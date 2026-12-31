#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "bfs_data_central.h"

#define CAP 16
#define INF_BYTE 255
#define BIG 1000000000
#define MAX_STATES 32768
#define HT_SIZE (1 << 18)

typedef struct {
    uint8_t vhat[28];
    uint8_t sigma[30];
    uint8_t theta;
} State;

static State states[MAX_STATES];
static int depth_arr[MAX_STATES];
static int ht_key[HT_SIZE];

static inline uint64_t hash_state(const State *s) {
    uint64_t h = 1469598103934665603ULL;
    const uint8_t *p = (const uint8_t *)s;
    for (size_t i = 0; i < sizeof(State); i++) {
        h ^= p[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static int find_or_insert(const State *s, int *n_states, int new_depth) {
    uint64_t h = hash_state(s) & (HT_SIZE - 1);
    while (ht_key[h] != -1) {
        int idx = ht_key[h];
        if (memcmp(&states[idx], s, sizeof(State)) == 0) return idx;
        h = (h + 1) & (HT_SIZE - 1);
    }
    int idx = (*n_states)++;
    if (idx >= MAX_STATES) { fprintf(stderr, "MAX_STATES exceeded\n"); exit(2); }
    states[idx] = *s;
    depth_arr[idx] = new_depth;
    ht_key[h] = idx;
    return idx;
}

static int transitions_for_ci_pq(const State *cur, int ci, int p, int q, State *nxt,
                                 int *out_diff, int *out_det_fail, int *out_inv_fail,
                                 int *out_spurious16, int *out_vhatmax, int *out_minb0, int *out_minT) {
    int raw_v[28];
    int vmin = BIG;
    for (int j = 0; j < 28; j++) {
        int best = BIG;
        for (int i = 0; i < 28; i++) {
            int val = (int)cur->vhat[i] + NMAT28[ci][i][j];
            if (val < best) best = val;
        }
        raw_v[j] = best;
        if (best < vmin) vmin = best;
    }
    int vmax_local = 0;
    for (int j = 0; j < 28; j++) {
        int vh = raw_v[j] - vmin;
        if (vh > vmax_local) vmax_local = vh;
        if (vh < 0 || vh > 255) *out_inv_fail = 1;
        nxt->vhat[j] = (uint8_t)vh;
    }
    if (vmax_local > *out_vhatmax) *out_vhatmax = vmax_local;

    int raw_x[30];
    int best_lt16_arr[30];
    int xmin = BIG;
    int has_cap16_input[30];
    for (int t = 0; t < 30; t++) {
        int best_lt16 = BIG;
        int best_ge16 = BIG;
        for (int s = 0; s < 30; s++) {
            int e = EEXC12[ci][s][t];
            if (e >= 999) continue;
            uint8_t sig = cur->sigma[s];
            if (sig == INF_BYTE) continue;
            int b = BOF30[s];
            int cost = e + p * (7 - b) + (b == 0 ? q : 0);
            if (sig < CAP) {
                int val = (int)sig + cost;
                if (val < best_lt16) best_lt16 = val;
            } else {
                int val = CAP + cost;
                if (val < best_ge16) best_ge16 = val;
            }
        }
        best_lt16_arr[t] = best_lt16;
        int best = best_lt16 < best_ge16 ? best_lt16 : best_ge16;
        raw_x[t] = best;
        has_cap16_input[t] = (best_ge16 < BIG && best_lt16 == BIG);
        if (best < xmin) xmin = best;
    }

    if (xmin >= BIG) { *out_inv_fail = 1; return 0; }
    *out_minT = xmin;
    if (xmin < 0 || xmin > 8) *out_inv_fail = 1;

    /* Determinism check: every cap16 input must be >= min(best_lt16[t], xmin + CAP) */
    for (int t = 0; t < 30; t++) {
        int cap_thresh = xmin + CAP;
        int thresh = best_lt16_arr[t] < cap_thresh ? best_lt16_arr[t] : cap_thresh;
        for (int s = 0; s < 30; s++) {
            int e = EEXC12[ci][s][t];
            if (e >= 999) continue;
            if (cur->sigma[s] == CAP) {
                int b = BOF30[s];
                int lb = CAP + e + p * (7 - b) + (b == 0 ? q : 0);
                if (lb < thresh) *out_det_fail = 1;
            }
        }
    }

    for (int t = 0; t < 30; t++) {
        if (raw_x[t] >= BIG) {
            nxt->sigma[t] = INF_BYTE;
        } else {
            int rel = raw_x[t] - xmin;
            if (rel >= CAP) {
                nxt->sigma[t] = CAP;
                if (has_cap16_input[t]) (*out_spurious16)++;
            } else {
                nxt->sigma[t] = (uint8_t)rel;
            }
        }
    }

    /* Check sigma[(0,7)] == 0 (index 29) and min_{b=0} sigma < CAP */
    if (nxt->sigma[29] != 0) *out_inv_fail = 1;
    int minb0 = BIG;
    for (int t = 0; t < 30; t++) {
        if (BOF30[t] == 0 && nxt->sigma[t] < minb0) minb0 = nxt->sigma[t];
    }
    *out_minb0 = minb0;
    if (minb0 >= CAP) *out_inv_fail = 1;

    int theta_new = (int)cur->theta + BASE12[ci] + xmin - vmin;
    if (theta_new < 0 || theta_new > 255) *out_inv_fail = 1;
    nxt->theta = (uint8_t)theta_new;

    int val_28 = BIG;
    for (int j = 0; j < 28; j++) {
        int val = (int)nxt->vhat[j] + FIN28[j];
        if (val < val_28) val_28 = val;
    }
    *out_diff = val_28 - (minb0 + theta_new);
    return 1;
}

int main(void) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    for (int i = 0; i < HT_SIZE; i++) ht_key[i] = -1;

    State init;
    int imin = BIG;
    for (int i = 0; i < 28; i++) if (INIT28[i] < imin) imin = INIT28[i];
    for (int i = 0; i < 28; i++) init.vhat[i] = (uint8_t)(INIT28[i] - imin);
    for (int s = 0; s < 30; s++) init.sigma[s] = (AOF30[s] == 0) ? 0 : INF_BYTE;
    init.theta = (uint8_t)(-imin); /* 158 */

    int n_states = 0;
    find_or_insert(&init, &n_states, 0);

    /* Build list of combos (ci, p, q) with p <= 25 (if MC==2 else 0), q <= 25 (if N2C==3 else 0) */
    int c_ci[1024], c_p[1024], c_q[1024], n_combos = 0;
    for (int ci = 0; ci < 12; ci++) {
        int pmax = (MC12[ci] == 2) ? 25 : 0;
        int qmax = (N2C12[ci] == 3) ? 25 : 0;
        for (int p = 0; p <= pmax; p++) {
            for (int q = 0; q <= qmax; q++) {
                if (n_combos >= 1024) { fprintf(stderr, "combos overflow\n"); return 2; }
                c_ci[n_combos] = ci;
                c_p[n_combos] = p;
                c_q[n_combos] = q;
                n_combos++;
            }
        }
    }

    long long total_trans = 0;
    int diff_fail = 0, det_fail = 0, inv_fail = 0, spurious16 = 0;
    int vhatmax = 0, minb0max = 0, minTmin = BIG, minTmax = -BIG;
    int th_min = 999, th_max = -999, maxdepth = 0;

    for (int head = 0; head < n_states; head++) {
        if (depth_arr[head] > maxdepth) maxdepth = depth_arr[head];
        for (int k = 0; k < n_combos; k++) {
            State nxt;
            int diff = 0, df = 0, inf = 0, sp16 = 0, mb0 = 0, mT = 0;
            int ok = transitions_for_ci_pq(&states[head], c_ci[k], c_p[k], c_q[k], &nxt,
                                           &diff, &df, &inf, &sp16, &vhatmax, &mb0, &mT);
            total_trans++;
            if (!ok) { inv_fail++; continue; }
            if (diff != 0) diff_fail++;
            if (df) det_fail++;
            if (inf) inv_fail++;
            spurious16 += sp16;
            if (mb0 > minb0max) minb0max = mb0;
            if (mT < minTmin) minTmin = mT;
            if (mT > minTmax) minTmax = mT;
            if (nxt.theta < th_min) th_min = nxt.theta;
            if (nxt.theta > th_max) th_max = nxt.theta;
            find_or_insert(&nxt, &n_states, depth_arr[head] + 1);
        }
    }

    /* Coordinatewise & joint saturation verification on all 9,899 reachable states */
    long long sat_checks = 0;
    int sat_fail = 0;
    int test_vals[5] = {26, 27, 60, 100, 1000};
    int joint_vals[9][2] = {
        {26, 26}, {27, 60}, {60, 27}, {100, 100}, {1000, 1000},
        {25, 1000}, {1000, 25}, {26, 25}, {25, 26}
    };
    for (int idx = 0; idx < n_states; idx++) {
        for (int ci = 0; ci < 12; ci++) {
            if (MC12[ci] == 2) {
                State ref, alt;
                int d1 = 0, f1 = 0, i1 = 0, s1 = 0, v1 = 0, m1 = 0, t1 = 0;
                int ok_r = transitions_for_ci_pq(&states[idx], ci, 25, 0, &ref, &d1, &f1, &i1, &s1, &v1, &m1, &t1);
                for (int tv = 0; tv < 5; tv++) {
                    int d2 = 0, f2 = 0, i2 = 0, s2 = 0, v2 = 0, m2 = 0, t2 = 0;
                    int ok_t = transitions_for_ci_pq(&states[idx], ci, test_vals[tv], 0, &alt, &d2, &f2, &i2, &s2, &v2, &m2, &t2);
                    sat_checks++;
                    if (!ok_r || !ok_t || d2 || f2 || i2 || s2 || memcmp(&ref, &alt, sizeof(State)) != 0) sat_fail++;
                }
            }
            if (N2C12[ci] == 3) {
                State ref, alt;
                int d1 = 0, f1 = 0, i1 = 0, s1 = 0, v1 = 0, m1 = 0, t1 = 0;
                int ok_r = transitions_for_ci_pq(&states[idx], ci, 0, 25, &ref, &d1, &f1, &i1, &s1, &v1, &m1, &t1);
                for (int tv = 0; tv < 5; tv++) {
                    int d2 = 0, f2 = 0, i2 = 0, s2 = 0, v2 = 0, m2 = 0, t2 = 0;
                    int ok_t = transitions_for_ci_pq(&states[idx], ci, 0, test_vals[tv], &alt, &d2, &f2, &i2, &s2, &v2, &m2, &t2);
                    sat_checks++;
                    if (!ok_r || !ok_t || d2 || f2 || i2 || s2 || memcmp(&ref, &alt, sizeof(State)) != 0) sat_fail++;
                }
            }
        }
        /* Joint (p, q) saturation on ci = 11 (MC=2, N2C=3) vs (25, 25) */
        {
            State ref, alt;
            int d1 = 0, f1 = 0, i1 = 0, s1 = 0, v1 = 0, m1 = 0, t1 = 0;
            int ok_r = transitions_for_ci_pq(&states[idx], 11, 25, 25, &ref, &d1, &f1, &i1, &s1, &v1, &m1, &t1);
            for (int jv = 0; jv < 9; jv++) {
                int d2 = 0, f2 = 0, i2 = 0, s2 = 0, v2 = 0, m2 = 0, t2 = 0;
                int ok_t = transitions_for_ci_pq(&states[idx], 11, joint_vals[jv][0], joint_vals[jv][1],
                                                 &alt, &d2, &f2, &i2, &s2, &v2, &m2, &t2);
                sat_checks++;
                if (!ok_r || !ok_t || d2 || f2 || i2 || s2 || memcmp(&ref, &alt, sizeof(State)) != 0) sat_fail++;
            }
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);

    printf("{\n");
    printf("  \"n_combos\": %d,\n", n_combos);
    printf("  \"states\": %d,\n", n_states);
    printf("  \"maxdepth\": %d,\n", maxdepth);
    printf("  \"transitions\": %lld,\n", total_trans);
    printf("  \"diff_fail\": %d,\n", diff_fail);
    printf("  \"det_fail\": %d,\n", det_fail);
    printf("  \"inv_fail\": %d,\n", inv_fail);
    printf("  \"spurious16\": %d,\n", spurious16);
    printf("  \"vhatmax\": %d,\n", vhatmax);
    printf("  \"minb0max\": %d,\n", minb0max);
    printf("  \"minT_range\": [%d, %d],\n", minTmin, minTmax);
    printf("  \"theta_range\": [%d, %d],\n", th_min, th_max);
    printf("  \"sat_checks\": %lld,\n", sat_checks);
    printf("  \"sat_fail\": %d,\n", sat_fail);
    printf("  \"runtime_s\": %.4f\n", elapsed);
    printf("}\n");
    return (diff_fail || det_fail || inv_fail || spurious16 || sat_fail) ? 1 : 0;
}
