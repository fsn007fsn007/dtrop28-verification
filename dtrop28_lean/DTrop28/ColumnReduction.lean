/-
  DTrop28/ColumnReduction.lean
  Column class reduction, standalone supplyMin allocation identity (e1 vs e4) (L=1 vs L=4),
  kind-0 deletion arithmetic, and arithmetic saturation inequalities (p, q >= 25) (p ≥ 25, q ≥ 25).
  Independent module: Lean 4.14.0 core only (no Mathlib, no ArmPeriodicity/MinPlus deps).
-/

namespace DTrop28.ColumnReduction

/-- Base cost contribution of an arm of length `L`. -/
def armBase (L : Nat) : Int :=
  let m := L / 3
  let r := L % 3
  if r < 2 then (8 * m : Int) else (8 * (m + 1) - 1 : Int)

/-- Number of length-1 arms (kind 10) in a column. -/
def count10 (col : List Nat) : Nat :=
  (col.filter (· == 1)).length

/-- Number of arms of length `L > 1` with `L ≡ 1 (mod 3)` (kind 1). -/
def count1 (col : List Nat) : Nat :=
  (col.filter (fun L => L > 1 && L % 3 == 1)).length

/-- Number of arms of length `L ≡ 2 (mod 3)` (kind 2). -/
def count2 (col : List Nat) : Nat :=
  (col.filter (fun L => L % 3 == 2)).length

/-- Column class index in `Fin 12`: `4 * min (count10 + count1) 2 + min count2 3`. -/
def colClass (col : List Nat) : Fin 12 :=
  let m := Nat.min (count10 col + count1 col) 2
  let n2 := Nat.min (count2 col) 3
  ⟨4 * m + n2, by
    have hm : m ≤ 2 := Nat.min_le_right _ _
    have hn : n2 ≤ 3 := Nat.min_le_right _ _
    omega⟩

/-- Excess kind-1/10 arm count beyond the saturation threshold 2. -/
def colP (col : List Nat) : Nat :=
  (count10 col + count1 col) - 2

/-- Excess kind-2 arm count beyond the saturation threshold 3. -/
def colQ (col : List Nat) : Nat :=
  count2 col - 3

/-- Sum of `armBase` over all arms in a column. -/
def colBase (col : List Nat) : Int :=
  col.foldl (fun acc L => acc + armBase L) 0

/-- Helper `h(t) = max(0, t - 1)`. -/
def h (t : Nat) : Nat := t - 1

/-- Sentinel infinity for infeasible arm allocations. -/
def INF : Nat := 1000000

/-- Exact excess curve for arm length `L = 1` (`b = h(x)`). -/
def e1 (b d : Nat) : Nat :=
  if d == 0 then
    if b == 7 then 0 else if b == 6 then 1 else INF
  else if b + d ≥ 6 then d + 1 else INF

/-- Exact excess curve for arm length `L = 4` (and all `L > 1, L ≡ 1 mod 3`). -/
def e4 (b d : Nat) : Nat :=
  let base := Nat.max (7 - b) (if d ≥ 1 then d + 1 else 0)
  let extra := if b ≥ 1 && b + d ≤ 5 && !(b == 1 && d == 0) then 1 else 0
  base + extra

/-- Minimum of a function over `0, 1, ..., 7`. -/
def min8 (f : Nat → Nat) : Nat :=
  Nat.min (f 0) (Nat.min (f 1) (Nat.min (f 2) (Nat.min (f 3)
    (Nat.min (f 4) (Nat.min (f 5) (Nat.min (f 6) (f 7)))))))

/-- Minimum value of `f` over `0..7` is `≤ f d` for every `d < 8`. -/
private theorem min8_le (f : Nat → Nat) (d : Nat) (hd : d < 8) : min8 f ≤ f d := by
  unfold min8
  match d with
  | 0 => exact Nat.min_le_left _ _
  | 1 => exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  | 2 => exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
  | 3 => exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)))
  | 4 => exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))))
  | 5 => exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)))))
  | 6 => exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))))))
  | 7 => exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))))))
  | d + 8 => omega

private theorem min_le_min_left (a b c : Nat) (h : b ≤ c) : Nat.min a b ≤ Nat.min a c :=
  Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) h⟩

/-- If `∀ d < 8, c ≤ f d`, then `c ≤ min8 f`. -/
private theorem le_min8 (c : Nat) (f : Nat → Nat) (hc : ∀ d, d < 8 → c ≤ f d) : c ≤ min8 f := by
  unfold min8
  apply Nat.le_min.mpr; refine ⟨hc 0 (by omega), ?_⟩
  apply Nat.le_min.mpr; refine ⟨hc 1 (by omega), ?_⟩
  apply Nat.le_min.mpr; refine ⟨hc 2 (by omega), ?_⟩
  apply Nat.le_min.mpr; refine ⟨hc 3 (by omega), ?_⟩
  apply Nat.le_min.mpr; refine ⟨hc 4 (by omega), ?_⟩
  apply Nat.le_min.mpr; refine ⟨hc 5 (by omega), ?_⟩
  apply Nat.le_min.mpr; refine ⟨hc 6 (by omega), hc 7 (by omega)⟩

/-- Minimum excess cost (capped at `INF`) to supply at least `need` units using `m` identical
    arms of curve `e` at backbone parameter `b = h(x)`. -/
def supplyMin (e : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, need => if need == 0 then 0 else INF
  | m + 1, b, need =>
      min8 (fun d =>
        let c := e b d
        let r := supplyMin e m b (need - d)
        Nat.min INF (c + r))

/-- Monotonicity of `supplyMin` in `need`. -/
theorem supplyMin_mono (e : Nat → Nat → Nat) :
    ∀ m b n₁ n₂, n₁ ≤ n₂ → supplyMin e m b n₁ ≤ supplyMin e m b n₂
  | 0, _, n₁, n₂, hle => by
      simp only [supplyMin]
      by_cases h1 : n₁ = 0
      · simp [h1]
      · have h2 : n₂ ≠ 0 := by omega
        simp [h1, h2]
  | m + 1, b, n₁, n₂, hle => by
      simp only [supplyMin]
      apply le_min8
      intro d hd
      apply Nat.le_trans (min8_le _ d hd)
      have ih := supplyMin_mono e m b (n₁ - d) (n₂ - d) (by omega)
      apply min_le_min_left
      omega

/-- Pointwise domination: `e4 b d ≤ e1 b d` for all `b < 8` and `d < 8`. -/
private theorem e4_le_e1 : ∀ b d : Fin 8, e4 b.val d.val ≤ e1 b.val d.val := by
  decide

/-- Explicit dominating witness for `e1` over `e4`: `d' = d` when `b + d ≥ 6`, else `6 - b`. -/
private def domWitness (b d : Nat) : Nat :=
  if b + d ≥ 6 then d else 6 - b

private theorem domWitness_lt8 : ∀ b d : Fin 8, domWitness b.val d.val < 8 := by
  decide

private theorem domWitness_ge : ∀ b d : Fin 8, d.val ≤ domWitness b.val d.val := by
  decide

private theorem e1_domWitness_le_e4 :
    ∀ b d : Fin 8, e1 b.val (domWitness b.val d.val) ≤ e4 b.val d.val := by
  decide

/-- Standalone supplyMin allocation identity (e1 vs e4): replacing `m` arms of length `1` with `m` arms of
    length `4` yields the exact same minimum excess cost for all `m`, all `b < 8`, and all `need`. -/
theorem phi_one_eq_phi_four :
    ∀ m b need, b < 8 → supplyMin e1 m b need = supplyMin e4 m b need
  | 0, _, _, _ => rfl
  | m + 1, b, need, hb => by
      apply Nat.le_antisymm
      · -- supplyMin e1 ≤ supplyMin e4
        simp only [supplyMin]
        apply le_min8
        intro d hd
        let d' := domWitness b d
        have hd' : d' < 8 := domWitness_lt8 ⟨b, hb⟩ ⟨d, hd⟩
        have hdd' : d ≤ d' := domWitness_ge ⟨b, hb⟩ ⟨d, hd⟩
        have hle : e1 b d' ≤ e4 b d := e1_domWitness_le_e4 ⟨b, hb⟩ ⟨d, hd⟩
        apply Nat.le_trans (min8_le _ d' hd')
        change Nat.min INF (e1 b d' + supplyMin e1 m b (need - d')) ≤
               Nat.min INF (e4 b d + supplyMin e4 m b (need - d))
        rw [phi_one_eq_phi_four m b (need - d') hb]
        have hmono := supplyMin_mono e4 m b (need - d') (need - d) (by omega)
        apply min_le_min_left
        omega
      · -- supplyMin e4 ≤ supplyMin e1
        simp only [supplyMin]
        apply le_min8
        intro d hd
        apply Nat.le_trans (min8_le _ d hd)
        have hle : e4 b d ≤ e1 b d := e4_le_e1 ⟨b, hb⟩ ⟨d, hd⟩
        change Nat.min INF (e4 b d + supplyMin e4 m b (need - d)) ≤
               Nat.min INF (e1 b d + supplyMin e1 m b (need - d))
        rw [phi_one_eq_phi_four m b (need - d) hb]
        apply min_le_min_left
        omega

/-- Kind-0 deletion monotonicity: increasing `x` by `D` and capping at `8` never decreases `h`. -/
theorem kind0_h_mono (x D : Nat) : h x ≤ h (Nat.min 8 (x + D)) ∨ x > 8 := by
  unfold h
  by_cases hx : x ≤ 8
  · left
    have : x ≤ Nat.min 8 (x + D) := Nat.le_min.mpr ⟨hx, by omega⟩
    omega
  · right; omega

/-- Kind-0 deletion arithmetic for reachable `x ≤ 8`: `h(x) ≤ h(min 8 (x + D))`. -/
theorem kind0_h_mono_le8 (x D : Nat) (hx : x ≤ 8) : h x ≤ h (Nat.min 8 (x + D)) := by
  unfold h
  have : x ≤ Nat.min 8 (x + D) := Nat.le_min.mpr ⟨hx, by omega⟩
  omega

/-- Kind-0 deletion cost dominance: summing `e0 ≥ d` pointwise yields `sum e0 ≥ sum d`. -/
theorem kind0_sum_ge : ∀ (pairs : List (Nat × Nat)),
    (∀ p ∈ pairs, p.1 ≥ p.2) →
    (pairs.map Prod.fst).sum ≥ (pairs.map Prod.snd).sum
  | [], _ => Nat.le_refl 0
  | (e0, d) :: rest, hall => by
      have hhead : e0 ≥ d := hall (e0, d) (by simp)
      have htail := kind0_sum_ge rest (fun p hp => hall p (List.mem_cons_of_mem _ hp))
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Universal `p`-saturation cutoff (`p ≥ 25`):
    When `sigma_07 = 0`, `e_07 ≤ 17`, and `minT ≤ 8`, every transition with `b ≤ 6`
    incurs penalty `p * (7 - b) ≥ 25 > minT + 16`, strictly exceeding the cap-16 threshold. -/
theorem p_saturation_ge_25
    (p b minT e_07 sigma_07 : Nat)
    (_h_sigma : sigma_07 = 0)
    (_h_e07 : e_07 ≤ 17)
    (h_minT : minT ≤ 8)
    (hp : p ≥ 25)
    (hb : b ≤ 6) :
    p * (7 - b) > minT + 16 := by
  have hdiff : 7 - b ≥ 1 := by omega
  have hmul : p * (7 - b) ≥ p * 1 := Nat.mul_le_mul_left p hdiff
  omega

/-- Universal `q`-saturation cutoff (`q ≥ 25`):
    When `minT ≤ 8`, every `b = 0` transition incurs penalty `+ q ≥ 25 > minT + 16`,
    strictly exceeding the cap-16 threshold. -/
theorem q_saturation_ge_25
    (q minT : Nat)
    (h_minT : minT ≤ 8)
    (hq : q ≥ 25) :
    q > minT + 16 := by
  omega

end DTrop28.ColumnReduction
