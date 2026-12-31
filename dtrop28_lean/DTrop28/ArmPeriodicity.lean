import DTrop28.GraphOpt

namespace DTrop28.ArmPeriodicity

open DTrop28.GraphOpt

/-- Shift-equivariance of `optMin` under adding a constant inside `Option.map`. -/
private theorem optMin_map_add (a b : Option Nat) (c : Nat) :
    optMin (a.map (· + c)) (b.map (· + c)) = (optMin a b).map (· + c) := by
  cases a <;> cases b <;> simp [optMin] <;> omega

/-- Shift-equivariance of `List.foldl` with `optMin`. -/
private theorem foldl_optMin_map_add {α : Type} (xs : List α) (acc : Option Nat)
    (f : α → Option Nat) (c : Nat) :
    xs.foldl (fun a x => optMin a ((f x).map (· + c))) (acc.map (· + c)) =
    (xs.foldl (fun a x => optMin a (f x)) acc).map (· + c) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, optMin_map_add]
    exact ih (optMin acc (f x))

/-- Shift-equivariance of `foldOptMin`. -/
private theorem foldOptMin_map_add {α : Type} (xs : List α) (f : α → Option Nat) (c : Nat) :
    foldOptMin xs (fun x => (f x).map (· + c)) = (foldOptMin xs f).map (· + c) := by
  simpa [foldOptMin] using foldl_optMin_map_add xs none f c

/-- One backward DP step on the 81-state `(pp, p)` arm state space. -/
def stepArmDP (prev : Fin 9 → Fin 9 → Option Nat) (pp p : Fin 9) : Option Nat :=
  foldOptMin fin9List fun q =>
    if p.val + h pp.val + h q.val ≥ 7 then
      (prev p q).map (· + p.val)
    else
      none

/-- Exact 81-state backward arm DP table for length `L` given `(pp, p)`. -/
def armDP : Nat → Fin 9 → Fin 9 → Option Nat
  | 0, _, _ => none
  | 1, pp, p => if p.val + h pp.val ≥ 7 then some p.val else none
  | L + 2, pp, p => stepArmDP (armDP (L + 1)) pp p

/-- `stepArmDP` commutes with adding a constant `c` to every DP entry. -/
theorem stepArmDP_shift (prev : Fin 9 → Fin 9 → Option Nat) (c : Nat) (pp p : Fin 9) :
    stepArmDP (fun a b => (prev a b).map (· + c)) pp p =
    (stepArmDP prev pp p).map (· + c) := by
  unfold stepArmDP
  rw [← foldOptMin_map_add]
  congr 1
  funext q
  split
  · cases hprev : prev p q <;> simp [hprev, Nat.add_right_comm]
  · rfl

/-- Base periodicity identity verified directly by kernel `decide`. -/
theorem armDP_5_eq_2_add_8 :
    ∀ pp p : Fin 9, armDP 5 pp p = (armDP 2 pp p).map (· + 8) := by
  decide

/-- Unconditional period-3 shift identity for `armDP` for all `L ≥ 2`. -/
theorem armDP_period3 (L : Nat) (hL : L ≥ 2) :
    ∀ pp p : Fin 9, armDP (L + 3) pp p = (armDP L pp p).map (· + 8) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  induction k with
  | zero => exact armDP_5_eq_2_add_8
  | succ k ih =>
    intro pp p
    change stepArmDP (armDP (k + 5)) pp p = (stepArmDP (armDP (k + 2)) pp p).map (· + 8)
    have hfun : armDP (k + 5) = fun a b => (armDP (k + 2) a b).map (· + 8) := by
      funext a b
      exact ih (by omega) a b
    rw [hfun]
    exact stepArmDP_shift (armDP (k + 2)) 8 pp p

/-- Exact arm cost indexed by length `L`, spine label `x : Fin 9`, and head help `d : Fin 8`. -/
def armCost (L : Nat) (x : Fin 9) (d : Fin 8) : Option Nat :=
  if d.val = 0 then
    optMin (armDP L x ⟨0, by decide⟩) (armDP L x ⟨1, by decide⟩)
  else
    armDP L x ⟨d.val + 1, by omega⟩

/-- Unconditional period-3 shift identity for `armCost` for all `L ≥ 2`. -/
theorem armCost_period3 (L : Nat) (hL : L ≥ 2) (x : Fin 9) (d : Fin 8) :
    armCost (L + 3) x d = (armCost L x d).map (· + 8) := by
  unfold armCost
  split
  · rw [armDP_period3 L hL x ⟨0, by decide⟩, armDP_period3 L hL x ⟨1, by decide⟩]
    exact optMin_map_add _ _ 8
  · exact armDP_period3 L hL x ⟨d.val + 1, by omega⟩

private theorem armBase_add_3 (L : Nat) : armBase (L + 3) = armBase L + 8 := by
  unfold armBase
  have hdiv : (L + 3) / 3 = L / 3 + 1 := by omega
  have hmod : (L + 3) % 3 = L % 3 := by omega
  rw [hdiv, hmod]
  dsimp only
  split <;> omega

private theorem armExcess_add_3 (L a d : Nat) (hL : L ≥ 2) :
    armExcess (L + 3) a d = armExcess L a d := by
  unfold armExcess
  have h1 : L + 3 ≠ 0 := by omega
  have h2 : L + 3 ≠ 1 := by omega
  have h3 : L ≠ 0 := by omega
  have h4 : L ≠ 1 := by omega
  have hmod : (L + 3) % 3 = L % 3 := by omega
  simp [h1, h2, h3, h4, hmod]

private theorem arm_closed_form_base_1 :
    ∀ x : Fin 9, ∀ d : Fin 8,
      armCost 1 x d = (armExcess 1 (h x.val) d.val).map (· + armBase 1) := by
  decide

private theorem arm_closed_form_base_2 :
    ∀ x : Fin 9, ∀ d : Fin 8,
      armCost 2 x d = (armExcess 2 (h x.val) d.val).map (· + armBase 2) := by
  decide

private theorem arm_closed_form_base_3 :
    ∀ x : Fin 9, ∀ d : Fin 8,
      armCost 3 x d = (armExcess 3 (h x.val) d.val).map (· + armBase 3) := by
  decide

private theorem arm_closed_form_base_4 :
    ∀ x : Fin 9, ∀ d : Fin 8,
      armCost 4 x d = (armExcess 4 (h x.val) d.val).map (· + armBase 4) := by
  decide

/-- Unconditional arm periodicity: exact closed form of `armCost L x d` for all `L ≥ 1`. -/
theorem arm_periodicity_unconditional (L : Nat) (hL : L ≥ 1) (x : Fin 9) (d : Fin 8) :
    armCost L x d = (armExcess L (h x.val) d.val).map (· + armBase L) := by
  if h1 : L = 1 then
    subst h1; exact arm_closed_form_base_1 x d
  else if h2 : L = 2 then
    subst h2; exact arm_closed_form_base_2 x d
  else if h3 : L = 3 then
    subst h3; exact arm_closed_form_base_3 x d
  else if h4 : L = 4 then
    subst h4; exact arm_closed_form_base_4 x d
  else
    have hsub : L - 3 ≥ 2 := by omega
    have hEq : L = (L - 3) + 3 := by omega
    rw [hEq, armCost_period3 (L - 3) hsub x d,
      arm_periodicity_unconditional (L - 3) (by omega) x d,
      armExcess_add_3 (L - 3) (h x.val) d.val hsub,
      armBase_add_3 (L - 3)]
    cases armExcess (L - 3) (h x.val) d.val with
    | none => rfl
    | some v => simp [Nat.add_assoc]
termination_by L

/-- Spine labels `0` and `1` induce identical arm costs for all `L ≥ 1` and `d : Fin 8`. -/
theorem armCost_zero_eq_one (L : Nat) (hL : L ≥ 1) (d : Fin 8) :
    armCost L ⟨0, by decide⟩ d = armCost L ⟨1, by decide⟩ d := by
  rw [arm_periodicity_unconditional L hL ⟨0, by decide⟩ d,
      arm_periodicity_unconditional L hL ⟨1, by decide⟩ d]
  rfl

end DTrop28.ArmPeriodicity
