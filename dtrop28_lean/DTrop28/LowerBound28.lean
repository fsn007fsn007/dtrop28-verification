import DTrop28.MinPlus
import DTrop28.Data28

namespace DTrop28.LowerBound28

open DTrop28.MinPlus
open DTrop28.Data28

/-- Lifting strict fooling-set inequalities along any order-preserving
    additive group homomorphism `φ : Int →+ α`. -/
theorem cert28_margins_pos_hom {α : Type} [LinearOrderedAddCommGroup α]
    (φ : OrderAddHom Int α) :
    ∀ i j : Fin 28, i ≠ j →
      LinearOrderedAddCommGroup.lt
        (LinearOrderedAddCommGroup.add (φ.toFun (certM i i)) (φ.toFun (certM j j)))
        (LinearOrderedAddCommGroup.add (φ.toFun (certM i j)) (φ.toFun (certM j i))) := by
  intro i j hij
  rw [← φ.map_add, ← φ.map_add]
  exact φ.map_lt (cert28_margins_pos i j hij)

/-- Conditional Lower Bound (given hEval on CERT28) `d_trop(7) ≥ 28` over ANY linearly ordered
    abelian group `α` adjoined with `+∞` (in particular `ℤ ∪ {+∞}`,
    `ℚ ∪ {+∞}`, and `ℝ ∪ {+∞}`), via any order-preserving additive
    homomorphism `φ : Int →+ α`. -/
theorem d_trop_7_ge_28_general {α : Type} [LinearOrderedAddCommGroup α]
    (φ : OrderAddHom Int α) {d : Nat}
    (A : MinPlusAutomaton (List Nat) α d)
    (hEval : ∀ i j : Fin 28, A.eval (certP i ++ certQ j) = WithTop.coe (φ.toFun (certM i j))) :
    28 ≤ d :=
  fooling_set_lower_bound A certP certQ (fun i j => φ.toFun (certM i j))
    hEval (cert28_margins_pos_hom φ)

/-- Specialization of `d_trop_7_ge_28_general` to `ℤ ∪ {+∞}`. -/
theorem d_trop_7_ge_28_Int {d : Nat}
    (A : MinPlusAutomaton (List Nat) Int d)
    (hEval : ∀ i j : Fin 28, A.eval (certP i ++ certQ j) = WithTop.coe (certM i j)) :
    28 ≤ d :=
  d_trop_7_ge_28_general (OrderAddHom.id Int) A hEval

end DTrop28.LowerBound28
