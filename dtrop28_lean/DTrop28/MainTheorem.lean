import DTrop28.MinPlus
import DTrop28.GraphOpt
import DTrop28.ArmPeriodicity
import DTrop28.Data28
import DTrop28.ColumnReduction
import DTrop28.LowerBound28
import DTrop28.UpperBound28

namespace DTrop28.MainTheorem

open DTrop28.MinPlus
open DTrop28.Data28
open DTrop28.LowerBound28
open DTrop28.UpperBound28

/-- A `d`-dimensional min-plus automaton over `(α, min, +)` computes `γ` exactly
    on all nonempty spine profiles `P ≠ []`. -/
def ComputesExact {α : Type} [LinearOrderedAddCommGroup α]
    (φ : OrderAddHom Int α) (γ : List (List Nat) → Int) (d : Nat) : Prop :=
  ∃ A : MinPlusAutomaton (List Nat) α d,
    ∀ P : List (List Nat), P ≠ [] → A.eval P = WithTop.coe (φ.toFun (γ P))

/-- `d` is the exact minimal min-plus automaton dimension for `γ` over `(α, min, +)`. -/
def IsMinDim {α : Type} [LinearOrderedAddCommGroup α]
    (φ : OrderAddHom Int α) (γ : List (List Nat) → Int) (d : Nat) : Prop :=
  ComputesExact φ γ d ∧ ∀ d' : Nat, ComputesExact φ γ d' → d ≤ d'

/-- Every `CERT28` instance `certP i ++ certQ j` is a nonempty spine profile. -/
theorem cert28_nonempty : ∀ i j : Fin 28, certP i ++ certQ j ≠ [] := by
  decide

/-- Conditional Assembly Schema for `d_trop(7) = 28` over any linearly ordered abelian group `α`
    adjoined with `+∞` (covering `ℤ ∪ {+∞}`, `ℚ ∪ {+∞}`, and `ℝ ∪ {+∞}`) and any strictly
    order-preserving additive homomorphism `φ : ℤ →+o α`.
    - The lower bound `28 ≤ d'` is proved inside Lean's kernel from `fooling_set_lower_bound`
      and `cert28_margins_pos`, conditional on the semantic-agreement hypothesis `hCert`
      identifying the embedded `certM` table with `γ` on the 784 `CERT28` instances
      (independently verified by exact tree DP in `verify_standalone.py`).
    - The upper bound `ComputesExact φ γ 28` is witnessed explicitly by `automaton28 α φ`,
      conditional on the exact-evaluation bridge `hUpper` (discharged externally by
      Theorem 4.3, Proposition 5.1, and the 9,899-state / 8,037,988-transition C BFS
      certificate in `bfs_central.c`). -/
theorem d_trop_7_eq_28_general {α : Type} [LinearOrderedAddCommGroup α]
    (φ : OrderAddHom Int α) (γ : List (List Nat) → Int)
    (hCert : ∀ i j : Fin 28, γ (certP i ++ certQ j) = certM i j)
    (hUpper : ∀ P : List (List Nat), P ≠ [] →
      (automaton28 α φ).eval P = WithTop.coe (φ.toFun (γ P))) :
    IsMinDim φ γ 28 := by
  constructor
  · exact ⟨automaton28 α φ, hUpper⟩
  · intro d' ⟨A, hA⟩
    apply d_trop_7_ge_28_general φ A
    intro i j
    rw [hA (certP i ++ certQ j) (cert28_nonempty i j), hCert i j]

/-- Specialization of the main theorem to `ℤ ∪ {+∞}`. -/
theorem d_trop_7_eq_28_Int (γ : List (List Nat) → Int)
    (hCert : ∀ i j : Fin 28, γ (certP i ++ certQ j) = certM i j)
    (hUpper : ∀ P : List (List Nat), P ≠ [] →
      (automaton28 Int (OrderAddHom.id Int)).eval P = WithTop.coe (γ P)) :
    IsMinDim (OrderAddHom.id Int) γ 28 :=
  d_trop_7_eq_28_general (OrderAddHom.id Int) γ hCert hUpper

end DTrop28.MainTheorem
