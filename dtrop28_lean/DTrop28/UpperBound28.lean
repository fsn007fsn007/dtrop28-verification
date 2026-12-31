import DTrop28.MinPlus
import DTrop28.Data28
import DTrop28.ColumnReduction

namespace DTrop28.UpperBound28

open DTrop28.MinPlus
open DTrop28.Data28
open DTrop28.ColumnReduction

/-- Exact base-cost shift for a column `C` relative to its canonical class `colClass C`. -/
def colShift (C : List Nat) : Int :=
  colBase C - base12 (colClass C)

/-- The canonical 28-state min-plus automaton over `ℤ ∪ {+∞}` (using only finite
    integer entries), lifted to any linearly ordered abelian group `α` via an
    order-preserving additive homomorphism `φ : Int →+ α`. -/
def automaton28 (α : Type) [LinearOrderedAddCommGroup α] (φ : OrderAddHom Int α) :
    MinPlusAutomaton (List Nat) α 28 where
  init := fun i => WithTop.coe (φ.toFun (init28 i))
  fin := fun i => WithTop.coe (φ.toFun (fin28 i))
  trans := fun C i j =>
    WithTop.coe (φ.toFun (nmat28 (colClass C) i j + colShift C))

/-- Abstract closure-invariance wrapper (NOT a formalization of the finite cap-16 BFS).
    Given any state space `State`, initial state `s0`, transition `step`, and predicate `InS`
    containing `s0` and closed under `step`, every reachable state `run s0 w` lies in `InS`.
    The actual 9,899-state / 8,037,988-transition cap-16 BFS closure, determinism checks,
    and readout identity are proved in Paper Proposition 5.1 and verified externally in C. -/
structure FiniteClosureCert (Alph State : Type) where
  s0 : State
  step : State → Alph → State
  InS : State → Prop
  init_mem : InS s0
  closed : ∀ s c, InS s → InS (step s c)

def FiniteClosureCert.run {Alph State : Type} (C : FiniteClosureCert Alph State) :
    State → List Alph → State
  | s, [] => s
  | s, c :: cs => C.run (C.step s c) cs

theorem FiniteClosureCert.run_mem {Alph State : Type} (C : FiniteClosureCert Alph State)
    (s : State) (hs : C.InS s) (w : List Alph) : C.InS (C.run s w) := by
  induction w generalizing s with
  | nil => exact hs
  | cons c cs ih => exact ih (C.step s c) (C.closed s c hs)

theorem FiniteClosureCert.eval_mem {Alph State : Type} (C : FiniteClosureCert Alph State)
    (w : List Alph) : C.InS (C.run C.s0 w) :=
  C.run_mem C.s0 C.init_mem w

/-- Two-line invariance wrapper applying `FiniteClosureCert.eval_mem` to an externally supplied
    soundness hypothesis `hSound`. Does not formalize cap-16 BFS transitions or discrepancies. -/
theorem bfs_closure_implies_exact_eval
    {α : Type} [LinearOrderedAddCommGroup α] (φ : OrderAddHom Int α)
    {State : Type} (C : FiniteClosureCert (List Nat) State)
    (γ : List (List Nat) → Int)
    (hSound : ∀ w : List (List Nat), w ≠ [] → C.InS (C.run C.s0 w) →
      (automaton28 α φ).eval w = WithTop.coe (φ.toFun (γ w))) :
    ∀ w : List (List Nat), w ≠ [] →
      (automaton28 α φ).eval w = WithTop.coe (φ.toFun (γ w)) := by
  intro w hw
  exact hSound w hw (C.eval_mem w)

end DTrop28.UpperBound28
