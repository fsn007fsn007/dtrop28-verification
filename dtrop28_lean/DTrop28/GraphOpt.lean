namespace DTrop28.GraphOpt

/-- Effective help contributed by a vertex with label `t` (`max (t - 1) 0`). -/
def h (t : Nat) : Nat := t - 1

/-- A column is the list of arm lengths (`L ≥ 1`) attached to a spine vertex. -/
abbrev Column := List Nat

/-- A spine profile is a (nonempty) list of columns along the spine path. -/
abbrev Profile := List Column

/-- Exact feasibility predicate for an arm `[f₁, ..., f_L]` attached to spine label `x`. -/
def ArmFeasible (x : Nat) : List Nat → Prop
  | [] => False
  | [f₁] => f₁ ≤ 8 ∧ f₁ + h x ≥ 7
  | f₁ :: f₂ :: rest => f₁ ≤ 8 ∧ f₁ + h x + h f₂ ≥ 7 ∧ ArmFeasible f₁ (f₂ :: rest)

/-- Period-3 baseline cost for an arm of length `L`. -/
def armBase (L : Nat) : Nat :=
  let m := L / 3
  if L % 3 < 2 then 8 * m else 8 * (m + 1) - 1

/-- Exact closed-form excess over `armBase L` for arm length `L`, spine help `a = h x`,
    and head help `d = h (f(u₁))`. -/
def armExcess (L a d : Nat) : Option Nat :=
  if L = 0 then
    none
  else if L = 1 then
    if d = 0 then
      if a = 7 then some 0 else if a = 6 then some 1 else none
    else
      if a + d ≥ 6 then some (d + 1) else none
  else if L % 3 = 2 then
    some (if d = 0 ∧ a ≥ 1 then 0 else 1)
  else if L % 3 = 0 then
    some (d + if d ≥ 1 ∧ a + d ≤ 5 then 1 else 0)
  else
    let base := max (7 - a) (if d ≥ 1 then d + 1 else 0)
    let extra := if a ≥ 1 ∧ a + d ≤ 5 ∧ !(a == 1 && d == 0) then 1 else 0
    some (base + extra)

/-- Minimum of two optional natural numbers (`none` represents `+∞`). -/
def optMin : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-- Addition of two optional natural numbers (`none` represents `+∞`). -/
def optAdd : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

/-- Fold `optMin` over a list. -/
def foldOptMin {α : Type} (xs : List α) (f : α → Option Nat) : Option Nat :=
  xs.foldl (fun acc x => optMin acc (f x)) none

/-- Explicit list of all values in `Fin 8`. -/
def fin8List : List (Fin 8) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]

/-- Explicit list of all values in `Fin 9`. -/
def fin9List : List (Fin 9) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩]

/-- Convolution of a single arm's supply options (`d : Fin 8`) into an existing supply table
    indexed by capped total help `s ∈ {0, ..., 7}`. -/
def convolveArm (table : Fin 8 → Option Nat) (acc : Fin 8 → Option Nat) : Fin 8 → Option Nat :=
  fun target =>
    foldOptMin fin8List fun s =>
      foldOptMin fin8List fun d =>
        if min 7 (s.val + d.val) == target.val then
          optAdd (acc s) (table d)
        else
          none

/-- Total arm supply cost table for a column attached to a spine vertex with label `x`. -/
def columnSupply (armTable : Nat → Fin 9 → Fin 8 → Option Nat) (col : Column) (x : Fin 9) :
    Fin 8 → Option Nat :=
  let init : Fin 8 → Option Nat := fun s => if s.val == 0 then some 0 else none
  col.foldl (fun acc L => convolveArm (armTable L x) acc) init

/-- Suffix minimum over `s ∈ [req, 7]`. -/
def suffixMin (supply : Fin 8 → Option Nat) (req : Nat) : Option Nat :=
  foldOptMin fin8List fun s =>
    if s.val ≥ req then supply s else none

/-- Minimum cost for a single spine vertex with label `cur`, left neighbor label `left`,
    right neighbor label `right`, and attached arm column `col`. -/
def nodeCost (armTable : Nat → Fin 9 → Fin 8 → Option Nat) (col : Column)
    (left : Nat) (cur : Fin 9) (right : Nat) : Option Nat :=
  let req := 7 - (cur.val + h left + h right)
  optAdd (some cur.val) (suffixMin (columnSupply armTable col cur) req)

/-- Exact uncapped tree DP over spine labels `x_i ∈ Fin 9` and arm supply convolution `0..7`
    with suffix minimum. -/
def exactTreeDP (armTable : Nat → Fin 9 → Fin 8 → Option Nat) (P : Profile) : Option Nat :=
  match P with
  | [] => none
  | [c₀] =>
    foldOptMin fin9List fun x₀ =>
      nodeCost armTable c₀ 0 x₀ 0
  | c₀ :: c₁ :: rest =>
    let init : Fin 9 → Fin 9 → Option Nat := fun x₀ x₁ =>
      nodeCost armTable c₀ 0 x₀ x₁.val
    let rec go (dp : Fin 9 → Fin 9 → Option Nat) (cur : Column) (tail : List Column) : Option Nat :=
      match tail with
      | [] =>
        foldOptMin fin9List fun prev =>
          foldOptMin fin9List fun x =>
            optAdd (dp prev x) (nodeCost armTable cur prev.val x 0)
      | nxt :: more =>
        let dp' : Fin 9 → Fin 9 → Option Nat := fun x y =>
          foldOptMin fin9List fun prev =>
            optAdd (dp prev x) (nodeCost armTable cur prev.val x y.val)
        go dp' nxt more
    go init c₁ rest

end DTrop28.GraphOpt
