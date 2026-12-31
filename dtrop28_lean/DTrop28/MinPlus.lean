namespace DTrop28.MinPlus

/-! # Linearly Ordered Abelian Groups -/

class LinearOrderedAddCommGroup (α : Type) where
  zero : α
  add : α → α → α
  neg : α → α
  le : α → α → Prop
  lt : α → α → Prop
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  add_left_neg : ∀ a : α, add (neg a) a = zero
  le_refl : ∀ a : α, le a a
  le_trans : ∀ {a b c : α}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : α}, le a b → le b a → a = b
  le_total : ∀ a b : α, le a b ∨ le b a
  add_le_add_left : ∀ {a b : α} (c : α), le a b → le (add c a) (add c b)
  lt_iff_le_not_le : ∀ a b : α, lt a b ↔ le a b ∧ ¬ le b a

namespace LinearOrderedAddCommGroup

section Basic
variable {α : Type} [LinearOrderedAddCommGroup α]

theorem add_zero (a : α) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : α) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem add_left_comm (a b c : α) : add a (add b c) = add b (add a c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem add_le_add_right {a b : α} (c : α) (h : le a b) : le (add a c) (add b c) := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left c h

theorem add_le_add {a b c d : α} (h₁ : le a b) (h₂ : le c d) :
    le (add a c) (add b d) :=
  le_trans (add_le_add_right c h₁) (add_le_add_left b h₂)

theorem le_of_add_le_add_left {a b c : α} (h : le (add c a) (add c b)) : le a b := by
  have h' : le (add (neg c) (add c a)) (add (neg c) (add c b)) :=
    add_le_add_left (neg c) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h'
  exact h'

theorem add_le_add_left_iff (a b c : α) : le (add c a) (add c b) ↔ le a b :=
  ⟨le_of_add_le_add_left, add_le_add_left c⟩

theorem not_lt_of_le {a b : α} (h : le b a) : ¬ lt a b := by
  intro hlt
  exact ((lt_iff_le_not_le a b).mp hlt).2 h

theorem le_of_lt {a b : α} (h : lt a b) : le a b :=
  ((lt_iff_le_not_le a b).mp h).1

theorem lt_irrefl (a : α) : ¬ lt a a :=
  not_lt_of_le (le_refl a)

end Basic

end LinearOrderedAddCommGroup

instance : LinearOrderedAddCommGroup Int where
  zero := 0
  add := (· + ·)
  neg := (-·)
  le := (· ≤ ·)
  lt := (· < ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  le_total := Int.le_total
  add_le_add_left := fun c h => Int.add_le_add_left h c
  lt_iff_le_not_le := fun a b => by
    omega

structure OrderAddHom (α β : Type) [LinearOrderedAddCommGroup α]
    [LinearOrderedAddCommGroup β] where
  toFun : α → β
  map_zero : toFun LinearOrderedAddCommGroup.zero = LinearOrderedAddCommGroup.zero
  map_add : ∀ a b : α,
    toFun (LinearOrderedAddCommGroup.add a b) =
      LinearOrderedAddCommGroup.add (toFun a) (toFun b)
  map_le : ∀ {a b : α},
    LinearOrderedAddCommGroup.le a b →
      LinearOrderedAddCommGroup.le (toFun a) (toFun b)
  map_lt : ∀ {a b : α},
    LinearOrderedAddCommGroup.lt a b →
      LinearOrderedAddCommGroup.lt (toFun a) (toFun b)

namespace OrderAddHom

def id (α : Type) [LinearOrderedAddCommGroup α] : OrderAddHom α α where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_le := fun h => h
  map_lt := fun h => h

def comp {α β γ : Type}
    [LinearOrderedAddCommGroup α]
    [LinearOrderedAddCommGroup β]
    [LinearOrderedAddCommGroup γ]
    (g : OrderAddHom β γ) (f : OrderAddHom α β) : OrderAddHom α γ where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := Eq.trans (congrArg g.toFun f.map_zero) g.map_zero
  map_add := fun a b => Eq.trans (congrArg g.toFun (f.map_add a b)) (g.map_add (f.toFun a) (f.toFun b))
  map_le := fun h => g.map_le (f.map_le h)
  map_lt := fun h => g.map_lt (f.map_lt h)

end OrderAddHom

/-! # WithTop Completion and Min-Plus Semiring Operations -/

inductive WithTop (α : Type) where
  | coe (a : α) : WithTop α
  | top : WithTop α

namespace WithTop

section Operations
variable {α : Type} [LinearOrderedAddCommGroup α]

def le : WithTop α → WithTop α → Prop
  | coe a, coe b => LinearOrderedAddCommGroup.le a b
  | _, top => True
  | top, coe _ => False

def add : WithTop α → WithTop α → WithTop α
  | coe a, coe b => coe (LinearOrderedAddCommGroup.add a b)
  | top, _ => top
  | _, top => top

noncomputable def min (x y : WithTop α) : WithTop α :=
  @ite (WithTop α) (le x y) (Classical.propDecidable (le x y)) x y

theorem le_refl (x : WithTop α) : le x x := by
  cases x with
  | coe a => exact LinearOrderedAddCommGroup.le_refl a
  | top => trivial

theorem le_trans {x y z : WithTop α} (hxy : le x y) (hyz : le y z) : le x z := by
  cases x <;> cases y <;> cases z
  · exact LinearOrderedAddCommGroup.le_trans hxy hyz
  · trivial
  · exact False.elim hyz
  · trivial
  · exact False.elim hxy
  · trivial
  · exact False.elim hyz
  · trivial

theorem le_antisymm {x y : WithTop α} (hxy : le x y) (hyx : le y x) : x = y := by
  cases x <;> cases y
  · exact congrArg coe (LinearOrderedAddCommGroup.le_antisymm hxy hyx)
  · exact False.elim hyx
  · exact False.elim hxy
  · rfl

theorem le_total (x y : WithTop α) : le x y ∨ le y x := by
  cases x <;> cases y
  · exact LinearOrderedAddCommGroup.le_total _ _
  · exact Or.inl trivial
  · exact Or.inr trivial
  · exact Or.inl trivial

theorem le_top (x : WithTop α) : le x top := by
  cases x <;> trivial

theorem min_le_left (x y : WithTop α) : le (min x y) x := by
  unfold min
  split
  · exact le_refl x
  · rename_i h
    cases le_total x y with
    | inl hxy => exact False.elim (h hxy)
    | inr hyx => exact hyx

theorem min_le_right (x y : WithTop α) : le (min x y) y := by
  unfold min
  split
  · rename_i h; exact h
  · exact le_refl y

theorem le_min {x y z : WithTop α} (hxy : le x y) (hxz : le x z) : le x (min y z) := by
  unfold min
  split
  · exact hxy
  · exact hxz

theorem min_eq_left_or_right (x y : WithTop α) : min x y = x ∨ min x y = y := by
  unfold min
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem min_eq_left {x y : WithTop α} (h : le x y) : min x y = x := by
  unfold min
  exact if_pos h

theorem min_eq_right {x y : WithTop α} (h : le y x) : min x y = y := by
  unfold min
  split
  · rename_i hxy; exact le_antisymm hxy h
  · rfl

theorem min_comm (x y : WithTop α) : min x y = min y x :=
  le_antisymm
    (le_min (min_le_right x y) (min_le_left x y))
    (le_min (min_le_right y x) (min_le_left y x))

theorem min_assoc (x y z : WithTop α) : min (min x y) z = min x (min y z) :=
  le_antisymm
    (le_min
      (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_min (le_trans (min_le_left _ _) (min_le_right _ _)) (min_le_right _ _)))
    (le_min
      (le_min (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      (le_trans (min_le_right _ _) (min_le_right _ _)))

theorem add_assoc (x y z : WithTop α) : add (add x y) z = add x (add y z) := by
  cases x <;> cases y <;> cases z <;> simp only [add]
  exact congrArg coe (LinearOrderedAddCommGroup.add_assoc _ _ _)

theorem add_comm (x y : WithTop α) : add x y = add y x := by
  cases x <;> cases y <;> simp only [add]
  exact congrArg coe (LinearOrderedAddCommGroup.add_comm _ _)

theorem top_add (x : WithTop α) : add top x = top := by
  cases x <;> rfl

theorem add_top (x : WithTop α) : add x top = top := by
  cases x <;> rfl

theorem add_le_add_left (x : WithTop α) {y z : WithTop α} (h : le y z) :
    le (add x y) (add x z) := by
  cases x <;> cases y <;> cases z
  · exact LinearOrderedAddCommGroup.add_le_add_left _ h
  · trivial
  · exact False.elim h
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

theorem add_le_add_right (z : WithTop α) {x y : WithTop α} (h : le x y) :
    le (add x z) (add y z) := by
  rw [add_comm x z, add_comm y z]
  exact add_le_add_left z h

theorem add_le_add {x₁ x₂ y₁ y₂ : WithTop α} (hx : le x₁ x₂) (hy : le y₁ y₂) :
    le (add x₁ y₁) (add x₂ y₂) :=
  le_trans (add_le_add_right y₁ hx) (add_le_add_left x₂ hy)

theorem add_min (x y z : WithTop α) : add x (min y z) = min (add x y) (add x z) := by
  cases min_eq_left_or_right y z with
  | inl hy =>
    have hyz : le y z := by
      rw [← hy]; exact min_le_right y z
    rw [hy, min_eq_left (add_le_add_left x hyz)]
  | inr hz =>
    have hzy : le z y := by
      rw [← hz]; exact min_le_left y z
    rw [hz, min_eq_right (add_le_add_left x hzy)]

theorem min_add (x y z : WithTop α) : add (min x y) z = min (add x z) (add y z) := by
  rw [add_comm (min x y) z, add_min, add_comm z x, add_comm z y]

noncomputable def finMin : {d : Nat} → (Fin d → WithTop α) → WithTop α
  | 0, _ => top
  | _ + 1, f => min (f ⟨0, Nat.zero_lt_succ _⟩) (finMin (fun i => f i.succ))

theorem finMin_le : {d : Nat} → (f : Fin d → WithTop α) → (i : Fin d) → le (finMin f) (f i)
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => min_le_left _ _
  | _ + 1, f, ⟨k + 1, hk⟩ =>
    le_trans (min_le_right _ _) (finMin_le (fun i => f i.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

theorem le_finMin : {d : Nat} → (f : Fin d → WithTop α) → (x : WithTop α) →
    (∀ i : Fin d, le x (f i)) → le x (finMin f)
  | 0, _, x, _ => le_top x
  | _ + 1, f, x, h =>
    le_min (h ⟨0, Nat.zero_lt_succ _⟩) (le_finMin (fun i => f i.succ) x (fun i => h i.succ))

theorem finMin_attained : {d : Nat} → (f : Fin d → WithTop α) → {x : α} →
    finMin f = coe x → ∃ i : Fin d, f i = coe x
  | 0, _, _, h => nomatch h
  | _ + 1, f, x, h => by
    change min (f ⟨0, Nat.zero_lt_succ _⟩) (finMin (fun i => f i.succ)) = coe x at h
    cases min_eq_left_or_right (f ⟨0, Nat.zero_lt_succ _⟩) (finMin (fun i => f i.succ)) with
    | inl h0 =>
      exact ⟨⟨0, Nat.zero_lt_succ _⟩, h0.symm.trans h⟩
    | inr htail =>
      have ⟨i, hi⟩ := finMin_attained (fun i => f i.succ) (htail.symm.trans h)
      exact ⟨i.succ, hi⟩

theorem finMin_add_left : {d : Nat} → (c : WithTop α) → (f : Fin d → WithTop α) →
    add c (finMin f) = finMin (fun i => add c (f i))
  | 0, c, _ => add_top c
  | _ + 1, c, f => by
    change add c (min (f ⟨0, Nat.zero_lt_succ _⟩) (finMin (fun i => f i.succ))) =
      min (add c (f ⟨0, Nat.zero_lt_succ _⟩)) (finMin (fun i => add c (f i.succ)))
    rw [add_min, finMin_add_left c (fun i => f i.succ)]

theorem finMin_add_right : {d : Nat} → (f : Fin d → WithTop α) → (c : WithTop α) →
    add (finMin f) c = finMin (fun i => add (f i) c)
  | 0, _, c => top_add c
  | _ + 1, f, c => by
    change add (min (f ⟨0, Nat.zero_lt_succ _⟩) (finMin (fun i => f i.succ))) c =
      min (add (f ⟨0, Nat.zero_lt_succ _⟩) c) (finMin (fun i => add (f i.succ) c))
    rw [min_add, finMin_add_right (fun i => f i.succ) c]

theorem finMin_comm {d₁ d₂ : Nat} (f : Fin d₁ → Fin d₂ → WithTop α) :
    finMin (fun i => finMin (fun j => f i j)) =
      finMin (fun j => finMin (fun i => f i j)) :=
  le_antisymm
    (le_finMin _ _ fun j => le_finMin _ _ fun i =>
      le_trans (finMin_le (fun i => finMin (fun j => f i j)) i) (finMin_le (fun j => f i j) j))
    (le_finMin _ _ fun i => le_finMin _ _ fun j =>
      le_trans (finMin_le (fun j => finMin (fun i => f i j)) j) (finMin_le (fun i => f i j) i))

theorem coe_of_add_eq_coe {x y : WithTop α} {z : α} (h : add x y = coe z) :
    ∃ a b : α, x = coe a ∧ y = coe b ∧ LinearOrderedAddCommGroup.add a b = z := by
  cases x with
  | top => cases y <;> nomatch h
  | coe a =>
    cases y with
    | top => nomatch h
    | coe b =>
      cases h
      exact ⟨a, b, rfl, rfl, rfl⟩

end Operations

end WithTop

/-! # Min-Plus (Tropical) Weighted Automata -/

structure MinPlusAutomaton (Alph : Type) (α : Type) [LinearOrderedAddCommGroup α] (d : Nat) where
  init : Fin d → WithTop α
  fin : Fin d → WithTop α
  trans : Alph → Fin d → Fin d → WithTop α

namespace MinPlusAutomaton

section Semantics
variable {Alph α : Type} [LinearOrderedAddCommGroup α] {d : Nat}

noncomputable def stepVec (A : MinPlusAutomaton Alph α d)
    (v : Fin d → WithTop α) (c : Alph) : Fin d → WithTop α :=
  fun j => WithTop.finMin (fun i => WithTop.add (v i) (A.trans c i j))

noncomputable def runVec (A : MinPlusAutomaton Alph α d)
    (v : Fin d → WithTop α) : List Alph → (Fin d → WithTop α)
  | [] => v
  | c :: cs => A.runVec (A.stepVec v c) cs

noncomputable def stepBack (A : MinPlusAutomaton Alph α d)
    (c : Alph) (w : Fin d → WithTop α) : Fin d → WithTop α :=
  fun i => WithTop.finMin (fun j => WithTop.add (A.trans c i j) (w j))

noncomputable def runBack (A : MinPlusAutomaton Alph α d) :
    List Alph → (Fin d → WithTop α) → (Fin d → WithTop α)
  | [], w => w
  | c :: cs, w => A.stepBack c (A.runBack cs w)

noncomputable def leftVec (A : MinPlusAutomaton Alph α d) (P : List Alph) : Fin d → WithTop α :=
  A.runVec A.init P

noncomputable def rightVec (A : MinPlusAutomaton Alph α d) (Q : List Alph) : Fin d → WithTop α :=
  A.runBack Q A.fin

noncomputable def eval (A : MinPlusAutomaton Alph α d) (w : List Alph) : WithTop α :=
  WithTop.finMin (fun i => WithTop.add (A.runVec A.init w i) (A.fin i))

theorem runVec_append (A : MinPlusAutomaton Alph α d) (v : Fin d → WithTop α)
    (P Q : List Alph) :
    A.runVec v (P ++ Q) = A.runVec (A.runVec v P) Q := by
  induction P generalizing v with
  | nil => rfl
  | cons c cs ih => exact ih (A.stepVec v c)

theorem dot_runVec_eq_runBack (A : MinPlusAutomaton Alph α d)
    (v : Fin d → WithTop α) (Q : List Alph) (w : Fin d → WithTop α) :
    WithTop.finMin (fun j => WithTop.add (A.runVec v Q j) (w j)) =
      WithTop.finMin (fun i => WithTop.add (v i) (A.runBack Q w i)) := by
  induction Q generalizing v with
  | nil => rfl
  | cons c cs ih =>
    calc
      WithTop.finMin (fun j => WithTop.add (A.runVec (A.stepVec v c) cs j) (w j))
          = WithTop.finMin (fun k => WithTop.add (A.stepVec v c k) (A.runBack cs w k)) :=
            ih (A.stepVec v c)
      _ = WithTop.finMin (fun k =>
            WithTop.finMin (fun i =>
              WithTop.add (WithTop.add (v i) (A.trans c i k)) (A.runBack cs w k))) := by
            congr 1; funext k
            exact WithTop.finMin_add_right (fun i => WithTop.add (v i) (A.trans c i k))
              (A.runBack cs w k)
      _ = WithTop.finMin (fun i =>
            WithTop.finMin (fun k =>
              WithTop.add (WithTop.add (v i) (A.trans c i k)) (A.runBack cs w k))) :=
            WithTop.finMin_comm _
      _ = WithTop.finMin (fun i =>
            WithTop.finMin (fun k =>
              WithTop.add (v i) (WithTop.add (A.trans c i k) (A.runBack cs w k)))) := by
            congr 1; funext i; congr 1; funext k
            exact WithTop.add_assoc (v i) (A.trans c i k) (A.runBack cs w k)
      _ = WithTop.finMin (fun i => WithTop.add (v i) (A.stepBack c (A.runBack cs w) i)) := by
            congr 1; funext i
            exact (WithTop.finMin_add_left (v i)
              (fun k => WithTop.add (A.trans c i k) (A.runBack cs w k))).symm

/-- Exact factorization (split) lemma for min-plus automaton evaluation on concatenated words. -/
theorem eval_append (A : MinPlusAutomaton Alph α d) (P Q : List Alph) :
    A.eval (P ++ Q) =
      WithTop.finMin (fun r => WithTop.add (A.leftVec P r) (A.rightVec Q r)) := by
  unfold eval leftVec rightVec
  rw [runVec_append]
  exact A.dot_runVec_eq_runBack (A.runVec A.init P) Q A.fin

end Semantics

end MinPlusAutomaton

/-! # Pigeonhole Principle and Universal Fooling-Set Lower Bound -/

theorem card_le_of_injective : ∀ {K d : Nat} (f : Fin K → Fin d),
    (∀ i j : Fin K, f i = f j → i = j) → K ≤ d
  | 0, d, _, _ => Nat.zero_le d
  | _ + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ _⟩)
  | k + 1, d' + 1, f, hInj => by
    let last : Fin (d' + 1) := ⟨d', Nat.lt_succ_self d'⟩
    let lastK : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let g : Fin k → Fin d' := fun i =>
      if h : (f i.castSucc).val < d' then
        ⟨(f i.castSucc).val, h⟩
      else
        ⟨(f lastK).val, by
          have hiEq : f i.castSucc = last := by
            apply Fin.ext
            dsimp only [last]
            omega
          have hne : f lastK ≠ f i.castSucc := fun heq => by
            have := hInj lastK i.castSucc heq
            exact Nat.ne_of_gt i.isLt (by simpa using congrArg Fin.val this)
          have hvalNe : (f lastK).val ≠ d' := fun hv =>
            hne (by apply Fin.ext; rw [hv, hiEq])
          omega⟩
    have hgInj : ∀ i j : Fin k, g i = g j → i = j := fun i j heq => by
      dsimp only [g] at heq
      split at heq <;> split at heq
      · have hfij : f i.castSucc = f j.castSucc := by
          apply Fin.ext
          have := congrArg Fin.val heq
          simpa using this
        have := hInj i.castSucc j.castSucc hfij
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · have hfkj : f i.castSucc = f lastK := by
          apply Fin.ext
          have := congrArg Fin.val heq
          simpa using this
        have := hInj i.castSucc lastK hfkj
        exact False.elim (Nat.ne_of_lt i.isLt (by simpa using congrArg Fin.val this))
      · have hfki : f lastK = f j.castSucc := by
          apply Fin.ext
          have := congrArg Fin.val heq
          simpa using this
        have := hInj lastK j.castSucc hfki
        exact False.elim (Nat.ne_of_gt j.isLt (by simpa using congrArg Fin.val this))
      · rename_i hni hnj
        have hfij : f i.castSucc = f j.castSucc := by
          apply Fin.ext
          omega
        have := hInj i.castSucc j.castSucc hfij
        exact Fin.ext (by simpa using congrArg Fin.val this)
    exact Nat.succ_le_succ (card_le_of_injective g hgInj)

/-- Universal min-plus fooling-set lower bound over any linearly ordered abelian group. -/
theorem fooling_set_lower_bound
    {Alph α : Type} [LinearOrderedAddCommGroup α] {d K : Nat}
    (A : MinPlusAutomaton Alph α d)
    (P Q : Fin K → List Alph)
    (m : Fin K → Fin K → α)
    (hEval : ∀ i j : Fin K, A.eval (P i ++ Q j) = WithTop.coe (m i j))
    (hFool : ∀ i j : Fin K, i ≠ j →
      LinearOrderedAddCommGroup.lt
        (LinearOrderedAddCommGroup.add (m i i) (m j j))
        (LinearOrderedAddCommGroup.add (m i j) (m j i))) :
    K ≤ d := by
  have hExists : ∀ i : Fin K,
      ∃ r : Fin d, ∃ u v : α,
        A.leftVec (P i) r = WithTop.coe u ∧
        A.rightVec (Q i) r = WithTop.coe v ∧
        LinearOrderedAddCommGroup.add u v = m i i := fun i => by
    have hdiag :
        WithTop.finMin (fun r => WithTop.add (A.leftVec (P i) r) (A.rightVec (Q i) r)) =
          WithTop.coe (m i i) := by
      rw [← A.eval_append (P i) (Q i), hEval i i]
    have ⟨r, hr⟩ := WithTop.finMin_attained _ hdiag
    have ⟨u, v, hu, hv, huv⟩ := WithTop.coe_of_add_eq_coe hr
    exact ⟨r, u, v, hu, hv, huv⟩
  let witness : Fin K → Fin d := fun i => Classical.choose (hExists i)
  have hWitness : ∀ i : Fin K,
      ∃ u v : α,
        A.leftVec (P i) (witness i) = WithTop.coe u ∧
        A.rightVec (Q i) (witness i) = WithTop.coe v ∧
        LinearOrderedAddCommGroup.add u v = m i i :=
    fun i => Classical.choose_spec (hExists i)
  have hInj : ∀ i j : Fin K, witness i = witness j → i = j := fun i j hEq => by
    by_cases hij : i = j
    · exact hij
    · exfalso
      have ⟨ui, vi, hui, hvi, huvi⟩ := hWitness i
      have ⟨uj, vj, huj, hvj, huvj⟩ := hWitness j
      have hEvalIJ :
          WithTop.le (WithTop.coe (m i j))
            (WithTop.add (A.leftVec (P i) (witness i)) (A.rightVec (Q j) (witness i))) := by
        rw [← hEval i j, A.eval_append (P i) (Q j)]
        exact WithTop.finMin_le _ (witness i)
      have hEvalJI :
          WithTop.le (WithTop.coe (m j i))
            (WithTop.add (A.leftVec (P j) (witness j)) (A.rightVec (Q i) (witness j))) := by
        rw [← hEval j i, A.eval_append (P j) (Q i)]
        exact WithTop.finMin_le _ (witness j)
      have hleIJ :
          LinearOrderedAddCommGroup.le (m i j) (LinearOrderedAddCommGroup.add ui vj) := by
        rw [hui, hEq, hvj] at hEvalIJ
        exact hEvalIJ
      have hleJI :
          LinearOrderedAddCommGroup.le (m j i) (LinearOrderedAddCommGroup.add uj vi) := by
        rw [huj, ← hEq, hvi] at hEvalJI
        exact hEvalJI
      have hSumLe :
          LinearOrderedAddCommGroup.le
            (LinearOrderedAddCommGroup.add (m i j) (m j i))
            (LinearOrderedAddCommGroup.add (m i i) (m j j)) := by
        have h1 := LinearOrderedAddCommGroup.add_le_add hleIJ hleJI
        have hRearr :
            LinearOrderedAddCommGroup.add
              (LinearOrderedAddCommGroup.add ui vj)
              (LinearOrderedAddCommGroup.add uj vi) =
            LinearOrderedAddCommGroup.add
              (LinearOrderedAddCommGroup.add ui vi)
              (LinearOrderedAddCommGroup.add uj vj) := by
          rw [LinearOrderedAddCommGroup.add_assoc,
              LinearOrderedAddCommGroup.add_comm uj vi,
              ← LinearOrderedAddCommGroup.add_assoc vj vi uj,
              LinearOrderedAddCommGroup.add_comm vj vi,
              LinearOrderedAddCommGroup.add_assoc vi vj uj,
              ← LinearOrderedAddCommGroup.add_assoc ui vi _,
              LinearOrderedAddCommGroup.add_comm vj uj]
        rw [hRearr, huvi, huvj] at h1
        exact h1
      exact LinearOrderedAddCommGroup.not_lt_of_le hSumLe (hFool i j hij)
  exact card_le_of_injective witness hInj

end DTrop28.MinPlus
