import ForbiddenGaps.PairFillers

/-!
# The block expression for jams

The initial gap list ends at the L of the first block. Each LR slot
then contributes an isolated length, and successive LR slots are
separated by a single positive RL slot. The last list starts at R.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}


/-- An entry of the prefix, including the one emitting the first block's L. -/
def Leading (a : Gap) := a.left ≠ some true ∧ a.right = some false
/-- An entry of the suffix after the final R. -/
def Trailing (a : Gap) := a.left = some true ∧ a.right ≠ some false
/-- The displayed jam expression from its first LR slot onward. -/
inductive Blocks (A : Nat → Prop) : Row → Prop where
  | last (i : Nat) (r : Row) : 0 < i → Isolated A i →
      (∀ a ∈ r, Trailing a) → Blocks A (B i :: r)
  | more (i j : Nat) (r : Row) : 0 < i → Isolated A i → 0 < j →
      Blocks A r → Blocks A (B i :: D j :: r)
/-- The manuscript's jam pattern in gap coordinates. -/
def Pattern (A : Nat → Prop) (w : Row) :=
  ∃ l r, w = l ++ r ∧ (∀ a ∈ l, Leading a) ∧ Blocks A r
/-- The three local conditions, also meaningful on fragments. -/
def Test (A : Nat → Prop) (w : Row) :=
  (∀ a ∈ w, Bond a → Hard A a) ∧ (∀ a ∈ w, Down a → 0 < a.z) ∧ Guard A w

/-- Local conditions restrict to a suffix. -/
theorem Test.tail (h : Test A (a :: r)) : Test A r :=
  ⟨fun _ t => h.1 _ (.tail _ t),fun _ t => h.2.1 _ (.tail _ t),
    fun l _ _ _ e => h.2.2 (a :: l) _ _ _ (by rw [e]; rfl)⟩

/-- A boundary has the unique record with its two prescribed ends. -/
theorem bond_eq (h : Bond a) : a = B a.z := by
  cases a; simp [Bond] at h; simp [h.1,h.2]
/-- Rigid positive lengths in the block expression give hard slots. -/
theorem hard_B (p : 0 < i) (e : Isolated A i) : Hard A (B i) :=
  (hard_iff (show ok (one A) (B i) from e.1)).mpr ⟨⟨rfl,rfl⟩,p,e⟩

/-- After a nonhard entry ending in R, only an R suffix can follow. -/
theorem trailing_after (k : Linked a.left (a :: r)) (h : Test A (a :: r))
    (p : a.right = some true) (e : ¬ Hard A a) : ∀ b ∈ r, Trailing b := by
  induction r generalizing a with
  | nil => simp
  | cons b r ih =>
    obtain ⟨x,t,l⟩ := Linked.near (l := []) k
    rw [p] at t; cases t
    have d : b.right ≠ some false := fun y => e ((h.2.2 [] a b r rfl).2 ⟨l,y⟩)
    intro c m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨l,d⟩
    have v : Linked b.left (b :: r) := Linked.rest (l := [a]) k
    have q : b.right = some true := by
      rcases (linked_iff.mp v).2 with f | ⟨y,g,_⟩
      · simp [f.2] at m
      cases y
      · contradiction
      exact g
    exact ih v h.tail q (fun z => by have := z.1; simp [Bond,l] at this) c m

/-- Starting at any hard LR slot in a legal locally valid suffix,
read off all successive positive separators and isolated lengths. -/
theorem blocks_of (k : Linked false (a :: r)) (h : Test A (a :: r))
    (g : Good (one A) (a :: r)) (b : Hard A a) : Blocks A (a :: r) := by
  suffices ∀ n, ∀ (a : Gap) (r : Row), r.length ≤ n → Linked false (a :: r) →
      Test A (a :: r) → Good (one A) (a :: r) → Hard A a → Blocks A (a :: r) from
    this _ a r (Nat.le_refl _) k h g b
  intro n
  induction n with
  | zero =>
    intro a r t k _ _ b
    simp at t
    subst r
    have e : a.right = none := Linked.final (l := []) k
    rw [b.1.2] at e; contradiction
  | succ n ih =>
    intro a r t k h g b
    have f := (hard_iff (good_cons.mp g).1).mp b
    have eq := bond_eq b.1
    rw [eq] at k ⊢
    have kr := (linked_more.mp k).2
    obtain ⟨Q,j,s,rfl⟩ := kr.uncons
    have y := h.tail
    have u := (good_cons.mp g).2
    by_cases d : Q = some false
    · subst Q
      have ks := (linked_more.mp kr).2
      obtain ⟨P,i,v,rfl⟩ := ks.uncons
      have m := (y.2.2 [] _ _ _ rfl).1 ⟨rfl,rfl⟩
      exact .more _ _ _ f.2.1 f.2.2 (y.2.1 (D j) (by simp) ⟨rfl,rfl⟩)
        (ih _ _ (by simp at t; omega) ks y.tail (good_cons.mp u).2 m)
    · refine .last _ _ f.2.1 f.2.2 ?_
      intro c mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact ⟨rfl,d⟩
      cases Q with
      | none => simp at kr; simp [kr] at m
      | some x =>
        cases x
        · contradiction
        exact trailing_after kr y rfl (fun z => by have := z.1; simp [Bond] at this) c m

end TwoRules
