import ForbiddenGaps.PairGrammar

/-!
# Matching the local test with the jam expression

The local adjacency conditions and the manuscript's nonempty chain
of positive isolated blocks describe the same set on legal words.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}


/-- Before the first hard slot the particles must all be L. -/
theorem Jam.pattern (h : Jam A w) (k : Linked P w) (t : P ≠ some true)
    (g : Good (one A) w) : Pattern A w := by
  induction k with
  | last =>
    obtain ⟨a,m,y⟩ := h.1
    have := y.1; simp at m; simp [m,Bond] at this
  | @next P x i r k ih =>
    have f : Test A (TwoRules.g P x i :: r) := h.2
    by_cases b : Bond (TwoRules.g P x i)
    · have u := b.1
      change P = some false at u
      subst P
      exact ⟨[],_,rfl,by simp,blocks_of (.next _ _ _ k) f g (f.1 _ (by simp) b)⟩
    have y : Jam A r := by
      obtain ⟨a,m,d⟩ := h.1
      exact ⟨⟨_,(List.mem_cons.mp m).resolve_left (by intro e; subst a; exact b d.1),d⟩,f.tail⟩
    cases x with
    | false =>
      obtain ⟨l,s,e,u,v⟩ := ih y (by decide) (good_cons.mp g).2
      refine ⟨TwoRules.g P false i :: l,s,by rw [e]; rfl,?_,v⟩
      intro a m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨t,rfl⟩
      · exact u a m
    | true =>
      obtain ⟨a,m,d⟩ := y.1
      have u := trailing_after (.next P true i k) f rfl (fun z => b z.1) a m
      have j := d.1.1
      rw [u.1] at j; contradiction

/-- Build a locally valid fragment by checking the new first slot and pair. -/
theorem Test.add (h : Test A w) (p : Bond a → Hard A a) (q : Down a → 0 < a.z)
    (f : ∀ b r, w = b :: r → (Down a → Hard A b) ∧ (Down b → Hard A a)) :
    Test A (a :: w) := by
  refine ⟨?_,?_,?_⟩
  · intro d m
    rcases List.mem_cons.mp m with rfl | t
    · exact p
    exact h.1 _ t
  · intro d m
    rcases List.mem_cons.mp m with rfl | t
    · exact q
    exact h.2.1 _ t
  · rintro (_ | ⟨c,l⟩) d b r e <;> simp at e
    · obtain ⟨rfl,rfl⟩ := e
      exact f _ _ rfl
    exact h.2.2 _ _ _ _ e.2

/-- A hard slot protects a following separator. -/
theorem Test.add_B (h : Test A w) (v : Hard A (B i)) : Jam A (B i :: w) :=
  ⟨⟨_,.head _,v⟩,h.add (fun _ => v) (by simp [Down])
    (fun _ _ _ => ⟨by simp [Down],fun _ => v⟩)⟩

/-- A right wing contains neither type of boundary. -/
theorem test_trailing (t : ∀ a ∈ w, Trailing a) : Test A w := by
  have no (a : Gap) (m : a ∈ w) : ¬ Down a := fun e => (t a m).2 e.2
  refine ⟨fun a m e => ?_,fun a m e => False.elim (no a m e),?_⟩
  · have := e.1; rw [(t a m).1] at this; contradiction
  · intro l a b r y
    exact ⟨fun e => False.elim (no a (by simp [y]) e),
      fun e => False.elim (no b (by simp [y]) e)⟩

/-- The block suffix satisfies the local tests, with a hard first slot. -/
theorem Blocks.local_test (h : Blocks A w) :
    Jam A w ∧ ∀ a r, w = a :: r → Hard A a := by
  induction h with
  | last i r p t u =>
    exact ⟨(test_trailing u).add_B (hard_B p t),by rintro a s e; cases e; exact hard_B p t⟩
  | more i j r p t v _ ih =>
    have f : Test A r := ih.1.2
    have k : Test A (D j :: r) := f.add (by simp [Bond]) (fun _ => v)
      (fun b u e => ⟨fun _ => ih.2 _ _ e,fun d => by
        have u := (ih.2 _ _ e).1.1; rw [d.1] at u; contradiction⟩)
    exact ⟨k.add_B (hard_B p t),by rintro a s e; cases e; exact hard_B p t⟩

/-- Prefixing an L wing preserves the local jam conditions. -/
theorem Pattern.jam (p : Pattern A w) : Jam A w := by
  obtain ⟨l,r,rfl,t,k⟩ := p
  have y : Jam A (l ++ r) ∧ ∀ a s, l ++ r = a :: s → ¬ Down a := by
    induction l with
    | nil =>
      exact ⟨k.local_test.1,fun _ _ e d => by
        have u := (k.local_test.2 _ _ e).1.1; rw [d.1] at u; contradiction⟩
    | cons a l ih =>
      have h := ih (fun b m => t b (.tail _ m))
      obtain ⟨b,m,d⟩ := h.1.1
      have f : Test A (l ++ r) := h.1.2
      have e := t a (.head _)
      have n : ¬ Down a := fun x => e.1 x.1
      have u : ¬ Bond a := fun x => by have := e.2; rw [x.2] at this; contradiction
      refine ⟨⟨⟨b,.tail _ m,d⟩,f.add (fun x => False.elim (u x)) (fun x => False.elim (n x))
        (fun _ _ v => ⟨fun x => False.elim (n x),fun x => False.elim (h.2 _ _ v x)⟩)⟩,?_⟩
      intro b s v
      cases v; exact n
  exact y.1

/-- On legal projected words the two jam definitions are equivalent. -/
theorem pattern_iff (g : Good (one A) w) (k : Linked none w) : Pattern A w ↔ Jam A w :=
  ⟨Pattern.jam,fun h => h.pattern k (by decide) g⟩

end TwoRules
