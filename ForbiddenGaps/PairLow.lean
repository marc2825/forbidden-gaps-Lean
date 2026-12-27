import ForbiddenGaps.PairBands

/-!
# Reachability invariants for two directional rules

A flip is possible only at contact. Thus a row with a boundary but no
low boundary is confined to its fixed skeleton and bands.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

/-- A boundary whose band contains zero. -/
def Bright (F : Rules) (w : Row) := ∃ a ∈ w, a.boundary ∧ a.low F
/-- Case (ii) in the two-sided proposition. -/
def Mobile (F : Rules) (w : Row) := Bright F w ∨ ∀ a ∈ w, ¬ a.boundary

/-- Within one band, the distinction between low and high is invariant. -/
theorem Band.low (h : Band F a b) (g : a.low F) : b.low F := by
  intro k z
  rw [← h.allow_eq]
  by_cases t : k ≤ a.z
  · exact g _ t
  · exact h.2.2 k (by omega) (by omega)

/-- Corresponding positions are boundaries simultaneously. -/
theorem Band.boundary (h : Band F a b) : a.boundary ↔ b.boundary := by
  simp [Gap.boundary,h.1,h.2.1]

/-- Find the corresponding gap in a matching row. -/
theorem Match.find (h : Match F u v) (m : a ∈ u) : ∃ b ∈ v, Band F a b := by
  induction h with
  | nil => contradiction
  | cons t _ ih =>
    rcases List.mem_cons.mp m with y | z
    · subst a; exact ⟨_,.head _,t⟩
    obtain ⟨b,n,k⟩ := ih z
    exact ⟨b,.tail _ n,k⟩

/-- Matching preserves case (ii). -/
theorem Match.mobile (h : Match F u v) (m : Mobile F u) : Mobile F v := by
  rcases m with ⟨a,i,q,z⟩ | no
  · obtain ⟨b,j,t⟩ := h.find i
    exact .inl ⟨b,j,t.boundary.mp q,t.low z⟩
  · refine .inr (fun a i q => ?_)
    obtain ⟨b,j,t⟩ := h.symm.find i
    exact no _ j (t.boundary.mp q)

/-- A contact between unlike particles witnesses a low boundary. -/
theorem bright_contact (c : Contact F) (ne : x ≠ y) (h : mid x y 0 ∈ w) :
    Bright F w := by
  refine ⟨_,h,⟨x,y,rfl,rfl,ne⟩,fun k z => ?_⟩
  have : k = 0 := Nat.eq_zero_of_le_zero z
  subst k
  exact c.zero _

/-- A single exchange either is a slide or witnesses a low boundary
on both sides. -/
theorem Step.cases_low (s : Step true u v) (c : Contact F) :
    Step false u v ∨ (Bright F u ∧ Bright F v) := by
  induction s with
  | slide => exact .inl (.slide _ _ _ _)
  | rev _ ih => exact ih.imp Step.rev And.symm
  | flip l P Q x y i j r e =>
    exact .inr ⟨bright_contact c e (by simp),bright_contact c (Ne.symm e) (by simp)⟩

/-- In case (i) every path is a slide path. -/
theorem Path.frozen (s : Route F u v) (c : Contact F) (h : ¬ Mobile F u) : Slides F u v := by
  induction s with
  | stay g => exact .stay g
  | edge g t e => exact .edge g t ((e.cases_low c).resolve_right (fun m => h (.inl m.1)))
  | join _ _ ih jh =>
    have p := ih h
    exact p.join (jh (fun m => h (p.matching.symm.mobile m)))

/-- The mobile set is invariant, even for rules with isolated loads. -/
theorem Path.mobile (s : Route F u v) (c : Contact F) (h : Mobile F u) : Mobile F v :=
  Classical.byContradiction fun t => t ((s.back.frozen c t).matching.symm.mobile h)

/-- A band containing zero has minimum zero. -/
theorem low_zero (t : Bottom F a) (h : a.low F) : a.z = 0 := by
  cases a with
  | mk P Q n =>
    cases n with
    | zero => rfl
    | succ n => exact False.elim (t ⟨g P Q n,rfl,h n (Nat.le_succ _)⟩)

/-- In a normal row every positive load past the first gap is at a boundary. -/
theorem Normal.positive (h : Normal F w) (m : a ∈ w.tail) (p : 0 < a.z) : a.boundary := by
  apply Classical.byContradiction
  intro b
  have y := low_zero (h _ m) (fun k _ => free_of_not b F k)
  omega

/-- A nonempty linked row has the prescribed left endpoint. -/
theorem Linked.head (h : Linked P (a :: r)) : a.left = P := (linked_iff.mp h).1
/-- The left neighbor is read from the preceding gap, and must be present. -/
theorem Linked.near (h : Linked P (l ++ a :: b :: r)) :
    ∃ x, a.right = some x ∧ b.left = some x := by
  induction l generalizing P with
  | nil =>
    rcases (linked_iff.mp h).2 with e | ⟨x,t,k⟩
    · simp at e
    · exact ⟨x,t,k.head⟩
  | cons c l ih =>
    rcases (linked_iff.mp h).2 with e | ⟨_,_,k⟩
    · simp at e
    · exact ih k

/-- The final gap has no right particle. -/
theorem Linked.final (h : Linked P (l ++ [a])) : a.right = none := by
  induction l generalizing P with
  | nil =>
    rcases (linked_iff.mp h).2 with e | ⟨_,_,k⟩
    · exact e.1
    · contradiction
  | cons c l ih =>
    rcases (linked_iff.mp h).2 with e | ⟨_,_,k⟩
    · simp at e
    · exact ih k

/-- Split a list at the last position. -/
theorem last_gap (h : l ≠ []) : ∃ s a, l = s ++ [a] := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases k : l = []
    · exact ⟨[],a,by rw [k]; rfl⟩
    obtain ⟨s,c,rfl⟩ := ih k
    exact ⟨a :: s,c,rfl⟩

end TwoRules
