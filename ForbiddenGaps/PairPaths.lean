import ForbiddenGaps.PairRows

/-!
# Legal contexts and physical rows

Any step preserves endpoint matching. The path lemmas also apply to
local fragments whose outside particles are held fixed.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

/-- F common exterior context preserves the transfer relation. -/
theorem Step.frame (h : Step f u v) (l r : Row) : Step f (l ++ u ++ r) (l ++ v ++ r) := by
  induction h with
  | slide s a b t => simpa using Step.slide (f := f) (l ++ s) a b (t ++ r)
  | flip s P Q x y i j t ne yes =>
    simpa using Step.flip (l ++ s) P Q x y i j (t ++ r) ne yes
  | rev _ ih => exact .rev ih

/-- Both endpoints are legal. -/
theorem Path.ends (h : Path F f u v) : Good F u ∧ Good F v := by
  induction h with
  | stay a => exact ⟨a,a⟩
  | edge a b => exact ⟨a,b⟩
  | join _ _ ih jh => exact ⟨ih.1,jh.2⟩

/-- Reverse any path. -/
theorem Path.back (h : Path F f u v) : Path F f v u := by
  induction h with
  | stay g => exact .stay g
  | edge a b s => exact .edge b a s.rev
  | join _ _ ih jh => exact .join jh ih

/-- Extend a path by fixed legal rows on either side. -/
theorem Path.frame (h : Path F f u v) (hl : Good F l) (hr : Good F r) :
    Path F f (l ++ u ++ r) (l ++ v ++ r) := by
  induction h with
  | stay g => exact .stay (by simp [g,hl,hr])
  | edge a b s => exact .edge (by simp [a,hl,hr]) (by simp [b,hl,hr]) (s.frame _ _)
  | join _ _ ih jh => exact .join ih jh

/-- Retain a fixed prefix. -/
theorem Path.pre (h : Path F f u v) (hl : Good F l) : Path F f (l ++ u) (l ++ v) := by
  simpa using h.frame hl good_nil
/-- Retain one fixed bin on the left. -/
theorem Path.keep (h : Path F f u v) (ha : ok F a) : Path F f (a :: u) (a :: v) :=
  h.pre (l := [a]) (by simp [ha])
/-- Retain a fixed suffix. -/
theorem Path.post (h : Path F f u v) (hr : Good F r) : Path F f (u ++ r) (v ++ r) :=
  h.frame good_nil hr

/-- Every slide is also permitted in the full graph. -/
theorem Step.full (h : Step false u v) : Step true u v := by
  induction h with
  | slide => exact .slide _ _ _ _
  | flip _ _ _ _ _ _ _ _ _ h => contradiction
  | rev _ ih => exact .rev ih
/-- Every slide path is a full path. -/
theorem Path.full (h : Slides F u v) : Route F u v := by
  induction h with
  | stay g => exact .stay g
  | edge a b s => exact .edge a b s.full
  | join _ _ ih jh => exact .join ih jh

/-- Recursive endpoint test. -/
theorem linked_iff : Linked P (a :: r) ↔ a.left = P ∧
    ((a.right = none ∧ r = []) ∨ ∃ x, a.right = some x ∧ Linked (some x) r) := by
  constructor
  · intro h
    cases h with
    | last => exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
    | next _ x _ t => exact ⟨rfl,.inr ⟨x,rfl,t⟩⟩
  · cases a
    rintro ⟨rfl,⟨h,rfl⟩ | ⟨x,h,t⟩⟩
    · simp at h; subst_vars; exact .last _ _
    · simp at h; subst_vars; exact .next _ _ _ t

/-- The gap immediately after a particle must continue from that particle. -/
@[simp] theorem linked_more : Linked P (g Q (some x) n :: r) ↔ Q = P ∧ Linked (some x) r := by
  rw [linked_iff]
  simp
/-- No gap follows the final exterior gap. -/
@[simp] theorem linked_last : Linked P (g Q none n :: r) ↔ Q = P ∧ r = [] := by
  rw [linked_iff]
  simp
/-- A linked list ends in a gap. -/
@[simp] theorem linked_nil : ¬ Linked P [] := by intro h; cases h

/-- Pull a change of suffix through a fixed prefix. -/
theorem linked_context (l : Row) (e : u = [] ↔ v = [])
    (h : ∀ Q, Linked Q u ↔ Linked Q v) : Linked P (l ++ u) ↔ Linked P (l ++ v) := by
  induction l generalizing P with
  | nil => exact h _
  | cons a l ih =>
    rw [List.cons_append,List.cons_append,linked_iff,linked_iff]
    simp only [List.append_eq_nil_iff,e,ih]

/-- A transfer or flip preserves matching endpoints in both directions. -/
theorem Step.linked (s : Step f u v) (P : Option Bool) : Linked P u ↔ Linked P v := by
  induction s with
  | rev _ ih => exact ih.symm
  | slide l a b r =>
    apply linked_context l (by simp)
    intro Q
    simp [linked_iff,up]
  | flip l _ _ _ _ _ _ _ _ _ =>
    apply linked_context l (by simp)
    intro Q
    simp [linked_iff]

/-- Every path starting at an actual row stays in actual rows. -/
theorem Path.linked (s : Path F f u v) (h : Linked P u) : Linked P v := by
  induction s with
  | stay => exact h
  | edge _ _ e => exact (e.linked _).mp h
  | join _ _ ih jh => exact jh (ih h)

/-- Vacancy count is invariant under every transfer and flip. -/
theorem Step.total (s : Step f u v) : load u = load v := by
  induction s with
  | rev _ ih => exact ih.symm
  | slide => simp [load,up]; omega
  | flip => simp [load]

/-- The whole path preserves the vacancy count. -/
theorem Path.total (s : Path F f u v) : load u = load v := by
  induction s with
  | stay => rfl
  | edge _ _ e => exact e.total
  | join _ _ ih jh => exact ih.trans jh

/-- A step preserves the multiset of particles. -/
theorem Step.content (s : Step f u v) : (sk u).Perm (sk v) := by
  induction s with
  | rev _ ih => exact ih.symm
  | slide l a b r =>
    have eq : sk (a :: b.up :: r) = sk (a.up :: b :: r) := rfl
    rw [sk_cat,sk_cat,eq]
  | flip l P Q x y i j r =>
    rw [sk_cat,sk_cat]
    cases Q <;> exact List.Perm.append_left _ (.swap _ _ _)

/-- A path preserves the multiset of particles. -/
theorem Path.content (s : Path F f u v) : (sk u).Perm (sk v) := by
  induction s with
  | stay => exact .refl _
  | edge _ _ e => exact e.content
  | join _ _ ih jh => exact ih.trans jh

end TwoRules
