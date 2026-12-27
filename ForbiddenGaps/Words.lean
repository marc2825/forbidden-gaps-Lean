import Mathlib.Data.List.Infix
import Mathlib.Logic.Relation

/-!
# Words over `L`, `o`, `R` with forbidden factors `L o^k R`

Shared definitions for Paper I, Section 1.1 and Section 2, and Paper II, Section 2.

* `Letter` is the alphabet `Σ = {L, o, R}`: two species of particles and a vacancy.
* `factor k` is the forbidden factor `L o^k R`, and `Admissible K w` says that `w`
  contains no factor `L o^k R` with `k ∈ K` (the paper's *K-admissible*).
  The allowed gaps are the complement `A = ℕ \ K`; we write `k ∉ K` for `k ∈ A`.
* `Swap` is one exchange of two adjacent *distinct* letters, over an arbitrary
  alphabet, `Edge P` is an edge of the graph induced on the words satisfying `P`,
  and `Reach P` is reachability (the reflexive-transitive closure of `Edge P`).
  The graph `G_K(a,b,c)` of the papers is the restriction of `Edge (Admissible K)`
  to the words of content `(a,b,c)`; `Swap` preserves the content
  (`Swap.count_eq`), so no extra content condition is needed on the edges.

No hypothesis on `K` is assumed in this module; in particular `0 ∈ K` is allowed.
-/

namespace Words

/-! ## Adjacent transpositions over an arbitrary alphabet -/

section Generic

variable {α : Type*}

/-- One exchange of two adjacent distinct letters: `u a b v ↦ u b a v` with `a ≠ b`.
Paper I, Section 1.1: "two words are adjacent if one can be obtained from the other by
swapping two distinct adjacent letters". -/
inductive Swap : List α → List α → Prop
  | mk (u v : List α) (a b : α) (h : a ≠ b) : Swap (u ++ a :: b :: v) (u ++ b :: a :: v)

/-- An edge of the graph induced on the words satisfying `P`
(for `P = Admissible K`, the graph `G_K` of Paper I, Section 1.1). -/
def Edge (P : List α → Prop) (w w' : List α) : Prop := P w ∧ P w' ∧ Swap w w'

/-- Reachability by a path of edges of the graph induced on `P` (a path of length zero
is allowed). For words satisfying `P` this is "lying in the same connected component". -/
def Reach (P : List α → Prop) : List α → List α → Prop := Relation.ReflTransGen (Edge P)

variable {P : List α → Prop} {w w' w'' : List α}

/-- Adjacent transpositions are reversible (the graphs are undirected). -/
theorem Swap.symm (h : Swap w w') : Swap w' w := by
  obtain ⟨u, v, a, b, hab⟩ := h
  exact Swap.mk u v b a (Ne.symm hab)

/-- An adjacent transposition permutes the letters. -/
theorem Swap.perm (h : Swap w w') : w.Perm w' := by
  obtain ⟨u, v, a, b, _⟩ := h
  exact List.Perm.append_left u (List.Perm.swap b a v)

/-- An adjacent transposition preserves the number of occurrences of every letter. -/
theorem Swap.count_eq [BEq α] (h : Swap w w') (a : α) : w.count a = w'.count a :=
  h.perm.count_eq a

/-- An adjacent transposition preserves the length. -/
theorem Swap.length_eq (h : Swap w w') : w.length = w'.length :=
  h.perm.length_eq

/-- Edges of an induced graph are symmetric. -/
theorem Edge.symm (h : Edge P w w') : Edge P w' w :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Reachability is symmetric: every path can be reversed. -/
theorem Reach.symm (h : Reach P w w') : Reach P w' w :=
  Relation.ReflTransGen.symmetric (fun _ _ e => Edge.symm e) h

/-- Reachability is transitive: paths can be concatenated. -/
theorem Reach.trans (h : Reach P w w') (h' : Reach P w' w'') : Reach P w w'' :=
  Relation.ReflTransGen.trans h h'

/-- Reachability is an equivalence relation on words. On the words satisfying `P` its
classes are the connected components of the induced graph; a word violating `P` is
isolated (it reaches only itself, see `Reach.eq_of_not`). -/
theorem Reach.equivalence : Equivalence (Reach P) :=
  ⟨fun _ => Relation.ReflTransGen.refl, Reach.symm, Reach.trans⟩

/-- Along a path, every word reached from a word satisfying `P` also satisfies `P`. -/
theorem Reach.prop (h : Reach P w w') (hw : P w) : P w' := by
  induction h with
  | refl => exact hw
  | tail _ e _ => exact e.2.1

/-- A word violating `P` has no edges, so it reaches only itself. -/
theorem Reach.eq_of_not (h : Reach P w w') (hw : ¬ P w) : w = w' := by
  induction h with
  | refl => rfl
  | tail _ e ih => subst ih; exact absurd e.1 hw

/-- Paths preserve the multiset of letters. -/
theorem Reach.perm (h : Reach P w w') : w.Perm w' := by
  induction h with
  | refl => exact List.Perm.refl _
  | tail _ e ih => exact ih.trans e.2.2.perm

/-- Paths preserve the number of occurrences of every letter (the content). -/
theorem Reach.count_eq [BEq α] (h : Reach P w w') (a : α) : w.count a = w'.count a :=
  h.perm.count_eq a

/-- A single edge is a path. -/
theorem Reach.single (h : Edge P w w') : Reach P w w' := Relation.ReflTransGen.single h

end Generic

/-! ## The three-letter alphabet -/

/-- The letters: left particle `L`, vacancy `o`, right particle `R`
(Paper I, Section 1.1, `Σ = {L, o, R}`). -/
inductive Letter where
  | L
  | o
  | R
  deriving DecidableEq, Repr

open Letter

/-- Finite words over `{L, o, R}`. -/
abbrev Word := List Letter

/-- The content `(a, b, c)`: the numbers of letters `L`, `o` and `R`. -/
def content (w : Word) : ℕ × ℕ × ℕ := (w.count L, w.count o, w.count R)

/-- The forbidden factor `L o^k R` (Paper I, Section 1.1, `F_K = {L o^k R : k ∈ K}`). -/
def factor (k : ℕ) : Word := L :: (List.replicate k o ++ [R])

/-- `K`-admissibility: no factor `L o^k R` with `k ∈ K` (Paper I, Section 1.1). -/
def Admissible (K : Set ℕ) (w : Word) : Prop := ∀ k ∈ K, ¬ factor k <:+: w

/-- The number of leading vacancies of a word. -/
def lead : Word → ℕ
  | [] => 0
  | L :: _ => 0
  | o :: w => lead w + 1
  | R :: _ => 0

/-- The first particle of a word, if any. -/
def first : Word → Option Letter
  | [] => none
  | L :: _ => some L
  | o :: w => first w
  | R :: _ => some R

/-- The last particle of a word, if any. -/
def last (w : Word) : Option Letter := first w.reverse

/-- The number of trailing vacancies of a word. -/
def trail (w : Word) : ℕ := lead w.reverse

variable {K : Set ℕ} {u v w w' : Word}

/-- Computation rule for `lead` (leading vacancies; the gap `z_0` of Paper I, Section 2.1). -/
@[simp] theorem lead_nil : lead [] = 0 := rfl
/-- Computation rule for `lead`: a word starting with `L` has `z_0 = 0`. -/
@[simp] theorem lead_L (w : Word) : lead (L :: w) = 0 := rfl
/-- Computation rule for `lead`: a leading vacancy adds one to `z_0`. -/
@[simp] theorem lead_o (w : Word) : lead (o :: w) = lead w + 1 := rfl
/-- Computation rule for `lead`: a word starting with `R` has `z_0 = 0`. -/
@[simp] theorem lead_R (w : Word) : lead (R :: w) = 0 := rfl
/-- Computation rule for `first` (the first particle `x_1`): the empty word has none. -/
@[simp] theorem first_nil : first [] = none := rfl
/-- Computation rule for `first`: the first particle of `L w` is `L`. -/
@[simp] theorem first_L (w : Word) : first (L :: w) = some L := rfl
/-- Computation rule for `first`: vacancies are skipped. -/
@[simp] theorem first_o (w : Word) : first (o :: w) = first w := rfl
/-- Computation rule for `first`: the first particle of `R w` is `R`. -/
@[simp] theorem first_R (w : Word) : first (R :: w) = some R := rfl

/-- A word has no particle exactly when all its letters are vacancies. -/
theorem first_eq_none_iff : first w = none ↔ ∀ a ∈ w, a = o := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp [ih]

/-- The first particle is never a vacancy. -/
theorem first_ne_o : first w ≠ some o := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp [ih]

/-- In a word without particles, every letter is a leading vacancy. -/
theorem lead_eq_length (h : first w = none) : lead w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp_all

/-- Leading vacancies never exceed the number of vacancies. -/
theorem lead_le_count : lead w ≤ w.count o := by
  induction w with
  | nil => simp
  | cons a w ih =>
    cases a <;> simp
    all_goals omega

/-- The first particle of `u ++ v` is that of `u`, or that of `v` if `u` has none. -/
theorem first_append : first (u ++ v) = (first u).or (first v) := by
  induction u with
  | nil => simp
  | cons a u ih => cases a <;> simp [ih]

/-- Leading vacancies of `u ++ v`: those of `u`, plus those of `v` if `u` has no particle. -/
theorem lead_append :
    lead (u ++ v) = if first u = none then lead u + lead v else lead u := by
  induction u with
  | nil => simp
  | cons a u ih =>
    cases a <;> simp only [List.cons_append, lead_L, lead_o, lead_R, first_L, first_o,
      first_R, ih] <;> split_ifs <;> simp_all
    all_goals omega

/-- A word has a last particle iff it has a first particle. -/
theorem last_eq_none_iff : last w = none ↔ first w = none := by
  simp [last, first_eq_none_iff]

/-- The empty word has no last particle. -/
theorem last_nil : last [] = none := rfl

/-- The last particle of `a :: w` is that of `w`, or `a` itself if `w` has none. -/
theorem last_cons (a : Letter) (w : Word) : last (a :: w) = (last w).or (first [a]) := by
  simp [last, first_append]

/-- Trailing vacancies of `a :: w` (the last gap `z_m`): if `w` has no particle, add the vacancies of `a`. -/
theorem trail_cons (a : Letter) (w : Word) :
    trail (a :: w) = if last w = none then trail w + lead [a] else trail w := by
  simp [trail, last, lead_append]

/-- The last particle of `u ++ v` is that of `v`, or that of `u` if `v` has none. -/
theorem last_append : last (u ++ v) = (last v).or (last u) := by
  simp [last, first_append]

/-- Trailing vacancies of `u ++ v`: those of `v`, plus those of `u` if `v` has no particle. -/
theorem trail_append :
    trail (u ++ v) = if last v = none then trail v + trail u else trail v := by
  simp [trail, last, lead_append]

/-- In a word without particles, every letter is a trailing vacancy. -/
theorem trail_eq_length (h : first w = none) : trail w = w.length := by
  rw [trail, lead_eq_length, List.length_reverse]
  rw [first_eq_none_iff] at h ⊢
  simpa using h

/-! ## The recursive characterization of admissibility -/

/-- `o^k R` is a prefix exactly when the first particle is `R` after `k` vacancies. -/
theorem prefix_iff (k : ℕ) (w : Word) :
    List.replicate k o ++ [R] <+: w ↔ first w = some R ∧ lead w = k := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => simp
    | cons a w => cases a <;> simp [List.cons_prefix_cons]
  | succ k ih =>
    cases w with
    | nil => simp [List.replicate_succ]
    | cons a w =>
      cases a <;> simp [List.replicate_succ, List.cons_prefix_cons, ih]

/-- A forbidden factor `L o^k R` starts at the first letter exactly in the obvious case. -/
theorem factor_prefix_iff (k : ℕ) (a : Letter) (w : Word) :
    factor k <+: a :: w ↔ a = L ∧ first w = some R ∧ lead w = k := by
  rw [factor, List.cons_prefix_cons, prefix_iff]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩

/-- The empty word is admissible. -/
@[simp] theorem admissible_nil : Admissible K [] := by
  intro k _ h
  have := h.length_le
  simp [factor] at this

/-- Recursive characterization: an `L` followed by `o^k R` must have `k ∉ K`
(i.e. the gap `k` is allowed); vacancies and `R` impose nothing. -/
theorem admissible_cons (a : Letter) (w : Word) :
    Admissible K (a :: w) ↔ (a = L → first w = some R → lead w ∉ K) ∧ Admissible K w := by
  unfold Admissible
  simp only [List.infix_cons_iff, factor_prefix_iff, not_or]
  constructor
  · intro h
    exact ⟨fun ha hf hk => (h _ hk).1 ⟨ha, hf, rfl⟩, fun k hk => (h k hk).2⟩
  · rintro ⟨h1, h2⟩ k hk
    refine ⟨?_, h2 k hk⟩
    rintro ⟨ha, hf, rfl⟩
    exact h1 ha hf hk

/-- A word without particles is admissible. -/
theorem admissible_of_first_eq_none (h : first w = none) : Admissible K w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    cases a <;> simp_all [admissible_cons]

/-- Concatenation: `u ++ v` is admissible iff both parts are and, when the last particle
of `u` is `L` and the first particle of `v` is `R`, the gap across the cut,
`trail u + lead v`, is allowed. -/
theorem admissible_append (u v : Word) :
    Admissible K (u ++ v) ↔ Admissible K u ∧ Admissible K v ∧
      (last u = some L → first v = some R → trail u + lead v ∉ K) := by
  induction u with
  | nil => simp [last]
  | cons a u ih =>
    rw [List.cons_append, admissible_cons, ih, admissible_cons, first_append, lead_append,
      last_cons, trail_cons]
    rcases hf : first u with _ | p
    · have hl : last u = none := last_eq_none_iff.mpr hf
      have hu : Admissible K u := admissible_of_first_eq_none hf
      have ht : trail u = lead u := by rw [trail_eq_length hf, lead_eq_length hf]
      cases a <;> simp [hl, hu, ht]
      all_goals tauto
    · have hl : last u ≠ none := fun h => by
        rw [last_eq_none_iff, hf] at h; exact Option.noConfusion h
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hl
      cases a <;> simp [hq]
      all_goals tauto

/-! ## Edge cases: words without vacancies or without one species -/

/-- A word with no `L` is admissible for every `K`. -/
theorem admissible_of_L_not_mem (h : L ∉ w) : Admissible K w := by
  intro k _ hf
  exact h (hf.subset (by simp [factor]))

/-- A word with no `R` is admissible for every `K`. -/
theorem admissible_of_R_not_mem (h : R ∉ w) : Admissible K w := by
  intro k _ hf
  exact h (hf.subset (by simp [factor]))

/-- A word with no vacancy is admissible iff it does not contain `LR` when `0 ∈ K`. -/
theorem admissible_of_o_not_mem (h : o ∉ w) :
    Admissible K w ↔ (0 ∈ K → ¬ [L, R] <:+: w) := by
  constructor
  · intro ha h0
    exact ha 0 h0
  · intro h0 k hk hf
    cases k with
    | zero => exact h0 hk hf
    | succ k => exact h (hf.subset (by simp [factor, List.replicate_succ]))

/-! ## Slides and flips -/

/-- A slide exchanges a particle with an adjacent vacancy, in either direction
(Paper I, Section 2.1). -/
def Slide (w w' : Word) : Prop :=
  ∃ u v p, p ≠ o ∧ ((w = u ++ o :: p :: v ∧ w' = u ++ p :: o :: v) ∨
    (w = u ++ p :: o :: v ∧ w' = u ++ o :: p :: v))

/-- A flip exchanges two adjacent particles of different species, `LR ↔ RL`
(Paper I, Section 2.1). -/
def Flip (w w' : Word) : Prop :=
  ∃ u v, (w = u ++ L :: R :: v ∧ w' = u ++ R :: L :: v) ∨
    (w = u ++ R :: L :: v ∧ w' = u ++ L :: R :: v)

/-- Every adjacent transposition of distinct letters is a slide or a flip, and conversely
(Paper I, Section 2.1: "An edge at `w` is of one of two types"). -/
theorem swap_iff : Swap w w' ↔ Slide w w' ∨ Flip w w' := by
  constructor
  · rintro ⟨u, v, a, b, hab⟩
    cases a <;> cases b <;> simp only [ne_eq, not_true_eq_false] at hab
    · exact Or.inl ⟨u, v, L, by simp, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨u, v, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨u, v, L, by simp, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨u, v, R, by simp, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨u, v, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨u, v, R, by simp, Or.inr ⟨rfl, rfl⟩⟩
  · rintro (⟨u, v, p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨u, v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Swap.mk u v o p (Ne.symm hp)
    · exact Swap.mk u v p o hp
    · exact Swap.mk u v L R (by simp)
    · exact Swap.mk u v R L (by simp)

/-- Slides are reversible. -/
theorem Slide.symm (h : Slide w w') : Slide w' w := by
  obtain ⟨u, v, p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨u, v, p, hp, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨u, v, p, hp, Or.inl ⟨h2, h1⟩⟩

/-- Flips are reversible. -/
theorem Flip.symm (h : Flip w w') : Flip w' w := by
  obtain ⟨u, v, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨u, v, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨u, v, Or.inl ⟨h2, h1⟩⟩

/-- Paths in `G_K` preserve the content `(a, b, c)`. -/
theorem Reach.content_eq (h : Reach (Admissible K) w w') : content w = content w' := by
  simp [content, h.count_eq]

end Words
