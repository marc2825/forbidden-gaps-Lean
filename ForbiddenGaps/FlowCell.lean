import ForbiddenGaps.FlowDistance

/-!
# Free cuts and minority bounds in a vacancy cell, Paper II, Lemma 4.6
-/
namespace Vacancy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting Gaps Slides
variable {x y z : Word} {M i₁ i₂ : ℕ}

/-- Conditions used on a cell. A contact, free exteriors and
one bounded particle population suffice. Leading and trailing
vacancies are allowed. -/
def Cell (K : Set ℕ) (M : ℕ) (u : Word) :=
  Pile.Left K u ∧ Pile.Right K u ∧ Contact u ∧ min (u.count L) (u.count R) ≤ M

/-- Each cell is main by its contact. -/
theorem Cell.main (c : Cell K M u) (h0 : 0 ∉ K) : Main K u :=
  contact_main h0 c.1.1 c.2.2.1

/-- Concatenating a pile on either side retains contact and the
free exterior. -/
theorem Cell.pad (c : Cell K M u) (i j : ℕ) : Cell K M (copies o i ++ u ++ copies o j) := by
  have e := c.2.1.pad i
  have h : Pile.Left K (copies o i ++ u) := by
    refine ⟨e.1,?_⟩
    rw [last_append,show last (copies o i) = none by rw [last_eq,blanks]; rfl]
    simpa using c.1.2
  refine ⟨h.pad j,⟨(h.pad j).1,?_⟩,Convoy.suffix_contact
    (Convoy.prefix_contact c.2.2.1 _) _,?_⟩
  · rw [first_append,show first (copies o j) = none by rw [first_eq,blanks]; rfl]
    simpa using e.2
  simpa [copies,List.count_replicate] using c.2.2.2

/-- A cell remains a cell after appending a pile. -/
theorem Cell.back (c : Cell K M u) (j : ℕ) : Cell K M (u ++ copies o j) := c.pad 0 j

/-- A cell remains a cell after prepending a pile. -/
theorem Cell.front (c : Cell K M u) (i : ℕ) : Cell K M (copies o i ++ u) := by
  simpa only [show copies o 0 = [] by rfl,List.append_nil] using c.pad i 0

/-- Removing vacancies keeps the literal contact, both free cuts
and both particle counts. -/
theorem Cell.packed (c : Cell K M u) (h0 : 0 ∉ K) : Cell K M (skeleton u) := by
  have h := (admissible_of_o_not_mem (o_not_mem_skeleton u)).mpr
    (fun t => (h0 t).elim)
  refine ⟨⟨h,?_⟩,⟨h,?_⟩,?_,?_⟩
  · rw [last_eq,clean,← last_eq]
    exact c.1.2
  · rw [first_eq,clean,← first_eq]
    exact c.2.1.2
  · obtain ⟨a,b,e⟩ := c.2.2.1
    exact ⟨skeleton a,skeleton b,by simp [e,skeleton_append]⟩
  rw [count_skeleton _ L (by decide),count_skeleton _ R (by decide)]
  exact c.2.2.2

/-- Cost coefficient for a local use of the minority bound. -/
def localRate (p M : ℕ) := (24*p+380)*M

/-- At bounded minority, legal transport in one cell costs its
ambient distance plus localRate times the length. -/
theorem local_move (rules : Rules K p) (a : Cell K M u) (b : Cell K M v)
    (s : skeleton u = skeleton v) (h : u.count o = v.count o) :
    Budget K u v (distance Swap u v + localRate p M*u.length) := by
  apply (minority_path rules (a.main rules.zero) (b.main rules.zero) (perm s h)).weaken
  rw [← Nat.mul_assoc 4,← Nat.mul_assoc 4,show 4*(6*p+95) = 24*p+380 by omega]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a.2.2.2)) _

end Vacancy
