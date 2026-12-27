import ForbiddenGaps.SeedAccess

/-!
# Ambient cost of enlarging a moving factor, Paper II, Lemma 4.4
-/
namespace Convoy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting
variable {x y z d : Word} {j₁ j₂ l₁ r₁ m M : ℕ}

/-- Arbitrarily rearrange a factor within its square length budget.
Extracting the entire target leaves the empty word. -/
theorem reorder_all (e : u.Perm v) : Ambient u v (v.length*u.length) := by
  have f : Seed.Fits v u := fun s => (e.count_eq s).symm.le
  obtain ⟨b,h⟩ := Seed.extract f
  have le := h.1.length_eq
  rw [e.length_eq,List.length_append] at le
  have empty : b = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [empty] using h

/-- If a bounded factor gains selected letters, its new length is
still at most the length of the whole window. -/
theorem fits_length (e : a.Perm (d ++ v)) (f : (w ++ d).Perm z) :
    z.length ≤ (a ++ w).length := by
  have m := e.length_eq
  have n := f.length_eq
  simp only [List.length_append] at m n ⊢
  omega

/-- Moving w past a and selecting d from a costs at most |z|·|a|.
Rearranging w and d into z costs at most |z|² more. -/
theorem select_letters (h : Seed.Fits d a) (f : (w ++ d).Perm z) :
    ∃ v, a.Perm (d ++ v) ∧ Ambient (a ++ w) (z ++ v) (2*z.length*(a ++ w).length) := by
  obtain ⟨v,x⟩ := Seed.extract h
  have h₁ : Ambient (a ++ w) ((w ++ d) ++ v)
      (w.length*a.length + d.length*a.length) := by
    simpa only [List.append_assoc] using (exchange a w).join (x.before w)
  have h₂ := (reorder_all f).after v
  refine ⟨v,x.1,(h₁.join h₂).weaken ?_⟩
  have l := f.length_eq
  rw [List.length_append] at l
  rw [← Nat.add_mul,l,f.length_eq,← Nat.mul_add,Nat.mul_assoc 2,Nat.two_mul,
    ← Nat.mul_add]
  have := fits_length x.1 f
  exact Nat.mul_le_mul_left _ (by simp only [List.length_append] at *; omega)

/-- Every particle species absent from the original factor is
absent from the unselected remainder. -/
theorem absent {s : Letter} (e : a.Perm (d ++ v)) (no : s ∉ a) : s ∉ v :=
  fun h => no (e.mem_iff.mpr (List.mem_append_right _ h))

/-- With a binary stationary factor and at most M letters in the
new packet, one particle population in the full window is at most M. -/
theorem rare (h : L ∉ a ∨ R ∉ a) (f : (w ++ d).Perm z) (le : z.length ≤ M) :
    min ((a ++ w).count L) ((a ++ w).count R) ≤ M := by
  have e := f.length_eq
  rw [List.length_append] at e
  have bound {s : Letter} (no : s ∉ a) : (a ++ w).count s ≤ M := by
    rw [List.count_append,List.count_eq_zero.mpr no,zero_add]
    exact (List.count_le_length (a := s) (l := w)).trans (by omega)
  rcases h with g|g
  · exact (min_le_left _ _).trans (bound g)
  exact (min_le_right _ _).trans (bound g)

end Convoy
