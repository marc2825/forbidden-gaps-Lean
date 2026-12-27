import ForbiddenGaps.SeedSelect

/-!
# Preparing the two runs at a contact in Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

namespace Seed
variable {x y z : Word}

/-- In a binary factor every unrestricted move is legal. -/
theorem binary_pay (r : Rules K p) (miss : L ∉ u ∨ R ∉ u)
    (e : Ambient u v (4*u.length)) : Pay K p u v 1 := by
  have con : Counting.Content (u.count L) (u.count o) (u.count R) u := ⟨rfl,rfl,rfl⟩
  have z : u.count L*u.count o*u.count R = 0 := by
    rcases miss with h|h <;> simp [List.count_eq_zero.mpr h]
  exact pay ⟨_,e.2.trans (Nat.mul_le_mul_right _ (by unfold price; omega)),
    binary_lift r.zero con z (shortest e.1).1⟩

/-- Split before the first L, or at the end when there is none. -/
theorem run (u : Word) : ∃ b t, u = b ++ t ∧ L ∉ b ∧ first t ≠ some R := by
  by_cases m : L ∈ u
  · obtain ⟨a,b,e,no⟩ := last_occ (List.mem_reverse.mpr m)
    have f := congrArg List.reverse e
    exact ⟨b.reverse,L :: a.reverse,by simpa using f,by simpa using no,by simp⟩
  exact ⟨u,[],by simp,by simp [m],by decide⟩

/-- A right-leading suffix has a nonempty initial run of R's. -/
theorem right_run (h : first u = some R) :
    ∃ b t, u = b ++ t ∧ L ∉ b ∧ R ∈ b ∧ first t ≠ some R := by
  obtain ⟨b,t,rfl,no,f⟩ := run u
  refine ⟨b,t,rfl,no,first_mem ?_,f⟩
  rw [first_append] at h
  cases e : first b with
  | none => simp [e,f] at h
  | some x => simpa [e] using h

/-- Gather one more R, and also the following R when present.
After the selected R the cut is either free or immediately followed by R. -/
theorem gather_right (r : Rules K p) (g : Admissible K u) (h : first u = some R) :
    ∃ t, (first t ≠ some R ∨ ∃ v, t = R :: v) ∧ Pay K p u (R :: t) 1 := by
  obtain ⟨b,t,rfl,no,m,f⟩ := right_run h
  have fb : Pile.Right K t := ⟨suffix_good g,f⟩
  have pos := List.count_pos_iff.mpr m
  by_cases two : 2 ≤ b.count R
  · have fit : Fits [R,R] b := by intro x; cases x <;> simp; omega
    obtain ⟨v,d⟩ := front fit (by decide)
    exact ⟨R :: (v ++ t),.inr ⟨_,rfl⟩,(binary_pay r (.inl no) d).right fb⟩
  have fit : Fits [R] b := by intro x; cases x <;> simp; omega
  obtain ⟨v,d⟩ := front fit (by decide)
  have free : R ∉ v := spent d.1 (by simp; omega)
  refine ⟨v ++ t,.inl ?_,(binary_pay r (.inl no) d).right fb⟩
  rw [first_append]
  cases e : first v with
  | none => simpa using f
  | some x =>
    have : x ≠ R := fun eq => free (first_mem (by rw [e,eq]))
    simpa using this

end Seed

end Park
