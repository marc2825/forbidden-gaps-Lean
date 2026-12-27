import ForbiddenGaps.SeedEdge

/-!
# Locating the previous ascending part in Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

namespace Seed
variable {x y z : Word}

/-- The prefix is empty or ends in a literal R. -/
def Cut (x : Word) := x = [] ∨ ∃ z, x = z ++ [R]

/-- Every cut used on the left is free. -/
theorem Cut.free (h : Cut x) : last x ≠ some L := by
  rcases h with rfl|⟨z,rfl⟩
  · decide
  simp [last]

/-- Split after the last R, keeping trailing vacancies on the right. -/
theorem separate (x : Word) : ∃ y a, x = y ++ a ∧ Cut y ∧ R ∉ a := by
  by_cases h : R ∈ x
  · obtain ⟨z,a,e,no⟩ := last_occ h
    exact ⟨z ++ [R],a,by simp [e],.inr ⟨z,rfl⟩,no⟩
  exact ⟨[],x,rfl,.inl rfl,h⟩

/-- The part preceding a left run has an R to lend. It adds an L
to the active run unless the new part reaches the absolute left edge. -/
theorem previous (h : Cut x) (ne : x ≠ []) :
    ∃ y a b, x = (y ++ a) ++ R :: b ∧ Cut y ∧ R ∉ a ∧ L ∉ b ∧ (y = [] ∨ L ∈ a) := by
  obtain ⟨z,rfl⟩ := h.resolve_left ne
  by_cases m : L ∈ z
  · obtain ⟨w,t,rfl,no⟩ := last_occ m
    obtain ⟨y,a,rfl,cut,ha⟩ := separate w
    obtain ⟨c,b,hc,e⟩ := Park.first_R (u := t ++ [R]) (by simp)
    have n : L ∉ t ++ [R] := by simp [no]
    rw [e] at n
    exact ⟨y,a ++ L :: c,b,by simp [e],cut,by simp [ha,hc],
      fun l => n (by simp [l]),.inr (by simp)⟩
  obtain ⟨a,b,ha,e⟩ := Park.first_R (u := z ++ [R]) (by simp)
  have n : L ∉ z ++ [R] := by simp [m]
  rw [e] at n
  exact ⟨[],a,b,e,.inl rfl,ha,fun l => n (by simp [l]),.inl rfl⟩

end Seed

end Park
