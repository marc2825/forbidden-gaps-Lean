import ForbiddenGaps.ParkingCuts

/-!
# Rightmost useful part in the last sweep of Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- Split at the last occurrence of a specified letter. -/
theorem last_occ {x : Letter} (m : x ∈ u) :
    ∃ a b, u = a ++ x :: b ∧ x ∉ b := by
  induction u with
  | nil => simp at m
  | cons y u ih =>
    by_cases h : x ∈ u
    · obtain ⟨a,b,e,no⟩ := ih h
      exact ⟨y :: a,b,by simp [e],no⟩
    · have : x = y := (List.mem_cons.mp m).resolve_right h
      exact ⟨[],u,by simp [this],h⟩

/-- Splitting after the last R leaves a free left exterior. -/
theorem before_last_run (u : Word) :
    ∃ x a, u = x ++ a ∧ last x ≠ some L ∧ R ∉ a := by
  by_cases h : R ∈ u
  · obtain ⟨x,a,e,no⟩ := last_occ h
    exact ⟨x ++ [R],a,by simp [e],by simp [last],no⟩
  exact ⟨[],u,rfl,by decide,h⟩

/-- A mixed piece has a selected last L followed by the next R,
with no R before the selected L and no L after it. -/
def Mixed (u : Word) : Prop :=
  ∃ a t b, R ∉ a ∧ R ∉ t ∧ L ∉ t ∧ L ∉ b ∧ u = a ++ L :: (t ++ R :: b)

/-- Every prefix containing L ends in a nonempty part that is either
free of R or mixed. The cut on the left is free in both cases. -/
theorem split_last (h : L ∈ u) :
    ∃ x y, u = x ++ y ∧ last x ≠ some L ∧ 0 < y.length ∧ (R ∉ y ∨ Mixed y) := by
  obtain ⟨z,b,e,no⟩ := last_occ h
  obtain ⟨x,a,f,cut,ha⟩ := before_last_run z
  refine ⟨x,a ++ L :: b,by simp [e,f],cut,by simp,?_⟩
  by_cases m : R ∈ b
  · obtain ⟨t,s,ht,d⟩ := first_R m
    simp [d] at no
    exact .inr ⟨a,t,s,ha,ht,no.1,no.2,by rw [d]⟩
  exact .inl (by simp [ha,m])

end Park
