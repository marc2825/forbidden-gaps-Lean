import ForbiddenGaps.ParkingWindow

/-!
# Finding a free cut near the first R, Paper II, Theorem A.2
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- Stop after the first L followed in the skeleton by another L,
or take the entire word. The leading species controls the extra L. -/
theorem cut_aux (g : Admissible K u) :
    ∃ a b, u = a ++ b ∧ Pile.Right K b ∧
      a.count L ≤ a.count R + (if first u = some L then 1 else 0) ∧
      (b = [] ∨ ∃ x, a = x ++ [L]) := by
  induction u with
  | nil => exact ⟨[],[],rfl,empty_right _,by simp,.inl rfl⟩
  | cons x u ih =>
    have e := tail_good g
    by_cases pair : x = L ∧ first u = some L
    · obtain ⟨rfl,f⟩ := pair
      exact ⟨[L],u,rfl,⟨e,by simp [f]⟩,by simp,.inr ⟨[],rfl⟩⟩
    obtain ⟨a,b,rfl,fb,l,h⟩ := ih e
    refine ⟨x::a,b,rfl,fb,?_,?_⟩
    · cases x with
      | L =>
        have f : first (a ++ b) ≠ some L := fun t => pair ⟨rfl,t⟩
        rw [if_neg f] at l
        simp
        omega
      | R => simp; split at l <;> omega
      | o => simpa using l
    · rcases h with f|⟨y,rfl⟩
      · exact .inl f
      exact .inr ⟨x::y,rfl⟩

/-- A short prefix in particle count, ending at a free right cut. -/
theorem cut (g : Admissible K u) :
    ∃ a b, u = a ++ b ∧ Pile.Right K b ∧
      a.count L ≤ a.count R + 1 ∧ (b = [] ∨ ∃ x, a = x ++ [L]) := by
  obtain ⟨a,b,f,d,l,h⟩ := cut_aux g
  exact ⟨a,b,f,d,by split at l <;> omega,h⟩

/-- If the whole suffix has a contact, the selected prefix is main
and contains L, even when the cut removes that initial witness. -/
theorem cut_contact (h0 : 0 ∉ K) (g : Admissible K u) (s : Contact u) :
    ∃ a b, u = a ++ b ∧ Pile.Right K b ∧ Main K a ∧
      a.count L ≤ a.count R + 1 ∧ 0 < a.count L := by
  obtain ⟨a,b,rfl,f,l,h⟩ := cut g
  refine ⟨a,b,rfl,f,?_,l,?_⟩
  · rcases h with rfl|⟨x,rfl⟩
    · simp only [List.append_nil] at s g
      exact contact_main h0 g s
    exact tail_main (prefix_good g)
  · rcases h with rfl|⟨x,rfl⟩
    · rw [List.append_nil] at s
      obtain ⟨x,y,rfl⟩ := s
      simp
    simp

/-- Identify the first R in a word known to contain one. -/
theorem first_R (g : R ∈ u) : ∃ a b, R ∉ a ∧ u = a ++ R :: b := by
  induction u with
  | nil => contradiction
  | cons x u ih =>
    by_cases e : x = R
    · subst x; exact ⟨[],u,by simp,rfl⟩
    obtain ⟨a,b,h,rfl⟩ := ih ((List.mem_cons.mp g).resolve_left (Ne.symm e))
    exact ⟨x::a,b,by simp [h,Ne.symm e],rfl⟩

/-- At a contact, either the displayed R is first or the suffix
strictly after the first R has its own contact. -/
theorem locate (s : Contact u) :
    (∃ a b, R ∉ a ∧ u = a ++ L :: R :: b) ∨
    ∃ a b, R ∉ a ∧ u = a ++ R :: b ∧ Contact b := by
  obtain ⟨x,y,rfl⟩ := s
  by_cases t : R ∈ x
  · obtain ⟨a,v,h,rfl⟩ := first_R t
    exact .inr ⟨a,v ++ L :: R :: y,h,by simp,⟨v,y,rfl⟩⟩
  exact .inl ⟨x,y,t,rfl⟩

end Park
