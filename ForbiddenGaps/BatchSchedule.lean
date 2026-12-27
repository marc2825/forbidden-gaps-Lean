import ForbiddenGaps.BatchStep

/-!
# A single batch per passive letter, Paper II C.2
-/
namespace Batch
open Words Words.Letter Gaps Packing Sweep Compartments Metrics Passage Cleaning
open TwoRight (pad pad_succ pad_last)
variable {u v w p q t : Word} {i j k n : ℕ} {x y : Letter}

/-- If the passive list is empty, all particles are R. -/
theorem all_right (g : erase R u = []) : u = copies R (u.count R) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | o => simp [erase] at g
    | L => simp [erase] at g
    | R =>
      have e : erase R u = [] := by simpa [erase] using g
      simpa [copies,List.replicate_succ] using congrArg (List.cons R) (ih e)

/-- Recover the initial R run and the entire remaining passive list. -/
theorem expose (g : erase R u = x :: t) :
    x ≠ R ∧ ∃ i w, u = copies R i ++ x :: w ∧ erase R w = t := by
  induction u with
  | nil => contradiction
  | cons a u ih =>
    by_cases h : a = R
    · subst a
      have e : erase R u = x :: t := by simpa [erase] using g
      obtain ⟨z,i,w,rfl,f⟩ := ih e
      exact ⟨z,i+1,w,by simp [copies,List.replicate_succ],f⟩
    · have e : a = x ∧ erase R u = t := by simpa [erase,h] using g
      obtain ⟨rfl,k⟩ := e
      exact ⟨h,0,u,rfl,k⟩

/-- The unmatched part of a pair of initial runs is sent across x.
The suffix has exactly the R supply demanded by the other word. -/
theorem excess_supply (e : x ≠ R)
    (r : (copies R (j+k) ++ x :: u).count R = (copies R j ++ x :: v).count R) :
    (copies R k ++ u).count R = v.count R := by
  simp [copies,e] at r ⊢
  omega

/-- The passive-list induction does not need an ordering hypothesis on
successive transfers. The longer of the two runs pays for the current batch. -/
theorem schedule (p : Word) (e : erase R u = erase R v) (r : u.count R = v.count R) :
    Can p u v := by
  generalize ha : erase R u = s at e
  induction s generalizing u v p with
  | nil =>
    have eq : u = v := (all_right ha).trans (by rw [r]; exact (all_right e.symm).symm)
    subst v
    exact (Route.nil _).weaken (Nat.zero_le _) (Nat.zero_le _)
  | cons x t ih =>
    obtain ⟨ne,i,a,rfl,ea⟩ := expose ha
    obtain ⟨_,j,b,rfl,eb⟩ := expose e.symm
    have g := ea.trans eb.symm
    rcases Nat.le_total j i with le|le
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      apply step ne g
      exact ih _ (excess_supply ne r) ((strip_run _ _).trans ea) eb.symm
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      apply Can.back _ (by rw [strip_head ne,strip_head ne,ea,eb])
      apply step ne g.symm
      exact ih _ (excess_supply ne r.symm) ((strip_run _ _).trans eb) ea.symm

end Batch
