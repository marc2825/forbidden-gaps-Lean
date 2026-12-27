import ForbiddenGaps.FewVacancies
import ForbiddenGaps.SeedAccess

/-!
# Vacancy costs for the two directions

Paper II, Theorem A.7 and Corollary A.8. The two packing directions
partition all particle-vacancy pairs, without any admissibility hypothesis.
-/
namespace Corners
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting
variable {K : Set ℕ} {u v w a b t x y s : Word} {n p i j k m q d : ℕ}

/-- The number I of vacancies preceding particles, counted with multiplicity. -/
def ahead : Word → ℕ
  | [] => 0
  | o :: w => (skeleton w).length + ahead w
  | L :: w => ahead w
  | R :: w => ahead w

/-- Each vacancy and particle contribute to just one direction. -/
theorem partition (w : Word) :
    ahead w + Pile.work w = w.count o * (skeleton w).length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp only [ahead,Pile.work,skeleton,List.count_cons,
      List.length_cons] <;> simp [Nat.add_mul,Nat.mul_add] <;> omega

/-- The cross term counts vacancies on the left and particles on the right. -/
theorem ahead_cat (u v : Word) :
    ahead (u ++ v) = ahead u + ahead v + u.count o * (skeleton v).length := by
  induction u with
  | nil => simp [ahead]
  | cons x u ih =>
    cases x <;> simp [ahead,ih,skeleton_append,Nat.add_mul]
    omega

/-- The reflected work is exactly the complementary pair count. -/
theorem ahead_reflect (w : Word) : ahead (sigma w) = Pile.work w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp [sigma_cons,ahead_cat,ih,ahead,Pile.work,count_sigma_o,Nat.add_comm]

/-- Choose the estimated packing direction before making any moves. -/
theorem opposite (w : Word) :
    ahead w + ahead (sigma w) = w.count o * (skeleton w).length := by
  rw [ahead_reflect,partition]

/-- Equality of particle multisets after deleting all vacancies. -/
theorem same_particles (e : u.Perm v) : (skeleton u).Perm (skeleton v) := by
  have h : (erase o u).Perm (erase o v) := e.filter _
  rwa [erase_o,erase_o] at h
/-- A vacancy-free word has zero packing cost. -/
theorem ahead_clean (c : o ∉ u) : ahead u = 0 := by
  have e := partition u
  rw [List.count_eq_zero.mpr c,zero_mul] at e
  omega

/-- A path pays for the net decrease in I and for all necessary
skeleton changes. A slide and a flip cannot pay for each other. -/
theorem progress (h : Steps Swap u v n) :
    ∃ j, Steps Swap (skeleton u) (skeleton v) j ∧ ahead u + j ≤ ahead v + n := by
  induction h with
  | nil => exact ⟨0,.nil _,le_rfl⟩
  | @cons u v w n e _ ih =>
    obtain ⟨j,q,f⟩ := ih
    have g := partition u
    rw [e.perm.count_eq,(same_particles e.perm).length_eq,← partition v] at g
    rcases swap_iff.mp e with h | h
    · have := Pile.slide_effect h
      exact ⟨j,by rw [Zero.skeleton_slide h]; exact q,by omega⟩
    · have := Pile.flip_effect h
      exact ⟨j+1,.cons (flip_projects h) q,by omega⟩

/-- The corresponding bound for the ambient distance. -/
theorem progress_bound (e : u.Perm v) :
    ahead u + distance Swap (skeleton u) (skeleton v) ≤ ahead v + distance Swap u v := by
  obtain ⟨j,h,f⟩ := progress (shortest e).1
  exact (Nat.add_le_add_left ((shortest (same_particles e)).2 _ h) _).trans f

/-- The packed representative with the input particle order and all vacancies last. -/
def finish (w : Word) : Word := skeleton w ++ copies o (w.count o)
/-- Packing the vacancies right leaves no vacancy before a particle. -/
theorem ahead_finish (w : Word) : ahead (finish w) = 0 := by
  have t (i : ℕ) : ahead (copies o i) = 0 := by
    have e := partition (copies o i)
    simp [length_skeleton,copies,List.count_replicate] at e
    exact e.1
  rw [finish,ahead_cat,ahead_clean (o_not_mem_skeleton _),t,
    List.count_eq_zero.mpr (o_not_mem_skeleton _),zero_mul,zero_add,zero_add]
/-- Packing leaves the particle order intact. -/
theorem sk_finish (w : Word) : skeleton (finish w) = skeleton w :=
  Few.trailing (o_not_mem_skeleton _) _

end Corners
