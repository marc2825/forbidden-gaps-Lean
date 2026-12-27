import ForbiddenGaps.OneRightGraph

/-!
# Three path statistics for Paper II, Proposition 5.1(b)

For a single L and two R particles, position is the zero-based position of L,
rank counts the R particles before L, and inside counts vacancies between the
two R particles. The definitions extend to all words. Each swap changes
position or inside by at most one and never changes both at once.
-/
namespace TwoRight
open Words Words.Letter Compartments
variable {u v w : Word} {s i : ℕ}

/-- Sum of the zero-based positions of all L particles. -/
def position : Word → ℕ
  | [] => 0
  | _ :: w => w.count L + position w

/-- Number of ordered RL pairs. -/
def rank : Word → ℕ
  | [] => 0
  | a :: w => (if a = R then w.count L else 0) + rank w

/-- Count vacancies with precisely one R to their right. -/
def inside : Word → ℕ
  | [] => 0
  | a :: w => (if a = o ∧ w.count R = 1 then 1 else 0) + inside w

/-- Appending a common prefix adds the same quantities to all three
statistics on suffixes of the same content. -/
theorem offsets (p : Word) (eq : u.Perm v) :
    ∃ x y z, position (p++u) = x + position u ∧ position (p++v) = x + position v ∧
      rank (p++u) = y + rank u ∧ rank (p++v) = y + rank v ∧
      inside (p++u) = z + inside u ∧ inside (p++v) = z + inside v := by
  induction p with
  | nil => exact ⟨0,0,0,by simp⟩
  | cons a p ih =>
    obtain ⟨x,y,z,h1,h2,h3,h4,h5,h6⟩ := ih
    have e := List.Perm.append_left p eq
    refine ⟨(p++v).count L + x, (if a = R then (p++v).count L else 0) + y,
      (if a = o ∧ (p++v).count R = 1 then 1 else 0) + z,?_⟩
    simp only [List.cons_append,position,rank,inside,h1,h2,h3,h4,h5,h6,e.count_eq,
      Nat.add_assoc, and_self]

/-- A flip that would change rank zero to positive, in the displayed direction. -/
def Turn (u v : Word) :=
  ∃ p q, u = p ++ L :: R :: q ∧ v = p ++ R :: L :: q

/-- Single-edge alternatives. Only an LR flip can change rank. -/
theorem swap_effect (sw : Swap u v) :
    (position u = position v ∧ rank u = rank v ∧ inside u ≤ inside v+1 ∧
      inside v ≤ inside u+1) ∨
    (inside u = inside v ∧ position u ≤ position v+1 ∧ position v ≤ position u+1 ∧
      (rank u = rank v ∨ (Turn u v ∧ rank v = rank u+1) ∨ (Turn v u ∧ rank u = rank v+1))) := by
  obtain ⟨p,q,a,b,ne⟩ := sw
  obtain ⟨x,y,z,h1,h2,h3,h4,h5,h6⟩ := offsets p (List.Perm.swap b a q)
  rw [h1,h2,h3,h4,h5,h6]
  cases a <;> cases b <;> try contradiction
  · right; simp [inside,position,rank]; omega
  · right
    refine ⟨?_,?_,?_,.inr (.inl ⟨⟨p,q,rfl,rfl⟩,?_⟩)⟩ <;>
      simp [inside,position,rank] <;> omega
  · right; simp [inside,position,rank]; omega
  · left; simp [inside,position,rank]; split_ifs <;> omega
  · right
    refine ⟨?_,?_,?_,.inr (.inr ⟨⟨p,q,rfl,rfl⟩,?_⟩)⟩ <;>
      simp [inside,position,rank] <;> omega
  · left; simp [inside,position,rank]; split_ifs <;> omega

/-- The ambient metric always dominates the change in position. -/
theorem position_bound (p : Steps Swap u v i) : position u ≤ position v + i := by
  induction p with
  | nil => exact le_rfl
  | cons e _ ih =>
    rcases swap_effect e with ⟨eq,_⟩ | ⟨_,le,_⟩ <;> omega

end TwoRight
