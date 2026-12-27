import ForbiddenGaps.FirstLow

/-!
# Additive path bounds around the forced crossing, Paper II 5.1(c)

All statistics are computed on words. The same two L letters persist
through a path because swaps preserve their count. No choice of labels
for indistinguishable particles is required.
-/
namespace TwoLeft
open Words Words.Letter Compartments
open TwoRight (pad pad_succ)
variable {u v w : Word} {i s : ℕ}

/-- Vacancy–R pairs with the vacancy on the left. -/
def work : Word → ℕ
  | [] => 0
  | x :: t => (if x = o then t.count R else 0) + work t

/-- All letters between the two L particles. -/
def span : Word → ℕ
  | [] => 0
  | x :: t => (if x ≠ L ∧ t.count L = 1 then 1 else 0) + span t

/-- Only the vacancies between the two L particles. -/
def holes : Word → ℕ
  | [] => 0
  | x :: t => (if x = o ∧ t.count L = 1 then 1 else 0) + holes t

/-- Count RL pairs. Each R has weight equal to the number of Ls to its right. -/
abbrev rank := TwoRight.rank

/-- Costs of a common prefix depend only on the suffix content. -/
theorem increments (p : Word) (eq : u.Perm v) :
    ∃ a b c d, work (p++u) = a + work u ∧ work (p++v) = a + work v ∧
      span (p++u) = b + span u ∧ span (p++v) = b + span v ∧
      holes (p++u) = c + holes u ∧ holes (p++v) = c + holes v ∧
      rank (p++u) = d + rank u ∧ rank (p++v) = d + rank v := by
  induction p with
  | nil => exact ⟨0,0,0,0,by simp⟩
  | cons x p ih =>
    obtain ⟨a,b,c,d,w1,w2,s1,s2,h1,h2,r1,r2⟩ := ih
    have e := List.Perm.append_left p eq
    refine ⟨(if x = o then (p++v).count R else 0) + a,
      (if x ≠ L ∧ (p++v).count L = 1 then 1 else 0) + b,
      (if x = o ∧ (p++v).count L = 1 then 1 else 0) + c,
      (if x = R then (p++v).count L else 0) + d,?_⟩
    unfold rank at *
    simp only [List.cons_append,work,span,holes,TwoRight.rank,w1,w2,s1,s2,h1,h2,r1,r2,
      e.count_eq,Nat.add_assoc,and_self]

/-- Three one-step inequalities for the first leg, second leg and ambient path. -/
theorem one_step (sw : Swap u v) :
    work u + span u ≤ work v + span v + 1 ∧
    work u + holes v + rank v ≤ work v + holes u + rank u + 1 ∧
    work u + rank v ≤ work v + rank u + 1 := by
  obtain ⟨p,q,x,y,ne⟩ := sw
  obtain ⟨a,b,c,d,w1,w2,s1,s2,h1,h2,r1,r2⟩ := increments p (List.Perm.swap y x q)
  rw [w1,w2,s1,s2,h1,h2,r1,r2]
  cases x <;> cases y <;> try contradiction
  all_goals
    simp [work,span,holes,rank,TwoRight.rank]
    split_ifs <;> omega

/-- The bounds telescope over arbitrary unrestricted paths. -/
theorem costs (p : Steps Swap u v i) :
    work u + span u ≤ work v + span v + i ∧
    work u + holes v + rank v ≤ work v + holes u + rank u + i ∧
    work u + rank v ≤ work v + rank u + i := by
  induction p with
  | nil => simp
  | cons e _ ih =>
    have := one_step e
    omega

/-- A suffix with no L contributes none of the three L statistics. -/
theorem suffix_empty (h : w.count L = 0) : span w = 0 ∧ holes w = 0 ∧ rank w = 0 := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x w ih =>
    cases x <;> simp at h
    all_goals
      obtain ⟨a,b,c⟩ := ih h
      unfold rank at *
      simp [span,holes,TwoRight.rank,h,a,b,c]

/-- Padding contributes once per R to work, and to both middle counts
exactly when one L remains. -/
theorem pad_values (n : ℕ) (w : Word) :
    work (pad n w) = n*w.count R + work w ∧
    span (pad n w) = (if w.count L = 1 then n else 0) + span w ∧
    holes (pad n w) = (if w.count L = 1 then n else 0) + holes w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pad_succ,work,span,holes,ih.1,ih.2.1,ih.2.2,Nat.succ_mul]
    simp
    split_ifs <;> omega

/-- At the witness the intervening letters are exactly the k vacancies. -/
theorem witness_values (h : Witness s w) (l : w.count L = 2) :
    span w ≤ s ∧ holes w ≤ s ∧ rank w = 0 := by
  obtain ⟨p,k,t,hk,rfl⟩ := h
  simp at l
  obtain ⟨a,b,c⟩ := suffix_empty (w := R::t) (by simp [l])
  simp [span,holes,rank,TwoRight.rank,l] at a b c
  simp [span,holes,rank,TwoRight.rank,pad_values,a,b,c,l,hk]

end TwoLeft
