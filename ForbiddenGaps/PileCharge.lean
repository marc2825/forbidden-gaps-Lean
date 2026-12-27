import ForbiddenGaps.ExactCounts

/-!
# Measuring the movement of a pile, Paper II, Appendix A
-/
namespace Pile
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Sweep

/-- Number of particle-before-vacancy pairs. Flips have zero cost
for this statistic. -/
def work : Word → ℕ
  | [] => 0
  | o :: t => work t
  | _ :: t => t.count o + work t

/-- A fixed prefix has the same contribution before and after a move. -/
theorem offset (a : Word) (eq : u.count o = v.count o) :
    ∃ s, work (a ++ u) = s + work u ∧ work (a ++ v) = s + work v := by
  induction a with
  | nil => exact ⟨0,by simp⟩
  | cons x a ih =>
    obtain ⟨s,h,j⟩ := ih
    cases x with
    | o => exact ⟨s,h,j⟩
    | L | R =>
      exact ⟨(a ++ v).count o + s,by simp [work,h,List.count_append,eq,add_assoc],
        by simp [work,j,List.count_append,add_assoc]⟩

/-- A single slide changes the statistic by one, in either direction. -/
theorem slide_effect (h : Slide u v) : work u = work v + 1 ∨ work v = work u + 1 := by
  obtain ⟨a,t,x,hx,f⟩ := h
  obtain ⟨s,d,e⟩ := offset a ((List.Perm.swap x o t).count_eq o)
  rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [d,e] <;>
    cases x <;> simp [work] at hx ⊢ <;> omega

/-- A flip has no effect on particle-before-vacancy pairs. -/
theorem flip_effect (h : Words.Flip u v) : work u = work v := by
  rcases h with ⟨a,t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  all_goals
    obtain ⟨s,d,e⟩ := offset a ((List.Perm.swap R L t).count_eq o)
    rw [d,e]
    simp [work]

/-- The drop in the potential is a lower bound on actual slides. -/
theorem lower (h : Counted K u v i j) : work u ≤ work v + i := by
  induction h with
  | nil => exact le_rfl
  | slide e => have d := slide_effect e.2.2; omega
  | flip _ f => rw [flip_effect f]; exact le_rfl
  | join _ _ x y => omega

/-- A packed prefix contributes its size times the trailing vacancy count. -/
theorem packed_work (c : o ∉ u) (b : Word) :
    work (u ++ b) = work b + u.length * b.count o := by
  induction u with
  | nil => simp
  | cons x u ih =>
    obtain ⟨hx,hu⟩ := show o ≠ x ∧ o ∉ u by simpa using c
    cases x <;> simp [work,ih hu,List.count_eq_zero.mpr hu,Nat.succ_mul] at hx ⊢ <;> omega

/-- Initial vacancies cannot precede a particle-before-vacancy pair
as its particle. -/
theorem pad_work (i : ℕ) (b : Word) : work (copies o i ++ b) = work b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show copies o (i+1) = o :: copies o i from List.replicate_succ,List.cons_append,work,ih]

/-- The exact potential drop across a packed factor, even with
arbitrary words on either side. -/
theorem work_change (c : o ∉ u) (a b : Word) (i : ℕ) :
    work (a ++ u ++ copies o i ++ b) =
    work (a ++ copies o i ++ u ++ b) + u.length*i := by
  have e : (u ++ copies o i ++ b).count o = (copies o i ++ u ++ b).count o := by
    simp only [List.count_append]
    omega
  obtain ⟨s,x,y⟩ := offset a e
  simp only [List.append_assoc] at x y ⊢
  rw [x,y,packed_work c,pad_work,pad_work,packed_work c,List.count_append,
    show (copies o i).count o = i by simp [copies],Nat.mul_add]
  omega

/-- A route with the ideal slide budget necessarily realizes that
budget exactly, regardless of the number of flips. -/
theorem exact_slides (c : o ∉ u)
    (d : Route K (a ++ u ++ copies o i ++ b) (a ++ copies o i ++ u ++ b) (u.length*i) j) :
    ∃ f ≤ j, Counted K (a ++ u ++ copies o i ++ b) (a ++ copies o i ++ u ++ b)
      (u.length*i) f := by
  obtain ⟨m,f,l,r,q⟩ := d.realize
  have z := lower q
  rw [work_change c] at z
  have eq : m = u.length*i := by omega
  exact ⟨f,r,eq ▸ q⟩

end Pile
