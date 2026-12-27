import ForbiddenGaps.CrossingCost

/-!
# Lower bounds for the high-band pair in Paper II 5.1(c)
-/
namespace TwoLeft
open Words Words.Letter Compartments
open TwoRight (pad pad_succ pad_last)
variable {u v : Word} {s n b q : ℕ} {K : Set ℕ}

/-- A run of q right particles followed by a suffix. -/
def rights (q : ℕ) (w : Word) := List.replicate q R ++ w

/-- The initial word P with v vacancies. -/
def start (v q : ℕ) : Word := L :: pad v (rights q [L])

/-- The final word Q with v vacancies. -/
def finish (v q : ℕ) : Word := rights q (L :: pad v [L])

/-- A run of length zero contributes nothing. -/
@[simp] theorem rights_zero (w : Word) : rights 0 w = w := rfl

/-- Insert the first R of a run. -/
theorem rights_succ (q : ℕ) (w : Word) : rights (q+1) w = R :: rights q w := by
  simp [rights,List.replicate_succ]

/-- Insert the last R of a run. -/
theorem rights_last (q : ℕ) (w : Word) : rights (q+1) w = rights q (R :: w) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [rights_succ,rights_succ q (R::w),ih]

/-- A run contains no L. -/
@[simp] theorem rights_L (q : ℕ) (w : Word) : (rights q w).count L = w.count L := by
  simp [rights,List.count_replicate]

/-- The R population increases by q. -/
@[simp] theorem rights_R (q : ℕ) (w : Word) : (rights q w).count R = q + w.count R := by
  simp [rights]

/-- An initial R run adds no vacancies. -/
@[simp] theorem rights_o (q : ℕ) (w : Word) : (rights q w).count o = w.count o := by
  simp [rights,List.count_replicate]

/-- Prefixing R particles changes the L span when a single L remains,
and counts one inversion per remaining L. -/
theorem rights_values (q : ℕ) (w : Word) :
    work (rights q w) = work w ∧ holes (rights q w) = holes w ∧
    span (rights q w) = (if w.count L = 1 then q else 0) + span w ∧
    rank (rights q w) = q*w.count L + rank w := by
  induction q with
  | zero => simp
  | succ q ih =>
    obtain ⟨a,b,c,d⟩ := ih
    unfold rank at *
    rw [rights_succ,work,holes,span,TwoRight.rank,a,b,c,d,Nat.succ_mul]
    simp
    split_ifs <;> omega

/-- Evaluate the statistics at P and Q without any path hypothesis. -/
theorem endpoints (b q : ℕ) : work (start b q) = b*q ∧ span (start b q) = b+q ∧
    rank (start b q) = q ∧ work (finish b q) = 0 ∧ holes (finish b q) = b ∧
    rank (finish b q) = 2*q := by
  simp [start,finish,pad_values,rights_values,work,span,holes,rank,TwoRight.rank,Nat.mul_comm]

/-- Initial vacancies do not affect which side of the crossing a word is on. -/
theorem pad_before (b s : ℕ) (w : Word) : Before s (pad b w) ↔ Before s w := by
  induction b with
  | zero => rfl
  | succ b ih => rw [pad_succ,Before,ih]

/-- The exact endpoints lie on opposite sides of the crossing. -/
theorem opposite (high : s < b) (hq : 1 ≤ q) :
    Before s (start b q) ∧ ¬ Before s (finish b q) := by
  cases q with
  | zero => omega
  | succ q => simp [start,finish,Before,Low,rights_succ,lead,Nat.not_le.mpr high]

/-- Every legal path pays for both legs of the mandatory detour. -/
theorem lower (cut : Cut K s) (high : s < b) (hq : 1 ≤ q)
    (p : Steps (Edge (Admissible K)) (start b q) (finish b q) n) :
    (b+3)*q + 2*(b-s) ≤ n := by
  obtain ⟨h,g⟩ := opposite high hq
  obtain ⟨w,i,j,hw,p1,p2,eq⟩ := exit_path cut.2 p h g
  have x := (costs p1).1
  have y := (costs p2).2.1
  have l : w.count L = 2 := by
    have r : (start b q).Perm w := by
      clear x
      have z {u v : Word} {n : ℕ} (t : Steps Swap u v n) : u.Perm v := by
        induction t with
        | nil => exact List.Perm.refl _
        | cons e _ ih => exact e.perm.trans ih
      exact z p1
    rw [← r.count_eq]; simp [start]
  have wit := witness_values hw l
  have := endpoints b q
  rw [Nat.add_mul]
  omega

/-- For the ambient metric it suffices to track vacancy–R pairs and RL pairs. -/
theorem ambient_lower (p : Steps Swap (start b q) (finish b q) n) :
    (b+1)*q ≤ n := by
  have := endpoints b q
  have e := (costs p).2.2
  rw [Nat.add_mul,one_mul]
  omega

end TwoLeft
