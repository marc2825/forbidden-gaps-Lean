import ForbiddenGaps.Excess

/-!
# Corner potentials for the diameter estimates of Paper II

The two statistics count disagreeing pairs relative to the orders
o < L < R and R < L < o. Their sum is B for every word.
-/
namespace Metrics
open Words Words.Letter Counting Compartments Packing Classification
variable {u v w : Word} {a b c n : ℕ} {K : Set ℕ}

/-- The first corner o^b L^a R^c. -/
def north (a b c : ℕ) : Word := copies o b ++ copies L a ++ copies R c

/-- The opposite corner R^c L^a o^b. -/
def south (a b c : ℕ) : Word := copies R c ++ copies L a ++ copies o b

/-- Disagreements with the order of the first corner. -/
def up : Word → ℕ
  | [] => 0
  | o :: t => up t
  | L :: t => t.count o + up t
  | R :: t => t.count L + t.count o + up t

/-- Disagreements with the order of the opposite corner. -/
def down : Word → ℕ
  | [] => 0
  | R :: t => down t
  | L :: t => t.count R + down t
  | o :: t => t.count R + t.count L + down t

/-- The potentials partition all pairs of unlike letters. -/
theorem sum_potentials (w : Word) :
    up w + down w = B (w.count L) (w.count o) (w.count R) := by
  unfold B
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp [up,down,Nat.succ_mul,Nat.mul_succ] <;> omega

/-- The sum formula at a given content. -/
theorem complement (con : Content a b c w) : up w + down w = B a b c := by
  rw [sum_potentials,con.1,con.2.1,con.2.2]

/-- Prefixing a common letter changes both up potentials by the same amount. -/
theorem up_prefix (p : Word) (eq : u.Perm v) :
    ∃ k, up (p++u) = k + up u ∧ up (p++v) = k + up v := by
  induction p with
  | nil => exact ⟨0,by simp⟩
  | cons x p ih =>
    obtain ⟨k,f,g⟩ := ih
    have e := List.Perm.append_left p eq
    cases x with
    | o => exact ⟨k,f,g⟩
    | L =>
      exact ⟨(p++v).count o + k,by rw [List.cons_append,up,e.count_eq,f,add_assoc],
        by rw [List.cons_append,up,g,add_assoc]⟩
    | R =>
      exact ⟨(p++v).count L + (p++v).count o + k,
        by rw [List.cons_append,up,e.count_eq,e.count_eq,f,add_assoc _ k],
        by rw [List.cons_append,up,g,add_assoc _ k]⟩

/-- A directed swap changes the first potential by at most one. -/
theorem up_step (sw : Swap u v) : up u ≤ up v+1 := by
  obtain ⟨p,t,x,y,ne⟩ := sw
  obtain ⟨k,e,g⟩ := up_prefix p (List.Perm.swap y x t)
  rw [e,g]
  cases x <;> cases y <;> simp [up] <;> omega

/-- Even a path allowed to use arbitrary swaps pays the full potential drop. -/
theorem up_bound (p : Steps Swap u v n) : up u ≤ up v+n := by
  induction p with
  | nil => exact le_rfl
  | cons e _ ih => have := up_step e; omega

/-- Both corners have the advertised counts. -/
theorem corner_counts (a b c : ℕ) :
    Content a b c (north a b c) ∧ Content a b c (south a b c) := by
  simp [Content,north,south,copies,List.count_replicate]

/-- The upper corner has no inversions in the first order. -/
theorem up_north (a b c : ℕ) : up (north a b c) = 0 := by
  induction b with
  | succ b ih => simpa [north,copies,List.replicate_succ,up] using ih
  | zero =>
    induction a with
    | succ a ih =>
      simpa [north,copies,List.replicate_succ,up,List.count_replicate] using ih
    | zero =>
      induction c with
      | zero => rfl
      | succ c ih =>
        simpa [north,copies,List.replicate_succ,up,List.count_replicate] using ih

/-- The lower corner has no inversions in the opposite order. -/
theorem down_south (a b c : ℕ) : down (south a b c) = 0 := by
  induction c with
  | succ c ih => simpa [south,copies,List.replicate_succ,down] using ih
  | zero =>
    induction a with
    | succ a ih =>
      simpa [south,copies,List.replicate_succ,down,List.count_replicate] using ih
    | zero =>
      induction b with
      | zero => rfl
      | succ b ih =>
        simpa [south,copies,List.replicate_succ,down,List.count_replicate] using ih

/-- The first potential attains B at the opposite corner. -/
theorem up_south (a b c : ℕ) : up (south a b c) = B a b c := by
  have h := complement (corner_counts a b c).2
  rwa [down_south,add_zero] at h

end Metrics
