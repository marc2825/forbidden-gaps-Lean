import ForbiddenGaps.StableLabels

/-!
# Inversions between arbitrary three-letter words

Each inversion is a pair of target positions that occur in reverse order.
Along an ambient edge the count changes by one. Lifting the entire path
shows that the bound applies even to paths whose intermediate skeletons
are unrestricted.
-/
namespace Passage
open Words Words.Letter Compartments
variable {c : ℕ → Letter} {xs ys zs : List ℕ} {u v w : Word} {x y : ℕ}
  {A B C : Letter} {n : ℕ}

/-- The number of labels less than x in a suffix. -/
def below (x : ℕ) (xs : List ℕ) := (xs.filter (· < x)).length

/-- Number of reversed pairs in the list of target positions. -/
def inv : List ℕ → ℕ
  | [] => 0
  | x :: xs => below x xs + inv xs

/-- A globally ordered list has no inversions. -/
theorem inv_zero (h : xs.Pairwise (· ≤ ·)) : inv xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    have e : xs.filter (· < x) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      simp only [List.mem_filter,decide_eq_true_eq] at hy
      exact (a y hy.1).not_gt hy.2
    simp [inv,below,e,ih b]

/-- An adjacent inverted pair contributes exactly one removable inversion. -/
theorem inv_drop (p t : List ℕ) (gt : y < x) :
    inv (p ++ x :: y :: t) = inv (p ++ y :: x :: t) + 1 := by
  induction p with
  | nil =>
    simp [inv,below,gt,not_lt_of_ge gt.le]
    omega
  | cons z p ih =>
    have e : below z (p ++ x :: y :: t) = below z (p ++ y :: x :: t) :=
      ((List.Perm.append_left p (List.Perm.swap y x t)).filter _).length_eq
    rw [List.cons_append,List.cons_append,inv,inv,e,ih,Nat.add_assoc]

/-- Any adjacent swap decreases the inversion count by at most one. -/
theorem inv_bound (e : Swap xs ys) : inv xs ≤ inv ys + 1 := by
  obtain ⟨p,t,x,y,ne⟩ := e
  rcases lt_or_gt_of_ne ne with h|h
  · rw [inv_drop p t h]
    omega
  · exact le_of_eq (inv_drop p t h)

/-- Lift a path to stable labels and retain its inversion lower bound. -/
theorem lift_path (p : Steps Swap u v n) (s : Stable c xs) (eq : xs.map c = u) :
    ∃ ys, xs.Perm ys ∧ Stable c ys ∧ ys.map c = v ∧ inv xs ≤ inv ys+n := by
  induction p generalizing xs with
  | nil => exact ⟨_,List.Perm.refl _,s,eq,le_rfl⟩
  | cons e _ ih =>
    obtain ⟨ys,sw,r,g,h⟩ := lift_swap eq s e
    obtain ⟨zs,z,k,f,le⟩ := ih g h
    have a := inv_bound sw
    exact ⟨zs,r.trans z,k,f,by omega⟩

/-- Every route to an ordered target costs at least the stable inversion count. -/
theorem ambient_lower (p : Steps Swap (xs.map c) (ys.map c) n)
    (s : Stable c xs) (perm : xs.Perm ys) (ord : ys.Pairwise (· ≤ ·)) : inv xs ≤ n := by
  obtain ⟨zs,r,b,h,le⟩ := lift_path p s rfl
  have eq := unique (r.symm.trans perm) b (stable_of_ordered ord c) h
  simpa [eq,inv_zero ord] using le

end Passage
