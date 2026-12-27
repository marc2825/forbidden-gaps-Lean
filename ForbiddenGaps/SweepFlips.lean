import ForbiddenGaps.Budgets

/-!
# Flip budgets for a packed segment
-/
namespace Sweep
open Words Words.Letter Symmetry Compartments Packing
variable {K : Set ℕ} {a b u v w : Word} {i j k q t : ℕ}

/-- Move one left particle across q packed right particles. -/
theorem front (h0 : 0 ∉ K) (q : ℕ)
    (h : Admissible K (a ++ copies R q ++ L :: b)) :
    Route K (a ++ copies R q ++ L :: b) (a ++ L :: (copies R q ++ b)) 0 q := by
  induction q generalizing b with
  | zero => simp [copies]; exact .nil _
  | succ q ih =>
    have eq : copies R (q+1) = copies R q ++ [R] := List.replicate_succ'
    have start : a ++ copies R (q+1) ++ L :: b = (a ++ copies R q) ++ R :: L :: b := by
      simp [eq]
    rw [start] at h ⊢
    have e := Flip.edge_RL_LR h0 h
    have r := Route.flip e ⟨_,_,.inr ⟨rfl,rfl⟩⟩
    simpa [eq,Nat.add_comm] using r.join (ih (b := R :: b) e.2.1)

/-- Restore ascending order by k*q flips, even with constrained exterior gaps. -/
theorem order (h0 : 0 ∉ K) (k q : ℕ)
    (h : Admissible K (a ++ copies R q ++ copies L k ++ b)) :
    Route K (a ++ copies R q ++ copies L k ++ b) (block a k q b) 0 (k*q) := by
  induction k generalizing a with
  | zero => simp [block,copies]; exact .nil _
  | succ k ih =>
    have eq : copies L (k+1) = L :: copies L k := List.replicate_succ
    rw [eq,List.append_assoc (a ++ copies R q),List.cons_append] at h ⊢
    have p := front h0 q h
    have start : Admissible K ((a ++ [L]) ++ copies R q ++ copies L k ++ b) := by
      simpa using p.good h
    have y := ih start
    simp only [List.append_assoc,List.cons_append,List.nil_append] at p y
    simpa [block,eq,Nat.succ_mul,Nat.add_comm] using p.join y

/-- Reverse a rectangle of flips when both exterior cuts are free. -/
theorem descend (h0 : 0 ∉ K) (ca : last a ≠ some L) (cb : first b ≠ some R)
    (h : Admissible K (block a k q b)) :
    Route K (block a k q b) (a ++ copies R q ++ copies L k ++ b) 0 (k*q) := by
  have e : Admissible K (a ++ (copies L k ++ copies R q) ++ b) := by simpa [block] using h
  obtain ⟨ha,hb,_⟩ := (admissible_append _ _).mp e
  have z := packed h0 ((admissible_append _ _).mp ha).1 hb ca cb
    (u := copies L k ++ copies R q) (by simp [copies]) List.perm_append_comm
  exact (order h0 k q (by simpa using z.prop e)).symm

end Sweep
