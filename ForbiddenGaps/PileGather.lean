import ForbiddenGaps.PilePath
import ForbiddenGaps.PrepareSweep

/-!
# Clearing the cut before a packed factor, Paper II, Corollary A.8
-/
namespace Few
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Sweep Gaps Classification

/-- A vacancy-free factor containing both species. -/
def Core (w : Word) := o ∉ w ∧ L ∈ w ∧ R ∈ w

/-- Gather the entire left run as in the diameter proof, but preserve
one distinguished trailing vacancy in the exterior. -/
theorem gather_end (good : Admissible K ((a ++ [o]) ++ L :: b)) :
    ∃ x h, last x ≠ some L ∧ x.count L + h = a.count L ∧
      x.count o = a.count o ∧ x.length ≤ a.length ∧
      Route K ((a ++ [o]) ++ L :: b) ((x ++ [o]) ++ copies L (h+1) ++ b)
        (h*(a.count o+1)) 0 := by
  induction n : a.length using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases e : last a = some L
    · obtain ⟨c,t,rfl⟩ := last_split e
      have pad : copies o t ++ [o] = copies o (t+1) := List.replicate_succ'.symm
      rw [List.append_assoc (c ++ [L]),pad] at good ⊢
      have p := collect_one good
      have nz : Admissible K ((c ++ copies o t ++ [o]) ++ L :: L :: b) := by
        rw [List.append_assoc c,pad]
        exact p.good good
      obtain ⟨x,h,f,d,r,s,q⟩ := ih (c ++ copies o t).length (by simp at n ⊢; omega)
        (b := L :: b) nz rfl
      rw [List.append_assoc c,pad] at q
      refine ⟨x,h+1,f,?_,?_,?_,?_⟩
      · simp [copies] at d ⊢; omega
      · simpa [copies] using r
      · simp at s n; omega
      rw [show copies L (h+1+1) = copies L (h+1) ++ [L] from List.replicate_succ',
        List.append_assoc (x ++ [o]),List.append_assoc (copies L (h+1)),List.singleton_append,
        ← List.append_assoc (x ++ [o])]
      apply (p.join q).weaken _ le_rfl
      simp [copies,Nat.succ_mul]
      omega
    · exact ⟨a,0,e,rfl,rfl,n.le,by simp [copies]; exact .nil _⟩

/-- A factor containing L starts with a run of R's followed by L,
possibly with an empty initial run. -/
theorem split_core (clean : o ∉ u) (mem : L ∈ u) :
    ∃ k v, u = copies R k ++ L :: v := by
  induction u with
  | nil => contradiction
  | cons x u ih =>
    cases x with
    | o => simp at clean
    | L => exact ⟨0,u,rfl⟩
    | R =>
      obtain ⟨k,v,rfl⟩ := ih (by simpa using clean) (by simpa using mem)
      exact ⟨k+1,v,by rw [show copies R (k+1) = R :: copies R k from List.replicate_succ]; rfl⟩

/-- Clear the left cut of a mixed packed factor that follows a vacancy.
One rotation of the first L suffices, even when the preceding bond
gap is positive and cannot be shortened by slides. -/
theorem clear (h0 : 0 ∉ K) (core : Core u)
    (good : Admissible K (a ++ [o] ++ u ++ b)) :
    ∃ x v h, Pile.Left K x ∧ Core v ∧ x.count L + h = a.count L ∧
      x.count o = a.count o ∧ x.length ≤ a.length ∧
      Route K (a ++ [o] ++ u ++ b) (x ++ [o] ++ v ++ b) (h*(a.count o+1)) u.length := by
  obtain ⟨k,t,rfl⟩ := split_core core.1 core.2.1
  have g : Admissible K (a ++ [o] ++ copies R k ++ L :: (t ++ b)) := by
    simpa using good
  have p := Sweep.front h0 k g
  obtain ⟨x,h,f,d,r,s,q⟩ := gather_end (p.good g)
  have xok : Admissible K x := by
    have m := q.good (p.good g)
    exact ((admissible_append _ _).mp ((admissible_append _ _).mp
      ((admissible_append _ _).mp m).1).1).1
  refine ⟨x,copies L (h+1) ++ copies R k ++ t,h,⟨xok,f⟩,?_,d,r,s,?_⟩
  · have c := core.1
    have j := core.2.2
    simp [Core,copies,List.mem_replicate] at c j ⊢
    exact ⟨c,by simpa using j⟩
  · simp only [List.append_assoc,List.cons_append] at p q ⊢
    exact (p.join q).weaken (by omega) (by simp [copies])

end Few
