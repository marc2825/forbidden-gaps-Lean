import ForbiddenGaps.SweepSlides

/-!
# Pack every available left particle against an L

The resulting left exterior has a free cut. A single particle crosses
no more vacancies than the entire initial left exterior contains.
-/
namespace Sweep
open Words Words.Letter Symmetry Compartments Packing
variable {K : Set ℕ} {a b u v w : Word} {i j k q t : ℕ}

/-- Incorporate one more L while all vacancies stay in the left exterior. -/
theorem collect_one (h : Admissible K ((a ++ [L] ++ copies o t) ++ L :: b)) :
    Route K ((a ++ [L] ++ copies o t) ++ L :: b) ((a ++ copies o t) ++ L :: L :: b) t 0 := by
  obtain ⟨ha,hb,_⟩ := (admissible_append _ _).mp h
  have g := ((admissible_append _ _).mp ((admissible_append _ _).mp ha).1).1
  have p := one (p := L) (by decide) (by decide) (by decide)
    (free_left g hb (by simp)) t
  simpa using p.symm

/-- Pack the entire left run. The count h is positive if the next exterior
particle was L. All h newly packed particles are taken from a. -/
theorem gather (good : Admissible K (a ++ L :: b)) :
    ∃ x h, last x ≠ some L ∧ (last a = some L → 0 < h) ∧
      Route K (a ++ L :: b) (x ++ copies L (h+1) ++ b) (h*a.count o) 0 := by
  induction n : a.length using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases e : last a = some L
    · obtain ⟨c,t,rfl⟩ := last_split e
      have p := collect_one good
      obtain ⟨x,h,f,_,r⟩ := ih (c ++ copies o t).length (by simp at n ⊢; omega)
        (p.good good) rfl
      refine ⟨x,h+1,f,fun _ => Nat.succ_pos _,?_⟩
      rw [show copies L (h+1+1) = copies L (h+1) ++ [L] from List.replicate_succ']
      rw [List.append_assoc x (copies L (h+1) ++ [L]),List.append_assoc (copies L (h+1)),
        List.singleton_append,← List.append_assoc x]
      apply (p.join r).weaken _ le_rfl
      simp [copies,Nat.succ_mul]
      omega
    · refine ⟨a,0,e,fun z => (e z).elim,?_⟩
      simp [copies]
      exact .nil _

/-- Counts of both particles and vacancies after a run is packed. -/
theorem gathered_counts {x : Word} {h : ℕ}
    (p : Route K (a ++ L :: b) (x ++ copies L (h+1) ++ b) i j) :
    x.count L + h = a.count L ∧ x.count R = a.count R ∧ x.count o = a.count o := by
  have l := p.perm.count_eq L
  have r := p.perm.count_eq R
  have z := p.perm.count_eq o
  simp [copies,List.count_replicate] at l r z
  omega

end Sweep
