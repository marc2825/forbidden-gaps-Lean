import ForbiddenGaps.PileGather

/-!
# One sweep with few vacancies, Paper II, Corollary A.8
-/
namespace Few
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Sweep Gaps Classification

variable {N B : ℕ}

/-- Move one vacancy to the far side of the enlarged packed block.
The rotation and all restoring flips have a combined budget of 3N. -/
theorem evacuate (h0 : 0 ∉ K) (core : Core u) (free : first b ≠ some R)
    (good : Admissible K (a ++ [o] ++ u ++ b))
    (sz : (a ++ [o] ++ u ++ b).length ≤ N) :
    ∃ x v h, Core v ∧ x.count L + h = a.count L ∧ x.count o = a.count o ∧
      x.length ≤ a.length ∧
      Route K (a ++ [o] ++ u ++ b) (x ++ v ++ (o :: b)) (h*(a.count o+1)+N) (3*N) := by
  obtain ⟨x,v,h,f,c,l,z,s,d⟩ := clear h0 core good
  have e := d.perm.length_eq
  have right : Pile.Right K b := ⟨((admissible_append _ _).mp good).2.1,free⟩
  have r := (Pile.route h0 f right c.1 1).symm
  have w : Route K (x ++ [o] ++ v ++ b) (x ++ v ++ (o :: b)) v.length (2*v.length) := by
    simpa only [show copies o 1 = [o] from rfl,List.append_assoc,List.singleton_append,
      Nat.mul_one] using r
  refine ⟨x,v,h,c,l,z,s,(d.join w).weaken ?_ ?_⟩ <;>
    simp only [List.length_append] at sz e <;> omega

/-- A full sweep to the left. Particles adjacent to the core are absorbed
without swaps. A vacancy is charged only once for the rotation and pile
crossing, and each gathered L pays for at most B slides. -/
theorem sweep (h0 : 0 ∉ K) (core : Core u) (free : first b ≠ some R)
    (good : Admissible K (a ++ u ++ b))
    (sz : (a ++ u ++ b).length ≤ N) (vac : a.count o ≤ B) :
    ∃ v, Core v ∧ Route K (a ++ u ++ b) (v ++ copies o (a.count o) ++ b)
      (a.count L * B + a.count o * N) (a.count o * (3*N)) := by
  induction n : a.length using Nat.strong_induction_on generalizing a u b with
  | h n ih =>
    cases a using List.reverseRecOn with
    | nil =>
      refine ⟨u,core,?_⟩
      simp [copies]
      exact .nil _
    | append_singleton a x =>
      by_cases particle : x ≠ o
      · have c : Core (x :: u) := by
          exact ⟨by simp [Ne.symm particle,core.1],List.mem_cons_of_mem _ core.2.1,
            List.mem_cons_of_mem _ core.2.2⟩
        have d : a ++ [x] ++ u = a ++ x :: u := by simp
        rw [d] at good sz ⊢
        have z : (a ++ [x]).count o = a.count o := by simp [particle]
        rw [z] at vac ⊢
        obtain ⟨v,f,q⟩ := ih a.length (by simp at n; omega) c free good sz vac rfl
        refine ⟨v,f,q.weaken (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _) le_rfl⟩
        rw [List.count_append]
        omega
      have xo : x = o := by exact of_not_not particle
      subst x
      obtain ⟨x,v,h,c,l,z,s,d⟩ := evacuate h0 core free good sz
      have size : (x ++ v ++ (o :: b)).length ≤ N := d.perm.length_eq ▸ sz
      have holes : a.count o + 1 ≤ B := by simpa using vac
      obtain ⟨w,f,r⟩ := ih x.length (by simp at n; omega) c (b := o :: b)
        (by simpa) (d.good good) size (by omega) rfl
      rw [z] at r
      rw [show (a ++ [o]).count o = a.count o+1 by simp,
        show (a ++ [o]).count L = a.count L by simp,← l,
        show copies o (a.count o+1) = copies o (a.count o) ++ [o] from List.replicate_succ']
      refine ⟨w,f,?_⟩
      rw [← List.append_assoc w,List.append_assoc (w ++ _),List.singleton_append]
      have charge := Nat.mul_le_mul_left h holes
      apply (d.join r).weaken
      · rw [Nat.add_mul (x.count L) h,Nat.succ_mul]
        omega
      · rw [Nat.succ_mul (a.count o)]
        omega

end Few
