import ForbiddenGaps.ThirdPhase

/-!
# Stable inversion removal in three consecutive phases
-/
namespace Passage
open Words Words.Letter Compartments
variable {c : ℕ → Letter} {xs ys zs : List ℕ} {u v w : Word} {x y : ℕ}
  {A B C : Letter} {n : ℕ}

/-- Sort a stable labeling by first moving only R, then only vacancies,
then only L. The sum of the three lengths is its inversion number. -/
theorem three_phases (s : Stable c xs) (perm : xs.Perm ys) (ord : ys.Pairwise (· ≤ ·)) :
    ∃ p q i j k, Phase c R xs p i ∧ Phase c o p q j ∧ Phase c L q ys k ∧
      i+j+k = inv xs := by
  obtain ⟨p,i,f,a⟩ := saturate R s
  obtain ⟨p₁,t,d⟩ := f.data s
  obtain ⟨q,j,g,b⟩ := saturate o t
  obtain ⟨p₂,u,e⟩ := g.data t
  obtain ⟨z,k,h,l⟩ := saturate L u
  obtain ⟨p₃,_,m⟩ := h.data u
  have sorted := passive_sorted (passive t a g b)
  rw [h.fixed] at sorted
  have eq := ordered_eq ((p₁.trans (p₂.trans p₃)).symm.trans perm) (final_order sorted l) ord
  subst z
  rw [inv_zero ord] at m
  exact ⟨p,q,i,j,k,f,g,h,by omega⟩

/-- A permutation of a word can be realized by unrestricted swaps.
The prefix allows the induction to pass through a common letter. -/
theorem swaps_of_perm (p : u.Perm v) (a : Word) :
    Relation.ReflTransGen Swap (a++u) (a++v) := by
  induction p generalizing a with
  | nil => exact .refl
  | cons x _ ih => simpa using ih (a++[x])
  | swap x y t =>
    by_cases eq : y = x
    · subst y; exact .refl
    · exact .single (Swap.mk a t y x eq)
  | trans _ _ ih jh => exact (ih a).trans (jh a)

/-- The target positions label every word of that content, uniquely
by the order in which equal letters occur. -/
theorem labeling (p : u.Perm v) :
    ∃! xs, xs.Perm (target v) ∧ Stable (color v) xs ∧ xs.map (color v) = u := by
  obtain ⟨n,f⟩ := steps_of_reach (swaps_of_perm p.symm [])
  obtain ⟨xs,perm,s,e,_⟩ := lift_path f (stable_of_ordered (ordered_target v) (color v))
    (read_target v)
  refine ⟨xs,⟨perm.symm,s,e⟩,?_⟩
  rintro ys ⟨a,b,d⟩
  exact unique (a.trans perm) b s (d.trans e.symm)

end Passage
