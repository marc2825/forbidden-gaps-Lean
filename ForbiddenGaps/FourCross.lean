import ForbiddenGaps.FourScore

/-!
# A forced visit to a low-score LLRR word, Paper II 6.2

Apply the one-sided crossing lemma at both ends. On leaving the union
of the two regions, the new left and right bonds are simultaneously low.
-/
namespace Four
open Words Words.Letter Compartments Symmetry Classification
open TwoRight (pad pad_zero pad_succ pad_last swap_pre swap_pad)
variable {K : Set ℕ} {s v t n : ℕ} {u w : Word}

/-- A particle-free suffix consists entirely of vacancies. -/
theorem empty_tail (l : u.count L = 0) (r : u.count R = 0) : ∃ c, u = pad c [] := by
  induction u with
  | nil => exact ⟨0,rfl⟩
  | cons x u ih =>
    cases x <;> simp at l r
    obtain ⟨c,e⟩ := ih l r
    exact ⟨c+1,by rw [pad_succ,e]⟩

/-- A suffix with just one R splits at that particle. -/
theorem one_tail (l : u.count L = 0) (r : u.count R = 1) :
    ∃ i c, u = pad i (R :: pad c []) := by
  induction u with
  | nil => simp at r
  | cons x u ih =>
    cases x with
    | L => simp at l
    | R =>
      simp at l r
      obtain ⟨c,e⟩ := empty_tail l r
      exact ⟨0,c,by rw [pad_zero,e]⟩
    | o =>
      simp at l r
      obtain ⟨i,c,e⟩ := ih l r
      exact ⟨i+1,c,by rw [pad_succ,e]⟩

/-- The union of the two one-sided regions before the forced flip. -/
def prior (s : ℕ) (u : Word) := TwoLeft.Before s u ∨ TwoLeft.Before s (sigma u)

/-- Both orientations of the crossing word have small score. -/
theorem cross_left (bad : s+1 ∈ K) (e : Edge (Admissible K) u w)
    (l : u.count L = 2) (r : u.count R = 2)
    (h : TwoLeft.Before s u) (g : ¬ prior s w) :
    score u ≤ 2*s ∧ score (sigma u) ≤ 2*s := by
  obtain ⟨p,k,z,le,rfl,rfl⟩ := TwoLeft.crossing bad e h (fun x => g (.inl x))
  simp at l r
  obtain ⟨i,c,rfl⟩ := one_tail (u := z) (by omega) (by omega)
  change ¬ prior s (afterFlip p k i c) at g
  have a : ¬ TwoLeft.Before s (sigma (afterFlip p k i c)) := fun x => g (.inr x)
  rw [reflect_after] at a
  simp [afterFlip,TwoLeft.pad_before,TwoLeft.Before,TwoLeft.Low,lead] at a
  change score (hub p k i c) ≤ 2*s ∧ score (sigma (hub p k i c)) ≤ 2*s
  rw [reflect_hub,score_hub,score_hub]
  omega

/-- On leaving the union, apply the crossing lemma at whichever end was active. -/
theorem cross (bad : s+1 ∈ K) (e : Edge (Admissible K) u w)
    (l : u.count L = 2) (r : u.count R = 2)
    (h : prior s u) (g : ¬ prior s w) : score u ≤ 2*s := by
  rcases h with x | x
  · exact (cross_left bad e l r x g).1
  · have a : ¬ prior s (sigma w) := by simpa [prior,or_comm] using g
    have b := cross_left bad (edge_sigma.mpr e) (by rw [count_sigma_L,r])
      (by rw [count_sigma_R,l]) x a
    simpa using b.2

/-- Charge both endpoints for reaching a crossing word of score at most 2s. -/
theorem detour (bad : s+1 ∈ K) (p : Steps (Edge (Admissible K)) u w n)
    (l : u.count L = 2) (r : u.count R = 2) (h : prior s u) (g : ¬ prior s w) :
    score u + score w ≤ 4*s+n := by
  induction p with
  | nil => exact (g h).elim
  | @cons x y z k e p ih =>
    by_cases hy : prior s y
    · have b := ih ((e.2.2.count_eq L).symm.trans l) ((e.2.2.count_eq R).symm.trans r) hy g
      have := single e.2.2
      omega
    · have a := cross bad e l r h hy
      have q : Steps Swap x z (k+1) := .cons e.2.2 (p.mono (fun _ _ t => t.2.2))
      have := score_bound (q.reverse (fun _ _ t => t.symm))
      omega

/-- The lower bound holds for all legal paths between the displayed words. -/
theorem lower (bad : s+1 ∈ K) (hi : s < v) (ht : s ≤ t)
    (p : Steps (Edge (Admissible K)) (state t v 0) (state (t+v-s) s 0) n) :
    4*t+3*v-5*s+4 ≤ n := by
  have a : prior s (state t v 0) := by
    right
    rw [reflect_state]
    simp [TwoLeft.Before,TwoLeft.Low,lead,hi]
  have b : ¬ prior s (state (t+v-s) s 0) := by
    rw [prior,reflect_state]
    simp [state,TwoLeft.Before,TwoLeft.Low,lead]
  have z := detour bad p (by simp [state]) (by simp [state]) a b
  rw [score_state,score_state] at z
  omega

end Four
