import ForbiddenGaps.RunPaths

/-!
# Moving the right particles through a vacancy run (Paper II, 5.1(c))
-/
namespace TwoLeft
open Words Words.Letter Compartments
open TwoRight (pad pad_succ pad_last pad_zero swap_pre swap_pad)
variable {K : Set ℕ} {s v n q : ℕ}

/-- Pass all q right particles left through n vacancies at cost q*n.
Legality is required only for the intermediate words of this route. -/
theorem rectangle (p t : Word) (n q : ℕ)
    (ok : ∀ i j, i+j+1 = q → ∀ l r, l+r = n →
      Admissible K (p ++ rights i (pad r (R :: pad l (rights j t))))) :
    Steps (Edge (Admissible K)) (p ++ pad n (rights q t))
      (p ++ rights q (pad n t)) (q*n) := by
  let f := fun i j => p ++ rights i (pad n (rights j t))
  suffices Steps (Edge (Admissible K)) (f 0 q) (f q 0) (q*n) by
    simpa [f] using this
  apply line
  intro i j h
  let g := fun l r => p ++ rights i (pad r (R :: pad l (rights j t)))
  have sw (l r) : Swap (g l (r+1)) (g (l+1) r) := by
    unfold g
    rw [pad_last r,pad_succ l]
    exact swap_pre p (rights_swap i (swap_pad r (Swap.mk [] _ o R (by decide))))
  have walk := legal_line g n sw (ok i j h)
  unfold f
  rw [rights_succ j,rights_last i]
  simpa only [g,pad_zero] using walk

/-- Slide the R run to the left of the s vacancies after recreating
the low bond. The first R alone must cross the constrained gaps. -/
theorem low_rectangle (cut : Cut K s) (h q : ℕ) :
    Steps (Edge (Admissible K)) (pad h (start s q))
      (pad h (L :: rights q (pad s [L]))) (q*s) := by
  have e (w : Word) : pad h [L] ++ w = pad h (L::w) := by simp [pad]
  unfold start
  rw [← e (pad s (rights q [L])),← e (rights q (pad s [L]))]
  apply rectangle
  intro i j _ l r eq
  rw [e,TwoRight.pad_legal,admissible_cons]
  refine ⟨?_,?_⟩
  · intro _ _
    cases i with
    | zero =>
      simp only [rights_zero,TwoRight.pad_lead,lead,add_zero]
      exact cut.1 r (by omega)
    | succ i => rw [lead_rights]; exact cut.1 _ (Nat.zero_le _)
  · simp [admissible_cons]

/-- Flip the first L right across all q packed right particles. -/
theorem flip_first (h0 : 0 ∉ K) (h q s : ℕ) :
    Steps (Edge (Admissible K)) (pad h (L :: rights q (pad s [L])))
      (pad h (rights q (L :: pad s [L]))) q := by
  let f := fun i j => pad h (rights i (L :: rights j (pad s [L])))
  have sw (i j) : Swap (f i (j+1)) (f (i+1) j) := by
    unfold f
    rw [rights_succ j,rights_last i]
    exact swap_pad h (rights_swap i (Swap.mk [] _ L R (by decide)))
  have ok (i j) : Admissible K (f i j) := by
    cases j <;> simp [f,rights_succ,admissible_cons,first,lead,h0]
  exact legal_line f q sw (fun i j _ => ok i j)

/-- On the descending skeleton the exterior vacancies can cross every R. -/
theorem free_rectangle (K : Set ℕ) (h q s : ℕ) :
    Steps (Edge (Admissible K)) (pad h (rights q (L :: pad s [L])))
      (rights q (pad h (L :: pad s [L]))) (q*h) := by
  apply rectangle [] (L :: pad s [L])
  intro i j _ l r _
  simp [admissible_cons]

/-- Finally the h vacancies pass the first L to restore the original L gap. -/
theorem restore (K : Set ℕ) (h q s : ℕ) :
    Steps (Edge (Admissible K)) (rights q (pad h (L :: pad s [L])))
      (finish (h+s) q) h := by
  let f := fun i j => rights q (pad j (L :: pad i (pad s [L])))
  have sw (i j) : Swap (f i (j+1)) (f (i+1) j) := by
    unfold f
    rw [pad_last j,pad_succ i]
    exact rights_swap q (swap_pad j (Swap.mk [] _ o L (by decide)))
  have walk := legal_line (K := K) f h sw (by intros; simp [f,admissible_cons])
  unfold finish
  rw [pad_add]
  exact walk

end TwoLeft
