import ForbiddenGaps.FourScore

/-!
# Reaching the LLRR skeleton in Paper II 6.2
-/
namespace Four
open Words Words.Letter Compartments Symmetry Classification
open TwoRight (pad pad_zero pad_succ pad_last swap_pre swap_pad)
variable {K : Set ℕ} {s v t n : ℕ} {u w : Word}

/-- The initial RL can be separated without changing the final LR bond. -/
theorem initial_good (free : v ∉ K) (a b c : ℕ) :
    Admissible K (R :: pad a (L :: pad b (L :: pad v (R :: pad c [])))) := by
  simp [admissible_cons,first,lead,free]

/-- The endpoint with optional trailing vacancies belongs to the main component. -/
theorem main (free : v ∉ K) (t c : ℕ) : Main K (state t v c) :=
  TwoLeft.leading_R (initial_good free 0 t c)

/-- Move the first pair right by k while the last bond remains fixed. -/
theorem translate_initial (free : v ∉ K) (k s c : ℕ) :
    Steps (Edge (Admissible K)) (state (k+s) v c) (pad k (state s v c)) (k*2) := by
  let f := fun i j => pad i (state (j+s) v c)
  suffices Steps (Edge (Admissible K)) (f 0 k) (f k 0) (k*2) by simpa [f] using this
  apply TwoLeft.line
  intro i j _
  let mid := pad i (R :: o :: L :: pad (j+s) (L :: pad v (R :: pad c [])))
  have a (i j) : Admissible K (f i j) :=
    (TwoRight.pad_legal _ _).mpr (main free _ _).1
  have b : Admissible K mid := (TwoRight.pad_legal _ _).mpr (initial_good free 1 _ _)
  refine .cons ⟨a _ _,b,?_⟩ (.cons ⟨b,a _ _,?_⟩ (.nil _))
  · unfold f state mid
    rw [show j+1+s = j+s+1 by omega,pad_succ (j+s)]
    exact swap_pad i (swap_pre [R] (Swap.mk [] _ L o (by decide)))
  · unfold f state mid
    rw [pad_last i]
    exact swap_pad i (Swap.mk [] _ R o (by decide))

/-- The central LR at gap zero is the only constrained bond at the hub. -/
theorem hub_good (h0 : 0 ∉ K) (p k r c : ℕ) : Admissible K (hub p k r c) := by
  simp [hub,admissible_cons,first,lead,h0]

/-- Between the two flips the first bond grows from zero to s. -/
theorem open_pair (cut : TwoLeft.Cut K s) (free : v ∉ K) (p c : ℕ) :
    Steps (Edge (Admissible K)) (pad p (state s v c)) (hub p s v c) (s+2) := by
  let f := fun i j => pad p (L :: pad i (R :: pad j (L :: pad v (R :: pad c []))))
  have ok (i j) (eq : i+j = s) : Admissible K (f i j) := by
    have hi := cut.1 i (by omega)
    simp [f,admissible_cons,first,lead,free,hi]
  have sw (i j) : Swap (f i (j+1)) (f (i+1) j) := by
    unfold f
    rw [pad_succ j,pad_last i]
    exact swap_pad p (swap_pre [L] (swap_pad i (Swap.mk [] _ R o (by decide))))
  have a : Edge (Admissible K) (pad p (state s v c)) (f 0 s) :=
    ⟨(TwoRight.pad_legal _ _).mpr (main free _ _).1,ok _ _ (by omega),
      swap_pad p (Swap.mk [] _ R L (by decide))⟩
  have b : Edge (Admissible K) (f s 0) (hub p s v c) :=
    ⟨ok _ _ (by omega),hub_good (cut.1 _ (Nat.zero_le _)) _ _ _ _,
      swap_pad p (swap_pre [L] (swap_pad s (Swap.mk [] _ R L (by decide))))⟩
  exact .cons a ((TwoLeft.legal_line f s sw ok).join (.cons b (.nil _)))

/-- Complete first leg, valid also when used in reverse with trailing vacancies. -/
theorem to_hub (cut : TwoLeft.Cut K s) (free : v ∉ K) (ht : s ≤ t) (c : ℕ) :
    Steps (Edge (Admissible K)) (state t v c) (hub (t-s) s v c) ((t-s)*2+(s+2)) := by
  have p := (translate_initial free (t-s) s c).join (open_pair cut free _ _)
  rw [Nat.sub_add_cancel ht] at p
  exact p

end Four
