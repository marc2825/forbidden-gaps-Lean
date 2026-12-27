import ForbiddenGaps.TwoRightWords

/-!
# Attaining both distances for the three-particle pair of Paper II 5.1(b)

Store one vacancy beyond the last R. Move L one place left, recursively solve
the shorter instance, then bring the stored vacancy back inside. The LR gap
alternates between s and s-1 until the single flip. The unrestricted path
simply moves L left through all vacancies and the first R.
-/
namespace TwoRight
open Words Words.Letter Compartments
variable {K : Set ℕ} {u v : Word} {n s t : ℕ}

/-- A common prefix leaves an unrestricted swap available. -/
theorem swap_pre (p : Word) (sw : Swap u v) : Swap (p++u) (p++v) := by
  obtain ⟨x,y,a,b,e⟩ := sw
  simpa only [List.append_assoc] using Swap.mk (p++x) y a b e

/-- An arbitrary vacancy run may precede the swap. -/
theorem swap_pad (i : ℕ) (sw : Swap u v) : Swap (pad i u) (pad i v) :=
  swap_pre _ sw

/-- Move the rightmost R left once to make one free slot. -/
theorem store_one (n s t : ℕ) : Swap (source n (s+1) t) (source n s (t+1)) := by
  unfold source
  rw [pad_last s,pad_succ t]
  exact swap_pre [R] (swap_pad n (swap_pre [L] (swap_pad s
    (Swap.mk [] _ o R (by decide)))))

/-- Move the unique L to the left, restoring the original bond gap. -/
theorem left_one (n s t : ℕ) : Swap (source (n+1) s t) (source n (s+1) t) := by
  unfold source
  rw [pad_last n,pad_succ s]
  exact swap_pre [R] (swap_pad n (Swap.mk [] _ o L (by decide)))

/-- Undo one stored vacancy after the flip. -/
theorem restore_one (n s t : ℕ) : Swap (target n s (t+1)) (target (n+1) s t) := by
  unfold target
  rw [show n+1+s = n+s+1 by omega,pad_last (n+s),pad_succ t]
  exact swap_pre [L,R] (swap_pad (n+s) (Swap.mk [] _ R o (by decide)))

/-- The base case has adjacent R and L and needs just one flip. -/
theorem turn_once (s t : ℕ) : Swap (source 0 s t) (target 0 s t) := by
  rw [source,target,zero_add]
  exact Swap.mk [] _ R L (by decide)

/-- A path achieving the unrestricted lower bound. -/
theorem ambient_path (n s t : ℕ) : Steps Swap (source n s t) (target n s t) (n+1) := by
  induction n generalizing s with
  | zero => exact .cons (turn_once _ _) (.nil _)
  | succ n ih =>
    have h : target (n+1) s t = target n (s+1) t := by
      unfold target; rw [show n+1+s = n+(s+1) by omega]
    rw [h]
    exact .cons (left_one _ _ _) (ih (s+1))

/-- An explicit admissible path attaining the lower bound with 3n slides
and one flip. Only its total length is encoded in the result. -/
theorem legal_path (bound : Initial K s) (hs : 1 ≤ s) (n t : ℕ) :
    Steps (Edge (Admissible K)) (source n s t) (target n s t) (3*n+1) := by
  cases s with
  | zero => omega
  | succ s =>
    induction n generalizing t with
    | zero =>
      exact .cons ⟨source_good bound le_rfl _ _,target_good bound _ _,turn_once _ _⟩ (.nil _)
    | succ n ih =>
      have aux := source_good bound (Nat.le_succ s) (n+1) (t+1)
      have e : Edge (Admissible K) (target n (s+1) (t+1)) (target (n+1) (s+1) t) :=
        ⟨target_good bound _ _,target_good bound _ _,restore_one _ _ _⟩
      rw [show 3*(n+1)+1 = 3*n+1+1+1+1 by omega]
      exact .cons ⟨source_good bound le_rfl _ _,aux,store_one _ _ _⟩
        (.cons ⟨aux,source_good bound le_rfl _ _,left_one _ _ _⟩
          ((ih (t+1)).join (.cons e (.nil _))))

/-- Paper II, Proposition 5.1(b) and Remark 5.2(b). These are actual
word paths, and both lower bounds quantify over every competing path. -/
theorem two_right_distances (bound : Initial K s) (hs : 1 ≤ s) (n : ℕ) :
    OneRight.Exact (Edge (Admissible K)) (source n s 0) (target n s 0) (3*n+1) ∧
    OneRight.Exact Swap (source n s 0) (target n s 0) (n+1) ∧
    (3*n+1)-(n+1) = 2*n :=
  ⟨⟨legal_path bound hs n 0,fun _ => legal_lower bound⟩,
    ⟨ambient_path _ _ _,fun _ => ambient_lower⟩,by omega⟩

end TwoRight
