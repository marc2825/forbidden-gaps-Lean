import ForbiddenGaps.ComponentCount

/-!
# Component count formulas, including the cases without both species

The integer h in the paper is n+1 here. The h=1 term includes both
exterior totals even when there are no separators.
-/
namespace Counting
open Words Classification Finset
variable {K : Set ℕ} {a b c n t l : ℕ}

/-- Paper I, Corollary 1.2. With either species absent the unique component
includes every vertex, including the empty word when a=b=c=0. -/
theorem count_absent (h0 : 0 ∉ K) (missing : a*c = 0) (b : ℕ) :
    Sized (IsComponent K a b c) 1 := by
  apply count_sets h0
  apply Sized.one Classification.Name.main
  intro x
  refine ⟨?_,fun e => e.symm ▸ main_exists h0 a b c⟩
  rw [Nat.mul_eq_zero] at missing
  cases x with
  | main => exact fun _ => rfl
  | wall B =>
    rintro ⟨w,con,h⟩
    have fit := (read_wall (K := K) (B := B) ⟨con,h⟩).1
    unfold Fits at fit
    omega
  | jam d =>
    intro h
    have fit := (jam_nonempty_iff (K := K) (d := d) (a := a)
      (b := b) (c := c) |>.mp h).2.1
    unfold Fits at fit
    omega

/-- Paper I, Corollary 1.2. For positive a and c, the fixed-content count of
actual connected components is the sum of 1, beta(b), and the jam coefficients. -/
theorem count_components (h0 : 0 ∉ K) (ha : 1 ≤ a) (hc : 1 ≤ c) (b : ℕ) :
    Sized (IsComponent K a b c) (1 + beta K b +
      ∑ n ∈ range (min a c), jamCoeff K n b) := by
  apply count_sets h0
  have one : Sized (fun x => x = Classification.Name.main) 1 :=
    Sized.one _ (fun _ => Iff.rfl)
  have rest := one.add (wall_names K b ha hc) (by rintro x rfl ⟨_,_,e⟩; cases e)
  have dis : ∀ x, (x = Classification.Name.main ∨ WallNames K a b c x) →
      JamNames K a b c x → False := by
    rintro x (rfl|⟨_,B,rfl⟩) ⟨_,d,e⟩ <;> cases e
  apply (rest.add (jam_names K a b c) dis).congr
  intro x
  constructor
  · rintro ((rfl|⟨p,_⟩)|⟨p,_⟩)
    · exact main_exists h0 a b c
    · exact p
    · exact p
  · intro hx
    cases x with
    | main => exact .inl (.inl rfl)
    | wall B => exact .inl (.inr ⟨hx,B,rfl⟩)
    | jam d => exact .inr ⟨hx,d,rfl⟩

end Counting
