import ForbiddenGaps.ThreePieces

/-!
# Access to a representative with all LR bonds packed

Reversal places the seed at the right, where the strengthened sweep
starts. A separate parking step suffices in the small minority case.
-/
namespace Corners
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
open Packing hiding binary
open Stocks hiding Q
open Sweep Classification Park Counting
variable {K : Set ℕ} {u v w a b t x y s : Word} {n p i j k m q d : ℕ}

/-- The affine access coefficient for Proposition A.5. -/
def cleanRate (p : ℕ) := 1200*p + 19100

/-- With at most one R, parking it creates a word with no LR bonds. -/
theorem clean_small (r : Rules K p) (g : Main K u) (h : u.count R ≤ 1) :
    ∃ v, Admissible Scan.positive v ∧ Budget K u v (cleanRate p*u.length) := by
  obtain ⟨v,n,t⟩ := parking r g
  have l := parked Scan.positive (u.count R)
  have f : (6*p+95)*u.count R ≤ cleanRate p := by
    apply (Nat.mul_le_mul_left _ h).trans
    unfold cleanRate; omega
  exact ⟨_,(admissible_append _ _).mpr ⟨l.1,left_good n,fun m => (l.2 m).elim⟩,
    t.weaken (Nat.mul_le_mul_right _ f)⟩

/-- When each species occurs at least twice, obtain a right-hand Q
by reflection and sweep it left through the rest of the word. -/
theorem clean_large (r : Rules K p) (g : Main K u)
    (hl : 2 ≤ u.count L) (hr : 2 ≤ u.count R) :
    ∃ v, Admissible Scan.positive v ∧ Budget K u v (cleanRate p*u.length) := by
  obtain ⟨w,d⟩ := Seed.lemma_A_3 r.zero r.middle r.high (mirror_main g)
    (by rw [count_sigma_L]; exact hr) (by rw [count_sigma_R]; exact hl)
  have h := d.mirror
  rw [sigma_sigma,sigma_append,show sigma [L,L,R,R] = Q from rfl,
    show (sigma u).length = u.length by simp [sigma]] at h
  obtain ⟨v,m,t⟩ := clean_sweep r (h.good g.1)
  refine ⟨_,m,(h.join t).weaken ?_⟩
  have e := h.perm.length_eq
  rw [List.length_append] at e
  have k := Nat.mul_le_mul_left (sweepRate p) (by omega : (sigma w).length ≤ u.length)
  rw [show cleanRate p = (864*p+13752)+sweepRate p by unfold cleanRate sweepRate price; omega,
    Nat.add_mul (864*p+13752) (sweepRate p)]
  exact Nat.add_le_add_left k _

/-- A packed-bond representative for every main word. No restriction
is imposed on the number of vacancies. -/
theorem clean_access (r : Rules K p) (g : Main K u) :
    ∃ v, Admissible Scan.positive v ∧ Budget K u v (cleanRate p*u.length) := by
  by_cases f : u.count R ≤ 1
  · exact clean_small r g f
  by_cases h : u.count L ≤ 1
  · obtain ⟨v,t,d⟩ := clean_small r (mirror_main g) (by rw [count_sigma_R]; exact h)
    refine ⟨sigma v,admissible_sigma.mpr t,?_⟩
    have y := d.mirror
    rw [sigma_sigma,show (sigma u).length = u.length by simp [sigma]] at y
    exact y
  exact clean_large r g (by omega) (by omega)

/-- A packed-bond word is main for every rule allowing zero. If it were
exceptional it would have at least one LR bond, necessarily a contact. -/
theorem packed_main (h0 : 0 ∉ K) (t : Admissible Scan.positive u) : Main K u := by
  have g := low_good (Scan.packed_low h0 t)
  by_contra non
  have x : Outside K (u.count L) (u.count o) (u.count R) u := ⟨⟨⟨rfl,rfl,rfl⟩,g⟩,non⟩
  obtain ⟨f,k⟩ := outside_chain x
  have b := tau_bond f k ⟨0,f.1⟩
  exact non (contact_main h0 g (bond_contact b (Scan.packed_iff.mp t _ b)))

end Corners
