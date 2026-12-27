import ForbiddenGaps.CountFormula

/-!
# No positive isolated values (Paper I, Corollary 1.3(a))
-/
namespace Counting
open Classification Compartments Slides Finset
variable {K : Set ℕ} {a b c l r n : ℕ}

/-- The hypothesis on the allowed set in Corollary 1.3(a). -/
def NoIso (K : Set ℕ) := ∀ i, ¬ Iso K i

/-- Without positive isolated values the jam series vanishes at every height. -/
theorem jam_zero (none : NoIso K) (n b : ℕ) : jamCoeff K n b = 0 := by
  apply (keys_size K n b).unique
  apply Sized.empty
  rintro d ⟨ok,h,_⟩
  exact none _ ((blocks_iso ok h).2 0 (Nat.succ_pos _))

/-- The sum of the main and wall counts is exact in this case. -/
theorem count_no_iso (h0 : 0 ∉ K) (none : NoIso K) (ha : 1 ≤ a) (hc : 1 ≤ c) (b : ℕ) :
    Sized (IsComponent K a b c) (1 + beta K b) := by
  simpa [jam_zero none] using count_components h0 ha hc b

/-- The first possible high band starts at 2. -/
theorem Start.two (h0 : 0 ∉ K) (p : Start K l) : 2 ≤ l := by
  by_contra e
  exact h0 (by rw [← show l-1 = 0 by omega]; exact p.2.1)

/-- Two distinct ordered band minima are separated by at least three. -/
theorem Start.spacing (p : Start K l) (q : Start K r) (lt : l < r) : l+3 ≤ r := by
  have a := q.2.1
  by_contra e
  rcases show r-1 = l ∨ r-1 = l+1 by omega with e|e
  · rw [e] at a; exact p.2.2.1 a
  · rw [e] at a; exact p.2.2.2 a

/-- The wall count is at most floor((b+1)/3), by an injection into the
indices of consecutive three-element intervals starting at 2. -/
theorem beta_le (h0 : 0 ∉ K) (b : ℕ) : beta K b ≤ (b+1)/3 := by
  obtain ⟨s,hs,hc⟩ := starts_size K b
  rw [← hc,← card_range ((b+1)/3)]
  apply card_le_card_of_injOn (fun k => (k-2)/3)
  · intro k hk
    obtain ⟨p,le⟩ := (hs k).mp hk
    have := p.two h0
    apply mem_range.mpr
    change (k-2)/3 < (b+1)/3
    omega
  · intro i hi j hj eq
    have p := ((hs i).mp hi).1
    have q := ((hs j).mp hj).1
    have li := p.two h0
    have lj := q.two h0
    change (i-2)/3 = (j-2)/3 at eq
    rcases lt_trichotomy i j with l|e|r
    · have := p.spacing q l; omega
    · exact e
    · have := q.spacing p r; omega

/-- Increasing the budget cannot decrease the number of wall bands. -/
theorem beta_mono (K : Set ℕ) (e : l ≤ r) : beta K l ≤ beta K r :=
  (starts_size K l).mono (starts_size K r) fun _ h => ⟨h.1,h.2.trans e⟩

/-- Every newly reached minimum strictly increases the wall count. -/
theorem beta_lt (q : Start K r) (lt : l < r) : beta K l < beta K r := by
  have e : Sized (fun k => k = r) 1 := Sized.one _ (fun _ => Iff.rfl)
  have u := (starts_size K l).add e (by rintro k ⟨_,le⟩ rfl; omega)
  apply u.mono (starts_size K r)
  rintro k (⟨p,h⟩|rfl)
  · exact ⟨p,by omega⟩
  · exact ⟨q,le_rfl⟩

end Counting
