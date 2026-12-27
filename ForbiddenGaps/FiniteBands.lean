import ForbiddenGaps.BandBounds

/-!
# Bounded counts and the maximum over all contents (Paper I 1.3(a))
-/
namespace Counting
open Slides Classification Compartments
variable {K : Set ℕ} {B : Set ℕ} {b n : ℕ}

/-- An arbitrary band of the allowed set, including the one at zero. -/
def Band (K : Set ℕ) (B : Set ℕ) := ∃ x, x ∉ K ∧ B = bandOf K x

/-- Bands contributing at budget b when there are no positive isolated values. -/
def Visible (K : Set ℕ) (b : ℕ) (B : Set ℕ) :=
  B = bandOf K 0 ∨ ∃ i, WallBand K B i ∧ i ≤ b

/-- A uniform bound on the actual number of components over all contents. -/
def BoundedCounts (K : Set ℕ) :=
  ∃ C, ∀ a b c, ∃ n, Sized (IsComponent K a b c) n ∧ n ≤ C

/-- An attained upper bound, with its value certified by a finite count. -/
def MaximumCount (K : Set ℕ) (N : ℕ) :=
  (∀ a b c, ∃ n, Sized (IsComponent K a b c) n ∧ n ≤ N) ∧
    ∃ a b c, Sized (IsComponent K a b c) N

/-- Without positive isolated values every band other than the zero band is
a potential wall band. The band at zero may itself be a singleton. -/
theorem band_cases (none : NoIso K) (g : Band K B) :
    B = bandOf K 0 ∨ ∃ i, WallBand K B i := by
  obtain ⟨x,ok,rfl⟩ := g
  by_cases hx : 0 ∈ bandOf K x
  · exact .inl (band_eq hx)
  right
  have pos : 0 < x := by
    by_contra e
    have eq : x = 0 := by omega
    subst x
    exact hx (SameBand.refl ok)
  have ni : ¬ Isolated K x := fun iso => none x ⟨pos,iso⟩
  apply band_start ok rfl hx
  refine ⟨x,?_⟩
  rcases room ok ni with up|⟨p,lo⟩
  · exact ⟨_,SameBand.refl ok,SameBand.of_close ok up (by omega),by omega⟩
  · exact ⟨_,SameBand.refl ok,SameBand.of_close ok lo (by omega),by omega⟩

/-- The finite initial collection consists of one zero band and beta(b) others. -/
theorem visible_size (h0 : 0 ∉ K) (b : ℕ) : Sized (Visible K b) (1+beta K b) := by
  have e : Sized (fun B => B = bandOf K 0) 1 := Sized.one _ (fun _ => Iff.rfl)
  have w : Sized (fun B => ∃ i, WallBand K B i ∧ i ≤ b) (beta K b) := by
    apply (starts_size K b).via (bandOf K)
    · exact fun i p => ⟨i,⟨p.1,rfl⟩,p.2⟩
    · exact fun i j p q eq => WallBand.unique (B := bandOf K i) ⟨p.1,rfl⟩ ⟨q.1,eq⟩
    · exact fun B ⟨i,wb,le⟩ => ⟨i,⟨wb.1,le⟩,wb.2.symm⟩
  apply e.add w
  rintro _ rfl ⟨i,wb,_⟩
  exact (Nat.not_lt.mpr (wb.le (x := 0) (SameBand.refl h0))) wb.1.1

/-- Every visible band is a band of the allowed set. -/
theorem visible_band (h0 : 0 ∉ K) (h : Visible K b B) : Band K B := by
  rcases h with rfl|⟨i,wb,_⟩
  · exact ⟨0,h0,rfl⟩
  · exact ⟨i,wb.1.2.2.1,wb.2⟩

/-- The size of any enumeration of all bands bounds every content count. -/
theorem band_upper (h0 : 0 ∉ K) (none : NoIso K) (cnt : Sized (Band K) n) (a b c : ℕ) :
    ∃ m, Sized (IsComponent K a b c) m ∧ m ≤ n := by
  have le := (visible_size h0 b).mono cnt (fun _ => visible_band h0)
  by_cases z : a*c = 0
  · exact ⟨_,count_absent h0 z b,by omega⟩
  have z' : ¬ (a = 0 ∨ c = 0) := fun h => z (Nat.mul_eq_zero.mpr h)
  exact ⟨_,count_no_iso h0 none (a := a) (c := c) (by omega) (by omega) b,le⟩

/-- A uniform bound rules out arbitrarily late band starts. -/
theorem last_start (h0 : 0 ∉ K) (none : NoIso K) (bounded : BoundedCounts K) :
    ∃ b, ∀ k, Start K k → k ≤ b := by
  obtain ⟨C,upper⟩ := bounded
  by_contra e
  have large (n : ℕ) : ∃ b, n ≤ beta K b := by
    induction n with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨b,le⟩ := ih
      have bad : ¬ ∀ k, Start K k → k ≤ b := fun h => e ⟨b,h⟩
      obtain ⟨k,p⟩ := not_forall.mp bad
      have q : Start K k := Classical.byContradiction (fun h => p (fun u => (h u).elim))
      have lt : b < k := Nat.lt_of_not_ge fun h => p (fun _ => h)
      exact ⟨k,Nat.lt_of_le_of_lt le (beta_lt q lt)⟩
  obtain ⟨b,le⟩ := large C
  obtain ⟨m,cnt,l⟩ := upper 1 b 1
  have eq := cnt.unique (count_no_iso h0 none le_rfl le_rfl b)
  omega

/-- The content (1,b,1) attains the full band count after the last start. -/
theorem attain_bands (h0 : 0 ∉ K) (none : NoIso K) (bound : BoundedCounts K) :
    ∃ n, Sized (Band K) n ∧ MaximumCount K n := by
  obtain ⟨b,last⟩ := last_start h0 none bound
  have cnt : Sized (Band K) (1+beta K b) := by
    apply (visible_size h0 b).congr
    intro B
    refine ⟨visible_band h0,fun h => ?_⟩
    rcases band_cases none h with e|⟨i,wb⟩
    · exact .inl e
    · exact .inr ⟨i,wb,last i wb.1⟩
  exact ⟨_,cnt,band_upper h0 none cnt,1,b,1,count_no_iso h0 none le_rfl le_rfl b⟩

/-- Paper I, Corollary 1.3(a), boundedness iff the entire band family is finite. -/
theorem bounded_iff (h0 : 0 ∉ K) (none : NoIso K) :
    BoundedCounts K ↔ {B | Band K B}.Finite := by
  classical
  constructor
  · intro bound
    obtain ⟨_,⟨s,mem,_⟩,_⟩ := attain_bands h0 none bound
    exact s.finite_toSet.subset (fun B h => (mem B).mpr h)
  · intro fin
    have cnt : Sized (Band K) fin.toFinset.card :=
      ⟨_,fun B => fin.mem_toFinset (a := B),rfl⟩
    exact ⟨_,band_upper h0 none cnt⟩

/-- Paper I, Corollary 1.3(a), the maximum is exactly the number of bands. -/
theorem band_maximum (h0 : 0 ∉ K) (none : NoIso K) (fin : {B | Band K B}.Finite) :
    ∃ n, Sized (Band K) n ∧ MaximumCount K n :=
  attain_bands h0 none ((bounded_iff h0 none).mpr fin)

end Counting
