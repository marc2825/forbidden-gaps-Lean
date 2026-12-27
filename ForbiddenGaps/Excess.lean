import ForbiddenGaps.PairMetrics

/-!
# Paper II, Theorem 1.1, the two maximum excesses

For E the outer maximum is taken over contents and the inner diameter
over main pairs in that content, exactly as in the manuscript.
-/
namespace Metrics
open Words Words.Letter Compartments Classification Counting
variable {K : Set ℕ} {a b c n d : ℕ} {p : Word × Word} {e δ : ℤ}

/-- The diameter is a maximum over actual main pairs of the given content. -/
def Diameter (K : Set ℕ) (a b c : ℕ) (d : ℕ) :=
  Peak (Pair K a b c) (fun z => distance (edges K) z.1 z.2) d

/-- Delta_K(n), using integer subtraction before taking the maximum. -/
def PairExcess (K : Set ℕ) (n : ℕ) (δ : ℤ) :=
  Peak (AtLength K n) (fun z => (distance (edges K) z.1 z.2 : ℤ) - distance Swap z.1 z.2) δ

/-- E_K(n), the greatest value of diameter minus the unlike-letter count B. -/
def DiameterExcess (K : Set ℕ) (n : ℕ) (e : ℤ) :=
  IsGreatest {z | ∃ a b c d, a+b+c = n ∧ Diameter K a b c d ∧ z = (d : ℤ) - B a b c} e

/-- The main component is inhabited for every content. -/
theorem pair_exists (h0 : 0 ∉ K) (a b c : ℕ) : ∃ p, Pair K a b c p := by
  obtain ⟨w,con,h⟩ := main_exists h0 a b c
  exact ⟨(w,w),con,h,h,List.Perm.refl _⟩

/-- The diameter exists for all contents, including zero populations. -/
theorem diameter_exists (h0 : 0 ∉ K) (a b c : ℕ) : ∃ d, Diameter K a b c d := by
  apply peak_exists _ (pair_exists h0 a b c)
  apply finite_pairs (a+b+c)
  intro p hp
  exact ⟨word_length hp.1,hp.2.2.2.length_eq.symm.trans (word_length hp.1)⟩

/-- Any main pair of the specified content belongs to the length graph. -/
theorem Pair.at_length (h : Pair K a b c p) (eq : a+b+c = n) : AtLength K n p :=
  ⟨(word_length h.1).trans eq,h.2⟩

/-- At fixed length, every integer-valued statistic on main pairs has a peak. -/
theorem length_peak (h0 : 0 ∉ K) (n : ℕ) (f : Word × Word → ℤ) :
    ∃ e, Peak (AtLength K n) f e := by
  obtain ⟨p,hp⟩ := pair_exists h0 n 0 0
  apply peak_exists _ ⟨p,hp.at_length rfl⟩
  apply finite_pairs n
  exact fun x h => ⟨h.1,h.2.2.2.length_eq.symm.trans h.1⟩

/-- The baseline evaluated at a pair's first endpoint. -/
def baseline (p : Word × Word) := B (p.1.count L) (p.1.count o) (p.1.count R)

/-- The baseline depends only on content. -/
theorem baseline_eq (h : Pair K a b c p) : baseline p = B a b c := by
  rw [baseline,h.1.1,h.1.2.1,h.1.2.2]

/-- Both maximum excesses are attained at every fixed length. -/
theorem excess_exists (h0 : 0 ∉ K) (n : ℕ) :
    (∃ δ, PairExcess K n δ) ∧ (∃ e, DiameterExcess K n e) := by
  refine ⟨length_peak h0 n _,?_⟩
  let f := fun p : Word × Word => (distance (edges K) p.1 p.2 : ℤ) - baseline p
  obtain ⟨e,⟨p,hp,rfl⟩,hi⟩ := length_peak h0 n f
  have bound (a b c d : ℕ) (len : a+b+c = n) (diam : Diameter K a b c d) :
      (d : ℤ) - B a b c ≤ f p := by
    obtain ⟨z,hz,rfl⟩ := diam.1
    have h := hi z (hz.at_length len)
    unfold f at h ⊢
    rwa [baseline_eq hz] at h
  refine ⟨f p,?_,?_⟩
  · let a := p.1.count L
    let b := p.1.count o
    let c := p.1.count R
    have h : Pair K a b c p := ⟨⟨rfl,rfl,rfl⟩,hp.2⟩
    have len := (word_length h.1).symm.trans hp.1
    obtain ⟨d,diam⟩ := diameter_exists h0 a b c
    refine ⟨a,b,c,d,len,diam,le_antisymm ?_ (bound _ _ _ _ len diam)⟩
    unfold f
    rw [baseline_eq h]
    have dg : distance (edges K) p.1 p.2 ≤ d := diam.2 p h
    omega
  · rintro _ ⟨a,b,c,d,len,diam,rfl⟩
    exact bound _ _ _ _ len diam

/-- Every certified main pair supplies a lower bound on E at its length. -/
theorem DiameterExcess.witness (m : DiameterExcess K n e) (h0 : 0 ∉ K)
    (h : Pair K a b c p) (len : a+b+c = n) (x : OneRight.Exact (edges K) p.1 p.2 d) :
    (d : ℤ) - B a b c ≤ e := by
  obtain ⟨D,g⟩ := diameter_exists h0 a b c
  have hi : distance (edges K) p.1 p.2 ≤ D := g.2 p h
  rw [distance_eq x] at hi
  have lo : (D : ℤ) - B a b c ≤ e := m.2 ⟨a,b,c,D,len,g,rfl⟩
  omega

/-- Exact distance certificates similarly give a lower bound for Delta. -/
theorem PairExcess.witness {k : ℕ} (m : PairExcess K n δ)
    (h : Pair K a b c p) (len : a+b+c = n) (x : OneRight.Exact (edges K) p.1 p.2 d)
    (y : OneRight.Exact Swap p.1 p.2 k) : (d : ℤ) - k ≤ δ := by
  have hi := m.2 p (h.at_length len)
  dsimp only at hi
  rw [distance_eq x,distance_eq y] at hi
  exact hi

end Metrics
