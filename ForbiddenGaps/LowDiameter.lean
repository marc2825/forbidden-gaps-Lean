import ForbiddenGaps.CornerRoutes

/-!
# The low induced diameter and the baseline comparison in Paper II
-/
namespace Metrics
open Words Words.Letter Counting Classification Compartments Slides
variable {K : Set ℕ} {a b c n d : ℕ} {u v : Word} {e δ : ℤ}

/-- The unrestricted diameter is a lower bound for the main diameter for
every forbidden set missing zero. -/
theorem diameter_lower (h0 : 0 ∉ K) (m : Diameter K a b c d) : B a b c ≤ d := by
  obtain ⟨cu,cv⟩ := corner_counts a b c
  have p : Pair K a b c (south a b c,north a b c) :=
    ⟨cv,south_main h0 _ _ _,north_main h0 _ _ _,cv.perm cu⟩
  have h := (pair_exact h0 p.2.1 p.2.2.1 p.2.2.2).1.1
  have s := h.mono (F := Swap) (fun _ _ z => z.2.2)
  exact ((ambient_corners a b c).2 _ s).trans (m.2 _ p)

/-- In an initial interval containing 0 and 1, every admissible word is main. -/
theorem interval_main (g : InitialInterval K) (h : Admissible K u) : Main K u := by
  let a := u.count L
  let b := u.count o
  let c := u.count R
  have con : Content a b c u := ⟨rfl,rfl,rfl⟩
  have p : Reach (Admissible K) (north a b c) u := Reach.symm (routes g con h).1.reach
  have m := north_main g.1 a b c
  exact (component (x := .main) g.1 m.1 h p.perm m).mp p

/-- Every initial interval containing 0 and 1 has main diameter exactly B. -/
theorem interval_diameter (g : InitialInterval K) (a b c : ℕ) : Diameter K a b c (B a b c) := by
  obtain ⟨d,m⟩ := diameter_exists g.1 a b c
  have lo := diameter_lower g.1 m
  obtain ⟨p,hp,rfl⟩ := m.1
  obtain ⟨k,le,pth⟩ := short_route g hp.1 (content_step hp.1 hp.2.2.2) hp.2.1.1 hp.2.2.1.1
  have hi := ((exact_of_steps pth).2 _ pth).trans le
  have eq := Nat.le_antisymm hi lo
  rw [← eq]
  exact m

/-- The forbidden set obtained by restricting all LR gaps to the band of zero. -/
def lowForbidden (K : Set ℕ) := {k | ¬ SameBand K 0 k}

/-- Low words in the manuscript's bond coordinates. -/
def LowWord (K : Set ℕ) (w : Word) := ∀ i, IsBond w i → gz w i ∈ bandOf K 0

/-- The restricted forbidden-factor graph is precisely the induced low graph. -/
theorem low_iff : Admissible (lowForbidden K) u ↔ LowWord K u := by
  constructor
  · exact fun g i h => not_not.mp (gz_not_mem g h)
  · exact fun h => legal (fun i b z => z (h i b))

/-- Low means all restricted gaps are legal, even with high bands present. -/
theorem low_good (h : LowWord K u) : Admissible K u :=
  legal fun i b => (show SameBand K 0 (gz u i) from h i b) _ (by omega) (by omega)

/-- The permitted low gaps are an initial interval containing 0 and 1. -/
theorem low_interval (h0 : 0 ∉ K) (h1 : 1 ∉ K) : InitialInterval (lowForbidden K) := by
  refine ⟨fun h => h (SameBand.refl h0),
    fun h => h (SameBand.of_close h0 h1 (by omega)),?_⟩
  intro i ok bad
  apply ok
  intro p
  apply bad
  intro j l h
  exact p j (by omega) (by omega)

/-- The low graph has diameter B, with every low word in its main class. -/
theorem low_diameter (h0 : 0 ∉ K) (h1 : 1 ∉ K) (a b c : ℕ) :
    Diameter (lowForbidden K) a b c (B a b c) ∧
    ∀ w, LowWord K w ↔ Main (lowForbidden K) w := by
  have g := low_interval h0 h1
  exact ⟨interval_diameter g a b c,
    fun _ => ⟨fun h => interval_main g (low_iff.mpr h),fun h => low_iff.mp h.1⟩⟩

/-- At each length, the maximum pair excess dominates the diameter excess,
and both are nonnegative. -/
theorem excess_order (h0 : 0 ∉ K) (x : DiameterExcess K n e) (y : PairExcess K n δ) :
    0 ≤ e ∧ e ≤ δ := by
  obtain ⟨a,b,c,d,len,m,eq⟩ := x.1
  have lo := diameter_lower h0 m
  obtain ⟨p,hp,rfl⟩ := m.1
  have hi := y.2 p (hp.at_length len)
  have le := ambient_le hp.1 (content_step hp.1 hp.2.2.2)
  dsimp only at eq hi lo
  omega

/-- All initial intervals containing 1 have zero diameter excess. -/
theorem interval_excess (g : InitialInterval K) (n : ℕ) : DiameterExcess K n 0 := by
  refine ⟨⟨n,0,0,B n 0 0,rfl,interval_diameter g _ _ _,by simp⟩,?_⟩
  rintro _ ⟨a,b,c,d,_,m,rfl⟩
  obtain ⟨p,hp,rfl⟩ := m.1
  have := (interval_diameter g a b c).2 p hp
  omega

/-- If every gap is allowed then restricting to admissible words changes no edge. -/
theorem empty_excess (n : ℕ) : PairExcess ∅ n 0 ∧ DiameterExcess ∅ n 0 := by
  have eq : edges ∅ = Swap := by
    funext u v
    apply propext
    exact ⟨fun h => h.2.2,fun sw => ⟨fun _ h => h.elim,fun _ h => h.elim,sw⟩⟩
  obtain ⟨p,hp⟩ := pair_exists unrestricted.1 n 0 0
  refine ⟨?_,interval_excess unrestricted n⟩
  unfold PairExcess
  rw [eq]
  exact ⟨⟨p,hp.at_length rfl,by simp⟩,fun _ _ => by simp⟩

end Metrics
