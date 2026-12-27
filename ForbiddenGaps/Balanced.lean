import ForbiddenGaps.QuadraticMetric

/-!
# The maximum main diameter over all contents of a given length
-/
namespace Metrics
open Words Words.Letter Counting Packing Classification
variable {K : Set ℕ} {a b c n d : ℕ} {u v : Word} {e δ : ℤ}

/-- Balanced contents have exactly floor(n²/3) unlike pairs. -/
theorem balanced (n : ℕ) : ∃ a b c, a+b+c = n ∧ B a b c = n^2/3 := by
  let k := n/3
  have cases3 : n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 := by unfold k; omega
  rcases cases3 with h|h|h
  · refine ⟨k,k,k,by omega,?_⟩
    have e : n^2 = 3*B k k k := by rw [h]; unfold B; ring
    omega
  · refine ⟨k,k,k+1,by omega,?_⟩
    have e : n^2 = 3*B k k (k+1)+1 := by rw [h]; unfold B; ring
    omega
  · refine ⟨k,k+1,k+1,by omega,?_⟩
    have e : n^2 = 3*B k (k+1) (k+1)+1 := by rw [h]; unfold B; ring
    omega

/-- Paper II 3.2. The maximum diameter is attained at each length and
lies between floor(n²/3) and 9n², uniformly in the forbidden set. -/
theorem maximum_diameter (h0 : 0 ∉ K) (n : ℕ) :
    ∃ d, IsGreatest {s | ∃ a b c, a+b+c = n ∧ Diameter K a b c s} d ∧
      n^2/3 ≤ d ∧ d ≤ 9*n^2 := by
  obtain ⟨p,hp⟩ := pair_exists h0 n 0 0
  have fin : {p | AtLength K n p}.Finite := finite_pairs n _ (fun _ h =>
    ⟨h.1,h.2.2.2.length_eq.symm.trans h.1⟩)
  obtain ⟨d,⟨z,hz,rfl⟩,maxi⟩ := peak_exists fin ⟨p,hp.at_length rfl⟩
    (fun w => distance (edges K) w.1 w.2)
  have high {a b c d} (len : a+b+c = n) (m : Diameter K a b c d) :
      d ≤ distance (edges K) z.1 z.2 := by
    obtain ⟨x,hx,rfl⟩ := m.1
    exact maxi x (hx.at_length len)
  refine ⟨_,⟨?_,?_⟩,?_,length_upper h0 hz⟩
  · have g : Pair K (z.1.count L) (z.1.count o) (z.1.count R) z := ⟨⟨rfl,rfl,rfl⟩,hz.2⟩
    have eq := (word_length g.1).symm.trans hz.1
    exact ⟨_,_,_,eq,⟨z,g,rfl⟩,fun x h => maxi x (h.at_length eq)⟩
  · rintro _ ⟨_,_,_,len,m⟩
    exact high len m
  · obtain ⟨a,b,c,len,eq⟩ := balanced n
    obtain ⟨d,g⟩ := diameter_exists h0 a b c
    rw [← eq]
    exact (diameter_lower h0 g).trans (high len g)

end Metrics
