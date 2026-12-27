import ForbiddenGaps.DistanceDeletion
import ForbiddenGaps.StockLegs

/-!
# Paper II, Appendix C in the original induced graphs

A diameter in the restricted graph uses only low vertices, including
intermediate words. The slide allowance is stated over the integers.
-/
namespace PaperII
open Words Words.Letter Compartments Gaps Metrics Classification Counting
variable {K I J : Set ℕ} {u v w : Word} {a b c n m s t p i j k d : ℕ}

open Passage Sweep

/-- Low words have exactly the edges induced from the original graph. -/
theorem induced_low :
    edges (lowForbidden K) = Edge (LowWord K) ∧
    (∀ u v, Edge (LowWord K) u v ↔ LowWord K u ∧ LowWord K v ∧ edges K u v) := by
  constructor
  · funext u v
    apply propext
    simp only [edges,Edge,low_iff]
  · intro u v
    exact ⟨fun e => ⟨e.1,e.2.1,low_good e.1,low_good e.2.1,e.2.2⟩,
      fun e => ⟨e.1,e.2.1,e.2.2.2.2⟩⟩

/-- Diameter taken over all low vertices at the specified content,
using paths that stay in the low subgraph. -/
def LowDiameter (K : Set ℕ) (a b c d : ℕ) :=
  Peak (fun z => Content a b c z.1 ∧ LowWord K z.1 ∧ LowWord K z.2 ∧ z.1.Perm z.2)
    (fun z => distance (Edge (LowWord K)) z.1 z.2) d

/-- Proposition C.1. The low graph has diameter B and every main
vertex has the stated access bound. For positive ac we retain the
intermediate bound B+2η as well as the coarser bound B+12n. -/
theorem proposition_C_1 (h0 : 0 ∉ K) (h1 : 1 ∉ K) (a b c : ℕ) :
    LowDiameter K a b c (B a b c) ∧
    (∀ u, Content a b c u → Main K u → ∃ w,
      Content a b c w ∧ LowWord K w ∧ Stocks.Budget K u w (eta a b c)) ∧
    (0 < a*c → ∃ d, Diameter K a b c d ∧ d ≤ B a b c + 2*eta a b c ∧
      B a b c + 2*eta a b c ≤ B a b c + 12*(a+b+c)) ∧
    ((∀ i, i ∉ K → i ∈ bandOf K 0) → Diameter K a b c (B a b c)) := by
  obtain ⟨low,e⟩ := low_diameter h0 h1 a b c
  refine ⟨?_,?_,?_,fun g => (single_band h0 h1 g).1 a b c⟩
  · unfold Diameter Pair at low
    unfold LowDiameter
    simp only [← e,induced_low.1] at low
    exact low
  · intro w h m
    obtain ⟨x,j,t,k,_,s,l⟩ := low_access h0 h1 m h
    exact ⟨x,t,k,j,l,s⟩
  · intro h
    obtain ⟨d,m⟩ := diameter_exists h0 a b c
    refine ⟨d,m,?_⟩
    rw [show B a b c = b*(a+c)+a*c by unfold B; ring]
    exact low_upper h0 h1 h m

/-- Prescribed flips and signed slide bound from Theorem C.3. -/
def Counts (K : Set ℕ) (u v : Word) :=
  let f := distance Swap (skeleton u) (skeleton v)
  ∃ i, Counted K u v i f ∧
    (i : ℤ) ≤ (distance Swap u v : ℤ) - f + 20*(u.count o : ℤ)

/-- Convert the stronger slide budget to the manuscript inequality.
The skeleton lower bound ensures subtraction was never truncated. -/
theorem signed_counts (q : u.Perm v)
    (h : ∃ i ≤ distance Swap u v - binary o u v + 12*u.count o,
      Counted K u v i (binary o u v)) : Counts K u v := by
  have e := skeleton_le q
  rw [binary,erase_o,erase_o] at h e
  obtain ⟨i,b,t⟩ := h
  exact ⟨i,t,by omega⟩

/-- Theorem C.3 gives the same counts in the auxiliary graph and on
low pairs, and the unrestricted main-pair estimate on the original graph. -/
theorem theorem_C_3 (h0 : 0 ∉ K) (h1 : 1 ∉ K) :
    (∀ u v, Admissible star u → Admissible star v → u.Perm v → Counts star u v) ∧
    (∀ u v, LowWord K u → LowWord K v → u.Perm v → Counts K u v) ∧
    (∀ u v, Main K u → Main K v → u.Perm v →
      distance (edges K) u v ≤ distance Swap u v + 44*u.length) := by
  refine ⟨fun _ _ g h q => signed_counts q (Batch.star_counts g h q),
    fun _ _ g h q => signed_counts q (Batch.low_counts h0 h1 g h q),?_⟩
  intro x y g h q
  have t : Content (x.count L) (x.count o) (x.count R) x := ⟨rfl,rfl,rfl⟩
  have e := Batch.main_cost (u := x) (v := y) h0 h1
    (a := x.count L) (b := x.count o) (c := x.count R) ⟨t,g,h,q⟩
  rw [← word_length t] at e
  omega

end PaperII
