import ForbiddenGaps.StockFixed

/-!
# Access to both prescribed ends, Paper II, Lemma 4.4
-/
namespace Convoy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting
variable {x y z d : Word} {j₁ j₂ l₁ r₁ m M : ℕ}

/-- The stock F has the contact in J and the correct inventory
for the rightward scan in reflected coordinates. -/
theorem single (h0 : 0 ∉ K) (p : ℕ) :
    Packet K (p+10) (p+13) (3*p+2) (F p) := by
  refine ⟨Stocks.inventory p,Stocks.left h0 p,?_⟩
  exact suffix_contact (suffix_contact
    (show Contact (J p) from ⟨[],R :: R :: (copies o p ++ [R]),rfl⟩) H) (Stocks.Q p)

/-- The pair FF′ has equal particle demands and the packet
invariant. Its final R follows from the initial L of F. -/
theorem double (h0 : 0 ∉ K) (p : ℕ) :
    Packet K (2*p+23) (2*p+23) (6*p+4) (F p ++ sigma (F p)) := by
  have c := counts p []
  have g := (legal h0 p (u := [])).mpr admissible_nil
  have firstF : first (F p) = some L := rfl
  refine ⟨?_,⟨by simpa [wrap] using g,?_⟩,
    suffix_contact (single h0 p).2.2 _⟩
  · simpa only [Content,wrap,List.append_nil,List.count_nil,zero_add] using c
  · rw [last_append,last_sigma,firstF]
    exact (by decide : some R ≠ some L)

/-- Explicit uniform access coefficient. The two packet sizes
are 10p+50 and 5p+25, including the prescribed vacancies. -/
def accessRate (p : ℕ) := toll p (2*p+22) (10*p+50) (5*p+25)

/-- Sharp inventory thresholds for access. The two prescribed
ends can use every particle and every vacancy of the original word. -/
theorem access_exact (rules : Rules K p) (g : Main K u)
    (hl : 2*p+23 ≤ u.count L) (ho : 6*p+4 ≤ u.count o) (hr : 2*p+23 ≤ u.count R) :
    ∃ v, Budget K u (wrap p v) (accessRate p*u.length) := by
  have a := single rules.zero p
  have b := double rules.zero p
  have d := fixed (h := 2*p+21) (l := p+8) (r := p+12) rules g
    (Stocks.left rules.zero p) a b hl hr ho
  have le : (F p).length = 5*p+25 := by rw [a.size]; omega
  have len : (F p ++ sigma (F p)).length = 10*p+50 := by rw [b.size]; omega
  rw [le,len] at d
  exact d

/-- Paper II, Lemma 4.4, under the original supply hypotheses.
The coefficient is chosen independently of K and the input word. -/
theorem lemma_4_4 (h0 : 0 ∉ K) (hp : p ∉ K) (hs : p+1 ∉ K) :
    Access K p (accessRate p) := by
  intro u g supply
  obtain ⟨l,b,c⟩ := supply
  exact access_exact ⟨h0,hp,hs⟩ g (by omega) b (by omega)

/-- At the manuscript thresholds the middle still contains two
particles of each species and exactly the unused vacancies. -/
theorem middle (rules : Rules K p) (g : Main K u) (supply : Supply p u) :
    ∃ v, Admissible K v ∧ 2 ≤ v.count L ∧ 2 ≤ v.count R ∧
      v.count o + (6*p+4) = u.count o ∧ Budget K u (wrap p v) (accessRate p*u.length) := by
  obtain ⟨v,d⟩ := lemma_4_4 rules.zero rules.middle rules.high g supply
  obtain ⟨hl,hr⟩ := reserve d.perm supply.1 supply.2.2
  exact ⟨v,(legal rules.zero p).mp (d.good g.1),hl,hr,
    (counts p v).2.1.symm.trans (d.perm.count_eq o).symm,d⟩

end Convoy
