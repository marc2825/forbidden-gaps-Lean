import ForbiddenGaps.BandInterpretation
import ForbiddenGaps.ExcessTable

/-!
# Paper II, the cases of Theorem 1.1 and the parameters of Proposition 6.1

Here bands are maximal allowed intervals, including unbounded intervals.
The additional hypotheses on minima and predecessors in the numerical
formulas are derived from the band, even for an infinite allowed set.
-/
namespace PaperII
open Words Words.Letter Compartments Gaps Metrics Classification Counting
variable {K I J : Set ℕ} {u v w : Word} {a b c n m s t p i j k d : ℕ}

open Slides

/-- The allowed lengths include a pair of consecutive integers. -/
def Consecutive (K : Set ℕ) := ∃ p : ℕ, p ∉ K ∧ p+1 ∉ K

/-- The manuscript's condition that there are at least two bands. -/
def Several (K : Set ℕ) :=
  ∃ I J, MaxInterval K I ∧ MaxInterval K J ∧ I ≠ J

/-- A point of an allowed band generates the entire band. -/
theorem generate (h : MaxInterval K I) (hi : i ∈ I) :
    i ∉ K ∧ I = bandOf K i := by
  obtain ⟨x,_,rfl⟩ := band_interval.mpr h
  change SameBand K x i at hi
  exact ⟨hi i (by omega) (by omega),band_eq hi⟩

/-- Multiple maximal intervals are equivalent to a witness outside
the band of zero, the formulation used by the finite estimates. -/
theorem several_iff (h0 : 0 ∉ K) :
    Several K ↔ ∃ m, m ∉ K ∧ m ∉ bandOf K 0 := by
  constructor
  · rintro ⟨I,J,h,k,ne⟩
    obtain ⟨x,hx,rfl⟩ := band_interval.mpr h
    obtain ⟨y,hy,rfl⟩ := band_interval.mpr k
    by_cases e : x ∈ bandOf K 0
    · exact ⟨y,hy,fun f => ne ((band_eq e).symm.trans (band_eq f))⟩
    exact ⟨x,hx,e⟩
  · rintro ⟨x,hx,out⟩
    refine ⟨bandOf K 0,bandOf K x,band_interval.mp ⟨0,h0,rfl⟩,
      band_interval.mp ⟨x,hx,rfl⟩,?_⟩
    intro e
    exact out (e.symm ▸ (show x ∈ bandOf K x from SameBand.refl hx))

/-- A band different from the zero band has a positive minimum. -/
theorem band_min (h : MaxInterval K I) (ne : I ≠ bandOf K 0) :
    ∃ v, IsLeast I v ∧ 0 < v := by
  classical
  have nonempty : ∃ v, v ∈ I := h.1
  let v := Nat.find nonempty
  have mem : v ∈ I := Nat.find_spec nonempty
  refine ⟨v,⟨mem,fun x hx => Nat.find_min' nonempty hx⟩,?_⟩
  by_contra e
  have z : 0 ∈ I := (show v = 0 by omega) ▸ mem
  exact ne (generate h z).2

/-- The preceding allowed point exists because zero is allowed.
The induction constructs a greatest element without finite-band assumptions. -/
theorem previous (h0 : 0 ∉ K) (pos : 0 < n) :
    ∃ s, IsGreatest {j | j ∉ K ∧ j < n} s := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : n ∉ K
    · exact ⟨n,⟨hn,Nat.lt_succ_self _⟩,fun _ h => Nat.le_of_lt_succ h.2⟩
    obtain ⟨s,⟨ok,lt⟩,top⟩ := ih (Nat.pos_of_ne_zero (fun e => hn (e.symm ▸ h0)))
    refine ⟨s,⟨ok,by omega⟩,?_⟩
    rintro j ⟨good,hj⟩
    have e : j ≠ n := fun e => hn (e ▸ good)
    exact top (show j ∈ {j | j ∉ K ∧ j < n} from ⟨good,by omega⟩)

/-- The four cases stated entirely with the terminology of the article. -/
theorem cases_of_rule (h0 : 0 ∉ K) :
    K = ∅ ∨ (∃ s, 1 ≤ s ∧ ∀ k, k ∉ K ↔ k ≤ s) ∨
      (Consecutive K ∧ Several K) ∨ ¬ Consecutive K := by
  rcases ExcessTable.exhaustive h0 with e | h | ⟨p,m,l,r,t,b⟩ | g
  · exact .inl e
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨⟨p,l,r⟩,(several_iff h0).mpr ⟨m,t,b⟩⟩))
  · exact .inr (.inr (.inr (fun ⟨p,l,r⟩ => r (g p l))))

end PaperII
