import ForbiddenGaps.FiniteBands

/-!
# Matching the local tests to the paper's definitions of Iso(A) and beta(b)
-/
namespace Counting
open Slides Classification Compartments
variable {K B : Set ℕ} {x b : ℕ}

/-- A band is an inclusion-maximal interval of allowed natural numbers. -/
def MaxInterval (K B : Set ℕ) :=
  let good := fun S : Set ℕ => ∀ i ∈ S, ∀ j ∈ S, ∀ k, min i j ≤ k → k ≤ max i j → k ∈ S ∧ k ∉ K
  B.Nonempty ∧ good B ∧ ∀ C, B ⊆ C → good C → C ⊆ B

/-- The SameBand representation gives exactly the nonempty maximal allowed intervals. -/
theorem band_interval : Band K B ↔ MaxInterval K B := by
  constructor
  · rintro ⟨i,ok,rfl⟩
    have mem : i ∈ bandOf K i := SameBand.refl ok
    refine ⟨⟨i,mem⟩,?_,?_⟩
    · intro x hx y hy k lo hi
      change SameBand K i x at hx
      change SameBand K i y at hy
      have rk : SameBand K x k := fun z a b => ((Classification.same_rev hx).trans hy) z (by omega) (by omega)
      exact ⟨hx.trans rk,rk k (by omega) (by omega)⟩
    · intro C sub good j hj k lo hi
      exact (good i (sub mem) j hj k lo hi).2
  · rintro ⟨⟨i,hi⟩,good,maxi⟩
    have ok := (good i hi i hi i (by omega) (by omega)).2
    have sub : B ⊆ bandOf K i := fun j hj k lo up => (good i hi j hj k lo up).2
    refine ⟨i,ok,Set.Subset.antisymm sub (maxi _ sub ?_)⟩
    intro x hx y hy k lo up
    change SameBand K i x at hx
    change SameBand K i y at hy
    have rk : SameBand K x k := fun z a b => ((Classification.same_rev hx).trans hy) z (by omega) (by omega)
    exact ⟨hx.trans rk,rk k (by omega) (by omega)⟩

/-- The local positive-isolation test is equivalent to singleton band membership. -/
theorem iso_band : Iso K x ↔ 0 < x ∧ Band K {x} := by
  constructor
  · rintro ⟨pos,iso⟩
    refine ⟨pos,x,iso.1,?_⟩
    ext y
    exact ⟨fun h => by have e : y = x := h; subst y; exact SameBand.refl iso.1,
      fun h => (pinned iso h).symm⟩
  · rintro ⟨pos,i,ok,e⟩
    have mem : x ∈ bandOf K i := by rw [← e]; exact Set.mem_singleton _
    have good := (show SameBand K i x from mem) x (by omega) (by omega)
    have eq := e.trans (band_eq mem)
    refine ⟨pos,good,Or.inr ?_,?_⟩
    · by_contra h
      have m : x-1 ∈ ({x} : Set ℕ) := by
        rw [eq]; exact SameBand.of_close good h (by omega)
      have : x-1 = x := m
      omega
    · by_contra h
      have m : x+1 ∈ ({x} : Set ℕ) := by
        rw [eq]; exact SameBand.of_close good h (by omega)
      have : x+1 = x := m
      omega

/-- The bands in beta(b), expressed with the minimum and two distinct members. -/
def CountedBand (K : Set ℕ) (b : ℕ) (B : Set ℕ) :=
  MaxInterval K B ∧ (∃ i j, i ∈ B ∧ j ∈ B ∧ i ≠ j) ∧
    ∃ l ∈ B, (∀ k ∈ B, l ≤ k) ∧ 1 ≤ l ∧ l ≤ b

/-- The filtered count of starts counts actual maximal intervals exactly once. -/
theorem beta_correct (K : Set ℕ) (b : ℕ) :
    Sized (CountedBand K b) (beta K b) := by
  apply (starts_size K b).via (bandOf K)
  · rintro i ⟨p,le⟩
    have h : WallBand K (bandOf K i) i := ⟨p,rfl⟩
    exact ⟨band_interval.mp ⟨i,p.2.2.1,rfl⟩,⟨i,i+1,h.first,h.second,by omega⟩,
      i,h.first,fun _ => h.le,p.1,le⟩
  · exact fun i j p q eq => WallBand.unique (B := bandOf K i) ⟨p.1,rfl⟩ ⟨q.1,eq⟩
  · rintro B ⟨bi,more,l,mem,low,pos,le⟩
    obtain ⟨i,ok,e⟩ := band_interval.mpr bi
    have z : 0 ∉ B := fun h => by have := low 0 h; omega
    obtain ⟨j,wb⟩ := band_start ok e z more
    exact ⟨j,⟨wb.1,(wb.le mem).trans le⟩,wb.2.symm⟩

end Counting
