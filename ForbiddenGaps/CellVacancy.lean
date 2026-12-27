import ForbiddenGaps.CellFactors
import ForbiddenGaps.FlowReduction

/-!
# Discharging the vacancy leg of Lemma 4.6, Paper II
-/
namespace Partitioning
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
variable {X Y : Letter} {d f g : Word}

/-- When vacancies move, every finished cell has both free cuts.
The improved bounds give a minority of at most 2p−1. -/
theorem vacancy_cell (hp : 2 ≤ p) (h0 : 0 ∉ K)
    (b : Block o R p h q w) : Vacancy.Cell K (2*p-1) w := by
  have f := b.free h0
  obtain ⟨z,e⟩ := b.ends
  have l : last w = some R := by simp [e,endWord,last]
  have k : first w = some L := by obtain ⟨_,rfl⟩ := b.begins; rfl
  have c := Vacancy.packed_contact b.packed k (List.mem_reverse.mp (first_mem l))
  have d := b.small
  exact ⟨⟨f.1,by simp [l]⟩,f,c,by rw [b.left,b.other]; omega⟩

/-- Pairing the packed cells gives precisely the alignment needed
by the vacancy transport algorithm. -/
theorem aligned (hp : 2 ≤ p) (h0 : 0 ∉ K) (s : Tandem o R p x y) :
    Vacancy.Aligned K (2*p-1) x y := by
  induction s with
  | nil => exact .nil
  | cons a b _ ih =>
    have e := a.fixed.trans b.fixed.symm
    rw [erase_o,erase_o] at e
    exact .cons (vacancy_cell hp h0 a) (vacancy_cell hp h0 b) e ih

/-- The common residual packet and reflected end form one free
right exterior. -/
theorem tail_free (h0 : 0 ∉ K) (f : Carrier K a) (p : ℕ) :
    Pile.Right K (a ++ sigma (F p)) := by
  have e := Stocks.right h0 p
  have g := (admissible_append _ _).mpr ⟨f.left.1,e.1,fun h => (f.left.2 h).elim⟩
  obtain ⟨z,rfl⟩ := f.begins
  exact after_L g

/-- Fulfill the complete preparation premise used in version 0.10.0. -/
theorem prepare (rules : Rules K p) (hp : 2 ≤ p) :
    Vacancy.Prepare K p (2*p-1) (rate p) := by
  intro u v _ e gu gv
  have s : erase o u = erase o v := by rw [erase_o,erase_o,e]
  obtain ⟨x,y,c,f,d,k⟩ := lemma_4_5 (.inl ⟨rfl,rfl⟩ : Mode o R) rules hp
    ((legal rules.zero p).mp gu) ((legal rules.zero p).mp gv) s
  refine ⟨_,_,x,y,head_free rules.zero p,tail_free rules.zero f p,aligned hp rules.zero c,?_,?_⟩
  · simpa only [List.append_assoc] using d
  simpa only [List.append_assoc] using k

/-- Uniform additive coefficient for the vacancy leg. -/
def vacancyRate (p : ℕ) := 4*rate p + 2*Vacancy.rate p (2*p-1)

/-- Lemma 4.6 for the moving vacancy, without a preparation
hypothesis. The ambient term has coefficient exactly one. -/
theorem vacancy_leg (rules : Rules K p) (hp : 2 ≤ p) :
    Leg K p (vacancyRate p) o :=
  Vacancy.leg rules (prepare rules hp)

/-- Numerical form of the additive coefficient for vacancies. -/
theorem vacancy_polynomial (hp : 2 ≤ p) :
    vacancyRate p = 57048*p^2 + 458104*p + 903652 := by
  rw [vacancyRate,polynomial,Vacancy.rate,Vacancy.localRate]
  have h : (24*p+380)*(2*p-1) + (24*p+380) = (24*p+380)*(2*p) := by
    rw [← Nat.mul_succ,show (2*p-1).succ = 2*p by omega]
  have z : (24*p+380)*(2*p) = 48*p^2 + 760*p := by ring
  omega

/-- Theorem 4.7 now requires only the right-particle leg of
Lemma 4.6. This implication is not a proof of that remaining leg. -/
theorem reduce_4_7 (p : ℕ) (hp : 2 ≤ p)
    (input : ∃ C : ℕ, ∀ K : Set ℕ, 0 ∉ K → p ∉ K → p+1 ∉ K → Leg K p C R) :
    ∃ d : ℕ, ∀ K : Set ℕ, 0 ∉ K → p ∉ K → p+1 ∉ K →
      ∀ u v : Word, Main K u → Main K v → u.Perm v →
        distance (edges K) u v ≤ distance Swap u v + d*u.length := by
  obtain ⟨C,h⟩ := input
  apply Convoy.reduce_4_7 p hp
  refine ⟨max C (vacancyRate p),?_⟩
  intro K h0 g f
  exact ⟨Vacancy.relax (h K h0 g f) (le_max_left _ _),
    Vacancy.relax (vacancy_leg ⟨h0,g,f⟩ hp) (le_max_right _ _)⟩

end Partitioning
