import ForbiddenGaps.FlowAligned

/-!
# From prepared cells to vacancy transport, Paper II, Lemmas 4.5 and 4.6
-/
namespace Vacancy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting Gaps Slides
variable {x y z : Word} {M i₁ i₂ : ℕ}

/-- The manuscript's packed cells starting in L and containing
an R have a literal contact at their first R. -/
theorem packed_contact (g : Admissible Scan.positive u)
    (f : first u = some L) (m : R ∈ u) : Contact u := by
  obtain ⟨a,b,no,rfl⟩ := Park.first_R m
  rcases binary_end no with ⟨k,rfl⟩|⟨x,k,_,rfl⟩
  · rw [first_pad] at f
    simp at f
  have z : k = 0 := by
    by_contra h
    exact g k (Nat.pos_of_ne_zero h) ⟨x,b,by simp [factor,copies]⟩
  exact ⟨x,b,by simp [z,copies]⟩

/-- The vacancy-cell hypotheses of Lemma 4.5 imply the conditions
used by the transport algorithm. Only one R is needed for contact. -/
theorem from_packed (h0 : 0 ∉ K) (hp : 2 ≤ p)
    (g : Admissible Scan.positive u) (f : first u = some L) (l : last u = some R)
    (bound : u.count L ≤ 5 ∨ u.count R ≤ 4*p+1) : Cell K (4*p+1) u := by
  have h := low_good (Scan.packed_low h0 g)
  have m : R ∈ u := List.mem_reverse.mp (first_mem l)
  exact ⟨⟨h,by simp [l]⟩,⟨h,by simp [f]⟩,packed_contact g f m,by omega⟩

/-- The part of Lemma 4.5 needed for vacancy transport. Preparation
provides a common exterior and compatible cells in linear time.
No path between the two cell sequences is included in this premise. -/
def Prepare (K : Set ℕ) (p M A : ℕ) := ∀ {u v : Word},
  u.Perm v → skeleton u = skeleton v →
  Admissible K (wrap p u) → Admissible K (wrap p v) →
  ∃ a b x y, Pile.Left K a ∧ Pile.Right K b ∧ Aligned K M x y ∧
    Budget K (wrap p u) (a ++ x ++ b) (A*(wrap p u).length) ∧
    Budget K (wrap p v) (a ++ y ++ b) (A*(wrap p v).length)

/-- Adding the two preparations and bounding the ambient distance
between prepared words costs at most four preparation budgets. -/
theorem leg {A : ℕ} (rules : Rules K p) (prep : Prepare K p M A) :
    Leg K p (4*A + 2*rate p M) o := by
  intro u v e h gu gv
  rw [erase_o,erase_o] at h
  obtain ⟨a,b,x,y,fa,fb,s,d,f⟩ := prep e h gu gv
  rw [← Stocks.size p e] at f
  have w : (wrap p u).Perm (wrap p v) := (e.append_left _).append_right _
  have eq := Stocks.cancel ((d.perm.symm.trans w).trans f.perm)
  have j := ((transport rules s (eq.count_eq o)).left fa).right fb
  have c := triangle d.perm.symm (w.trans f.perm)
  have t := triangle w f.perm
  rw [Stocks.isometry a b eq] at c
  have iso : distance Swap (wrap p u) (wrap p v) = distance Swap u v :=
    Stocks.isometry _ _ e
  rw [iso] at t
  have x₁ := d.symm.lower
  have x₂ := f.lower
  have len : x.length ≤ (wrap p u).length := by rw [d.perm.length_eq]; simp; omega
  have l := Nat.mul_le_mul_left (2*rate p M) len
  apply ((d.join j).join f.symm).weaken
  rw [Nat.add_mul (4*A),Nat.mul_assoc 4 A]
  omega

end Vacancy
