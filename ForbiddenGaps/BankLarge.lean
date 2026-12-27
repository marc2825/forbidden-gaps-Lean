import ForbiddenGaps.BankLoan

/-!
# Completion of the large-run estimate in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}
variable {b₁ b₂ : Word} {N t : ℕ}

/-- A single linear charge for staging, borrowing, crossing and
restoring. The actual surplus is absent from the coefficient. -/
def largeRate (p : ℕ) := stageRate p + 4 + restoreRate p

/-- Sum the three legal paths using exact ambient additivity.
The incoming run is k plus the target demand and the outgoing
run is k plus the original cell population. -/
theorem large_step (rules : Rules K p) (hp : 2 ≤ p) (ext : Exterior K p a)
    (f : Cell p (m+1) (t+p) x) (b : Cell p (m+1) (t+p) y) (k : ℕ) :
    Change K p a x y (k+y.count R) 0 (k+x.count R) (largeRate p*(x.length+y.length)) := by
  have d := (stage rules hp f).left (before_stage rules ext.good (k+y.count R))
  have l := loan rules hp ext.good m t k (y.count R) (x.count R)
  have j := restore_packet rules hp b ext (k+x.count R)
  rw [List.append_assoc a,List.append_assoc a] at d
  rw [List.append_assoc (J p),List.append_assoc (J p)] at d
  have path := (d.join l).join j
  have e := f.fixed.trans b.fixed.symm
  have len : (erase R x).length = m+1+(t+p) := by rw [layout f]; simp [copies]; omega
  unfold Change
  rw [show copies R 0 = [] by rfl,List.nil_append,large_sum e,len,e]
  have s : a ++ (packet p (k+y.count R) ++ x) =
      a ++ (J p ++ (copies R (k+y.count R) ++ (H ++ x))) := by simp [packet]
  rw [s]
  apply path.weaken
  have u := size f
  have c := Nat.mul_le_mul_left (stageRate p+4) (Nat.le_add_right x.length y.length)
  have z := Nat.mul_le_mul_left (restoreRate p) (Nat.le_add_left y.length x.length)
  rw [Nat.add_mul (stageRate p)] at c
  rw [largeRate,Nat.add_mul (stageRate p+4)]
  rw [← e]
  omega

/-- The outstanding single-cell comparison holds uniformly for
every admissible rule, including arbitrary large positive surplus. -/
theorem large (rules : Rules K p) (hp : 2 ≤ p) :
    Large K p (largeRate p) := by
  intro a x y h q k ext f b _
  obtain ⟨hl,hy⟩ := f.large
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le hy
  rw [Nat.add_comm] at e
  subst q
  exact large_step rules hp ext f b k

end Bank
