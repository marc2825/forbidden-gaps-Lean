import ForbiddenGaps.BankRefill

/-!
# Joining the loan and the protected crossing in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}
variable {b₁ b₂ : Word} {N t : ℕ}

/-- The two loaned particles join the incoming run. Reserve g and
send the remaining k+2 across the staged passives. -/
theorem combine_run (k g : ℕ) :
    copies R 2 ++ copies R (k+g) = copies R g ++ copies R (k+2) := by
  unfold copies
  rw [← List.replicate_add,← List.replicate_add,show 2+(k+g) = g+(k+2) by omega]

/-- The first right particle beyond the final vacancies protects
the restoration. The remaining k join the original e. -/
theorem separate_run (k e : ℕ) :
    copies R (k+1) ++ copies R e = R :: copies R (k+e) := by
  unfold copies
  rw [List.replicate_succ,List.cons_append,List.replicate_add]

/-- Borrowing, crossing and reserving the outside guard take
exactly the required ks term plus a linear allowance. -/
theorem loan (rules : Rules K p) (hp : 2 ≤ p) (ha : Admissible K a)
    (m t k g e : ℕ) :
    Budget K (a ++ (J p ++ (copies R (k+g) ++ (staged p m t ++ (copies R e ++ H)))))
      (a ++ (core p m t g ++ (copies o p ++ R :: (copies R (k+e) ++ H))))
      (2*p + ((m+1+(t+p))*k + 2*(m+1+(t+p)))) := by
  have z := staged_good rules t m e
  have l : Pile.Left K [] := ⟨admissible_nil,by decide⟩
  have x := free_right l.1 z l.2 (copies R (k+g)) (by simp [copies])
  rw [List.nil_append] at x
  have b := borrow rules ha x
  have f := add_R (reduced_free rules.zero ha p) g
  obtain ⟨s,y⟩ := suffix rules.zero e
  have d := passage rules hp f s y m t k
  rw [← List.append_assoc (copies R 2),combine_run] at b
  rw [← List.append_assoc (copies R (k+1)),separate_run] at d
  simp only [core,List.append_assoc,List.cons_append,List.nil_append] at b d ⊢
  exact b.join d

/-- The target core followed by its guard reconstitutes J and the
precise outgoing packet, with no particle debt. -/
theorem restore_packet (rules : Rules K p) (hp : 2 ≤ p) (f : Cell p (m+1) (t+p) y)
    (ext : Exterior K p a) (n : ℕ) :
    Budget K (a ++ (core p m t (y.count R) ++ (copies o p ++ R :: (copies R n ++ H))))
      (a ++ (y ++ packet p n))
      (distance Swap (copies R (y.count R) ++ erase R y) y + restoreRate p*y.length) := by
  simpa only [packet,J,stub,List.append_assoc,List.cons_append,List.nil_append] using
    restore rules hp f ext (suffix rules.zero n).1

end Bank
