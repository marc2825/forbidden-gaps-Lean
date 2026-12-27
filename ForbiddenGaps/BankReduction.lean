import ForbiddenGaps.BankRoute

/-!
# Reducing Theorem 4.7 to one large-run estimate, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}

/-- The recursive estimate starts and ends with JH and reattaches
the common right exterior for free. -/
theorem prepared (rules : Rules K p) (hp : 2 ≤ p) (big : Large K p C)
    (s : Tandem R o p x y) (e : x.Perm y) (f : Pile.Right K b) :
    Budget K ((J p ++ H) ++ x ++ b) ((J p ++ H) ++ y ++ b)
      (distance Swap x y + 2*rate p C*x.length) := by
  have ext : Exterior K p [] := .inl ⟨admissible_nil,by decide⟩
  have d := route (i := 0) (j := 0) rules hp big s ext (.inl rfl) (by rw [e.count_eq])
  unfold Route at d
  rw [← e.length_eq,← Nat.two_mul,← Nat.mul_assoc,Nat.mul_comm (rate p C) 2] at d
  simpa only [packet,show copies R 0 = [] by rfl,List.append_nil,List.nil_append]
    using d.right f

/-- Starting from arbitrary admissible wrapped inputs, only the
large-run comparison on a single cell is assumed. -/
theorem right_leg (rules : Rules K p) (hp : 2 ≤ p) (big : Large K p C) :
    Leg K p (4*Partitioning.rate p + 2*rate p C) R := by
  intro u v e h gu gv
  obtain ⟨x,y,s,c,d,f⟩ := lemma_4_5 (.inr ⟨rfl,rfl⟩ : Mode R o) rules hp
    ((Stocks.legal rules.zero p).mp gu) ((Stocks.legal rules.zero p).mp gv) h
  rw [← Stocks.size p e] at f
  rw [List.append_assoc ((J p ++ H) ++ x)] at d
  rw [List.append_assoc ((J p ++ H) ++ y)] at f
  have w : (wrap p u).Perm (wrap p v) := (e.append_left _).append_right _
  have eq := Stocks.cancel ((d.perm.symm.trans w).trans f.perm)
  have j := prepared rules hp big s eq (tail_free rules.zero c p)
  have z := triangle d.perm.symm (w.trans f.perm)
  have t := triangle w f.perm
  rw [Stocks.isometry _ _ eq] at z
  have iso : distance Swap (wrap p u) (wrap p v) = distance Swap u v :=
    Stocks.isometry _ _ e
  rw [iso] at t
  have x₁ := d.symm.lower
  have x₂ := f.lower
  have len : x.length ≤ (wrap p u).length := by rw [d.perm.length_eq]; simp; omega
  have l := Nat.mul_le_mul_left (2*rate p C) len
  apply ((d.join j).join f.symm).weaken
  rw [Nat.add_mul (4*Partitioning.rate p),Nat.mul_assoc 4 (Partitioning.rate p)]
  omega

/-- Precise remaining hypothesis for Theorem 4.7. It is local,
with a common constant over all forbidden sets for the same p.
The incoming run can be arbitrarily long relative to the cell. -/
theorem reduce_4_7 (p : ℕ) (hp : 2 ≤ p)
    (input : ∃ C : ℕ, ∀ K : Set ℕ, 0 ∉ K → p ∉ K → p+1 ∉ K → Large K p C) :
    ∃ d : ℕ, ∀ K : Set ℕ, 0 ∉ K → p ∉ K → p+1 ∉ K →
      ∀ u v : Word, Main K u → Main K v → u.Perm v →
        distance (edges K) u v ≤ distance Swap u v + d*u.length := by
  obtain ⟨C,h⟩ := input
  apply Partitioning.reduce_4_7 p hp
  exact ⟨_,fun K h0 g f => right_leg ⟨h0,g,f⟩ hp (h K h0 g f)⟩

end Bank
