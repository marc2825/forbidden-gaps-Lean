import ForbiddenGaps.BankWord

/-!
# Moving the two fixed factors in the ambient metric of Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}

/-- Move H back next to J in the unrestricted graph. -/
theorem pair_up (p i : ℕ) :
    Ambient (packet p i) (packet p 0 ++ copies R i) (2*i) := by
  have e := (exchange (copies R i) H).before (J p)
  simpa [packet,copies,H] using e

/-- At the exit, collect J and H at the left of the window. -/
theorem regroup (p d : ℕ) (v : Word) :
    Ambient (v ++ packet p d) (packet p 0 ++ (v ++ copies R d))
      (2*d+(p+7)*v.length) := by
  have a := (pair_up p d).before v
  have b := (exchange v (packet p 0)).after (copies R d)
  have e : (packet p 0).length = p+7 := by simp [packet,J,H,copies]
  rw [List.append_assoc,List.append_assoc (packet p 0),e] at b
  exact a.join b

/-- Moving the small distinguished factors contributes only linear
overhead to the exact ambient cost without those factors. -/
theorem with_packet (p : ℕ) (e : (copies R i ++ x).Perm (v ++ copies R d)) :
    Ambient (packet p i ++ x) (v ++ packet p d)
      (distance Swap (copies R i ++ x) (v ++ copies R d) +
        (p+11)*(packet p i ++ x).length) := by
  have f := (pair_up p i).after x
  rw [List.append_assoc] at f
  have g := regroup p d v
  have a : Ambient (copies R i ++ x) (v ++ copies R d)
      (distance Swap (copies R i ++ x) (v ++ copies R d)) := ⟨e,le_rfl⟩
  have b : Ambient (packet p 0 ++ (v ++ copies R d)) (v ++ packet p d)
      (2*d+(p+7)*v.length) :=
    ⟨g.1.symm,by rw [symmetric g.1.symm]; exact g.2⟩
  apply ((f.join (a.before (packet p 0))).join b).weaken
  have eq := e.length_eq
  have l : i+x.length ≤ (packet p i ++ x).length := by simp [packet,copies]; omega
  simp only [List.length_append,copies,List.length_replicate] at eq
  have m := Nat.mul_le_mul_left (p+7) (show v.length ≤ (packet p i ++ x).length by omega)
  rw [show p+11 = p+7+4 by omega,Nat.add_mul (p+7)]
  omega

/-- For matching cell projections, the balance equation gives the
permutation needed for the local ambient estimate. -/
theorem content (f : Cell p h q x) (g : Cell p h q y)
    (bal : i+x.count R = j+y.count R+d) :
    (copies R i ++ x).Perm ((copies R j ++ y) ++ copies R d) := by
  exact perm (by simp [project,blank,f.fixed,g.fixed])
    (by simpa [copies,Nat.add_assoc] using bal)

end Bank
