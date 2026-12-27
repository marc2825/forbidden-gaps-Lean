import ForbiddenGaps.BankCore

/-!
# Restoring a prepared cell at its true filling cost in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}
variable {b₁ b₂ : Word} {N t : ℕ}

/-- Move the short reduced stock past the designated run and the
passive prefix. Reorder the resulting p+5 terminal letters locally. -/
theorem core_sort (p m t g : ℕ) :
    Ambient (core p m t g) (copies R g ++ (staged p m t ++ stub))
      ((p+3)*(g+t+m) + (p+5)*(p+5)) := by
  let x := copies R g ++ copies o t ++ copies L m
  have e := (exchange (reduced p) x).after [R,L]
  have d := (small_core p).before x
  have le : (reduced p).length = p+3 := by simp [reduced,copies]
  have eq : x.length = g+t+m := by simp [x,copies,Nat.add_assoc]
  rw [le,eq,Nat.mul_comm _ (p+3),List.append_assoc x] at e
  have j := e.join d
  rw [staged,show copies L (m+1) = copies L m ++ [L] from List.replicate_succ']
  simpa only [core,x,List.append_assoc,List.cons_append,List.nil_append] using j

/-- After restoring the order of the passives, the remaining
ambient cost is exactly that of distributing the g leading R's. -/
theorem refill (hp : 2 ≤ p) (f : Cell p (m+1) (t+p) y) :
    Ambient (core p m t (y.count R)) (y ++ stub)
      (distance Swap (copies R (y.count R) ++ erase R y) y + (5*p+13)*y.length) := by
  have a := core_sort p m t (y.count R)
  have b := ((reverse (sort f)).after stub).before (copies R (y.count R))
  have c : Ambient (copies R (y.count R) ++ erase R y) y
      (distance Swap (copies R (y.count R) ++ erase R y) y) :=
    ⟨from_front y,le_rfl⟩
  have d := c.after stub
  rw [List.append_assoc] at d
  apply ((a.join b).join d).weaken
  have l := size f
  have hl := f.large.1
  have i := Nat.mul_le_mul_left (p+3) (show y.count R+t+m ≤ y.length by omega)
  have j := Nat.mul_le_mul_left (p+5) (show p+5 ≤ 2*y.length by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm (p+5) 2] at j
  have k := rectangle_bound hp f
  rw [show 5*p+13 = (p+3)+2*(p+5)+2*p by omega,Nat.add_mul ((p+3)+2*(p+5)),
    Nat.add_mul (p+3)]
  omega

/-- The protected restoration coefficient includes both ends of
the core and the cost of the exceptional letters. -/
def restoreRate (p : ℕ) := 5*p+13 + 3*((24*p+380)*(3*p))*2 + 8

/-- Legally restore the core while leaving the entire surplus in
the protected suffix. Its size never enters the additional charge. -/
theorem restore (rules : Rules K p) (hp : 2 ≤ p) (f : Cell p (m+1) (t+p) y)
    (ext : Exterior K p a) (hb : Admissible K b) :
    Budget K (a ++ (core p m t (y.count R) ++ (copies o p ++ R :: b)))
      (a ++ ((y ++ stub) ++ (copies o p ++ R :: b)))
      (distance Swap (copies R (y.count R) ++ erase R y) y + restoreRate p*y.length) := by
  have e := refill hp f
  obtain ⟨u,v⟩ := cores_main rules.zero f (y.count R)
  obtain ⟨l,r,x,z⟩ := boundaries f (y.count R)
  have n := near rules u v e.1 (core_bound hp f _)
  apply (protect_both rules ext hb l r x z n).weaken
  have s := core_size hp f
  have t₁ := Nat.mul_le_mul_left ((24*p+380)*(3*p)) s
  have t₂ := e.2
  rw [restoreRate,Nat.add_mul (5*p+13+_),Nat.add_mul (5*p+13),
    Nat.mul_assoc (3*_) 2,Nat.mul_assoc 3]
  omega

end Bank
