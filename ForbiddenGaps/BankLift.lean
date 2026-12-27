import ForbiddenGaps.BankAmbient

/-!
# Protecting a short window without multiplying the ambient term in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}

/-- Guard insertion occurs at the initial position even for a
window beginning with R. -/
theorem protected_start (f : Starts u) (p : ℕ) (a : Word) :
    Collar.arm p true a u = (a ++ (L :: copies o p)) ++ u := by
  obtain ⟨x,t,ne,rfl⟩ := f
  cases x with
  | o => contradiction
  | L | R => simp [Collar.arm,Collar.protect]

/-- Keep the ambient coefficient one when lifting a path behind
a guard. Only the excess doubles. -/
theorem protect (rules : Rules K p) (l : Exterior K p a) (f : Starts u)
    (g : Starts v) (b : Budget K u v (distance Swap u v+e)) :
    Budget K (a ++ u) (a ++ v) (distance Swap u v+2*e+2*u.length) := by
  rcases l with t|⟨z,h,rfl⟩
  · exact (b.left t).weaken (by omega)
  obtain ⟨k,le,q⟩ := b
  obtain ⟨i,j,t⟩ := Collar.record q
  have fit : Collar.Fits K true z := ⟨h,by simp⟩
  obtain ⟨m,_,c,w⟩ := t.extend rules.middle rules.high fit
  rw [protected_start f,protected_start g] at w
  have d := t.variation.1
  have := List.count_le_length (a := o) (l := u)
  exact ⟨_,by omega,w.steps⟩

/-- Bounded minority or bounded vacancy count controls the excess
of a main pair with no restriction on its ambient distance. -/
theorem near (rules : Rules K p) (f : Main K u) (g : Main K v)
    (e : u.Perm v) (lim : u.count L ≤ m ∨ u.count o ≤ m) :
    Budget K u v (distance Swap u v + ((24*p+380)*m)*u.length) := by
  refine ⟨_,?_,(pair_exact rules.zero f g e).1.1⟩
  rcases lim with l|o
  · apply (corollary_A_4 rules.zero rules.middle rules.high f g e).trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (le_trans (min_le_left _ _) l))) _
  apply (Few.bounded_vacancies rules.zero f g e o).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by omega))) _

/-- The packet adds just two left particles and p vacancies.
The moving run does not enter either bound. -/
theorem small_side (hp : 2 ≤ p) (c : Cell p h q x) (i : ℕ) :
    (packet p i ++ x).count L ≤ 3*p ∨ (packet p i ++ x).count o ≤ 3*p := by
  have f := c.small
  simp [packet,J,H,copies,List.count_replicate,c.left,c.other]
  omega

end Bank
