import ForbiddenGaps.BankShort

/-!
# The remaining local estimate for right particles in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}

/-- The outstanding large-run problem for one pair of prepared cells.
The incoming run has size g+k where g is the target demand and k is
positive. The charge is independent of k. Both choices of left cut
are included. There are no further cells in this statement. -/
def Large (K : Set ℕ) (p C : ℕ) := ∀ {a x y : Word} {h q k : ℕ},
  Exterior K p a → Cell p h q x → Cell p h q y → 0 < k →
  Change K p a x y (k+y.count R) 0 (k+x.count R) (C*(x.length+y.length))

/-- Increase only the excess in an oriented move. -/
theorem Change.weaken (t : Change K p a x y i j d n) (le : n ≤ m) :
    Change K p a x y i j d m :=
  Budget.weaken t (Nat.add_le_add_left le _)

/-- The short window covers all changes of sign, including a
nonzero incoming run on the target side. A large incoming source
run forces j to vanish and determines the outgoing size. -/
theorem change (rules : Rules K p) (hp : 2 ≤ p) (big : Large K p C)
    (ext : Exterior K p a) (f : Cell p h q x) (g : Cell p h q y)
    (one : i = 0 ∨ j = 0) (bal : i+x.count R = j+y.count R+d) :
    Change K p a x y i j d ((C+shortRate p)*(x.length+y.length)) := by
  by_cases h : i ≤ y.count R
  · have l := List.count_le_length (a := R) (l := y)
    exact (short rules hp ext f g bal (length_bound (n := x.length+y.length)
      hp f (by omega) (by omega))).weaken (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have : j = 0 := by omega
  subst j
  have t := big (k := i-y.count R) ext f g (by omega)
  rw [show i-y.count R+y.count R = i by omega,
    show i-y.count R+x.count R = d by omega] at t
  exact t.weaken (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

/-- Include one short reset in the charge for each pair of cells. -/
def rate (p C : ℕ) := (C+shortRate p)+shortRate p

/-- A transport comparison with identical prefix a and a single
moving packet at both endpoints. -/
noncomputable def Route (K : Set ℕ) (p : ℕ) (a u v : Word) (i j e : ℕ) :=
  Budget K (a ++ (packet p i ++ u)) (a ++ (packet p j ++ v))
    (distance Swap (copies R i ++ u) (copies R j ++ v) + e)

/-- Reverse the comparison while retaining its ambient distance. -/
theorem Route.reverse (t : Route K p a u v i j e) :
    Route K p a v u j i e := by
  unfold Route at t ⊢
  have r := t.symm
  have l := (t.perm.count_eq R)
  have s := (t.perm.count_eq L)
  have f := (t.perm.count_eq o)
  have m : (copies R i ++ u).Perm (copies R j ++ v) := by
    apply List.perm_iff_count.mpr
    simp only [packet,List.count_append] at l s f
    intro c
    cases c <;> simp only [List.count_append] <;> omega
  rwa [symmetric m.symm]

end Bank
