import ForbiddenGaps.BankLift

/-!
# Right-particle transport when the incoming run is short in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}

/-- Local coefficient after charging the packet to the cell. -/
def shortRate (p : ℕ) := (p+11+2*((24*p+380)*(3*p))+2)*7

/-- An oriented replacement emits j right particles followed by y.
Its exit packet holds d particles for the next cell. -/
noncomputable def Change (K : Set ℕ) (p : ℕ) (a x y : Word) (i j d e : ℕ) :=
  Budget K (a ++ (packet p i ++ x)) (a ++ ((copies R j ++ y) ++ packet p d))
    (distance Swap (copies R i ++ x) ((copies R j ++ y) ++ copies R d) + e)

/-- For a window of length at most 7N, the exact passive distance
is paid once, with only a linear additional charge. -/
theorem short (rules : Rules K p) (hp : 2 ≤ p) (ext : Exterior K p a)
    (f : Cell p h q x) (g : Cell p h q y) (bal : i+x.count R = j+y.count R+d)
    (size : (packet p i ++ x).length ≤ 7*n) :
    Change K p a x y i j d (shortRate p*n) := by
  have w := safe rules.zero p i
  have z := safe rules.zero p d
  have m : Main K (packet p i ++ x) := contact_main rules.zero
    ((admissible_append _ _).mpr ⟨w.left.1,(f.free rules.zero).1,
      fun t => (w.left.2 t).elim⟩) (Convoy.suffix_contact w.contact x)
  have b : Main K ((copies R j ++ y) ++ packet p d) := contact_main rules.zero
    ((admissible_append _ _).mpr ⟨(emit rules.zero g j).1,z.right.1,
      fun _ t => (z.right.2 t).elim⟩) (Convoy.prefix_contact z.contact _)
  have amb := with_packet p (content f g bal)
  have t := near rules m b amb.1 (small_side hp f i)
  have start : Starts (packet p i ++ x) := ⟨L,_,by decide,rfl⟩
  apply (protect rules ext start ((starts g.begins j).append _) t).weaken
  have le := amb.2
  unfold shortRate
  rw [Nat.mul_assoc _ 7]
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ size) _)
  rw [Nat.add_mul (p+11+2*((24*p+380)*(3*p))) 2,Nat.add_mul (p+11),
    Nat.mul_assoc 2 ((24*p+380)*(3*p))]
  omega

/-- A cell containing at least p vacancies pays for J and H.
The ambient length can still be quadratic in N. -/
theorem length_bound (hp : 2 ≤ p) (f : Cell p h q x)
    (hi : i ≤ n) (hx : x.length ≤ n) : (packet p i ++ x).length ≤ 7*n := by
  have le := f.large.2
  have m := List.count_le_length (a := o) (l := x)
  rw [f.other] at m
  simp [packet,J,H,copies]
  omega

/-- Reverse the short move with zero outgoing balance. The carried
particles may have to return to the front when the flow changes sign. -/
theorem reset (rules : Rules K p) (hp : 2 ≤ p) (ext : Exterior K p a)
    (f : Cell p h q y) (hj : j ≤ n) (hy : y.length ≤ n) :
    Budget K (a ++ ((copies R j ++ y) ++ packet p 0)) (a ++ (packet p j ++ y))
      (shortRate p*n) := by
  have t := short rules hp ext f f (d := 0) (j := j) (by omega) (length_bound hp f hj hy)
  have z : distance Swap (copies R j ++ y) (copies R j ++ y) = 0 :=
    Nat.eq_zero_of_le_zero ((shortest (.refl _)).2 _ (.nil _))
  unfold Change at t
  rw [show copies R 0 = [] by rfl,List.append_nil,z,zero_add] at t
  exact t.symm

end Bank
