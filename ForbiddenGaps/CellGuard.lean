import ForbiddenGaps.CellCost

/-!
# Lifting the replacements through the preceding cell in Lemma 4.5, Paper II
-/
namespace Partitioning
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
variable {X Y : Letter} {d f g : Word}

/-- The left exterior either has a free cut or ends in the exact
guard L followed by p vacancies. -/
def Exterior (K : Set ℕ) (p : ℕ) (a : Word) :=
  Pile.Left K a ∨ ∃ z, Admissible K z ∧ a = z ++ (L :: copies o p)

/-- At a literal L the guard is inserted at the very beginning. -/
theorem arm_eq (d : Begins u) (p : ℕ) (a : Word) :
    Collar.arm p true a u = (a ++ (L :: copies o p)) ++ u := by
  obtain ⟨t,rfl⟩ := d
  simp [Collar.arm,Collar.protect]

/-- The one-sided trace lift charges at most twice the local
length budget and twice the window size. -/
theorem lift (rules : Rules K p) (x : Exterior K p a)
    (f : Begins u) (g : Begins v) (d : Budget K u v n) :
    Budget K (a ++ u) (a ++ v) (2*n + 2*u.length) := by
  rcases x with h|⟨z,h,rfl⟩
  · exact (d.left h).weaken (by omega)
  obtain ⟨k,le,q⟩ := d
  obtain ⟨i,j,t⟩ := Collar.record q
  have b : Collar.Fits K true z := ⟨h,by simp⟩
  obtain ⟨m,_,c,w⟩ := t.extend rules.middle rules.high b
  rw [arm_eq f,arm_eq g] at w
  have := t.variation.1
  have := List.count_le_length (a := o) (l := u)
  exact ⟨_,by omega,w.steps⟩

/-- A completed block is legal and starts with a literal L. -/
theorem Block.free (d : Block X Y p h q w) (h0 : 0 ∉ K) : Pile.Right K w := by
  have e := low_good (Scan.packed_low h0 d.packed)
  obtain ⟨b,rfl⟩ := d.begins
  exact after_L e

/-- The preceding cell alone determines which left lift to use. -/
theorem extend (mode : Mode X Y) (h0 : 0 ∉ K) (g : Admissible K a)
    (d : Block X Y p h q w) : Exterior K p (a ++ w) := by
  have x := d.free h0
  have e := (admissible_append a w).mpr ⟨g,x.1,fun _ h => (x.2 h).elim⟩
  obtain ⟨z,f⟩ := d.ends
  rcases mode with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact .inl ⟨e,by simp [f,endWord,last]⟩
  have l : a ++ w = (a ++ z) ++ (L :: copies o p) := by simp [f,endWord]
  rw [l] at e
  exact .inr ⟨_,prefix_good e,l⟩

/-- Either form of left exterior is admissible. -/
theorem Exterior.good (x : Exterior K p a) : Admissible K a := by
  rcases x with f|⟨z,h,rfl⟩
  · exact f.1
  exact (admissible_append _ _).mpr ⟨h,admissible_of_R_not_mem (by simp [copies]),
    fun _ e => by simp at e⟩

end Partitioning
