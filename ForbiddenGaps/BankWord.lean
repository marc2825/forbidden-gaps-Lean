import ForbiddenGaps.BankCut

/-!
# Boundary properties of the moving factor in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}

/-- J and H bracket the incoming run of i moving right particles. -/
def packet (p i : ℕ) : Word := J p ++ copies R i ++ H

/-- A literal particle at the beginning admits exact left protection. -/
def Starts (u : Word) := ∃ x t, x ≠ o ∧ u = x :: t

/-- A nonempty initial run of R's supplies the first particle.
With an empty run the initial L of the cell suffices. -/
theorem starts (b : Begins u) (i : ℕ) : Starts (copies R i ++ u) := by
  cases i with
  | zero =>
    obtain ⟨t,rfl⟩ := b
    exact ⟨L,t,by decide,rfl⟩
  | succ i =>
    exact ⟨R,copies R i ++ u,by decide,by simp [copies,List.replicate_succ]⟩

/-- The first literal particle survives any extension on the right. -/
theorem Starts.append (f : Starts u) (v : Word) : Starts (u ++ v) := by
  obtain ⟨x,t,h,rfl⟩ := f
  exact ⟨x,t ++ v,h,rfl⟩

/-- The packet is legal, has free cuts, and contains the contact H. -/
theorem safe (h0 : 0 ∉ K) (p i : ℕ) : Carrier K (packet p i) := by
  have j : Pile.Left K (J p) :=
    ⟨prefix_good (head_free h0 p).1,by simp [J,last]⟩
  have l : Pile.Left K (packet p i) := by
    have e := j.seal h0 (u := copies R i ++ [L]) (by simp [copies])
    simpa [packet,H] using e
  exact ⟨⟨_,rfl⟩,⟨J p ++ copies R i ++ [L],by simp [packet,H]⟩,l,
    ⟨l.1,by simp [packet,J]⟩,⟨J p ++ copies R i,[],rfl⟩⟩

/-- The chosen passive order and the packed endpoints satisfy the
input conditions of the local right-particle replacement. -/
abbrev Cell (p h q : ℕ) (x : Word) := Block R o p h q x

/-- A cell, possibly preceded by a run of right particles, ends in
the prescribed guard and is admissible for every contact rule. -/
theorem emit (h0 : 0 ∉ K) (c : Cell p h q y) (j : ℕ) :
    Admissible K (copies R j ++ y) ∧ ∃ z, copies R j ++ y = z ++ (L :: copies o p) := by
  have f := c.free h0
  obtain ⟨b,e⟩ := c.ends
  exact ⟨(admissible_append _ _).mpr
    ⟨(parked K j).1,f.1,fun _ g => (f.2 g).elim⟩,
    copies R j ++ b,by simp [e,endWord]⟩

/-- An exterior ending in a guard can face an initial right particle
because the exact gap p is allowed. -/
theorem advance (rules : Rules K p) (f : Exterior K p a) (c : Cell p h q y) (j : ℕ) :
    Exterior K p (a ++ (copies R j ++ y)) := by
  obtain ⟨g,z,e⟩ := emit rules.zero c j
  have w : Admissible K (a ++ (copies R j ++ y)) := by
    rcases f with d|⟨b,h,rfl⟩
    · exact (admissible_append _ _).mpr ⟨d.1,g,fun t => (d.2 t).elim⟩
    obtain ⟨x,t,ne,k⟩ := starts c.begins j
    have fit : Collar.Fits K true b := ⟨h,by simp⟩
    have m := Collar.arm_good rules.middle fit g
    rw [k] at m ⊢
    cases x with
    | o => contradiction
    | L | R => simpa [Collar.arm,Collar.protect] using m
  have r : a ++ (copies R j ++ y) = (a ++ z) ++ (L :: copies o p) := by rw [e,List.append_assoc]
  rw [r] at w
  exact .inr ⟨_,prefix_good w,r⟩

end Bank
