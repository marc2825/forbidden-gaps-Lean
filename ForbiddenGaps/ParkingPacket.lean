import ForbiddenGaps.ParkingWindow

/-!
# A packet with a variable gap, Paper II, Theorem A.2
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- L, a reserve of g vacancies, then a packed contact and the group.
The reserve can start empty and grow up to p. -/
def packet (g q : ℕ) (b : Word) := L :: (copies o g ++ L :: (copies R q ++ b))

/-- Move the second L to the back of the group at full reserve. -/
def openPacket (p q : ℕ) (b : Word) := L :: (copies o p ++ copies R q ++ L :: b)

/-- A right run followed by L has no LR bond. -/
theorem core_good (h0 : 0 ∉ K) (f : Pile.Right K b) (q : ℕ) :
    Admissible K (copies R q ++ L :: b) := by
  simpa using f.add h0 (u := copies R q ++ [L]) (by simp [copies])

/-- The closed packet is legal at every reserve size. -/
theorem packet_good (h0 : 0 ∉ K) (ga : Admissible K a) (fb : Pile.Right K b)
    (i q : ℕ) : Admissible K (a ++ packet i q b) := by
  have t : Admissible K (L :: (copies R q ++ b)) := by
    simpa using fb.add h0 (u := L :: copies R q) (by simp [copies])
  have y := (after_L t).pad i
  refine (admissible_append _ _).mpr ⟨ga,?_,by simp [packet]⟩
  exact (admissible_cons _ _).mpr ⟨fun _ e => (y.2 e).elim,y.1⟩

/-- The open packet needs only the prescribed gap p. -/
theorem open_good (r : Rules K p) (ga : Admissible K a) (fb : Pile.Right K b)
    (q : ℕ) : Admissible K (a ++ openPacket p q b) := by
  have g := core_good r.zero fb q
  have eq : Collar.protect p (copies R q ++ L :: b) = openPacket p q b := by
    cases q <;> simp [copies,List.replicate_succ,Collar.protect,openPacket]
  rw [← eq]
  exact Collar.arm_good (g := true) r.middle ⟨ga,by simp⟩ g

/-- The two representations at full reserve differ by q flips. -/
theorem close_packet (r : Rules K p) (ga : Admissible K a) (fb : Pile.Right K b)
    (q : ℕ) : Budget K (a ++ openPacket p q b) (a ++ packet p q b) q := by
  have g : Admissible K (a ++ [L] ++ copies o p ++ copies R q ++ L :: b) := by
    simpa [openPacket] using open_good r ga fb q
  simpa [openPacket,packet] using cost (Sweep.front r.zero q g)

/-- An incoming vacancy enlarges a reserve that is still below p. -/
theorem grow_packet (h0 : 0 ∉ K) (ga : Admissible K a) (fb : Pile.Right K b) (i q : ℕ) :
    Budget K (a ++ o :: packet i q b) (a ++ packet (i+1) q b) 1 := by
  have d : Admissible K (a ++ [o]) :=
    (admissible_append _ _).mpr ⟨ga,admissible_of_L_not_mem (by simp),by simp⟩
  apply edge
  refine ⟨by simpa using packet_good h0 d fb i q,packet_good h0 ga fb _ _,?_⟩
  rw [packet,packet,show copies o (i+1) = o :: copies o i from List.replicate_succ,
    List.cons_append]
  exact .mk _ _ _ _ (by decide)

/-- Passing one L costs g slides and q flips, with no need for a
positive gap other than the full reserve used in the vacancy step. -/
theorem pass_L (h0 : 0 ∉ K) (ga : Admissible K a) (fb : Pile.Right K b) (i q : ℕ) :
    Budget K (a ++ L :: packet i q b) (a ++ packet i q (L :: b)) (i+q) := by
  have d := cost (collect_one (a := a ++ [L]) (t := i)
    (b := copies R q ++ b)
    (by
      have x : Admissible K (a ++ [L]) :=
        (admissible_append _ _).mpr ⟨ga,admissible_of_R_not_mem (by simp),by simp⟩
      have y := packet_good h0 x fb i q
      simpa [packet] using y))
  have z : Admissible K (L :: b) := by
    simpa using fb.add h0 (u := [L]) (by simp)
  have h : Admissible K ((a ++ [L] ++ copies o i ++ [L]) ++ copies R q ++ L :: b) := by
    simpa [packet] using packet_good h0 ga (after_L z) i q
  have e := (cost (Sweep.front h0 q h)).symm
  simp only [List.append_assoc,List.cons_append,List.nil_append,packet,zero_add,add_zero] at d e ⊢
  exact d.join e

end Park
