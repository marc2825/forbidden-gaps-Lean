import ForbiddenGaps.ParkingPacket

/-!
# One scan step with reserve p, Paper II, Theorem A.2
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- A protected translation of a descending R run and one L through
one vacancy. The path uses intermediate gap p+1. -/
theorem through (r : Rules K p) (ga : Admissible K a) (q : ℕ) :
    Budget K (a ++ o :: openPacket p q []) (a ++ openPacket p q [o]) (2*q+4) := by
  let u := copies R q ++ [L]
  have t : Route K (o :: u) (u ++ [o]) (1+q) 0 := by
    simpa [u,copies] using travel (a := []) (b := []) (K := K)
      admissible_nil admissible_nil (by decide) (by simp) 1 q 1
  obtain ⟨m,le,w⟩ := t.path
  obtain ⟨i,j,e⟩ := Collar.record w
  have z := e.variation.1
  have eq : (o :: u).count o = 1 := by simp [u,copies,List.count_replicate]
  rw [eq] at z
  obtain ⟨s,k,g,y⟩ := e.extend r.middle r.high (g := true) (a := a) ⟨ga,by simp⟩
  have in_eq : Collar.arm p true a (o :: u) = a ++ o :: openPacket p q [] := by
    cases q <;> simp [Collar.arm,Collar.protect,openPacket,u,copies,List.replicate_succ]
  have out_eq : Collar.arm p true a (u ++ [o]) = a ++ openPacket p q [o] := by
    cases q <;> simp [Collar.arm,Collar.protect,openPacket,u,copies,List.replicate_succ]
  rw [in_eq,out_eq] at y
  exact ⟨_,by omega,y.steps⟩

/-- With full reserve a vacancy passes the packet in at most 4q+4
moves, including the opening and closing flips. -/
theorem pass_o (r : Rules K p) (ga : Admissible K a) (fb : Pile.Right K b) (q : ℕ) :
    Budget K (a ++ o :: packet p q b) (a ++ packet p q (o :: b)) (4*q+4) := by
  have d : Admissible K (a ++ [o]) :=
    (admissible_append _ _).mpr ⟨ga,admissible_of_L_not_mem (by simp),by simp⟩
  have y : Pile.Right K (o :: b) := by simpa [copies] using fb.pad 1
  have f := (close_packet r d fb q).symm
  have g := (through r ga q).right fb
  have h := close_packet r ga y q
  simp only [packet,openPacket,List.append_assoc,List.cons_append,List.nil_append] at f g h ⊢
  exact ((f.join g).join h).weaken (by omega)

/-- A single non-R letter passes the packet. The output is again
a closed packet with reserve at most p and a free right cut. -/
theorem step (r : Rules K p) (ga : Admissible K a) (fb : Pile.Right K b) {x : Letter}
    (hx : x ≠ R) (hi : i ≤ p) (q : ℕ) :
    ∃ j ≤ p, Budget K (a ++ x :: packet i q b) (a ++ packet j q (x :: b)) (4*q+p+4) ∨
      (x = o ∧ Budget K (a ++ x :: packet i q b) (a ++ packet j q b) (4*q+p+4)) := by
  cases x with
  | R => contradiction
  | L => exact ⟨i,hi,.inl ((pass_L r.zero ga fb i q).weaken (by omega))⟩
  | o =>
    by_cases e : i = p
    · subst i
      exact ⟨p,le_rfl,.inl ((pass_o r ga fb q).weaken (by omega))⟩
    exact ⟨i+1,by omega,.inr ⟨rfl,(grow_packet r.zero ga fb i q).weaken (by omega)⟩⟩

/-- One pass over a binary prefix, at constant cost per letter
for fixed p and q. The exterior after the packet may change. -/
theorem scan (r : Rules K p) (d : R ∉ a) (fb : Pile.Right K b) (hi : i ≤ p) (q : ℕ) :
    ∃ t j, Pile.Right K t ∧ j ≤ p ∧
      Budget K (a ++ packet i q b) (packet j q t) (a.length*(4*q+p+4)) := by
  induction a using List.reverseRecOn generalizing i b with
  | nil => exact ⟨b,i,fb,hi,by simpa using Budget.stay K (packet i q b)⟩
  | append_singleton a x ih =>
    have ha : R ∉ a := fun e => d (List.mem_append_left _ e)
    have hx : x ≠ R := fun e => d (by simp [e])
    obtain ⟨j,hj,g⟩ := step r (left_good ha) fb hx hi q
    have fix (c : Word) (z : Pile.Right K c)
        (f : Budget K (a ++ x :: packet i q b) (a ++ packet j q c) (4*q+p+4)) :
        ∃ t k, Pile.Right K t ∧ k ≤ p ∧ Budget K ((a ++ [x]) ++ packet i q b)
          (packet k q t) ((a ++ [x]).length*(4*q+p+4)) := by
      obtain ⟨t,k,ft,hk,y⟩ := ih ha z hj
      refine ⟨t,k,ft,hk,?_⟩
      rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
        Nat.succ_mul,Nat.add_comm]
      exact f.join y
    rcases g with g|⟨_,g⟩
    · have xg : Pile.Right K (x :: b) := by
        cases x with
        | R => contradiction
        | L => exact after_L (by simpa using fb.add r.zero (u := [L]) (by simp))
        | o => simpa [copies] using fb.pad 1
      exact fix _ xg g
    exact fix _ fb g

end Park
