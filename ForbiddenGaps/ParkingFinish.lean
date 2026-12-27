import ForbiddenGaps.ParkingCross

/-!
# Dismantling a packet at the left edge, Paper II, Theorem A.2
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- Unpack a contact when its entire prefix consists of vacancies and
k consecutive L's. The group of R's crosses a rectangle of packed
flips and then a rectangle of slides, using free exterior cuts. -/
theorem end_group (h0 : 0 ∉ K) (fb : Pile.Right K b) (i k q : ℕ) :
    ∃ t, Budget K (copies o i ++ copies L k ++ copies R q ++ b)
      (copies R q ++ t) (k*q+q*i) := by
  have left := (show Pile.Left K [] from ⟨admissible_nil,by decide⟩).pad i
  have x : Pile.Left K (copies o i) := by simpa using left
  have g : Admissible K (block (copies o i) k q b) := by
    simpa [block] using Pile.good h0 x fb (u := copies L k ++ copies R q) (by simp [copies])
  have d := cost (descend h0 x.2 fb.2 g)
  have y := fb.add h0 (u := copies L k) (by simp [copies])
  have z := cost (run (p := R) (by decide) (by decide) (by decide)
    (free_right (a := []) admissible_nil y (by decide)) q i)
  simp only [block,List.append_assoc,List.nil_append,zero_add,add_zero] at d z ⊢
  exact ⟨_,d.join z⟩

/-- At the left end the remaining reserve need not have reached p.
Move the first L through it and use the free exterior. -/
theorem finish (h0 : 0 ∉ K) (fb : Pile.Right K b) (i q : ℕ) :
    ∃ t, Budget K (packet i q b) (copies R q ++ t) (i+(2*q+q*i)) := by
  have x : Admissible K (([] ++ [L] ++ copies o i) ++ L :: (copies R q ++ b)) := by
    simpa [packet] using packet_good h0 (a := []) admissible_nil fb i q
  have d := cost (collect_one x)
  obtain ⟨t,y⟩ := end_group h0 fb i 2 q
  simp only [show copies L 2 = [L,L] from rfl,List.append_assoc,List.cons_append,
    List.nil_append,add_zero,packet] at d y ⊢
  exact ⟨t,d.join y⟩

/-- The whole scan and dismantling have a uniform linear budget. -/
theorem from_packet (r : Rules K p) (ha : R ∉ a) (fb : Pile.Right K b)
    (sz : (a ++ packet 0 q b).length ≤ N) :
    ∃ t, Budget K (a ++ packet 0 q b) (copies R q ++ t) ((4*q+2*p+7)*N) := by
  obtain ⟨v,i,f,h,x⟩ := scan r ha fb (Nat.zero_le p) q
  obtain ⟨t,y⟩ := finish r.zero f i q
  have k := x.perm.length_eq
  have m : i ≤ N ∧ q ≤ N ∧ a.length ≤ N := by
    simp [packet,copies] at k sz
    omega
  have le := Nat.mul_le_mul_right (4*q+p+4) m.2.2
  have z := Nat.mul_le_mul m.2.1 h
  rw [Nat.mul_comm N p] at z
  rw [Nat.mul_comm N (4*q+p+4),Nat.add_mul,Nat.add_mul] at le
  refine ⟨t,(x.join y).weaken ?_⟩
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 p]
  omega

/-- With no R in a prefix, the letters after its last L are all
vacancies. -/
theorem binary_end (no : R ∉ a) :
    (∃ n, a = copies o n) ∨ ∃ x n, R ∉ x ∧ a = x ++ [L] ++ copies o n := by
  cases e : last a with
  | none =>
    exact .inl ⟨a.length,List.eq_replicate_of_mem (first_eq_none_iff.mp (last_eq_none_iff.mp e))⟩
  | some y =>
    cases y with
    | o => exact (first_ne_o e).elim
    | R => exact (no (List.mem_reverse.mp (first_mem e))).elim
    | L =>
      obtain ⟨x,i,rfl⟩ := last_split e
      exact .inr ⟨x,i,fun h => no (by simp [h]),rfl⟩

/-- A contact followed by q consecutive R's can bring all q to the
front across any binary prefix. The next right cut must be free. -/
theorem move_run (r : Rules K p) (ha : R ∉ a) (fb : Pile.Right K b)
    (sz : (a ++ L :: (copies R q ++ b)).length ≤ N) :
    ∃ t, Budget K (a ++ L :: (copies R q ++ b)) (copies R q ++ t) ((4*q+2*p+8)*N) := by
  rcases binary_end ha with ⟨i,rfl⟩|⟨x,i,d,rfl⟩
  · obtain ⟨t,g⟩ := end_group r.zero fb i 1 q
    simp only [show copies L 1 = [L] from rfl,List.append_assoc,List.singleton_append,one_mul] at g
    simp [copies] at sz
    have m := Nat.mul_le_mul_left q (show i ≤ N by omega)
    refine ⟨t,g.weaken ?_⟩
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 4 q]
    omega
  · have g : Admissible K ((x ++ [L] ++ copies o i) ++ L :: (copies R q ++ b)) := by
      simpa [packet] using packet_good r.zero (left_good d) fb i q
    have y := cost (collect_one g)
    have h : R ∉ x ++ copies o i := by simp [copies,d]
    have len : (x ++ copies o i ++ packet 0 q b).length ≤ N := by
      simp [packet,copies] at sz ⊢
      omega
    obtain ⟨t,z⟩ := from_packet r h fb len
    simp only [packet,show copies o 0 = [] from rfl,List.nil_append] at z
    have l : i ≤ N := by simp [copies] at sz; omega
    refine ⟨t,(y.join z).weaken ?_⟩
    apply le_trans (b := N + (4*q+2*p+7)*N) (by omega)
    exact le_of_eq (by ring)

end Park
