import ForbiddenGaps.HighDistance

/-!
# The detour at bounded ambient distance, Paper II, Proposition 6.1

Reflecting both words gives the same crossing as in Proposition 5.1(c).
Only the single missing value s+1 is needed to force the detour.
The allowed values below s need not be consecutive.
-/
namespace TwoLeft
open Words Words.Letter Compartments Symmetry
open TwoRight (pad pad_succ pad_last swap_pad)
variable {u w : Word} {s v q n : ℕ} {K : Set ℕ}

/-- Target in reflected coordinates. -/
def shifted (v s q : ℕ) := pad (v-s) (start s q)

/-- On every unconstrained swap the span can decrease by at most one
and the RL rank can increase by at most one. -/
theorem step_span (sw : Swap u w) : span u ≤ span w+1 ∧ rank w ≤ rank u+1 := by
  obtain ⟨p,t,x,y,ne⟩ := sw
  obtain ⟨_,_,_,_,_,_,s1,s2,_,_,r1,r2⟩ := increments p (List.Perm.swap y x t)
  rw [s1,s2,r1,r2]
  cases x <;> cases y <;> try contradiction
  all_goals simp [span,rank,TwoRight.rank]
  all_goals split_ifs <;> omega

/-- The two estimates hold on arbitrary swap paths. -/
theorem path_span (p : Steps Swap u w n) : span u ≤ span w+n ∧ rank w ≤ rank u+n := by
  induction p with
  | nil => simp
  | cons e _ ih => have := step_span e; omega

/-- The reflected target has returned to rank q and now has a low first bond. -/
theorem shifted_stats (v s : ℕ) (hq : 1 ≤ q) :
    span (shifted v s q) = s+q ∧ rank (shifted v s q) = q ∧ ¬ Before s (shifted v s q) := by
  have z := endpoints s q
  have g : (start s q).count L = 2 := by simp [start]
  have k : ¬ Before s (start s q) := by
    cases q with
    | zero => omega
    | succ q => simp [Before,start,rights_succ,Low,lead]
  unfold shifted
  rw [(pad_values _ _).2.1,pad_before,g,if_neg (by decide : (2:ℕ) ≠ 1),zero_add,z.2.1]
  exact ⟨rfl,by rw [rank,TwoRight.pad_rank]; exact z.2.2.1,k⟩

/-- The two necessary legs contribute at least q+v-s and q moves. -/
theorem shifted_lower (bad : s+1 ∈ K) (hi : s < v) (hq : 1 ≤ q)
    (p : Steps (Edge (Admissible K)) (start v q) (shifted v s q) n) :
    2*q+(v-s) ≤ n := by
  obtain ⟨_,r,stop⟩ := shifted_stats v s hq
  obtain ⟨w,i,j,hw,x,y,h⟩ := exit_path bad p (opposite hi hq).1 stop
  have eq : (start v q).Perm w := by
    have aux {a b : Word} {k : ℕ} (h : Steps Swap a b k) : a.Perm b := by
      induction h with
      | nil => exact List.Perm.refl _
      | cons e _ ih => exact e.perm.trans ih
    exact aux x
  have mid := witness_values hw (by rw [← eq.count_eq]; simp [start])
  have u := (path_span x).1
  have z := (path_span y).2
  have a := (endpoints v q).2.1
  omega

/-- The ambient path just moves the first L through the vacancy difference. -/
theorem shifted_ambient (hi : s < v) (hq : 1 ≤ q) :
    OneRight.Exact Swap (start v q) (shifted v s q) (v-s) := by
  constructor
  · let f := fun i j => pad i (L :: pad j (pad s (rights q [L])))
    have sw (i j) : Swap (f i (j+1)) (f (i+1) j) := by
      unfold f
      rw [pad_succ j,pad_last i]
      exact swap_pad i (Swap.mk [] _ L o (by decide))
    have p := line (E := Swap) f (v-s) 1 (fun i j _ => .cons (sw i j) (.nil _))
    unfold f at p
    rw [TwoRight.pad_zero,← pad_add,Nat.sub_add_cancel hi.le,TwoRight.pad_zero,mul_one] at p
    exact p
  · intro i p
    have x := (path_span p).1
    have z := (endpoints v q).2.1
    have a := (shifted_stats v s hq).1
    omega

/-- The high LR gap is removed, the first L shifts, and the low bond is
recreated, for exactly two runs of q flips and v-s slides. -/
theorem shifted_exact (h0 : 0 ∉ K) (allowed : s ∉ K) (bad : s+1 ∈ K)
    (hi : s < v) (free : v ∉ K) (hq : 1 ≤ q) :
    OneRight.Exact (Edge (Admissible K)) (start v q) (shifted v s q) (2*q+(v-s)) := by
  have p := (across_second h0 free 0 q).reverse (fun _ _ e => e.symm)
  have r := (p.join (shift_first h0 hi q)).join (across_second h0 allowed (v-s) q)
  rw [show q+(v-s)+q = 2*q+(v-s) by omega] at r
  exact ⟨r,fun _ => shifted_lower bad hi hq⟩

end TwoLeft
