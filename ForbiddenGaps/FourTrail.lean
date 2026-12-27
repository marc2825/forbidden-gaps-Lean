import ForbiddenGaps.FourLead

/-!
# Completing the route for Paper II, Proposition 6.2
-/
namespace Four
open Words Words.Letter Compartments Symmetry Classification
open TwoRight (pad pad_zero pad_succ pad_last swap_pre swap_pad)
variable {K : Set ℕ} {s v t n : ℕ} {u w : Word}

/-- In the LLRR skeleton slide the last R left without changing the central bond. -/
theorem shift_last (h0 : 0 ∉ K) (p s d : ℕ) :
    Steps (Edge (Admissible K)) (hub p s (s+d) 0) (hub p s s d) d := by
  let f := fun i j => hub p s (s+j) i
  have sw (i j) : Swap (f i (j+1)) (f (i+1) j) := by
    unfold f hub
    rw [← Nat.add_assoc,pad_last (s+j),pad_succ i]
    exact swap_pad p (swap_pre [L] (swap_pad s
      (swap_pre [L,R] (swap_pad (s+j) (Swap.mk [] _ o R (by decide))))))
  exact TwoLeft.legal_line f d sw (fun _ _ _ => hub_good h0 _ _ _ _)

/-- Move the final pair through the trailing run, alternating gaps s and s-1. -/
theorem translate_final (cut : TwoLeft.Cut K s) (hs : 1 ≤ s) (t d : ℕ) :
    Steps (Edge (Admissible K)) (state t s d) (state (t+d) s 0) (d*2) := by
  cases s with
  | zero => omega
  | succ s =>
    let f := fun i j => state (t+i) (s+1) j
    suffices Steps (Edge (Admissible K)) (f 0 d) (f d 0) (d*2) from this
    apply TwoLeft.line
    intro i j _
    have a (i j) : Admissible K (f i j) := (main (cut.1 _ le_rfl) _ _).1
    have b : Admissible K (state (t+i+1) s (j+1)) := (main (cut.1 _ (by omega)) _ _).1
    refine .cons ⟨a _ _,b,?_⟩ (.cons ⟨b,a _ _,?_⟩ (.nil _))
    · unfold f state
      rw [pad_succ s,pad_last (t+i)]
      exact swap_pre [R,L] (swap_pad (t+i) (Swap.mk [] _ L o (by decide)))
    · unfold f state
      rw [← Nat.add_assoc,pad_succ j,pad_last s]
      exact swap_pre [R,L] (swap_pad (t+i+1) (swap_pre [L] (swap_pad s
        (Swap.mk [] _ R o (by decide)))))

/-- Concatenate the two visits to the hub and the final translation. -/
theorem upper (cut : TwoLeft.Cut K s) (hs : 1 ≤ s) (hi : s < v) (free : v ∉ K) (ht : s ≤ t) :
    Steps (Edge (Admissible K)) (state t v 0) (state (t+v-s) s 0) (4*t+3*v-5*s+4) := by
  have a := to_hub cut free ht 0
  have b := shift_last (cut.1 _ (Nat.zero_le _)) (t-s) s (v-s)
  rw [Nat.add_sub_of_le hi.le] at b
  have c := (to_hub cut (cut.1 s le_rfl) ht (v-s)).reverse (fun _ _ e => e.symm)
  have p := ((a.join b).join c).join (translate_final cut hs t (v-s))
  rw [show t+(v-s) = t+v-s by omega,show (t-s)*2+(s+2)+(v-s)+((t-s)*2+(s+2))+
    (v-s)*2 = 4*t+3*v-5*s+4 by omega] at p
  exact p

/-- In the ambient graph only the second L needs to move. -/
theorem ambient (hi : s < v) (t : ℕ) :
    OneRight.Exact Swap (state t v 0) (state (t+v-s) s 0) (v-s) := by
  constructor
  · let f := fun i j => R :: L :: pad (t+i) (L :: pad j (pad s [R]))
    have sw (i j) : Swap (f i (j+1)) (f (i+1) j) := by
      unfold f
      rw [← Nat.add_assoc,pad_succ j,pad_last (t+i)]
      exact swap_pre [R,L] (swap_pad (t+i) (Swap.mk [] _ L o (by decide)))
    have p := TwoLeft.line (E := Swap) f (v-s) 1 (fun i j _ => .cons (sw i j) (.nil _))
    unfold f at p
    rw [← TwoLeft.pad_add,Nat.sub_add_cancel hi.le,pad_zero,mul_one,
      show t+(v-s) = t+v-s by omega] at p
    exact p
  · intro i p
    have a := score_bound (p.reverse (fun _ _ sw => sw.symm))
    rw [score_state,score_state] at a
    omega

end Four
