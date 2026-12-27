import ForbiddenGaps.Exceptional
import ForbiddenGaps.ComponentCount

/-!
# The main component is large, Paper I, Theorem 1.5 (full version 1.6)

All counts below are of actual words or their exact gap images. In the
top layer d ≥ 2 the isolated-coordinate injection of MassCount now applies
without a postulated numerical hypothesis. For d=1 it is never needed.
-/
namespace Counting
open Words Words.Letter Gaps Slides Classification Finset
variable {K : Set ℕ} {a b c j n : ℕ} {u v w : Word}

/-- Recover the tuple of actual gaps in a fixed number of slots. -/
def gapTuple (m : ℕ) (w : Word) (k : Fin (m+1)) := gz w k.val

/-- Reading the tuple loses no information about the gap list. -/
theorem gapTuple_list (con : Content a b c w) :
    List.ofFn (gapTuple (a+c) w) = gaps w := by
  obtain ⟨z,hz⟩ := as_tuple con.parts.1
  have eq : gapTuple (a+c) w = z := by
    funext k
    change entry (gaps w) k.val = z k
    rw [← hz,entry_tuple]
  rw [eq,hz]

/-- The gap tuple of an exceptional word determines that word in its layer. -/
theorem exceptional_inj (x : Exceptional K a b c j u) (y : Exceptional K a b c j v)
    (e : gapTuple (a+c) u = gapTuple (a+c) v) : u = v := by
  have eq := congrArg List.ofFn e
  rw [gapTuple_list x.1.1.1,gapTuple_list y.1.1.1] at eq
  have h := decode_coords u
  rw [exceptional_skeleton x y,eq,decode_coords] at h
  exact h.symm

/-- The paper's 2^j injection now starts at the actual exceptional vertex set.
Released vacancies are deposited in gap zero, outside all selected bonds. -/
theorem exceptional_injection (fit : Fits a c j) (hj : 2 ≤ j)
    (cnt : Sized (Exceptional K a b c j) n) : 2^j*n ≤ W K (a+c) b 0 := by
  obtain ⟨s,mem,card⟩ := cnt.image (gapTuple (a+c))
    (fun _ _ x y e => exceptional_inj x y e)
  rw [W_zero,← MassCount.card_antidiagonalTuple,← card]
  apply MassCount.card_bound (fun l => l ∉ K) (tau fit) (tau_inj fit) (tau_ne fit)
  intro z hz
  obtain ⟨w,x,rfl⟩ := (mem z).mp hz
  refine ⟨(vertex_payload x.1.1 (gapTuple_list x.1.1.1)).1,fun i => ?_⟩
  obtain ⟨good,bad⟩ := exceptional_slot x hj fit i
  exact ⟨good,fun free => free bad⟩

/-- Connect the recursive positive-index sum of Mass to the finite sum
including layer zero. -/
theorem sum_terms (f : ℕ → ℕ) (d : ℕ) :
    (∑ j ∈ range (d+1), f j) = f 0 + Mass.terms f d := by
  induction d with
  | zero => simp [Mass.terms]
  | succ d ih =>
    rw [sum_range_succ,ih,Mass.terms,Nat.add_assoc]

/-- Interchanging a and c has no effect on the number of skeletons. -/
theorem weighted_eq (a c j : ℕ) (f : ℕ → ℕ) :
    a.choose j * c.choose j * f j = Mass.weighted (min a c) (max a c) f j := by
  unfold Mass.weighted
  rcases le_total a c with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,Nat.mul_comm (a.choose j)]

/-- Exact number V of all vertices, as W_0 plus the positive weighted layers. -/
theorem vertex_size (K : Set ℕ) (a b c : ℕ) :
    Sized (Vertex K a b c) (W K (a+c) b 0 + Mass.terms
      (Mass.weighted (min a c) (max a c) (W K (a+c) b)) (min a c)) := by
  let f := Mass.weighted (min a c) (max a c) (W K (a+c) b)
  have z : f 0 = W K (a+c) b 0 := by simp [f,Mass.weighted]
  rw [← z,← sum_terms]
  apply Sized.fibers (fun w => tally (skeleton w))
  · exact fun w p => Nat.lt_succ_of_le (tally_le p.1.shape)
  · intro j _
    unfold f
    rw [← weighted_eq]
    exact layer_size K a b c j

/-- Exact layer counts E_j for all j, including empty layers. -/
theorem exceptional_sizes (K : Set ℕ) (a b c : ℕ) :
    ∃ E : ℕ → ℕ, ∀ j, Sized (Exceptional K a b c j) (E j) := by
  have h (j : ℕ) : ∃ n, Sized (Exceptional K a b c j) n :=
    (layer_size K a b c j).subfamily fun _ he => ⟨he.1.1,he.2⟩
  exact Classical.axiomOfChoice h

/-- The zero-bond layer has no exceptional words. -/
theorem outside_size {E : ℕ → ℕ} (sizes : ∀ j, Sized (Exceptional K a b c j) (E j)) :
    Sized (Outside K a b c) (Mass.terms E (min a c)) := by
  have z : E 0 = 0 := by
    apply (sizes 0).unique
    apply Sized.empty
    rintro w ⟨x,e⟩
    have := (outside_chain x).1.1
    omega
  have s : Sized (Outside K a b c) (∑ j ∈ range (min a c+1), E j) :=
    Sized.fibers (fun w => tally (skeleton w)) E
      (fun w x => Nat.lt_succ_of_le (tally_le x.1.1.shape)) (fun j _ => sizes j)
  rwa [sum_terms,z,zero_add] at s

/-- Paper I 1.5, first assertion. V and E are finite counts of actual admissible
words and those outside the main component. Positivity of V and the denominator
make the cross-multiplied inequality equivalent to the fraction in the paper. -/
theorem main_mass (h0 : 0 ∉ K) (ha : 1 ≤ a) (hc : 1 ≤ c) (b : ℕ) :
    ∃ V E, Sized (Vertex K a b c) V ∧ Sized (Outside K a b c) E ∧
      0 < V ∧ 0 < max (a+c) (a*c) ∧ max (a+c) (a*c) * E ≤ V := by
  obtain ⟨E,sizes⟩ := exceptional_sizes K a b c
  have cnt := vertex_size K a b c
  refine ⟨_,_,cnt,outside_size sizes,?_,by omega,?_⟩
  · obtain ⟨w,con,main⟩ := main_exists h0 a b c
    exact cnt.positive.mpr ⟨w,con,class_good main⟩
  · have fit : Fits a c (min a c) := ⟨by omega,min_le_left _ _,min_le_right _ _⟩
    have h := Mass.aggregate (min a c) (max a c) fit.1 (by omega) E (W K (a+c) b)
      (fun j _ _ => exceptional_le (sizes j)) (W_le _ _ _ _)
      (fun hd => exceptional_injection fit hd (sizes _))
    have prod : min a c * max a c = a*c := by
      rcases le_total a c with le|le
      · rw [min_eq_left le,max_eq_right le]
      · rw [min_eq_right le,max_eq_left le,Nat.mul_comm]
    rwa [prod,show min a c + max a c = a+c by omega] at h

end Counting
