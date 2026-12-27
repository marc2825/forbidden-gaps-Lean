import ForbiddenGaps.KeyCode
import ForbiddenGaps.Families

/-!
# Counting keys of fixed height and isolated total
-/
namespace Counting
open Classification Finset
variable {K : Set ℕ} {d : JamKey} {x y : List ℕ} {n b t : ℕ}

/-- Split a list of odd length into the sums at even and odd indices. -/
theorem parity_sum (f : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ range (2*n+1), f k =
      (∑ i ∈ range (n+1), f (2*i)) + (∑ i ∈ range n, f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ (fun i => f (2*i)) (n+1),sum_range_succ (fun i => f (2*i+1)) n,
      show 2*(n+1) = 2*n+1+1 by omega]
    simp only [Nat.add_assoc,show (1:ℕ)+1 = 2 by rfl]
    omega

/-- Paper I 3.1, r+s plus the two ordinary sums of isolated and separator gaps. -/
theorem weight_split (h : d.h = n+1) :
    weight d = d.r + d.s + (blocks d n).sum +
      ∑ i ∈ range n, d.middle (2*i+1) := by
  simp only [weight,center,blocks,segment_sum,width,h,Nat.add_sub_cancel,zero_add]
  rw [parity_sum]
  omega

/-- Subtracting the compulsory separator vacancies converts the total budget
to a sum of n+1 isolated entries, n fixed vacancies, and n+2 free entries. -/
theorem weight_free (ok : ValidKey K d) (h : d.h = n+1) :
    weight d = (blocks d n).sum + n + (freeVector d n).sum := by
  have e : (∑ i ∈ range n, d.middle (2*i+1)) = (∑ i ∈ range n, freeAt d n i) + n := by
    calc
      _ = ∑ i ∈ range n, (freeAt d n i + 1) := by
        apply sum_congr rfl
        intro i hi
        have lt := mem_range.mp hi
        rw [freeAt,if_pos lt]
        exact (Nat.sub_add_cancel (ok.body _ (by unfold width; omega)).1).symm
      _ = _ := by simp [sum_add_distrib]
  rw [weight_split h,e,freeVector,segment_sum]
  simp only [zero_add,sum_range_succ]
  have e1 : freeAt d n n = d.r := by simp [freeAt]
  have e2 : freeAt d n (n+1) = d.s := by simp [freeAt]
  omega

/-- The target space for a fixed block count and budget. -/
def Keys (K : Set ℕ) (n b : ℕ) (d : JamKey) :=
  ValidKey K d ∧ d.h = n+1 ∧ weight d = b

/-- The free lists form a simplex as soon as the compulsory load fits. -/
theorem free_size (n b t : ℕ) :
    Sized (fun y : List ℕ => y.length = n+2 ∧ t+n+y.sum = b) (tailCount (n+1) b (t+n)) := by
  unfold tailCount
  split_ifs with le
  · rw [Nat.add_comm (b-(t+n)),Nat.choose_symm_add]
    apply (parts (n+1) (b-(t+n))).congr
    intro y
    unfold Parts
    omega
  · exact Sized.empty fun _ h => by omega

/-- For fixed isolated total t, each ordered tuple contributes one ordinary
stars-and-bars factor, including the case of insufficient budget. -/
theorem keys_fiber {m : ℕ} (cnt : Sized (IsoList K (n+1) t) m) (b : ℕ) :
    Sized (fun d => Keys K n b d ∧ (blocks d n).sum = t)
      (m * tailCount (n+1) b (t+n)) := by
  apply (cnt.prod (free_size n b t)).via (fun p => encodeKey n p.1 p.2)
  · rintro ⟨x,y⟩ ⟨hx,hy,tot⟩
    have ok := encode_valid hx y
    have bl := encode_blocks hx.1.1 y
    have fr := encode_free hy x
    exact ⟨⟨ok,rfl,by rw [weight_free ok (n := n) rfl,bl,fr,hx.1.2]; exact tot⟩,
      by rw [bl,hx.1.2]⟩
  · rintro ⟨x,y⟩ ⟨u,v⟩ ⟨hx,hy,_⟩ ⟨hu,hv,_⟩ e
    have a := congrArg (fun d => blocks d n) e
    have c := congrArg (fun d => freeVector d n) e
    simp only [encode_blocks hx.1.1,encode_blocks hu.1.1] at a
    simp only [encode_free hy,encode_free hv] at c
    exact Prod.ext a c
  · rintro d ⟨⟨ok,h,rfl⟩,rfl⟩
    exact ⟨(blocks d n,freeVector d n),⟨blocks_iso ok h,length_segment _ _ _,
      (weight_free ok h).symm⟩,recover_key ok h⟩

end Counting
