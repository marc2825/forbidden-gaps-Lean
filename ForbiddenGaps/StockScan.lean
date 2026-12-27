import ForbiddenGaps.StockMixed

/-!
# A leftward scan collecting an arbitrary vacancy demand, Paper II, Lemma 4.4
-/
namespace Convoy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting
variable {x y z d : Word} {j₁ j₂ l₁ r₁ m M : ℕ}

/-- Sweep a packet across its whole prefix and finish in the
specified layout. The vacancy count may increase by any available
amount. The bound is linear also when every part is a singleton. -/
theorem scan (rules : Rules K p) (s : Packet K (l+2) (r+1) j w)
    (out : Packet K (l+2) (r+1) k z) (le : j ≤ k) (have_o : k ≤ j + u.count o)
    (g : Admissible K (u ++ w)) :
    ∃ v, Budget K (u ++ w) (z ++ v) (charge p z.length*(u.length+1)) := by
  induction n : u.length using Nat.strong_induction_on generalizing u w j with
  | h n ih =>
    subst n
    by_cases m : L ∈ u
    · obtain ⟨x,y,rfl,cut,pos,piece⟩ := split_last m
      rw [List.append_assoc] at g
      let e := min (k-j) (y.count o)
      have ey : e ≤ y.count o := min_le_right _ _
      have next : j+e ≤ k := by unfold e; omega
      have supply : k ≤ j+e+x.count o := by
        rw [List.count_append] at have_o
        unfold e
        omega
      have mid := slot_spec rules.zero l r (j+e)
      obtain ⟨t,free,d⟩ := change rules s mid (monotone mid out next) pos piece ey
        (suffix_good g)
      have fx : Pile.Left K x := ⟨prefix_good g,cut⟩
      have h : Budget K (x ++ (y ++ w)) ((x ++ slot l r (j+e)) ++ t)
          (charge p z.length*y.length) := by
        simpa only [List.append_assoc] using d.left fx
      obtain ⟨v,path⟩ := ih x.length (by simp [pos]) mid next supply
        (prefix_good (h.good g)) rfl
      have len : (x ++ y).length+1 = y.length+(x.length+1) := by simp; omega
      refine ⟨v ++ t,?_⟩
      rw [len,Nat.mul_add (charge p z.length)]
      simpa only [List.append_assoc] using h.join (path.right free)
    have eo : j+(k-j) = k := by omega
    have target : Packet K (l+2) (r+1) (j+(k-j)) z := eo.symm ▸ out
    obtain ⟨v,_,d⟩ := one_kind rules s target le_rfl (.inl m) (by omega) g
    have size := monotone s out le
    exact ⟨v,d.weaken (one_fee p (by omega) (by rw [List.length_append]; omega))⟩

/-- The starting packet has a contact, so its length is positive.
The budget can therefore be expressed using the full input length. -/
theorem sweep_left (rules : Rules K p) (s : Packet K (l+2) (r+1) j w)
    (out : Packet K (l+2) (r+1) k z) (le : j ≤ k) (have_o : k ≤ (u ++ w).count o)
    (g : Admissible K (u ++ w)) :
    ∃ v, Budget K (u ++ w) (z ++ v) (charge p z.length*(u ++ w).length) := by
  rw [List.count_append,s.1.2.1] at have_o
  obtain ⟨v,h⟩ := scan rules s out le (by omega) g
  exact ⟨v,h.weaken (Nat.mul_le_mul_left _ (by rw [List.length_append,s.size]; omega))⟩

/-- Without collecting vacancies, reflection gives a scan to the
right with precisely the original reflected packet as output. -/
theorem sweep_right (rules : Rules K p) (s : Packet K (l+2) (r+1) j w)
    (g : Admissible K (sigma w ++ u)) :
    ∃ v, Budget K (sigma w ++ u) (v ++ sigma w)
      (charge p w.length*(sigma w ++ u).length) := by
  have e := admissible_sigma.mpr g
  rw [sigma_append,sigma_sigma] at e
  obtain ⟨v,d⟩ := sweep_left rules s s le_rfl (by rw [List.count_append,s.1.2.1]; omega) e
  refine ⟨sigma v,?_⟩
  have y := d.mirror
  rw [sigma_append,sigma_append,sigma_sigma] at y
  simpa only [sigma,List.length_append,List.length_reverse,List.length_map,Nat.add_comm] using y

end Convoy
