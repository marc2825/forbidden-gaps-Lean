import ForbiddenGaps.EqWitness

/-!
# Shortest disconnected contents

Full version of Paper I, Proposition 6.7, final assertion and examples.
The length is minimized over all contents with at least one neutral letter.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- A disconnected content attaining the minimum possible length. -/
def Shortest (A : Nat → Prop) (p q e : Nat) :=
  0 < e ∧ Separated A p q e ∧
  ∀ a b c, 0 < c → Separated A a b c → p+q+e ≤ a+b+c

/-- When one is forbidden, the shortest length is five. -/
theorem shortest_five (zero : A 0) (bad : ¬ A 1) : Shortest A 3 1 1 := by
  obtain ⟨g,h,x⟩ := five_letters zero bad
  refine ⟨by decide,⟨_,_,g,h,x⟩,?_⟩
  intro p q e pos sep
  have a : ¬ p ≤ 2 := fun t => at_most_two zero pos t sep
  have b : q ≠ 0 := by
    intro y
    subst q
    exact no_vacancies zero p e sep
  omega

/-- With one allowed, every isolated load is positive. -/
theorem positive_isolated (one : A 1) (h : Iso A i) : 0 < i := by
  cases i with
  | zero => exact False.elim (h.2.1 one)
  | succ => exact Nat.succ_pos _

/-- With one allowed, the first isolated and forbidden loads give the
minimum length 2i+k+5 at content (4,2i+k,1). -/
theorem shortest_positive (zero : A 0) (one : A 1)
    (hi : Least (fun n => 0 < n ∧ Iso A n) i) (hk : Least (fun n => ¬ A n) k) :
    Shortest A 4 (2*i+k) 1 ∧ 4+(2*i+k)+1 = 2*i+k+5 := by
  refine ⟨⟨by decide,separated_iff.mpr (Budget.disconnect
    ⟨by decide,i,k,hi.1.2,hk.1,by omega⟩ zero (by decide)),?_⟩,by omega⟩
  intro p q e pos sep
  rcases (bin_criterion zero pos).mp (separated_iff.mp sep) with
    ⟨big,j,n,x,y,b⟩ | ⟨_,_,_,t⟩
  · have ij := hi.2 j ⟨positive_isolated one x,x⟩
    have kn := hk.2 n y
    have a := Nat.mul_le_mul_right j (show 2 ≤ e+1 by omega)
    have c := Nat.le_mul_of_pos_left n pos
    omega
  · have := t 0 ⟨zero,one⟩
    omega

/-- An isolated load supplies both finite minima needed in the second
case. No extra attainment assumption is needed. -/
theorem shortest_exists (zero : A 0) (one : A 1) (x : ∃ n, Iso A n) :
    ∃ i k, Least (fun n => 0 < n ∧ Iso A n) i ∧ Least (fun n => ¬ A n) k ∧
      Shortest A 4 (2*i+k) 1 ∧ 4+(2*i+k)+1 = 2*i+k+5 := by
  obtain ⟨n,h⟩ := x
  obtain ⟨i,m,_⟩ := finite_least (P := fun j => 0 < j ∧ Iso A j)
    (i := n) ⟨positive_isolated one h,h⟩
  obtain ⟨k,f,_⟩ := finite_least (P := fun j => ¬ A j) h.2.1
  exact ⟨i,k,m,f,shortest_positive zero one m f⟩

/-- K = {2,4} first disconnects at length thirteen. -/
theorem minimum_two_four : Shortest (fun n => n ≠ 2 ∧ n ≠ 4) 4 8 1 := by
  refine (shortest_positive (i := 3) (k := 2) (by decide) (by decide) ?_ ?_).1
  · exact ⟨by unfold Iso; decide,fun j y => by unfold Iso at y; omega⟩
  · exact ⟨by decide,fun j y => by omega⟩

/-- K = {2,3,5} first disconnects at length fifteen. The symmetric
example of Proposition 6.3(c) has length sixteen. -/
theorem minimum_two_three_five :
    Shortest (fun n => n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 5) 4 10 1 ∧ 4+(3*4-1)+1 = 16 := by
  refine ⟨(shortest_positive (i := 4) (k := 2) (by decide) (by decide) ?_ ?_).1,rfl⟩
  · exact ⟨by unfold Iso; decide,fun j y => by unfold Iso at y; omega⟩
  · exact ⟨by decide,fun j y => by omega⟩

end EqualEnds
