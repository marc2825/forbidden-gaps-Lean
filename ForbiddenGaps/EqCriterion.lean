import ForbiddenGaps.EqCut

/-!
# Exact connectivity in the bin graph

The finite-minimum statement uses existential quantification for reached
thresholds and universal quantification for strict upper bounds.
-/
namespace EqualEnds
open Bin
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- A legal row is mobile whenever the trapping budget fails. -/
theorem mobile_of_no_budget (zero : A 0) (pos : 0 < e) (n : ¬ Budget A p q e)
    (g : Content p q e w) (t : Good A w) : Mobile A w :=
  Classical.byContradiction fun k => n (Trapped.budget ⟨t,k⟩ g zero pos)

/-- Paper I, Theorem 6.4 in the bin graph. -/
theorem bin_criterion (zero : A 0) (pos : 0 < e) :
    Disconnected A p q e ↔ Budget A p q e ∨ (p = 3 ∧ e = 1 ∧ Short A q) := by
  constructor
  · intro h
    by_cases n : Budget A p q e
    · exact .inl n
    right
    obtain ⟨u,v,gu,gv,hu,hv,sep⟩ := h
    have mu := mobile_of_no_budget zero pos n gu hu
    have mv := mobile_of_no_budget zero pos n gv hv
    have no : ¬ (2 ≤ e ∨ A 1 ∨ p ≤ 2) := fun r => sep (mobile_connected zero r gu gv mu mv)
    have ee : e = 1 := by omega
    subst e
    have nz : q ≠ 0 := by
      intro eq
      subst q
      exact sep ((mobile_empty mu gu).join (mobile_empty mv gv).back)
    have bad : ¬ A 1 := fun h => no (.inr (.inl h))
    have pp : p = 3 := by
      apply Classical.byContradiction
      intro ne
      exact n ⟨by omega,0,1,⟨zero,bad,.inl rfl⟩,bad,by omega⟩
    subst p
    exact ⟨rfl,rfl,(four_cut zero).mp ⟨_,_,gu,gv,hu,hv,sep⟩⟩
  · rintro (h | ⟨rfl,rfl,s⟩)
    · exact h.disconnect zero pos
    · exact (four_cut zero).mpr s

/-- A finite minimum of a subset of the naturals. -/
def Least (P : Nat → Prop) (i : Nat) := P i ∧ ∀ j, P j → i ≤ j

/-- A witness ensures a finite minimum at or below it. -/
theorem finite_least {P : Nat → Prop} (h : P i) : ∃ j, Least P j ∧ j ≤ i := by
  obtain ⟨j,lo,t⟩ := lower P i
  exact ⟨j,⟨t (lo i h),lo⟩,lo i h⟩

/-- The two alternatives of Theorem 6.4 expressed with the actual minima.
A missing lower threshold is unattainable. A missing upper threshold imposes
no bound on positive q. -/
def Thresholds (A : Nat → Prop) (p q e : Nat) :=
  (2*e+2 ≤ p ∧ ∃ i k, Least (Iso A) i ∧ Least (fun n => ¬ A n) k ∧
      (e+1)*i+e*k ≤ q) ∨
  (p = 3 ∧ e = 1 ∧ 0 < q ∧ ∀ h, Least (Pair A) h → q < 2*h)

/-- Eliminating minima gives the witness formulation. -/
theorem thresholds_iff :
    Thresholds A p q e ↔ Budget A p q e ∨ (p = 3 ∧ e = 1 ∧ Short A q) := by
  constructor
  · rintro (⟨pbig,i,k,hi,hk,t⟩ | ⟨pp,ee,x,b⟩)
    · exact .inl ⟨pbig,i,k,hi.1,hk.1,t⟩
    · refine .inr ⟨pp,ee,x,?_⟩
      intro t m
      obtain ⟨h,s,l⟩ := finite_least m
      have := b h s
      omega
  · rintro (⟨pbig,i,k,hi,hk,t⟩ | ⟨pp,ee,x,b⟩)
    · obtain ⟨j,u,r⟩ := finite_least hi
      obtain ⟨m,v,s⟩ := finite_least (P := fun n => ¬ A n) hk
      exact .inl ⟨pbig,j,m,u,v,Nat.le_trans (Nat.add_le_add
        (Nat.mul_le_mul_left _ r) (Nat.mul_le_mul_left _ s)) t⟩
    · exact .inr ⟨pp,ee,x,fun n h => b n h.1⟩

/-- The global criterion of Proposition 6.3, including a finite obstruction
for every isolated value. -/
theorem bin_universal (zero : A 0) :
    (∀ p q e, 0 < e → ¬ Disconnected A p q e) ↔ ∀ i, ¬ Iso A i := by
  constructor
  · intro all i h
    exact all 4 (2*i+(i+1)) 1 (by decide)
      (Budget.disconnect ⟨by decide,i,i+1,h,h.2.1,by omega⟩ zero (by decide))
  · intro no p q e pos h
    rcases (bin_criterion zero pos).mp h with ⟨_,i,_,t,_⟩ | ⟨_,_,_,t⟩
    · exact no i t
    · have one : A 1 := Classical.byContradiction fun bad => no 0 ⟨zero,bad,.inl rfl⟩
      have := t 0 ⟨zero,one⟩
      omega

end EqualEnds
