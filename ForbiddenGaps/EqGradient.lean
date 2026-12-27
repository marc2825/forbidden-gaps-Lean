import ForbiddenGaps.EqBands

/-!
# A descent step for the prefix discrepancy

A bin unable to receive propagates a positive incoming surplus to the
right. The search cannot hit a rigid bin or the end of the row.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

variable {d₀ d₁ : Int}

/-- The sum is symmetric upon reversing the signed discrepancy. -/
theorem cost_symm (t : Int) (u v : Row) : cost t u v = cost (-t) v u := by
  induction u generalizing v t with
  | nil => cases v <;> rfl
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      rw [cost,cost,ih,show -t+b.z-a.z = -(t+a.z-b.z) by omega,Int.natAbs_neg]

/-- The discrepancy vanishes on the diagonal. -/
theorem cost_self (u : Row) : cost 0 u u = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [cost,show (0 : Int)+a.z-a.z = 0 by omega,ih]; rfl

/-- Putting identical legal bins on the left preserves agreement. -/
theorem Agree.keep (s : Agree A 0 u v) (h : ok A a) : Agree A 0 (a :: u) (a :: v) := by
  rw [Agree,show (0 : Int)+a.z-a.z = 0 by omega]
  exact ⟨.self h,fun _ => rfl,s⟩

/-- One legal slide preserves the band and compartment invariants. -/
theorem Step.agree (h : Step false u v) (g : Good A u) (k : Good A v) : Agree A 0 u v := by
  induction h with
  | rev _ ih => simpa using (ih k g).symm
  | token _ _ _ _ h => contradiction
  | water l a b r =>
    induction l with
    | cons c l ih =>
      exact (ih (good_cons.mp g).2 (good_cons.mp k).2).keep (good_cons.mp g).1
    | nil =>
      simp only [List.nil_append,good_cons] at g k
      simp only [List.nil_append,Agree]
      refine ⟨Band.neighbor g.1 k.1,fun _ => trivial,(Band.neighbor k.2.1 g.2.1).symm,
        fun n => False.elim (n (.inr ⟨b,rfl,k.2.1⟩)),?_⟩
      rw [show (0 : Int)+a.z-a.up.z+b.up.z-b.z = 0 by simp [up]; omega]
      exact Agree.self g.2.2

/-- Every slide path preserves agreement. -/
theorem Path.agree (s : Slides A u v) : Agree A 0 u v := by
  induction s with
  | stay g => exact .self g
  | edge a b h => exact h.agree a b
  | join _ _ ih jh => exact ih.trans jh

/-- A slide changes just one prefix discrepancy by one. In particular
the cost to any fixed target changes by at most one. -/
theorem Step.lipschitz (h : Step false u v) (t : Int) (w : Row) :
    cost t u w ≤ cost t v w+1 ∧ cost t v w ≤ cost t u w+1 := by
  induction h generalizing t w with
  | rev _ ih => exact (ih t w).symm
  | token _ _ _ _ h => contradiction
  | water l a b r =>
    induction l generalizing t w with
    | cons c l ih =>
      cases w with
      | nil => simp [cost]
      | cons d w =>
        have := ih (t+c.z-d.z) w
        rw [List.cons_append,List.cons_append,cost,cost]
        omega
    | nil =>
      cases w with
      | nil => simp [cost]
      | cons c w =>
        cases w with
        | nil => simp only [List.nil_append,cost,up]; omega
        | cons d w =>
          simp only [List.nil_append,cost]
          rw [show t+a.z-c.z+b.up.z-d.z = t+a.up.z-c.z+b.z-d.z by simp [up]; omega]
          simp only [up]
          omega

/-- A legal step on the first row that reduces the cost by exactly one. -/
def Descent (A : Nat → Prop) (t : Int) (u v : Row) :=
  ∃ w, Step false u w ∧ Good A w ∧ cost t w v + 1 = cost t u v

/-- A descent in the tail can be carried out under the current head bin. -/
theorem Descent.keep (s : Descent A (d₀+a.z-b.z) u v) (g : ok A a) :
    Descent A d₀ (a :: u) (b :: v) := by
  obtain ⟨w,h,t,k⟩ := s
  refine ⟨a :: w,?_,good_cons.mpr ⟨g,t⟩,?_⟩
  · simpa using h.frame [a] []
  · rw [cost,cost, Nat.add_assoc,k]

/-- Find a rightward descent by following a positive surplus until a bin
can accept a unit. -/
theorem seek (m : Agree A d₀ (a :: u) (b :: v)) (sur : 0 < d₀+a.z-b.z)
    (down : ∃ y, a = y.up ∧ ok A y) : Descent A d₀ (a :: u) (b :: v) := by
  induction u generalizing v a b d₀ with
  | nil =>
    cases v <;> simp [Agree] at m <;> omega
  | cons c u ih =>
    cases v with
    | nil => simp [Agree] at m
    | cons d v =>
      rw [Agree] at m
      have rest := m.2.2
      rw [Agree] at rest
      by_cases can : ok A c.up
      · obtain ⟨y,rfl,hy⟩ := down
        have gu := (good_cons.mp m.2.2.ends.1).2
        refine ⟨y :: c.up :: u,.rev (.water [] y c u),by simp [hy,can,gu],?_⟩
        simp only [cost]
        rw [show d₀+y.z-b.z+c.up.z-d.z = d₀+y.up.z-b.z+c.z-d.z by simp [up]; omega]
        simp only [up] at sur ⊢
        omega
      · have loose : Loose A c := Classical.byContradiction fun n =>
          (Int.ne_of_gt sur) (rest.2.1 n)
        have ge : d.z ≤ c.z := Nat.le_of_not_gt fun t => can (rest.1.increase t)
        exact (ih m.2.2 (by omega) (loose.resolve_left can)).keep m.1.ends.1

/-- Unless the rows coincide, one of the two rows admits a descent. -/
theorem descent (m : Agree A 0 u v) :
    u = v ∨ Descent A 0 u v ∨ Descent A 0 v u := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [Agree]
  | cons a u ih =>
    cases v with
    | nil => simp [Agree] at m
    | cons b v =>
      have h := m
      rw [Agree] at h
      rcases Nat.lt_trichotomy a.z b.z with t | t | t
      · exact .inr (.inr (seek (by simpa using m.symm : Agree A 0 (b :: v) (a :: u))
          (by omega) (h.1.symm.decrease t)))
      · have eq : a = b := (h.1.put_eq a.z).trans (congrArg b.put t)
        subst b
        have z : (0 : Int)+a.z-a.z = 0 := by omega
        rw [z] at h
        rcases ih h.2.2 with e | s | s
        · exact .inl (by rw [e])
        · exact .inr (.inl (Descent.keep (by rw [z]; exact s) h.1.ends.1))
        · exact .inr (.inr (Descent.keep (by rw [z]; exact s) h.1.ends.1))
      · exact .inr (.inl (seek m (by omega) (h.1.decrease t)))

end EqualEnds
