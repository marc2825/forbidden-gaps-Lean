import ForbiddenGaps.EqPocket

/-!
# Bands and compartment sums in the bin graph

A signed incoming discrepancy keeps track of the difference of the
two prefix loads. Requiring it to vanish at every rigid bin and at the
end is the compartment-sum condition. No assumption on A is used.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

variable {d₀ d₁ : Int}

/-- The flags and marker counts agree and every intermediate load is legal. -/
def Band (A : Nat → Prop) (a b : Bin) := a.side = b.side ∧ a.x = b.x ∧
  ∀ n, min a.z b.z ≤ n → n ≤ max a.z b.z → ok A (a.put n)

/-- Match the bands and require zero cumulative discrepancy before every
rigid position and at the end. The initial discrepancy is zero on full rows. -/
def Agree (A : Nat → Prop) : Int → Row → Row → Prop
  | t, [], [] => t = 0
  | t, a :: u, b :: v =>
      Band A a b ∧ (¬ Loose A a → t = 0) ∧ Agree A (t+a.z-b.z) u v
  | _, _, _ => False

/-- Sum of absolute prefix discrepancies. The last summand is zero on
equal-content rows. -/
def cost : Int → Row → Row → Nat
  | t, a :: u, b :: v => (t+a.z-b.z).natAbs + cost (t+a.z-b.z) u v
  | _, _, _ => 0

/-- Corresponding bins have the same admissibility test at every load. -/
theorem Band.put_eq (h : Band A a b) (k : Nat) : a.put k = b.put k := by
  simp [put,h.1,h.2.1]

/-- Both endpoints of a band are legal. -/
theorem Band.ends (h : Band A a b) : ok A a ∧ ok A b := by
  have k := h.2.2 b.z (by omega) (by omega)
  rw [h.put_eq] at k
  exact ⟨h.2.2 a.z (by omega) (by omega),k⟩

/-- A legal bin belongs to its own band. -/
theorem Band.self (h : ok A a) : Band A a a :=
  ⟨rfl,rfl,fun n l r => by rw [show n = a.z by omega]; exact h⟩

/-- An adjacent legal load belongs to the same band. -/
theorem Band.neighbor (h : ok A a) (g : ok A a.up) : Band A a a.up := by
  refine ⟨rfl,rfl,fun n l r => ?_⟩
  simp only [up] at l r
  rcases (show n = a.z ∨ n = a.z+1 by omega) with rfl | rfl
  · exact h
  · exact g

/-- Reversing a band comparison preserves the interval test. -/
theorem Band.symm (h : Band A a b) : Band A b a := by
  refine ⟨h.1.symm,h.2.1.symm,fun n l r => ?_⟩
  rw [← h.put_eq]
  exact h.2.2 _ (by omega) (by omega)

/-- Overlapping intervals form one band. -/
theorem Band.trans (h : Band A a b) (g : Band A b c) : Band A a c := by
  refine ⟨h.1.trans g.1,h.2.1.trans g.2.1,fun n l r => ?_⟩
  by_cases t : min a.z b.z ≤ n ∧ n ≤ max a.z b.z
  · exact h.2.2 n t.1 t.2
  rw [h.put_eq]
  exact g.2.2 n (by omega) (by omega)

/-- A bin below its target can accept one unit. -/
theorem Band.increase (h : Band A a b) (t : a.z < b.z) : ok A a.up :=
  h.2.2 (a.z+1) (by omega) (by omega)

/-- A bin above its target can give one unit. -/
theorem Band.decrease (h : Band A a b) (t : b.z < a.z) :
    ∃ c, a = c.up ∧ ok A c := by
  refine ⟨a.put (a.z-1),?_,h.2.2 _ (by omega) (by omega)⟩
  cases a
  simp [up,put] at *
  omega

/-- A rigid bin cannot differ from a second bin in the same band. -/
theorem Band.fixed (h : Band A a b) (g : ¬ Loose A a) : a = b := by
  have e : a.z = b.z := by
    rcases Nat.lt_trichotomy a.z b.z with t | t | t
    · exact False.elim (g (.inl (h.increase t)))
    · exact t
    · exact False.elim (g (.inr (h.decrease t)))
  have k := h.put_eq a.z
  exact k.trans (congrArg b.put e)

/-- Matching rows are legal at both ends. -/
theorem Agree.ends (h : Agree A d₀ u v) : Good A u ∧ Good A v := by
  induction u generalizing v d₀ with
  | nil => cases v <;> simp_all [Agree]
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      rw [Agree] at h
      obtain ⟨x,y⟩ := ih h.2.2
      exact ⟨good_cons.mpr ⟨h.1.ends.1,x⟩,good_cons.mpr ⟨h.1.ends.2,y⟩⟩

/-- Reachability invariants for the trivial path. -/
theorem Agree.self (h : Good A u) : Agree A 0 u u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨x,y⟩ := good_cons.mp h
    rw [Agree,show (0 : Int)+a.z-a.z = 0 by omega]
    exact ⟨.self x,fun _ => rfl,ih y⟩

/-- Agreement is symmetric after reversing the signed discrepancy. -/
theorem Agree.symm (h : Agree A d₀ u v) : Agree A (-d₀) v u := by
  induction u generalizing v d₀ with
  | nil => cases v <;> simp_all [Agree]
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      rw [Agree] at h ⊢
      rw [show -d₀ + b.z - a.z = -(d₀ + a.z - b.z) by omega]
      refine ⟨h.1.symm,fun n => ?_,ih h.2.2⟩
      have e := h.1.symm.fixed n
      subst b
      rw [h.2.1 n,Int.neg_zero]

/-- Agreement composes by addition of discrepancies. -/
theorem Agree.trans (h : Agree A d₀ u v) (k : Agree A d₁ v w) :
    Agree A (d₀+d₁) u w := by
  induction u generalizing v w d₀ d₁ with
  | nil => cases v <;> cases w <;> simp_all [Agree]
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      cases w with
      | nil => contradiction
      | cons c w =>
        rw [Agree] at h k ⊢
        rw [show d₀+d₁+a.z-c.z = (d₀+a.z-b.z)+(d₁+b.z-c.z) by omega]
        refine ⟨h.1.trans k.1,fun n => ?_,ih h.2.2 k.2.2⟩
        have e := h.1.fixed n
        subst b
        rw [h.2.1 n,k.2.1 n]
        rfl

end EqualEnds
