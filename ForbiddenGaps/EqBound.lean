import ForbiddenGaps.EqTrapped

/-!
# Necessary cost of a trapped class

Paper I, Lemma 6.5, forward direction. A finite budget can use only
finite witnesses. The formulation also covers empty sets of thresholds.
-/
namespace EqualEnds
open Bin
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- Condition (i) with finite witnesses for the two thresholds. -/
def Budget (A : Nat → Prop) (p q e : Nat) : Prop :=
  2*e+2 ≤ p ∧ ∃ i k, Iso A i ∧ ¬ A k ∧ (e+1)*i + e*k ≤ q

/-- A finite minimum, or a lower bound above any relevant load. -/
theorem lower (P : Nat → Prop) (q : Nat) :
    ∃ i, (∀ t, P t → i ≤ t) ∧ (i ≤ q → P i) := by
  induction q with
  | zero =>
    by_cases h : P 0
    · exact ⟨0,fun _ _ => Nat.zero_le _,fun _ => h⟩
    exact ⟨1,fun t m => Nat.pos_of_ne_zero fun e => h (e ▸ m),by omega⟩
  | succ q ih =>
    obtain ⟨i,hi,pi⟩ := ih
    by_cases h : i ≤ q
    · exact ⟨i,hi,fun _ => pi h⟩
    by_cases t : P (q+1)
    · exact ⟨q+1,fun j y => by have := hi j y; omega,fun _ => t⟩
    exact ⟨q+2,fun j y => by
      have := hi j y
      have : j ≠ q+1 := fun e => t (e ▸ y)
      omega,by omega⟩

/-- A positive particle count gives two outer bins. -/
theorem bookends (h : flags w = shape (p+1)) :
    ∃ a l b, w = a :: (l ++ [b]) ∧ a.side = true ∧ b.side = true ∧
      flags l = List.replicate p false := by
  obtain ⟨a,t,rfl,ha,ht⟩ := List.map_eq_cons_iff.mp (show w.map Bin.side =
    true :: (List.replicate p false ++ [true]) from h)
  obtain ⟨l,r,rfl,hl,hr⟩ := List.map_eq_append_iff.mp ht
  obtain ⟨b,rfl,hb⟩ := List.map_eq_singleton_iff.mp hr
  exact ⟨a,l,b,rfl,ha,hb,hl⟩

/-- Split a row at its first occupied bin. -/
theorem firstMark (h : 0 < marks w) :
    ∃ l a r, w = l ++ a :: r ∧ marks l = 0 ∧ 0 < a.x := by
  induction w with
  | nil => simp [marks] at h
  | cons b s ih =>
    by_cases x : b.x = 0
    · obtain ⟨l,a,r,rfl,z,m⟩ := ih (by simpa [marks,x] using h)
      exact ⟨b::l,a,r,rfl,by simp [marks,x,z],m⟩
    exact ⟨[],b,s,rfl,rfl,Nat.pos_of_ne_zero x⟩

/-- An isolated bin costs one position and at least the least isolated load. -/
theorem wall_cost (h : ∃ c ∈ l, Iso A c.z) (hi : ∀ t, Iso A t → i ≤ t) :
    1 ≤ l.length ∧ i ≤ load l := by
  obtain ⟨c,m,g⟩ := h
  obtain ⟨s,t,rfl,_⟩ := List.eq_append_cons_of_mem m
  have := hi _ g
  simp only [List.length_append,List.length_cons,load_cat,load]
  omega

/-- Count walls between an unrestricted left endpoint and the right outer
bin. The left endpoint is marked whenever the interior is unoccupied. -/
theorem Trapped.cost (zero : A 0) (hi : ∀ t, Iso A t → i ≤ t)
    (hk : ∀ t, ¬ A t → k ≤ t) (hb : b.side = true)
    (h : Trapped A (a :: (v ++ [b]))) (ha : a.openBin)
    (count : marks v = e) (pos : 0 < a.x ∨ 0 < e) :
    2*e+1 ≤ v.length ∧ (e+1)*i + e*k ≤ load v := by
  induction e generalizing a v with
  | zero =>
    have t := h.wall zero ha (.inl hb) (.inl (pos.resolve_right (by omega)))
    simpa using wall_cost t hi
  | succ e ih =>
    obtain ⟨l,c,r,rfl,ml,x⟩ := firstMark (w := v) (by omega)
    obtain ⟨one,bad,_⟩ := h.single (a := c) (by simp) x
    have ck := hk _ bad
    have left : Trapped A (a :: (l ++ [c])) := by
      apply Trapped.part (l := []) (r := r ++ [b])
      simpa using h
    have right : Trapped A (c :: (r ++ [b])) := by
      apply Trapped.part (l := a :: l) (r := [])
      simpa using h
    obtain ⟨ll,lc⟩ := wall_cost (left.wall zero ha (.inr x) (.inr x)) hi
    have mr : marks r = e := by simp [marks,ml,one] at count; omega
    obtain ⟨rl,rc⟩ := ih right (.inr x) mr (.inl x)
    simp only [List.length_append,List.length_cons,load_cat,load]
    rw [Nat.succ_mul (e+1),Nat.succ_mul e k]
    omega

/-- Every trapped class with at least one marker meets both inequalities. -/
theorem Trapped.budget (h : Trapped A w) (g : Content p q e w)
    (zero : A 0) (pos : 0 < e) : Budget A p q e := by
  obtain ⟨f,l,m⟩ := g
  cases p with
  | zero =>
    obtain ⟨a,rfl,ha⟩ := List.map_eq_singleton_iff.mp (show w.map Bin.side = [true] from f)
    have z := h.outer (a := a) (by simp) ha
    simp [marks,z] at m
    omega
  | succ p =>
    obtain ⟨a,v,b,rfl,ha,hb,hv⟩ := bookends f
    have za := h.outer (a := a) (by simp) ha
    have zb := h.outer (a := b) (by simp) hb
    have len : v.length = p := by simpa [flags] using congrArg List.length hv
    have cnt : marks v = e := by simpa [marks,za,zb] using m
    obtain ⟨i,hi,pi⟩ := lower (Iso A) q
    obtain ⟨k,hk,pk⟩ := lower (fun t => ¬ A t) q
    obtain ⟨ll,lc⟩ := h.cost zero hi hk hb (.inl ha) cnt (.inr pos)
    simp only [load,load_cat] at l
    have li : i ≤ (e+1)*i := Nat.le_mul_of_pos_left i (Nat.succ_pos e)
    have lk := Nat.le_mul_of_pos_left k pos
    exact ⟨by omega,i,k,pi (by omega),pk (by omega),by omega⟩

end EqualEnds
