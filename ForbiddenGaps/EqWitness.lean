import ForbiddenGaps.EqPacked

/-!
# A forbidden occupied gap between two isolated gaps

Full version of Paper I, Proposition 6.7(b). The three gaps occur in
the original word. Finding them requires no preliminary rearrangement.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- Two different inner positions flank a marked inner bin of forbidden
load. Membership in the prefix and suffix records their order. -/
def Flanked (A : Nat → Prop) (w : Row) :=
  ∃ l a r, w = l ++ a :: r ∧ a.side = false ∧ a.x = 1 ∧ ¬ A a.z ∧
    (∃ b ∈ l, Wall A b) ∧ (∃ c ∈ r, Wall A c)

/-- The ordered witnesses can be read directly in a trapped word. -/
theorem Trapped.flanked (h : Trapped A w) (g : Content p q e w)
    (zero : A 0) (pos : 0 < e) : Flanked A w := by
  have big := (h.budget g zero pos).1
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨b,v,c,rfl,hb,hc,_⟩ := bookends g.1
    have y := h.outer (a := b) (by simp) hb
    have z := h.outer (a := c) (by simp) hc
    have t := g.2.2
    simp [marks,y,z] at t
    obtain ⟨l,a,r,rfl,_,x⟩ := firstMark (w := v) (by omega)
    have left : Trapped A (b :: (l ++ [a])) := by
      apply Trapped.part (l := []) (r := r ++ [c])
      simpa using h
    have right : Trapped A (a :: (r ++ [c])) := by
      apply Trapped.part (l := b :: l) (r := [])
      simpa using h
    obtain ⟨u,m,f⟩ := left.barrier zero (.inl hb) (.inr x) (.inr x)
    obtain ⟨v,n,k⟩ := right.barrier zero (.inr x) (.inl hc) (.inl x)
    obtain ⟨one,bad,side⟩ := h.single (a := a) (by simp) x
    exact ⟨b :: l,a,r ++ [c],by simp,side,one,bad,⟨u,by simp [m],f⟩,⟨v,by simp [n],k⟩⟩

/-- Full Proposition 6.7(b). Nonreachability of the prescribed packed
word gives the three inner gaps in their stated order. -/
theorem flanked_word {W : Text} (zero : A 0) (one : A 1) (pos : 0 < e)
    (h : Vertex A p q e W) (n : ¬ Reach A W (packed p q e)) : Flanked A (code W) := by
  obtain ⟨g,t⟩ := packed_ok zero pos p q
  have k : Trapped A (code W) :=
    ⟨(legal_code _).mp h.2,fun m => n (reach_code.mpr (mobile_connected zero (.inr (.inl one))
      (counts_iff.mp h.1) (counts_iff.mp g.1) m t))⟩
  exact k.flanked (counts_iff.mp h.1) zero pos

end EqualEnds
