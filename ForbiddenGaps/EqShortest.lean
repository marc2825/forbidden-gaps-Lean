import ForbiddenGaps.EqGradient

/-!
# Shortest slide paths

A path of exactly the sum of the absolute prefix discrepancies exists
if and only if the band and compartment data agree.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- A slide path carrying its exact length. -/
inductive Chain (A : Nat → Prop) : Row → Row → Nat → Prop where
  | stay {u} : Good A u → Chain A u u 0
  | edge {u v} : Good A u → Good A v → Step false u v → Chain A u v 1
  | join {u v w i j} : Chain A u v i → Chain A v w j → Chain A u w (i+j)

/-- Forgetting the number of slides gives a slide path. -/
theorem Chain.path (s : Chain A u v n) : Slides A u v := by
  induction s with
  | stay h => exact .stay h
  | edge h t e => exact .edge h t e
  | join _ _ ih jh => exact ih.join jh

/-- Reversal preserves the length. -/
theorem Chain.back (s : Chain A u v n) : Chain A v u n := by
  induction s with
  | stay h => exact .stay h
  | edge h t e => exact .edge t h e.rev
  | join _ _ ih jh => rw [Nat.add_comm]; exact jh.join ih

/-- A legal descent followed by a solution for a smaller cost yields a
path of the prescribed total length. -/
theorem descend_chain (h : Agree A 0 u v) (s : Descent A 0 u v)
    (b : cost 0 u v ≤ n)
    (ih : ∀ l r, Agree A 0 l r → cost 0 l r < n → Chain A l r (cost 0 l r)) :
    Chain A u v (cost 0 u v) := by
  obtain ⟨w,t,g,e⟩ := s
  have m : Agree A 0 w v := (t.rev.agree g h.ends.1).trans h
  have p := ih w v m (by omega)
  rw [← e,Nat.add_comm]
  exact .join (.edge h.ends.1 g t) p

/-- Construct a shortest slide path by induction on the cost. -/
theorem Agree.shortest (m : Agree A 0 u v) : Chain A u v (cost 0 u v) := by
  suffices s : ∀ n, ∀ l r, Agree A 0 l r → cost 0 l r ≤ n → Chain A l r (cost 0 l r) from
    s _ _ _ m (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l r h b
    have push : ∀ x y, Agree A 0 x y → cost 0 x y < n → Chain A x y (cost 0 x y) :=
      fun x y t k => ih _ k _ _ t (Nat.le_refl _)
    rcases descent h with e | d | d
    · subst r
      rw [cost_self]
      exact .stay h.ends.1
    · exact descend_chain h d b push
    · have eq : cost 0 l r = cost 0 r l := cost_symm 0 l r
      rw [eq] at b ⊢
      exact (descend_chain (by simpa using h.symm : Agree A 0 r l) d b push).back

/-- A path cannot be shorter than the sum of prefix discrepancies. -/
theorem Chain.bound (s : Chain A u v n) (w : Row) : cost 0 u w ≤ n + cost 0 v w := by
  induction s with
  | stay => omega
  | edge _ _ h => have := (h.lipschitz 0 w).1; omega
  | join _ _ ih jh => omega

/-- Exact slide classification, also valid when there are markers.
The count in a marked bin is held fixed as required by the paper. -/
theorem slide_classes : Slides A u v ↔ Agree A 0 u v :=
  ⟨Path.agree,fun h => h.shortest.path⟩

/-- The word version of the slide-class characterization of Section 6. -/
theorem word_slide_classes {U V : Text} :
    Travel A false U V ↔ Agree A 0 (code U) (code V) :=
  travel_code.trans slide_classes

end EqualEnds
