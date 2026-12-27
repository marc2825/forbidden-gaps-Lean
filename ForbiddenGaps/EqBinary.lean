import ForbiddenGaps.EqShortest

/-!
# Binary words and isometry

Paper I, Proposition 6.2. Setting the marker count to zero gives the
binary alphabet. Each transfer now lifts to exactly one exchange.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

open NeutralWalk.Letter
variable {U V W L R : Text}

/-- A word path with its actual number of adjacent transpositions. -/
inductive Length (A : Nat → Prop) : Text → Text → Nat → Prop where
  | stay {U} : Legal A U → Length A U U 0
  | edge {U V} : Legal A U → Legal A V → Swap true U V → Length A U V 1
  | join {U V W i j} : Length A U V i → Length A V W j → Length A U W (i+j)

/-- Forget the length of an admissible path. -/
theorem Length.path (s : Length A U V n) : Reach A U V := by
  apply travel_iff.mp
  induction s with
  | stay g => exact .stay g
  | edge a b h => exact .edge a b h
  | join _ _ ih jh => exact ih.join jh

/-- An admissible path also occurs in the unrestricted graph. -/
theorem Length.unrestricted (s : Length A U V n) : Length (fun _ => True) U V n := by
  have g (T : Text) : Legal (fun _ => True) T := fun _ _ _ _ _ => trivial
  induction s with
  | stay => exact .stay (g _)
  | edge _ _ e => exact .edge (g _) (g _) e
  | join _ _ ih jh => exact ih.join jh

/-- The marker count is read exactly by the encoding. -/
theorem marker_count (W : Text) : marks (code W) = W.count x := (code_stats W).2.2

/-- A shuffle of a binary word does nothing. -/
theorem Shuffle.binary (s : Shuffle U V) (h : U.count x = 0) : U = V := by
  induction s with
  | stay => rfl
  | flip l r => simp [List.count_append] at h
  | back s ih =>
    have z := s.code_eq
    exact (ih (by rw [← marker_count,z,marker_count,h])).symm
  | join _ _ ih jh =>
    have eq := ih h
    exact eq.trans (jh (eq ▸ h))

/-- On binary words the encoding followed by rendering is literally the
identity, since each bin has only one order. -/
theorem binary_render (h : U.count x = 0) : U = render (code U) :=
  (sortBins U).binary h

/-- An admissible transfer with no markers lifts to exactly one swap. -/
theorem binary_swap (s : Step false u v) (g : Good A u) (h : Good A v)
    (f : flags u = shape p) (x0 : marks u = 0) :
    Length A (render u) (render v) 1 := by
  have t := s.stats.1.symm.trans f
  obtain ⟨U,V,a,b,c⟩ := s.words
  have z := a.binary (by rw [← marker_count,decode f,x0])
  have y := c.binary (by rw [← marker_count,decode t,← s.stats.2.2,x0])
  subst U V
  obtain ⟨l,r,i,j,ne,_,e⟩ := b
  exact .edge ((legal_code _).mpr (by rw [decode f]; exact g))
    ((legal_code _).mpr (by rw [decode t]; exact h)) ⟨l,r,i,j,ne,.inl rfl,e⟩

/-- Binary paths lift with their precise length unchanged. -/
theorem Chain.binary (s : Chain A u v n) (f : flags u = shape p) (z : marks u = 0) :
    Length A (render u) (render v) n := by
  induction s with
  | stay g => exact .stay ((legal_code _).mpr (by rw [decode f]; exact g))
  | edge g h t => exact binary_swap t g h f z
  | join s _ ih jh =>
    have e := s.path.stats
    exact (ih f z).join (jh (e.1.symm.trans f) (e.2.2.symm.trans z))

/-- On marker-free words every exchange is a slide. The matching
condition uses all inner gaps, with both outer gaps unrestricted. -/
theorem binary_iff (z : U.count x = 0) :
    Reach A U V ↔ Agree A 0 (code U) (code V) := by
  rw [reach_code]
  constructor
  · intro h
    exact ((noMarkers h.ends.1 ((marker_count U).trans z)).onlySlides h).agree
  · exact fun h => h.shortest.path.full

/-- Even if all restrictions are dropped, each swap can close at most one
unit of the prefix discrepancy. -/
theorem Length.lower (s : Length A U V n) (z : U.count x = 0) (r : Row) :
    cost 0 (code U) r ≤ n + cost 0 (code V) r := by
  induction s with
  | stay => omega
  | edge g h s =>
    rcases s.project with e | t
    · rw [e]; omega
    have a := (legal_code _).mp g
    have b := (legal_code _).mp h
    have locked := noMarkers a ((marker_count _).trans z)
    have step := (t.or_free a b).resolve_right fun f => locked.lock f.1
    have := (step.lipschitz 0 r).1
    omega
  | join s _ ih jh =>
    have h := ih z
    have t := jh (((s.path.perm.count_eq x).symm).trans z)
    omega

/-- Proposition 6.2, isometry. The same length is achieved in the induced
and unrestricted graphs and is minimal in both. -/
theorem binary_isometry (z : U.count x = 0) (h : Reach A U V) :
    let d := cost 0 (code U) (code V)
    Length A U V d ∧ Length (fun _ => True) U V d ∧
    (∀ n, Length A U V n → d ≤ n) ∧ ∀ n, Length (fun _ => True) U V n → d ≤ n := by
  have y := (h.perm.count_eq x).symm.trans z
  have s := ((binary_iff z).mp h).shortest.binary (code_stats U).1 ((marker_count U).trans z)
  rw [← binary_render z,← binary_render y] at s
  have low {B : Nat → Prop} (n : Nat) (g : Length B U V n) :
      cost 0 (code U) (code V) ≤ n := by
    simpa only [cost_self,Nat.add_zero] using g.lower z (code V)
  exact ⟨s,s.unrestricted,low,low⟩

end EqualEnds
