import ForbiddenGaps.EqShuffle

/-!
# Exact correspondence of the two graphs

A bin transfer lifts to one exchange across the particle, preceded and
followed only by vacancy-marker exchanges. The proof treats slide paths
and full paths uniformly.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

open NeutralWalk.Letter
variable {U V W L R : Text}

/-- Lift one raw transfer, with within-bin shuffles at both ends. -/
theorem Step.words (s : Step f u v) :
    ∃ U V, Shuffle (render u) U ∧ Swap f U V ∧ Shuffle (render v) V := by
  induction s with
  | rev _ ih =>
    obtain ⟨U,V,g,t,h⟩ := ih
    exact ⟨V,U,h,t.back,g⟩
  | water l a b r =>
    rw [render_pair,render_pair]
    let L := start l ++ chunk a
    let R := chunk b ++ finish r
    refine ⟨L ++ dot :: o :: R,L ++ o :: dot :: R,?_,
      ⟨L,R,dot,o,by simp [dot],.inr (.inr rfl),rfl,rfl⟩,?_⟩
    · have e : chunk b.up = o :: chunk b := by simp [chunk,up,List.replicate_succ]
      simp [e,L,R,Shuffle.stay]
    · simpa [L,R] using (vacancyLast a).frame (start l) (dot :: R)
  | token l a b r yes =>
    rw [render_pair,render_pair]
    let L := start l ++ chunk a
    let R := chunk b ++ finish r
    refine ⟨L ++ dot :: x :: R,L ++ x :: dot :: R,?_,
      ⟨L,R,dot,x,by simp [dot],.inl yes,rfl,rfl⟩,?_⟩
    · simpa [L,R] using (markerFirst b (finish r)).pre (L ++ [dot])
    · simp [L,R,markerLast,Shuffle.stay]

/-- Lift each bin path to one on canonical representatives. -/
theorem Path.lift (s : Path A f u v) (hu : flags u = shape p) :
    Travel A f (render u) (render v) := by
  induction s with
  | stay g =>
    exact .stay ((legal_code _).mpr (by rw [decode hu]; exact g))
  | edge g h s =>
    have hv := s.stats.1.symm.trans hu
    have a := (legal_code (A := A) _).mpr (by rw [decode hu]; exact g :
      Good A (code (render _)))
    have b := (legal_code (A := A) _).mpr (by rw [decode hv]; exact h :
      Good A (code (render _)))
    obtain ⟨U,V,x,t,y⟩ := s.words
    exact .join (x.travel a) (.join (.edge (x.legal a) (y.legal b) t) (y.travel b).back)
  | join s _ ih jh => exact .join (ih hu) (jh (s.stats.1.symm.trans hu))

/-- Word paths and bin paths are equivalent, even with all marker
transfers disabled. No additional hypothesis of legality is needed. -/
theorem travel_code : Travel A f U V ↔ Path A f (code U) (code V) := by
  refine ⟨Travel.project,fun h => ?_⟩
  have g := (legal_code _).mpr h.ends.1
  have t := (legal_code _).mpr h.ends.2
  exact .join ((sortBins U).travel g)
    (.join (h.lift (code_stats U).1) ((sortBins V).travel t).back)

/-- Exact quotient of the original word graph of admissible exchanges. -/
theorem reach_code : Reach A U V ↔ Route A (code U) (code V) :=
  travel_iff.symm.trans travel_code

/-- A slide class of actual words in which no word has a removable
marker. A marker is removable precisely if its bin after removal is legal. -/
def WordTrap (A : Nat → Prop) (U : Text) :=
  Legal A U ∧ ¬ ∃ V, Travel A false U V ∧ Free A (code V)

/-- The slide-class definition of trapping passes through the encoding
in both directions. -/
theorem trap_code : WordTrap A U ↔ Trapped A (code U) := by
  rw [WordTrap,legal_code]
  constructor
  · rintro ⟨g,no⟩
    refine ⟨g,?_⟩
    rintro ⟨v,s,m⟩
    have f := s.stats.1.symm.trans (code_stats U).1
    exact no ⟨render v,travel_code.mpr (by rw [decode f]; exact s),by rw [decode f]; exact m⟩
  · rintro ⟨g,no⟩
    refine ⟨g,?_⟩
    rintro ⟨V,s,m⟩
    exact no ⟨_,s.project,m⟩

end EqualEnds
