import ForbiddenGaps.EqLift

/-!
# Paper I, Theorem 6.4, Lemma 6.5 and Proposition 6.6

All statements here quantify over actual words. The graph uses ordinary
counts and swaps of adjacent distinct letters.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

open NeutralWalk.Letter
variable {U V W L R : Text}

/-- An admissible vertex with the specified three letter counts. -/
def Vertex (A : Nat → Prop) (p q e : Nat) (W : Text) := Counts p q e W ∧ Legal A W
/-- Two admissible words of the given content with no admissible path. -/
def Separated (A : Nat → Prop) (p q e : Nat) :=
  ∃ U V, Vertex A p q e U ∧ Vertex A p q e V ∧ ¬ Reach A U V

/-- Disconnectedness passes to and from the bin graph. -/
theorem separated_iff : Separated A p q e ↔ Disconnected A p q e := by
  constructor
  · rintro ⟨U,V,⟨a,b⟩,⟨c,d⟩,no⟩
    exact ⟨_,_,counts_iff.mp a,counts_iff.mp c,(legal_code _).mp b,
      (legal_code _).mp d,fun s => no (reach_code.mpr s)⟩
  · rintro ⟨u,v,g,h,t,m,no⟩
    refine ⟨_,_,realize g t,realize h m,?_⟩
    rw [reach_code,decode g.1,decode h.1]
    exact no

/-- Theorem 6.4. Exact disconnection criterion, with all three thresholds
expressed as minima and the empty sets interpreted as infinity. -/
theorem exact_connectivity (zero : A 0) (pos : 0 < e) :
    Separated A p q e ↔ Thresholds A p q e :=
  separated_iff.trans ((bin_criterion zero pos).trans thresholds_iff.symm)

/-- Lemma 6.5. Trapped slide classes exist exactly at the first threshold. -/
theorem trapped_classes (zero : A 0) (pos : 0 < e) :
    (∃ W, Counts p q e W ∧ WordTrap A W) ↔ Budget A p q e := by
  rw [← trapped_iff zero pos]
  constructor
  · rintro ⟨U,g,t⟩
    exact ⟨_,counts_iff.mp g,trap_code.mp t⟩
  · rintro ⟨w,g,t⟩
    exact ⟨_,(realize g t.1).1,trap_code.mpr (by rw [decode g.1]; exact t)⟩

/-- A nontrapped legal word is mobile. -/
theorem movable (h : Legal A W) (n : ¬ WordTrap A W) : Mobile A (code W) :=
  Classical.byContradiction fun no => n (trap_code.mpr ⟨(legal_code _).mp h,no⟩)

/-- A trapped word stays in its slide class under any full word path. -/
theorem WordTrap.closed (h : WordTrap A U) (s : Reach A U V) :
    Travel A false U V ∧ WordTrap A V := by
  have t := trap_code.mp h
  have u := t.onlySlides (reach_code.mp s)
  exact ⟨travel_code.mpr u,trap_code.mpr (t.along u)⟩

/-- Proposition 6.6, first part. Any two vertices outside trapped classes
are connected in the three stated regimes. -/
theorem mobile_words (zero : A 0) (reg : 2 ≤ e ∨ A 1 ∨ p ≤ 2)
    (g : Vertex A p q e U) (h : Vertex A p q e V)
    (u : ¬ WordTrap A U) (v : ¬ WordTrap A V) : Reach A U V :=
  reach_code.mpr (mobile_connected zero reg (counts_iff.mp g.1) (counts_iff.mp h.1)
    (movable g.2 u) (movable h.2 v))

/-- Proposition 6.6, second part. The line coordinate is exactly z₀ + z₁. -/
theorem four_words (zero : A 0) (g : Vertex A 3 q 1 U) (h : Vertex A 3 q 1 V) :
    Reach A U V ↔ Line A q (left (code U)) (left (code V)) :=
  reach_code.trans (four_iff zero ⟨counts_iff.mp g.1,(legal_code _).mp g.2⟩
    ⟨counts_iff.mp h.1,(legal_code _).mp h.2⟩)

/-- The deleted edge condition of Proposition 6.6 in terms of the least
pair. Both inequalities are automatic if there is no pair. -/
theorem deleted (h : i < q) :
    ¬ Gate A q i ↔ ∀ n, Least (Pair A) n → i+1 ≤ n ∧ q-(i+1) < n := by
  constructor
  · intro no n t
    have bad : ¬ (n ≤ i ∨ i+1+n ≤ q) := fun z => no ⟨n,t.1,z⟩
    omega
  · rintro t ⟨k,y,z⟩
    obtain ⟨n,a,b⟩ := finite_least y
    have := t n a
    omega

/-- Proposition 6.3(a) and its converse, over all finite contents. -/
theorem universal (zero : A 0) :
    (∀ p q e, 0 < e → ¬ Separated A p q e) ↔ ∀ i, ¬ Iso A i := by
  simp only [separated_iff]
  exact bin_universal zero

/-- Proposition 6.3(b). The stated words of content (3,1,1) are
admissible and lie in different components. -/
theorem five_letters (zero : A 0) (bad : ¬ A 1) :
    Vertex A 3 1 1 [dot,dot,dot,o,x] ∧ Vertex A 3 1 1 [o,x,dot,dot,dot] ∧
    ¬ Reach A [dot,dot,dot,o,x] [o,x,dot,dot,dot] := by
  have g : Vertex A 3 1 1 [dot,dot,dot,o,x] := by
    refine ⟨by unfold Counts; decide,(legal_code _).mpr ?_⟩
    simp [code,first,rest,ok,openBin,up,mark,inn,out,zero]
  have t : Vertex A 3 1 1 [o,x,dot,dot,dot] := by
    refine ⟨by unfold Counts; decide,(legal_code _).mpr ?_⟩
    simp [code,first,rest,ok,openBin,inn,out,zero]
  have s : Short A 1 := by
    refine ⟨by decide,fun n pair => ?_⟩
    have : n ≠ 0 := by intro e; subst n; exact bad pair.2
    omega
  exact ⟨g,t,fun p => s.cut ((four_words zero g t).mp p)⟩

end EqualEnds
