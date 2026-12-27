import ForbiddenGaps.WalkTheorem
import ForbiddenGaps.Words

/-!
# Agreement with the common graph in both manuscripts

The self-contained proof of Theorem 5.1 uses only Lean's standard library.
Here we identify its legal paths with the project's original Mathlib-based
reachability relation and restate both parts using that relation.
-/
namespace NeutralWalk
universe u
variable {P : Type u}
open Letter
variable {C : Arcs P} {A : Rule P} {v w : Word P}

/-- The two definitions describe exactly the same distinct adjacent swaps. -/
theorem swap_iff : Exchange v w ↔ Words.Swap v w := by
  rw [exchange_iff]
  constructor
  · rintro ⟨a,b,s,t,ne,rfl,rfl⟩
    exact .mk a b s t ne
  · rintro ⟨a,b,s,t,ne⟩
    exact ⟨a,b,s,t,ne,rfl,rfl⟩

/-- Every constructed path is a path in the induced graph of Words. -/
theorem Path.reach (h : Path C A v w) : Words.Reach (Legal C A) v w := by
  induction h with
  | stay => exact .refl
  | edge a b e => exact Words.Reach.single ⟨a,b,swap_iff.mp e⟩
  | join _ _ ih jh => exact Words.Reach.trans ih jh

/-- The path definitions agree on legal initial vertices. This hypothesis
is needed for the case of the empty path in Words.Reach. -/
theorem path_iff (hv : Legal C A v) : Path C A v w ↔ Words.Reach (Legal C A) v w := by
  refine ⟨Path.reach,?_⟩
  intro h
  induction h with
  | refl => exact .stay hv
  | tail _ e ih => exact .join ih (.edge e.1 e.2.1 (swap_iff.mpr e.2.2))

/-- The universal condition of Paper I, Theorem 5.1, stated in the
common graph with permutation equality for content. -/
theorem reach_criterion (C : Arcs P) :
    (∀ A : Rule P, Zero C A → ∀ v w, x ∈ v → v.Perm w →
      Legal C A v → Legal C A w → Words.Reach (Legal C A) v w) ↔ ¬ Three C := by
  rw [← (theorem_5_1 C).1]
  exact ⟨fun h A z v w m p a b => (path_iff a).mpr (h A z v w m p a b),
    fun h A z v w m p a b => (h A z v w m p a b).reach⟩

/-- The same explicit obstruction for every positive marker count,
using the common graph's reachability relation. -/
theorem reach_obstruction (c : Three C) (e : Nat) (he : 1 ≤ e) :
    ∃ v w, markers v = e ∧ markers w = e ∧ v.Perm w ∧ Legal C barrier v ∧
      Legal C barrier w ∧ ¬ Words.Reach (Legal C barrier) v w := by
  obtain ⟨v,w,n,m,p,h,k,notPath⟩ := obstruction c e he
  exact ⟨v,w,n,m,p,h,k,fun z => notPath ((path_iff h).mpr z)⟩

/-- The hypercube description also gives the exact component of this
word in the project's original reachability relation. -/
theorem reach_component {d : Quad P} (f : Follows C d) (l : List Bool) (w : Word P) :
    Words.Reach (Legal C barrier) (train d l) w ↔
      ∃ m : List Bool, m.length = l.length ∧ w = train d m := by
  rw [← path_iff (train_legal C d l),component f]

end NeutralWalk
