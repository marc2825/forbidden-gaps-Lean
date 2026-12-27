import ForbiddenGaps.WalkSweep
import ForbiddenGaps.WalkComponent

/-!
# Paper I, Theorem 5.1, the neutral-letter criterion

The quantifiers range over arbitrary pair-dependent allowed sets and
every finite content containing a marker. We also prove the criterion
separately for every prescribed positive number of markers.
-/
namespace NeutralWalk
universe u
variable {P : Type u}
open Letter
variable {C : Arcs P} {A : Rule P} {a b v w : Word P}

/-- The contents are equal exactly when the multiplicity of each
letter agrees, including the vacancy and the neutral letter. -/
theorem content_iff [DecidableEq P] :
    v.Perm w ↔ ∀ t : Letter P, v.count t = w.count t := List.perm_iff_count

/-- A word has the same content as one with all vacancies first,
all markers last and only particles between them. -/
theorem gather (w : Word P) : ∃ (n : Nat) (u : Word P) (e : Nat),
    o ∉ u ∧ x ∉ u ∧ w.Perm (holes n ++ (u ++ List.replicate e x)) := by
  induction w with
  | nil => exact ⟨0,[],0,by simp,by simp,.refl _⟩
  | cons t w ih =>
    obtain ⟨n,u,e,no,nx,perm⟩ := ih
    cases t with
    | atom p =>
      exact ⟨n,atom p :: u,e,by simp [no],by simp [nx],
        (List.Perm.cons _ perm).trans List.perm_middle.symm⟩
    | o =>
      exact ⟨n+1,u,e,no,nx,by simpa [holes,List.replicate_succ] using List.Perm.cons o perm⟩
    | x =>
      have move : (x :: w).Perm (w ++ [x]) := List.perm_append_comm (l₁ := [x])
      have step := move.trans (perm.append_right [x])
      exact ⟨n,u,e+1,no,nx,by simpa [List.replicate_succ'] using step⟩

/-- Every content has at least one vertex when zero is allowed. This
precludes vacuity in the pairwise formulation of connectivity. -/
theorem nonempty_content (z : Zero C A) (w : Word P) : ∃ v, w.Perm v ∧ Legal C A v := by
  obtain ⟨n,u,e,no,_,perm⟩ := gather w
  exact ⟨_,perm,add_left n (packed z (by simp [no]))⟩

/-- The marker statistic is positive precisely for words containing x. -/
theorem positive : 0 < markers w ↔ x ∈ w := by
  rw [markers,List.countP_pos_iff]
  constructor
  · rintro ⟨t,m,e⟩
    cases t <;> simp_all [isX]
  · exact fun h => ⟨x,h,rfl⟩

/-- The fixed-content graph fails to be connected for at least one
content with exactly e markers. The paths themselves preserve content. -/
def DisconnectedAt (C : Arcs P) (A : Rule P) (e : Nat) : Prop :=
  ∃ v w, markers v = e ∧ markers w = e ∧ v.Perm w ∧ Legal C A v ∧ Legal C A w ∧
    ¬ Path C A v w

/-- The packed representative starts with a vacancy, so it cannot belong
to the component of a nonempty train. -/
theorem separated {d : Quad P} (f : Follows C d) (i : Bool) (l : List Bool) :
    ∃ w, (train d (i :: l)).Perm w ∧ Legal C barrier w ∧
      ¬ Path C barrier (train d (i :: l)) w := by
  obtain ⟨n,u,e,no,_,perm⟩ := gather (train d (i :: l))
  have om : o ∈ train d (i :: l) := by simp [train,block]
  have pos : n ≠ 0 := by
    intro hn
    subst n
    have m := perm.mem_iff.mp om
    simp [holes,no] at m
  refine ⟨_,perm,add_left n (packed (barrier_zero C) (by simp [no])),?_⟩
  intro path
  obtain ⟨m,_,eq⟩ := (component f _ _).mp path
  cases n with
  | zero => contradiction
  | succ k => cases m <;> simp [holes,List.replicate_succ,train,block] at eq

/-- The final assertion of Theorem 5.1. For every positive marker count
the single rule excluding one and three yields a disconnected content. -/
theorem obstruction (c : Three C) (e : Nat) (he : 1 ≤ e) :
    DisconnectedAt C barrier e := by
  obtain ⟨p,q,r,s,f,g,h⟩ := c
  let d : Quad P := ⟨p,q,r,s⟩
  have follows : Follows C d := ⟨f,g,h⟩
  cases e with
  | zero => contradiction
  | succ k =>
    let l := List.replicate k false
    obtain ⟨w,perm,ok,no⟩ := separated follows false l
    have count : markers (train d (false :: l)) = k + 1 := by simp [train_count,l]
    exact ⟨_,w,count,(perm.countP_eq isX).symm.trans count,perm,train_legal _ _ _,ok,no⟩

/-- Universal connectivity for an arbitrary fixed positive number of
markers. Permutation equality is equality of content. -/
def UniversalAt (C : Arcs P) (e : Nat) : Prop :=
  ∀ A : Rule P, Zero C A → ∀ v w, markers v = e → v.Perm w →
    Legal C A v → Legal C A w → Path C A v w

/-- The no-walk criterion holds separately at every positive marker count. -/
theorem criterion_at (C : Arcs P) (e : Nat) (he : 1 ≤ e) :
    UniversalAt C e ↔ ¬ Three C := by
  constructor
  · intro un c
    obtain ⟨v,w,n,_,p,h,k,notPath⟩ := obstruction c e he
    exact notPath (un barrier (barrier_zero C) v w n p h k)
  · intro h A z v w n p hv hw
    exact connected z h hv hw p (positive.mp (n.symm ▸ he))

/-- Property (i) in Paper I, Theorem 5.1. The contact assumption
is imposed only on arcs of C. -/
def Universal (C : Arcs P) : Prop :=
  ∀ A : Rule P, Zero C A → ∀ v w, x ∈ v → v.Perm w →
    Legal C A v → Legal C A w → Path C A v w

/-- Paper I, Theorem 5.1. The graph is connected for every allowed family
and all contents with a marker if and only if C has no three-arc walk.
In the opposite case the stated uniform rule works for every e at least one. -/
theorem theorem_5_1 (C : Arcs P) :
    (Universal C ↔ ¬ Three C) ∧
    (Three C → ∀ e : Nat, 1 ≤ e → DisconnectedAt C barrier e) := by
  refine ⟨⟨?_,?_⟩,obstruction⟩
  · intro un c
    obtain ⟨v,w,n,_,p,h,k,notPath⟩ := obstruction c 1 (by decide)
    exact notPath (un barrier (barrier_zero C) v w (positive.mp (by omega)) p h k)
  · intro h A z v w m p hv hw
    exact connected z h hv hw p m

end NeutralWalk
