import ForbiddenGaps.EqCriterion
import ForbiddenGaps.WalkFactors

/-!
# Equal-end words and their bin encoding

The word alphabet and the infix definition of legality are the ones
from Section 5 specialized to a single particle species.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

open NeutralWalk.Letter
abbrev Text := NeutralWalk.Word Unit
abbrev dot : NeutralWalk.Letter Unit := atom ()
abbrev Legal (A : Nat → Prop) := NeutralWalk.Legal (P := Unit) (fun _ _ => True) (fun _ _ => A)
abbrev Reach (A : Nat → Prop) := NeutralWalk.Path (P := Unit) (fun _ _ => True) (fun _ _ => A)
variable {U V W L R : Text}

/-- The ordinary counts of the three letters. -/
def Counts (p q e : Nat) (W : Text) :=
  W.count dot = p ∧ W.count o = q ∧ W.count x = e

/-- Legality is exactly the exclusion of the stated factors. -/
theorem legal_iff : Legal A W ↔
    ∀ n, ¬ A n → ¬ (dot :: (List.replicate n o ++ [dot])) <:+: W := by
  constructor
  · exact fun g n bad m => bad (g () () n trivial m)
  · exact fun h _ _ n _ m => Classical.byContradiction fun t => h n t m

/-- The first bin is provisionally inner unless there is no particle. -/
def first : Text → Bin
  | [] => out 0 0
  | atom _ :: _ => inn 0 0
  | o :: W => (first W).up
  | x :: W => (first W).mark

/-- All subsequent bins, with their definitive flags. -/
def rest : Text → Row
  | [] => []
  | atom _ :: W => first W :: rest W
  | o :: W => rest W
  | x :: W => rest W

/-- Encoding following a particle. -/
def body (W : Text) := first W :: rest W
/-- Encoding of a whole word. -/
def code (W : Text) := out (first W).z (first W).x :: rest W

/-- The first visible particle is precisely the case of a constrained
initial bin. Its load then agrees with the uninterrupted vacancy run. -/
theorem reading (W : Text) :
    (NeutralWalk.front W = some () ↔ ¬ (first W).openBin) ∧
    (NeutralWalk.front W = some () → NeutralWalk.lead W = (first W).z) := by
  induction W with
  | nil => simp [NeutralWalk.front,first,out,openBin]
  | cons t W ih =>
    cases t with
    | atom u => simp [NeutralWalk.front,NeutralWalk.lead,first,inn,openBin]
    | x => simp [NeutralWalk.front,first,openBin,mark]
    | o =>
      exact ⟨ih.1,fun h => congrArg Nat.succ (ih.2 h)⟩

/-- The original infix constraint checks exactly the bins after particles. -/
theorem legal_rest (W : Text) : Legal A W ↔ Good A (rest W) := by
  induction W with
  | nil => exact iff_of_true NeutralWalk.empty_ok good_nil
  | cons t W ih =>
    unfold Legal at ih ⊢
    rw [NeutralWalk.legal_cons,ih]
    cases t with
    | x | o => simp [rest]
    | atom s =>
      change (_ ∧ Good A (rest W)) ↔ Good A (first W :: rest W)
      rw [good_cons]
      apply and_congr_left
      intro _
      obtain ⟨f,z⟩ := reading W
      constructor
      · intro h
        by_cases y : (first W).openBin
        · exact .inl y
        · exact .inr ((z (f.mpr y)) ▸ h () () rfl trivial (f.mpr y))
      · intro h _ _ _ _ g
        have y := h.resolve_left (f.mp g)
        exact (z g).symm ▸ y

/-- Legality on words and on whole rows coincides. -/
theorem legal_code (W : Text) : Legal A W ↔ Good A (code W) := by
  simp [code,legal_rest]

/-- Read the provisional flags and both totals by ordinary list counts. -/
theorem body_stats (W : Text) :
    flags (body W) = List.replicate (W.count dot) false ++ [true] ∧
    load (body W) = W.count o ∧ marks (body W) = W.count x := by
  induction W with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons t W ih =>
    obtain ⟨f,z,m⟩ := ih
    cases t with
    | atom s =>
      simp [body,rest,first,inn,flags,load,marks,dot,List.replicate_succ] at *
      exact ⟨f,z,m⟩
    | o | x =>
      simp [body,rest,first,up,mark,flags,load,marks,dot] at *
      exact ⟨f,by omega,by omega⟩

/-- Complete encoding preserves the three counts and has the correct
outer flags, including the zero-particle case. -/
theorem code_stats (W : Text) : Content (W.count dot) (W.count o) (W.count x) (code W) := by
  obtain ⟨f,z,m⟩ := body_stats W
  refine ⟨?_,z,m⟩
  have t := congrArg List.tail f
  cases eq : W.count dot with
  | zero =>
    rw [eq] at t
    exact congrArg (List.cons true) t
  | succ n =>
    rw [eq,List.replicate_succ] at t
    exact congrArg (List.cons true) t

/-- Content in the two models agrees in both directions. -/
theorem counts_iff : Counts p q e W ↔ Content p q e (code W) := by
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    exact code_stats W
  · rintro ⟨f,z,m⟩
    obtain ⟨u,v,w⟩ := code_stats W
    have y := congrArg List.length (u.symm.trans f)
    rw [shape_len,shape_len] at y
    exact ⟨by omega,v.symm.trans z,w.symm.trans m⟩

end EqualEnds
