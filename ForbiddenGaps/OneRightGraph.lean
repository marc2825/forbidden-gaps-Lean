import ForbiddenGaps.OneRightWords

/-!
# The one-R distances in the full word graph

Theorem one_right_distances uses the manuscript's actual endpoints, the
original induced graph, and a lower bound over all its paths. The two
directions of the coding preserve lengths, including the zero-edge case.
-/
namespace Compartments
variable {α : Type*} {E : α → α → Prop} {x y z : α} {i j : ℕ}

/-- Concatenation adds the numbers of steps. -/
theorem Steps.join (p : Steps E x y i) (q : Steps E y z j) : Steps E x z (i+j) := by
  induction p with
  | nil => simpa using q
  | cons e _ ih =>
    rw [Nat.succ_add]
    exact .cons e (ih q)

/-- A path of positive length factors through an actual first neighbor. -/
theorem Steps.uncons (h : Steps E x y (i+1)) : ∃ z, E x z ∧ Steps E z y i := by
  cases h with
  | cons e t => exact ⟨_,e,t⟩

/-- Reversal preserves the length of a path with reversible edges. -/
theorem Steps.reverse (p : Steps E x y i) (rev : ∀ a b, E a b → E b a) : Steps E y x i := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact ih.join (.cons (rev _ _ e) (.nil _))

end Compartments

namespace OneRight
open Compartments
variable {A : ℕ → Prop} {K : Set ℕ} {u v : Word} {n : ℕ}

/-- Every encoded walk supplies a legal word path with exactly its length. -/
theorem to_steps (ok : ∀ i, A i ↔ i ∉ K) (p : Walk A u v n) :
    Steps (Words.Edge (Words.Admissible K)) (read u) (read v) n := by
  induction p with
  | stay => exact .nil _
  | move h a b =>
    exact .cons ⟨(legal_iff ok).mp a,(legal_iff ok).mp b,read_step h⟩ (.nil _)
  | rev _ ih => exact ih.reverse (fun _ _ h => h.symm)
  | join _ _ ih ig => exact ih.join ig

/-- No additional paths are available in the original graph. An edge
cannot lose or duplicate R, so the next vertex is again representable. -/
theorem of_steps (ok : ∀ i, A i ↔ i ∉ K) (a : Legal A u)
    (p : Steps (Words.Edge (Words.Admissible K)) (read u) (read v) n) :
    Walk A u v n := by
  induction n generalizing u with
  | zero =>
    have eq : ∀ x y, Steps (Words.Edge (Words.Admissible K)) x y 0 → x = y := by
      intro x y t; cases t; rfl
    have := read_inj (eq _ _ p)
    subst v
    exact .stay a
  | succ n ih =>
    obtain ⟨w,e,t⟩ := p.uncons
    obtain ⟨x,y,eq,rfl,h⟩ := full_step e.2.2 (count_R u)
    have := read_inj eq
    subst x
    have b := (legal_iff ok).mpr e.2.1
    have step : Walk A u y 1 := by
      rcases h with h|h
      · exact .move h a b
      · exact .rev (.move h b a)
    rw [show n+1 = 1+n by omega]
    exact .join step (ih b t)

/-- Exact distance in an induced graph on ordinary words. -/
def Exact (E : Words.Word → Words.Word → Prop) (x y : Words.Word) (d : ℕ) :=
  Steps E x y d ∧ ∀ k, Steps E x y k → d ≤ k

/-- Transfer both attainment and minimality, with no restriction on the
intermediate vertices beyond ordinary admissibility. -/
theorem distance_steps (ok : ∀ i, A i ↔ i ∉ K) (a : Legal A u) (h : Distance A u v n) :
    Exact (Words.Edge (Words.Admissible K)) (read u) (read v) n :=
  ⟨to_steps ok h.1,fun j p => h.2 j (of_steps ok a p)⟩

open Packing Classification
local notation "LL" => Words.Letter.L
local notation "RR" => Words.Letter.R
local notation "oo" => Words.Letter.o

/-- First endpoint of Paper II 5.1(a), with the paper's actual a. -/
def startWord (a b : ℕ) := copies LL a ++ RR :: copies oo b

/-- Second endpoint of Paper II 5.1(a), with the paper's actual a. -/
def finishWord (a b : ℕ) := copies LL (a-1) ++ copies oo b ++ [LL,RR]

/-- Match the first specialized endpoint to the printed word. -/
theorem start_eq (a b : ℕ) : read (start a b) = startWord (a+1) b := by
  simp [start,read,expand,color,P,O,startWord,copies,List.map_replicate]

/-- Match the reversed left part of the second endpoint to the printed word. -/
theorem finish_eq (a b : ℕ) : read (finish a b) = finishWord (a+1) b := by
  simp [finish,read,expand,color,P,O,finishWord,copies,List.map_replicate]

/-- Both endpoints have a literal contact, so they belong to the residual
class of the classification in Paper I. -/
theorem endpoints (h0 : 0 ∉ K) (a b : ℕ) :
    Main K (startWord (a+1) b) ∧ Main K (finishWord (a+1) b) := by
  have h (s t : Words.Word) (hs : Words.Letter.R ∉ s) (ht : Words.Letter.L ∉ t) :
      Main K (s ++ LL :: RR :: t) := by
    have good : Words.Admissible K (s ++ LL :: RR :: t) :=
      (Flip.admissible_LR s t).mpr
        ⟨Words.admissible_of_R_not_mem hs,h0,Words.admissible_of_L_not_mem ht⟩
    exact (main_iff h0 good).mpr (from_contact h0 good ⟨s,t,rfl⟩)
  constructor
  · rw [startWord,show copies LL (a+1) = copies LL a ++ [LL] from List.replicate_succ']
    simpa using h (copies LL a) (copies oo b) (by simp [copies]) (by simp [copies])
  · exact h (copies LL a ++ copies oo b) [] (by simp [copies]) (by simp)

/-- Paper II 5.1(a) and 5.2(a) in the common word graph. The constrained
lower bound is attained, and the unrestricted minimum is exactly 2b. -/
theorem one_right_distances (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h0 : 0 ∉ K)
    (sep : ∀ i, i < b → i ∉ K → i+1 ∈ K) :
    Main K (startWord a b) ∧ Main K (finishWord a b) ∧
    Exact (Words.Edge (Words.Admissible K)) (startWord a b) (finishWord a b) (2*a*(b+1)) ∧
    Exact Words.Swap (startWord a b) (finishWord a b) (2*b) := by
  cases a with
  | zero => omega
  | succ a =>
    have h := distances (A := fun k => k ∉ K) a b hb h0
      (fun i le hi next => next (sep i le hi))
    have s := (endpoints h0 a b).1
    have ok : Legal (fun k => k ∉ K) (start a b) :=
      (legal_iff (K := K) (fun _ => Iff.rfl)).mpr (by rw [start_eq]; exact s.1)
    have d := distance_steps (K := K) (fun _ => Iff.rfl) ok h.1
    have ambient := distance_steps (K := ∅) (A := fun _ => True)
      (fun _ => by simp) (.inr trivial) h.2
    rw [start_eq,finish_eq] at d ambient
    have free (w : Words.Word) : Words.Admissible ∅ w := fun _ e => absurd e (by simp)
    exact ⟨s,(endpoints h0 a b).2,d,ambient.1.mono (fun _ _ e => e.2.2),
      fun j p => ambient.2 j (p.mono fun x y e => ⟨free x,free y,e⟩)⟩

end OneRight
