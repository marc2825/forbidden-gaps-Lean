import ForbiddenGaps.MinorityBound

/-!
# The local ambient distances for the LLRR construction, Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- The four-particle block of Lemma A.3. -/
def Q : Word := [L,L,R,R]

/-- A same-content ambient displacement with a numerical budget. -/
noncomputable def Ambient (u v : Word) (i : ℕ) := u.Perm v ∧ distance Swap u v ≤ i

/-- Add the costs of two ambient changes. -/
theorem Ambient.join (x : Ambient u v i) (y : Ambient v w j) : Ambient u w (i+j) :=
  ⟨x.1.trans y.1,(triangle x.1 y.1).trans (Nat.add_le_add x.2 y.2)⟩

/-- Relax a numerical ambient bound. -/
theorem Ambient.weaken (x : Ambient u v i) (d : i ≤ j) : Ambient u v j :=
  ⟨x.1,x.2.trans d⟩

/-- A stationary prefix does not change the ambient cost. -/
theorem Ambient.before (x : Ambient u v i) (a : Word) : Ambient (a ++ u) (a ++ v) i :=
  ⟨x.1.append_left a,by rw [Stocks.prepend a x.1]; exact x.2⟩

/-- A stationary suffix does not change the ambient cost. -/
theorem Ambient.after (x : Ambient u v i) (b : Word) : Ambient (u ++ b) (v ++ b) i :=
  ⟨x.1.append_right b,by rw [Stocks.append b x.1]; exact x.2⟩

/-- Move one selected occurrence through a prefix. Equal letters
may exchange their roles without an actual swap. -/
theorem pull (a : Word) (x : Letter) : Ambient (a ++ [x]) (x :: a) a.length := by
  induction a with
  | nil => exact ⟨.refl _,(shortest (.refl _)).2 _ (.nil _)⟩
  | cons y a ih =>
    have step : Ambient (y :: x :: a) (x :: y :: a) 1 := by
      by_cases e : y = x
      · subst y
        exact ⟨.refl _,((shortest (.refl _)).2 _ (.nil _)).trans (by decide)⟩
      have h := Swap.mk [] a y x e
      exact ⟨h.perm,(shortest h.perm).2 _ (.cons h (.nil _))⟩
    exact (ih.before [y]).join step

/-- Interchanging consecutive factors costs at most the product
of their lengths in the unrestricted graph. -/
theorem exchange (a b : Word) :
    Ambient (a ++ b) (b ++ a) (b.length*a.length) := by
  induction b with
  | nil =>
    simp only [List.append_nil,List.nil_append,List.length_nil,zero_mul]
    exact ⟨.refl _,(shortest (.refl _)).2 _ (.nil _)⟩
  | cons x b ih =>
    have d := ((pull a x).after b).join (ih.before [x])
    simpa [Nat.succ_mul,Nat.add_comm] using d

/-- The first replacement in the final leftward sweep of Lemma A.3,
taking RLLR to the front of the right run. -/
theorem across_right (b : Word) : Ambient (b ++ Q) ([R,L,L,R] ++ b) (4*(b ++ Q).length) := by
  have d := (exchange b Q).join ((exchange [L,L] [R]).after (R :: b))
  apply d.weaken
  simp [Q]
  omega

/-- The second replacement selects the indicated L and turns the
three following particles RRL into the remaining letters of Q. -/
theorem across_left (a t : Word) :
    Ambient (a ++ L :: (t ++ [R,R,L])) (Q ++ (a ++ t))
      (4*(a ++ L :: (t ++ [R,R,L])).length) := by
  let s := a ++ L :: t
  have d := pull (s ++ [R,R]) L
  have x := ((pull a L).after (t ++ [R,R])).before [L]
  have y := (exchange (a ++ t) [R,R]).before [L,L]
  simp only [s,List.append_assoc,List.cons_append,List.nil_append,Q] at d x y ⊢
  apply ((d.join x).join y).weaken
  simp
  omega

end Park
