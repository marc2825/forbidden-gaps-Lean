import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Basic

/-! Paper II, Proposition 5.1(a) and Remark 5.2(a).
In a word with one R, store its left half in *reverse* order and
its right half in ordinary order. Thus the first entry on each side
is adjacent to R. There are no restrictions on either binary half
except the initial run of vacancies in the reversed left half.
-/
namespace OneRight
inductive Letter where | L | o
open Letter
abbrev Half := List Letter
abbrev Word := Half × Half
def ls : Half → ℕ
  | [] => 0
  | L :: x => ls x + 1
  | o :: x => ls x
def holes : Half → ℕ
  | [] => 0
  | L :: x => holes x
  | o :: x => holes x + 1
def gap : Half → ℕ
  | o :: x => gap x + 1
  | _ => 0
/-- The only possible LR bond ends at the unique R. -/
def Legal (A : ℕ → Prop) (w : Word) := ls w.1 = 0 ∨ A (gap w.1)
def total (w : Word) := holes w.1 + holes w.2
def particles (w : Word) := ls w.1 + ls w.2
def leftInv : Half → ℕ
  | [] => 0
  | L :: x => leftInv x
  | o :: x => ls x + leftInv x
def rightInv : Half → ℕ
  | [] => 0
  | L :: x => holes x + rightInv x
  | o :: x => rightInv x
/-- Number of inversions in the order o < R < L. -/
def pot (w : Word) := leftInv w.1 + rightInv w.2 + ls w.1 * (holes w.2 + 1) + holes w.2
/-- Swap o,L in an arbitrary binary context. -/
inductive Swap : Half → Half → Prop where
  | here (x) : Swap (o :: L :: x) (L :: o :: x)
  | later {x y} (z) : Swap x y → Swap (z :: x) (z :: y)
/-- The four possible kinds of adjacent moves, oriented to reduce inversions. -/
inductive Down : Word → Word → Prop where
  | left {x y} (r) : Swap x y → Down (x,r) (y,r)
  | right {x y} (l) : Swap x y → Down (l,y) (l,x)
  | flip (l r) : Down (L :: l,r) (l,L :: r)
  | slide (l r) : Down (l,o :: r) (o :: l,r)
/-- Undirected legal walks with their exact number of steps. -/
inductive Walk (A : ℕ → Prop) : Word → Word → ℕ → Prop where
  | stay {x} : Legal A x → Walk A x x 0
  | move {x y} : Down x y → Legal A x → Legal A y → Walk A x y 1
  | rev {x y k} : Walk A x y k → Walk A y x k
  | join {x y z i j} : Walk A x y i → Walk A y z j → Walk A x z (i+j)
/-- Existence of a path and minimality over all legal walks. -/
def Distance (A : ℕ → Prop) (x y : Word) (d : ℕ) :=
  Walk A x y d ∧ ∀ k, Walk A x y k → d ≤ k

variable {A : ℕ → Prop} {x y : Word} {k b : ℕ}

/-- A binary swap changes one inversion and preserves both populations. -/
theorem swapCounts {u v : Half} (h : Swap u v) :
    ls u = ls v ∧ holes u = holes v ∧ leftInv u = leftInv v + 1 ∧
    rightInv v = rightInv u + 1 := by
  induction h with
  | here => simp [ls,holes,leftInv,rightInv]; omega
  | later z _ ih => cases z <;> simp [ls,holes,leftInv,rightInv] <;> omega

/-- Each oriented step preserves content and decreases the potential by one. -/
theorem stepCounts (h : Down x y) :
    total x = total y ∧ particles x = particles y ∧ pot x = pot y + 1 := by
  cases h with
  | left r hs | right r hs =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := swapCounts hs
    simp only [total,particles,pot,h₁,h₂,h₃,h₄]
    exact ⟨trivial,trivial, by ring⟩
  | flip l r | slide l r =>
    simp only [total,particles,pot,holes,ls,rightInv,leftInv]
    refine ⟨?_,?_,?_⟩ <;> first | trivial | ring

/-- Every walk preserves the content and bounds the change of potential. -/
theorem walkCounts (h : Walk A x y k) :
    total x = total y ∧ particles x = particles y ∧
    pot x ≤ pot y + k ∧ pot y ≤ pot x + k := by
  induction h with
  | stay => simp
  | move h _ _ => have := stepCounts h; omega
  | rev _ ih => omega
  | join _ _ h₁ h₂ => omega

/-- With no L on the left there are no left inversions. -/
theorem noLeft (w : Half) (h : ls w = 0) : leftInv w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [ls,leftInv] at *; omega

/-- With no vacancy on the right there are no right inversions. -/
theorem noRight (w : Half) (h : holes w = 0) : rightInv w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [holes,rightInv] at *; omega

/-- A bond gap is at most the number of vacancies in the left half. -/
theorem gapBound (w : Half) : gap w ≤ holes w := by
  induction w with
  | nil => decide
  | cons a w ih => cases a <;> simp [holes,gap,ih]

/-- No consecutive gap values from zero through b are both allowed. -/
def Separated (A : ℕ → Prop) (b : ℕ) := ∀ i, i < b → A i → A (i+1) → False

/-- Crossing the last vacancy forces the sorted pivot o^b R L^a. -/
theorem forced (sep : Separated A b) (h : Down x y) (hx : Legal A x) (hy : Legal A y)
    (size : total x = b) (change : ¬ (holes x.2 = 0 ↔ holes y.2 = 0)) : pot y = 0 := by
  cases h with
  | left => exact False.elim (change Iff.rfl)
  | right l hs => have := (swapCounts hs).2.1; simp_all
  | flip l r => simp [holes] at change
  | slide l r =>
    simp [holes] at change
    simp [Legal,ls,gap] at hx hy
    simp [total,holes] at size
    have z : ls l = 0 := by
      by_contra hn
      exact sep (gap l) (by have := gapBound l; omega) (hx.resolve_left hn) (hy.resolve_left hn)
    simp [pot,ls,leftInv,z,change,noLeft l z,noRight r change]

/-- On opposite sides of the last-vacancy cut, both distances to the pivot must be paid. -/
theorem barrier (sep : Separated A b) (w : Walk A x y k) (sz : total x = b) :
    (holes x.2 = 0 ↔ holes y.2 = 0) ∨ pot x + pot y ≤ k := by
  induction w with
  | stay => exact .inl Iff.rfl
  | @move u v h hx hy =>
    by_cases e : holes u.2 = 0 ↔ holes v.2 = 0
    · exact .inl e
    · have := forced sep h hx hy sz e
      have := stepCounts h
      right; omega
  | rev w ih =>
    have h := walkCounts w
    rcases ih (by omega) with h'|h'
    · exact .inl h'.symm
    · right; omega
  | join w v ih jh =>
    have h₁ := walkCounts w
    have h₂ := walkCounts v
    rcases ih sz with e|e
    · rcases jh (by omega) with f|f
      · exact .inl (e.trans f)
      · right; omega
    · right; omega

abbrev O (n : ℕ) := List.replicate n o
abbrev P (n : ℕ) := List.replicate n L

/-- An oriented sequence of adjacent swaps inside a binary half. -/
inductive Batch : Half → Half → ℕ → Prop where
  | nil (x) : Batch x x 0
  | step {x y} : Swap x y → Batch x y 1
  | cat {x y z i j} : Batch x y i → Batch y z j → Batch x z (i+j)

/-- Prepending a fixed letter preserves the entire swap sequence. -/
theorem Batch.cons {u v : Half} (z) (h : Batch u v k) : Batch (z :: u) (z :: v) k := by
  induction h with
  | nil => exact .nil _
  | step h => exact .step (.later z h)
  | cat _ _ ih jh => exact .cat ih jh

/-- Move a single L through b vacancies. -/
theorem pass (b) (w : Half) : Batch (O b ++ L :: w) (L :: (O b ++ w)) b := by
  induction b with
  | zero => exact .nil _
  | succ b ih => exact .cat (ih.cons o) (.step (.here _))

/-- Exchange two constant runs by exactly a*b swaps. -/
theorem rect (a b) : Batch (O b ++ P a) (P a ++ O b) (a*b) := by
  induction a with
  | zero => simp [P]; exact .nil _
  | succ a ih =>
    rw [Nat.succ_mul, Nat.add_comm (a*b) b]
    exact .cat (pass b (P a)) (ih.cons L)

/-- Lift a batch on the reversed left side when all its placements are legal. -/
theorem liftLeft {u v : Half} (h : Batch u v k) (r : Half)
    (ok : ∀ l, Legal A (l,r)) : Walk A (u,r) (v,r) k := by
  induction h with
  | nil => exact .stay (ok _)
  | step h => exact .move (.left _ h) (ok _) (ok _)
  | cat _ _ ih jh => exact .join ih jh

/-- A packed LR contact protects the left batch. -/
theorem protect {u v : Half} (h : Batch u v k) (h₀ : A 0) :
    Walk A (L :: u,[]) (L :: v,[]) k := by
  induction h with
  | nil => exact .stay (.inr h₀)
  | step h => exact .move (.left _ (.later L h)) (.inr h₀) (.inr h₀)
  | cat _ _ ih jh => exact .join ih jh

/-- A batch to the right of an initial R encounters no bond. -/
theorem liftRight {u v : Half} (h : Batch u v k) : Walk A ([],v) ([],u) k := by
  induction h with
  | nil => exact .stay (.inl rfl)
  | step h => exact .move (.right _ h) (.inl rfl) (.inl rfl)
  | cat _ _ ih jh => rw [Nat.add_comm]; exact .join jh ih

/-- An all-vacancy prefix has no L. -/
theorem vacant (n) : ls (O n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Move R left through a packed L-run, with arbitrary right context. -/
theorem flips (a b) (r : Half) (h₀ : A 0) :
    Walk A (P a ++ O b,r) (O b,P a ++ r) a := by
  induction a generalizing r with
  | zero => exact .stay (.inl (vacant b))
  | succ a ih =>
    have ok : Legal A (P a ++ O b,L :: r) := by
      cases a with
      | zero => exact .inl (vacant b)
      | succ => exact .inr h₀
    have pr : P (a+1) ++ r = P a ++ L :: r := by
      rw [show P (a+1) = P a ++ [L] from List.replicate_add a 1 L]; simp
    rw [pr, Nat.add_comm a 1]
    have h := Walk.join (Walk.move (.flip _ _) (.inr h₀) ok) (ih (L :: r))
    simpa only [Nat.add_comm 1 a, P, List.replicate_succ, List.cons_append] using h

/-- Pass R rightward across b vacancies where every intermediate gap is legal. -/
theorem slides (b) (l r : Half) (ok : ∀ t, Legal A (O t ++ l,r)) :
    Walk A (l,O b ++ r) (O b ++ l,r) b := by
  induction b generalizing r with
  | zero => exact .stay (ok 0)
  | succ b ih =>
    have h := ih (o :: r) (fun t => ok t)
    have h' : O b ++ o :: r = O (b+1) ++ r := by
      rw [show O (b+1) = O b ++ [o] from List.replicate_add b 1 o]; simp
    rw [h'] at h
    exact .join h (.move (.slide _ _) (ok b) (ok (b+1)))

/-- Constant runs have their prescribed populations and zero internal inversions. -/
theorem runCounts (a : ℕ) : holes (O a) = a ∧ ls (O a) = 0 ∧
    holes (P a) = 0 ∧ ls (P a) = a ∧ leftInv (P a) = 0 ∧ rightInv (O a) = 0 := by
  induction a <;> simp_all [O,P,List.replicate_succ,holes,ls,leftInv,rightInv]

/-- Count inversions contributed by an initial run of vacancies in the reversed half. -/
theorem pref (a b : ℕ) : holes (O b ++ P a) = b ∧ ls (O b ++ P a) = a ∧
    leftInv (O b ++ P a) = b*a := by
  induction b with
  | zero => simp only [O,List.replicate_zero,List.nil_append, Nat.zero_mul]; exact ⟨(runCounts a).2.2.1,(runCounts a).2.2.2.1,(runCounts a).2.2.2.2.1⟩
  | succ b ih =>
    change holes (o :: (O b ++ P a)) = _ ∧ ls (o :: (O b ++ P a)) = _ ∧ leftInv (o :: (O b ++ P a)) = _
    simp only [holes,ls,leftInv,ih.1,ih.2.1,ih.2.2,Nat.succ_mul,Nat.add_comm,true_and]

/-- Endpoints with a+1 copies of L (a indexes the number of spare copies). -/
def start (a b : ℕ) : Word := (P (a+1),O b)
def finish (a b : ℕ) : Word := (L :: (O b ++ P a),[])
def pivot (a b : ℕ) : Word := (O b,P (a+1))

/-- The explicit paths to the forced intermediate word. -/
theorem routes (a b : ℕ) (h₀ : A 0) :
    Walk A (start a b) (pivot a b) ((a+1)+(a+1)*b+b) ∧
    Walk A (finish a b) (pivot a b) (a*b+(a+1)) := by
  have f : Walk A (P (a+1),O b) ([],P (a+1) ++ O b) (a+1) := by
    simpa [O] using flips (a+1) 0 (O b) h₀
  have s : Walk A ([],O b ++ P (a+1)) (O b,P (a+1)) b := by
    have ok : ∀ t, Legal A (O t ++ [],P (a+1)) := by
      intro t; left; rw [List.append_nil]; exact vacant t
    simpa using slides b [] (P (a+1)) ok
  have g : Walk A (L :: (P a ++ O b),[]) (O b,P (a+1)) (a+1) := by
    simpa [P,List.replicate_succ] using flips (a+1) b [] h₀
  exact ⟨.join (.join f (liftRight (rect (a+1) b))) s, .join (protect (rect a b) h₀) g⟩

/-- Paper II 5.1(a) and 5.2(a): exact constrained and ambient distances for all sizes. -/
theorem distances (a b : ℕ) (pos : 0 < b) (h₀ : A 0) (sep : Separated A b) :
    Distance A (start a b) (finish a b) (2*(a+1)*(b+1)) ∧
    Distance (fun _ => True) (start a b) (finish a b) (2*b) := by
  obtain ⟨f,g⟩ := routes a b h₀
  have hs : pot (start a b) = (a+1)*(b+1)+b := by
    simp [start,pot,(runCounts (a+1)).2.2.2.2.1,(runCounts (a+1)).2.2.2.1,
          (runCounts b).1,(runCounts b).2.2.2.2.2]
  have ht : pot (finish a b) = b*a+(a+1) := by
    simp [finish,pot,ls,holes,leftInv,rightInv,(pref a b).2.1,(pref a b).2.2]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [show 2*(a+1)*(b+1) = ((a+1)+(a+1)*b+b)+(a*b+(a+1)) by ring]
    exact .join f (.rev g)
  · intro j w
    have sz : total (start a b) = b := by simp [total,start,(runCounts (a+1)).2.2.1,(runCounts b).1]
    rcases barrier sep w sz with e|e
    · simp [start,finish,holes,(runCounts b).1] at e; omega
    · rw [hs,ht] at e; nlinarith
  · have s := slides (A:=fun _ => True) b (P (a+1)) [] (fun _ => .inr trivial)
    rw [List.append_nil] at s
    rw [two_mul]
    exact .join s (liftLeft (pass b (P a)) [] (fun _ => .inr trivial))
  · intro j w
    have h := (walkCounts w).2.2.1
    rw [hs,ht] at h
    nlinarith
end OneRight
