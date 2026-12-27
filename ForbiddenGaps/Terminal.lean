import Mathlib.Data.Nat.Choose.Basic
/-!
Paper I, Lemma 3.3. The skeleton uses indices 1,...,m.
A true entry denotes L and a false entry denotes R. Free indices include
the endpoints 0 and m. Two free indices belong to the same compartment
exactly when the closed interval between them contains no tight bond.
-/
namespace Terminal
abbrev Skeleton := ℕ → Bool
def Bond (x : Skeleton) (m i : ℕ) :=
  1 ≤ i ∧ i < m ∧ x i = true ∧ x (i+1) = false
def Descent (x : Skeleton) (m i : ℕ) :=
  1 ≤ i ∧ i < m ∧ x i = false ∧ x (i+1) = true
def Tight (x : Skeleton) (m : ℕ) (z : ℕ → ℕ) (A : ℕ → Prop) (i : ℕ) :=
  Bond x m i ∧ A (z i) ∧ (z i = 0 ∨ ¬ A (z i - 1)) ∧ ¬ A (z i+1)
def Same (T : ℕ → Prop) (i j : ℕ) :=
  ∀ k, min i j ≤ k → k ≤ max i j → ¬ T k
def Stuck (x : Skeleton) (m : ℕ) (z : ℕ → ℕ) (T : ℕ → Prop) :=
  ∀ i, Descent x m i → 0 < z i ∧
    ∀ j, j ≤ m → ¬ Bond x m j → Same T i j → j = i

variable {x : Skeleton} {m i : ℕ} {z : ℕ → ℕ} {T : ℕ → Prop}

/-- The two immediate neighbors of each terminal descent are tight bonds.
If a neighboring bond were loose, the index beyond it would be free. -/
theorem bracket (b : ∀ j, T j → Bond x m j) (h : Stuck x m z T)
    (d : Descent x m i) : T (i-1) ∧ T (i+1) := by
  have unique := (h i d).2
  obtain ⟨hi,hm,xi,xn⟩ := d
  have ni : ¬ Bond x m i := fun q => by simp [Bond,xi] at q
  constructor
  · by_contra no
    by_cases e : Bond x m (i-1)
    · have bound := e.1
      have free : ¬ Bond x m (i-2) := by
        intro q
        have u := q.2.2.2
        rw [show i-2+1 = i-1 by omega,e.2.2.1] at u
        contradiction
      have eq := unique (i-2) (by omega) free (by
        intro k l r a
        have ne : k ≠ i := by intro t; subst k; exact ni (b _ a)
        have nd : k ≠ i-1 := by intro t; subst k; exact no a
        have : k = i-2 := by omega
        subst k; exact free (b _ a))
      omega
    · have eq := unique (i-1) (by omega) e (by
        intro k l r a
        have ne : k ≠ i := by intro t; subst k; exact ni (b _ a)
        have : k = i-1 := by omega
        subst k; contradiction)
      omega
  · by_contra no
    by_cases e : Bond x m (i+1)
    · have bound := e.2.1
      have free : ¬ Bond x m (i+2) := by
        intro q
        have u := e.2.2.2
        rw [q.2.2.1] at u
        contradiction
      have eq := unique (i+2) (by omega) free (by
        intro k l r a
        have ne : k ≠ i := by intro t; subst k; exact ni (b _ a)
        have nd : k ≠ i+1 := by intro t; subst k; exact no a
        have : k = i+2 := by omega
        subst k; exact free (b _ a))
      omega
    · have eq := unique (i+1) (by omega) e (by
        intro k l r a
        have ne : k ≠ i := by intro t; subst k; exact ni (b _ a)
        have : k = i+1 := by omega
        subst k; contradiction)
      omega

/-- Every R to the left of an L forces an intervening descent. -/
theorem intervenes {u v : ℕ} (hu : 1 ≤ u) (hv : v ≤ m) (lt : u < v)
    (r : x u = false) (l : x v = true) :
    ∃ j, u ≤ j ∧ j < v ∧ Descent x m j := by
  induction v with
  | zero => omega
  | succ v ih =>
    cases e : x v with
    | false => exact ⟨v,by omega,by omega,by omega,by omega,e,l⟩
    | true =>
      have ne : u ≠ v := by intro t; subst v; simp [r] at e
      obtain ⟨j,jh,jl,d⟩ := ih (by omega) (by omega) e
      exact ⟨j,jh,by omega,d⟩

/-- A bounded nonempty set of indices has first and last elements. -/
theorem ends (n : ℕ) (ex : ∃ i, i ≤ n ∧ T i) :
    ∃ f l, T f ∧ T l ∧ ∀ i, i ≤ n → T i → f ≤ i ∧ i ≤ l := by
  induction n with
  | zero =>
    obtain ⟨i,hi,ti⟩ := ex
    exact ⟨i,i,ti,ti,fun j hj _ => by omega⟩
  | succ n ih =>
    by_cases e : ∃ i, i ≤ n ∧ T i
    · obtain ⟨f,l,tf,tl,h⟩ := ih e
      obtain ⟨i,hi,ti⟩ := e
      have hfi := h i hi ti
      by_cases last : T (n+1)
      · refine ⟨f,n+1,tf,last,?_⟩
        intro j hj tj
        by_cases le : j ≤ n
        · exact ⟨(h j le tj).1,hj⟩
        · omega
      · refine ⟨f,l,tf,tl,?_⟩
        intro j hj tj
        have ne : j ≠ n+1 := by intro t; subst j; contradiction
        exact h j (by omega) tj
    · obtain ⟨i,hi,ti⟩ := ex
      have ge : ∀ j, T j → n < j := by
        intro j tj; by_contra! bad; exact e ⟨j,bad,tj⟩
      refine ⟨i,i,ti,ti,?_⟩
      intro j hj tj
      have := ge i ti
      have := ge j tj
      omega

/-- A descent cannot be delayed beyond the first R after a tight bond,
if another tight bond lies to its right. -/
theorem next (b : ∀ j, T j → Bond x m j) (h : Stuck x m z T)
    {l : ℕ} (ti : T i) (tl : T l) (lt : i < l) :
    Descent x m (i+1) ∧ T (i+2) := by
  obtain ⟨hi,_,_,r⟩ := b _ ti
  obtain ⟨_,lm,left,_⟩ := b _ tl
  have diff : i+1 ≠ l := by intro e; subst l; simp [r] at left
  let S := fun j => i+1 ≤ j ∧ j < l ∧ Descent x m j
  have ex : ∃ j, j ≤ l ∧ S j := by
    obtain ⟨j,jh,jl,d⟩ := intervenes (m:=m) (by omega) (by omega) (by omega) r left
    exact ⟨j,by omega,jh,jl,d⟩
  obtain ⟨j,_,⟨jh,jl,d⟩,_,first⟩ := ends l ex
  have prev := (b _ (bracket b h d).1).2.2.1
  have eq : j = i+1 := by
    by_contra ne
    have ne' : i+1 ≠ j-1 := by intro e; rw [← e,r] at prev; contradiction
    obtain ⟨k,kh,kl,dk⟩ := intervenes (m:=m) (by omega) (by omega) (by omega) r prev
    have := first k (by omega) ⟨kh,by omega,dk⟩
    omega
  subst j
  exact ⟨d,(bracket b h d).2⟩

/-- Shape in coordinates: a pure left prefix, a pure right suffix and an
alternating chain of tight LR bonds separated by positive RL gaps. The no-bond
case means that every L precedes every R, including the empty skeleton. -/
def Shape (x : Skeleton) (m : ℕ) (z : ℕ → ℕ) (T : ℕ → Prop) :=
  ((∀ i, ¬ T i) ∧ ∀ u v, 1 ≤ u → u < v → v ≤ m → x u = false → x v = false) ∨
  ∃ f l, T f ∧ T l ∧ f ≤ l ∧ (∀ i, T i → f ≤ i ∧ i ≤ l) ∧
    (∀ i, 1 ≤ i → i ≤ f → x i = true) ∧
    (∀ i, l < i → i ≤ m → x i = false) ∧
    ∀ i, f ≤ i → i ≤ l →
      (T i ∧ (i-f)%2 = 0) ∨ (Descent x m i ∧ 0 < z i ∧ (i-f)%2 = 1)

/-- Paper I, Lemma 3.3. In fact any designated subset of bonds works. -/
theorem shape (b : ∀ j, T j → Bond x m j) (h : Stuck x m z T) :
    Shape x m z T := by
  by_cases ex : ∃ i, i ≤ m ∧ T i
  · right
    obtain ⟨f,l,tf,tl,bd⟩ := ends m ex
    have bounds : ∀ j, T j → f ≤ j ∧ j ≤ l :=
      fun j tj => bd j (Nat.le_of_lt (b j tj).2.1) tj
    have fl := (bounds f tf).2
    obtain ⟨hf,mf,xf,_⟩ := b _ tf
    obtain ⟨hl,ml,_,xl⟩ := b _ tl
    refine ⟨f,l,tf,tl,fl,bounds,?_,?_,?_⟩
    · intro i hi le
      cases e : x i with
      | true => rfl
      | false =>
        have ne : i ≠ f := by intro eq; subst i; simp [xf] at e
        obtain ⟨j,_,lt,d⟩ := intervenes (m:=m) hi (by omega) (by omega) e xf
        have := bounds _ (bracket b h d).1
        omega
    · intro i hi le
      cases e : x i with
      | false => rfl
      | true =>
        have ne : l+1 ≠ i := by intro eq; subst i; simp [xl] at e
        obtain ⟨j,ge,_,d⟩ := intervenes (m:=m) (by omega) le (by omega) xl e
        have := bounds _ (bracket b h d).2
        omega
    · intro i
      induction i with
      | zero => intro ge _; omega
      | succ i ih =>
        intro ge le
        by_cases eq : i+1 = f
        · exact .inl ⟨by rw [eq]; exact tf,by omega⟩
        rcases ih (by omega) (by omega) with ⟨ti,even⟩|⟨d,_,odd⟩
        · have d := (next b h ti tl (by omega)).1
          exact .inr ⟨d,(h _ d).1,by omega⟩
        · exact .inl ⟨(bracket b h d).2,by omega⟩
  · have none : ∀ j, ¬ T j := fun j tj => ex ⟨j,(b j tj).2.1.le,tj⟩
    left
    refine ⟨none,?_⟩
    intro u v hu lt hv r
    cases e : x v with
    | false => rfl
    | true =>
      obtain ⟨j,_,_,d⟩ := intervenes hu hv lt r e
      exact False.elim (none _ (bracket b h d).1)

/-- Specialization to the tight bonds of the forbidden-gap model. -/
theorem terminalShape {A : ℕ → Prop} (h : Stuck x m z (Tight x m z A)) :
    Shape x m z (Tight x m z A) :=
  shape (fun _ t => t.1) h
end Terminal
