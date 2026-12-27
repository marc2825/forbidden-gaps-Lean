import ForbiddenGaps.Words

/-!
# A neutral letter when `0 ∈ K`: Paper I, Theorem 1.4 (second assertion)

Paper I, Section 1.2: a word over `{L, o, R, x}` is `K`-admissible if it has no factor in
`F_K = {L o^k R : k ∈ K}`, and `G^x_K(a,b,c,e)` is the adjacent-transposition graph on the
admissible words with `a, b, c, e` occurrences of `L, o, R, x`.

Theorem 1.4: "If `0 ∈ K` and `a, c, e ≥ 1`, it is disconnected." Proof in Section 5:
exchanging `RL → LR` creates the forbidden factor `LR`, and `LR → RL` is impossible because
`LR` does not occur; hence the word obtained by deleting all `o` and `x` is invariant, and
`R^c L^a x^e o^b`, `L^a x^e R^c o^b` lie in different components.

This module formalizes exactly that argument (`particles_reach`, `disconnected`).
The companion module ForbiddenGaps.NeutralSort proves the first assertion
directly by a marker sweep when 0 is allowed.
-/

namespace Neutral

open Words

/-- The four letters `L, o, R, x`; `x` is the neutral letter. -/
inductive Letter4 where
  | L
  | o
  | R
  | x
  deriving DecidableEq, Repr

open Letter4

/-- Words over `{L, o, R, x}`. -/
abbrev Word4 := List Letter4

/-- The forbidden factor `L o^k R` as a word over four letters. -/
def factor4 (k : ℕ) : Word4 := L :: (List.replicate k o ++ [R])

/-- `K`-admissibility of a word over four letters: no factor `L o^k R` with `k ∈ K`. -/
def Admissible4 (K : Set ℕ) (w : Word4) : Prop := ∀ k ∈ K, ¬ factor4 k <:+: w

/-- The content `(a, b, c, e)`. -/
def content4 (w : Word4) : ℕ × ℕ × ℕ × ℕ := (w.count L, w.count o, w.count R, w.count x)

/-- Particles are the letters `L` and `R`. -/
def isParticle : Letter4 → Bool
  | L => true
  | o => false
  | R => true
  | x => false

/-- Delete all `o` and `x`: the word of particles. -/
def particles (w : Word4) : Word4 := w.filter isParticle

/-- Leading vacancies (the letter `x` is not a vacancy). -/
def lead4 : Word4 → ℕ
  | [] => 0
  | L :: _ => 0
  | o :: w => lead4 w + 1
  | R :: _ => 0
  | x :: _ => 0

/-- The first letter that is not `o`. -/
def first4 : Word4 → Option Letter4
  | [] => none
  | L :: _ => some L
  | o :: w => first4 w
  | R :: _ => some R
  | x :: _ => some x

variable {K : Set ℕ} {w w' : Word4}

/-- `o^k R` is a prefix exactly when the first non-vacancy letter is `R` after `k` vacancies (the letter `x` counts as a non-vacancy). -/
theorem prefix4_iff (k : ℕ) (w : Word4) :
    List.replicate k o ++ [R] <+: w ↔ first4 w = some R ∧ lead4 w = k := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => simp [first4]
    | cons a w => cases a <;> simp [List.cons_prefix_cons, first4, lead4]
  | succ k ih =>
    cases w with
    | nil => simp [List.replicate_succ, first4]
    | cons a w =>
      cases a <;> simp [List.replicate_succ, List.cons_prefix_cons, ih, first4, lead4]

/-- Recursive characterization of admissibility over four letters. -/
theorem admissible4_cons (a : Letter4) (w : Word4) :
    Admissible4 K (a :: w) ↔ (a = L → first4 w = some R → lead4 w ∉ K) ∧ Admissible4 K w := by
  unfold Admissible4
  have hp : ∀ k, factor4 k <+: a :: w ↔ a = L ∧ first4 w = some R ∧ lead4 w = k := by
    intro k
    rw [factor4, List.cons_prefix_cons, prefix4_iff]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  simp only [List.infix_cons_iff, hp, not_or]
  constructor
  · intro h
    exact ⟨fun ha hf hk => (h _ hk).1 ⟨ha, hf, rfl⟩, fun k hk => (h k hk).2⟩
  · rintro ⟨h1, h2⟩ k hk
    refine ⟨?_, h2 k hk⟩
    rintro ⟨ha, hf, rfl⟩
    exact h1 ha hf hk

/-- The empty four-letter word is admissible. -/
theorem admissible4_nil : Admissible4 K [] := by
  intro k _ h
  have := h.length_le
  simp [factor4] at this

/-- Prepending letters other than `L` does not affect admissibility. -/
theorem admissible4_replicate (n : ℕ) (a : Letter4) (ha : a ≠ L) (w : Word4) :
    Admissible4 K (List.replicate n a ++ w) ↔ Admissible4 K w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, admissible4_cons, ih]
    simp [ha]

/-- Prepending `L`s is harmless when the next non-vacancy letter is not `R`. -/
theorem admissible4_replicate_L (n : ℕ) (w : Word4) (hw : first4 w ≠ some R) :
    Admissible4 K (List.replicate n L ++ w) ↔ Admissible4 K w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, admissible4_cons, ih]
    cases n with
    | zero => simp [hw]
    | succ n => simp [List.replicate_succ, first4]

/-- **Invariance of the particle word.** If `0 ∈ K`, every edge of the graph on admissible
four-letter words preserves the word obtained by deleting all `o` and `x`. -/
theorem particles_edge (h0 : 0 ∈ K) (h : Edge (Admissible4 K) w w') :
    particles w = particles w' := by
  obtain ⟨hw, hw', ⟨u, v, a, b, hab⟩⟩ := h
  have lr : ∀ s t : Word4, ¬ Admissible4 K (s ++ L :: R :: t) := fun s t ha =>
    ha 0 h0 ⟨s, t, by simp [factor4]⟩
  cases a <;> cases b <;> simp_all [particles, List.filter_append, isParticle]

/-- If `0 ∈ K`, the particle word is constant on every component. -/
theorem particles_reach (h0 : 0 ∈ K) (h : Reach (Admissible4 K) w w') :
    particles w = particles w' := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (particles_edge h0 e)

/-- **Paper I, Theorem 1.4 (second assertion).** If `0 ∈ K` and `a, c, e ≥ 1`, the graph
`G^x_K(a,b,c,e)` is disconnected: the admissible words `R^c L^a x^e o^b` and
`L^a x^e R^c o^b`, both of content `(a, b, c, e)`, are not joined by any path. -/
theorem disconnected (h0 : 0 ∈ K) (a b c e : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (he : 1 ≤ e) :
    ∃ w w' : Word4, content4 w = (a, b, c, e) ∧ content4 w' = (a, b, c, e) ∧
      Admissible4 K w ∧ Admissible4 K w' ∧ ¬ Reach (Admissible4 K) w w' := by
  let w1 : Word4 := List.replicate c R ++ (List.replicate a L ++
    (List.replicate e x ++ List.replicate b o))
  let w2 : Word4 := List.replicate a L ++ (List.replicate e x ++
    (List.replicate c R ++ List.replicate b o))
  have hx : ∀ t : Word4, first4 (List.replicate e x ++ t) = some x := by
    intro t
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    simp [List.replicate_succ, first4]
  have hbase : Admissible4 K (List.replicate b o) := by
    simpa using (admissible4_replicate b o (by decide) [] (K := K)).mpr admissible4_nil
  refine ⟨w1, w2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [w1, content4, List.count_replicate]
  · simp [w2, content4, List.count_replicate]
  · show Admissible4 K w1
    rw [admissible4_replicate c R (by decide), admissible4_replicate_L a _ (by simp [hx]),
      admissible4_replicate e x (by decide)]
    exact hbase
  · show Admissible4 K w2
    rw [admissible4_replicate_L a _ (by simp [hx]), admissible4_replicate e x (by decide),
      admissible4_replicate c R (by decide)]
    exact hbase
  · intro hr
    have hp := particles_reach h0 hr
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp [w1, w2, particles, List.filter_append, List.replicate_succ, isParticle] at hp

end Neutral
