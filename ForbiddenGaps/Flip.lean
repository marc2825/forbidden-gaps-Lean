import ForbiddenGaps.Gaps

/-!
# Flips: Paper I, Lemma 2.4 and Paper II, Lemma 2.3

Paper I, Lemma 2.4 (in the model of the introduction, `0 ∉ K`). Let `w` be admissible.

* (a) A flip at `i` that turns `x_i x_{i+1} = R L` into `L R` is always admissible.
* (b) A flip at `i` that turns `L R` into `R L` is admissible iff
  (`x_{i-1} = L ⇒ z_{i-1} ∈ A`) and (`x_{i+2} = R ⇒ z_{i+1} ∈ A`), where a condition on a
  non-existent letter is vacuous.

We first prove both parts for words `u ++ [R, L] ++ v` and `u ++ [L, R] ++ v` with
arbitrary `u, v` (`flip_RL_LR`, `flip_LR_RL_iff`). In this form `x_{i-1}` is the last
particle `last u` of `u` (absent if `u` has no particle), `z_{i-1}` is the number
`trail u` of trailing vacancies of `u`, `x_{i+2}` is the first particle `first v` of `v`,
and `z_{i+1}` is the number `lead v` of leading vacancies of `v`.
Then we restate them in skeleton coordinates (`flip_RL_LR_coords`, `flip_LR_RL_coords`)
and prove that flips in coordinates are exactly adjacent transpositions of words
(`flip_coords`, `skeleton_flip`, `gaps_flip`).

Part (a) needs only `0 ∉ K`; part (b) needs no hypothesis on `K` beyond the admissibility
of `w` (which already forces `0 ∉ K` because `w` contains `LR`).
Paper II, Lemma 2.3 is part (a) under Paper II's standing hypothesis `K ⊆ {1, 2, …}`.
-/

namespace Flip

open Words Words.Letter Gaps

variable {K : Set ℕ} {u v w w' : Word}

/-- Admissibility around a factor `RL`: the bonds that can touch it are the one ending in
its `R` (gap `trail u`) and the one starting at its `L` (gap `lead v`). -/
theorem admissible_RL (u v : Word) :
    Admissible K (u ++ R :: L :: v) ↔ Admissible K u ∧ (last u = some L → trail u ∉ K) ∧
      (first v = some R → lead v ∉ K) ∧ Admissible K v := by
  rw [admissible_append, admissible_cons, admissible_cons]
  simp only [first_R, lead_R, add_zero, forall_const, reduceCtorEq, true_and,
    IsEmpty.forall_iff]
  tauto

/-- Admissibility around a factor `LR`: its own bond has gap `0`, and no other bond can
touch it. -/
theorem admissible_LR (u v : Word) :
    Admissible K (u ++ L :: R :: v) ↔ Admissible K u ∧ 0 ∉ K ∧ Admissible K v := by
  rw [admissible_append, admissible_cons, admissible_cons]
  simp only [first_L, first_R, lead_R, Option.some.injEq, reduceCtorEq, false_implies,
    forall_const, true_and, implies_true, and_true]

/-- **Paper I, Lemma 2.4(a)** (word form). If `0 ∉ K`, a flip `RL → LR` inside an admissible
word gives an admissible word. The context `u, v` is arbitrary (possibly empty, possibly
without particles). -/
theorem flip_RL_LR (h0 : 0 ∉ K) (h : Admissible K (u ++ R :: L :: v)) :
    Admissible K (u ++ L :: R :: v) := by
  rw [admissible_RL] at h
  rw [admissible_LR]
  exact ⟨h.1, h0, h.2.2.2⟩

/-- **Paper I, Lemma 2.4(b)** (word form). Let `u ++ [L, R] ++ v` be admissible. The flip
`LR → RL` gives an admissible word iff
(the last particle of `u` is `L` ⇒ its gap `trail u` is allowed) and
(the first particle of `v` is `R` ⇒ its gap `lead v` is allowed).
If `u` (resp. `v`) has no particle, the corresponding condition is vacuous. -/
theorem flip_LR_RL_iff (h : Admissible K (u ++ L :: R :: v)) :
    Admissible K (u ++ R :: L :: v) ↔
      (last u = some L → trail u ∉ K) ∧ (first v = some R → lead v ∉ K) := by
  rw [admissible_LR] at h
  rw [admissible_RL]
  tauto

/-- Paper I, Lemma 2.4(b), boundary cases: if the particle before the factor `LR` is not `L`
(in particular, if `u` has no particle) and the particle after it is not `R` (in particular,
if `v` has no particle), then the flip `LR → RL` is admissible. -/
theorem flip_LR_RL_of_free (h : Admissible K (u ++ L :: R :: v)) (hu : last u ≠ some L)
    (hv : first v ≠ some R) : Admissible K (u ++ R :: L :: v) :=
  (flip_LR_RL_iff h).mpr ⟨fun e => absurd e hu, fun e => absurd e hv⟩

/-- Paper I, Lemma 2.4(a) as a statement about the graph: the flip `RL → LR` at an
admissible word is an edge of `G_K`. -/
theorem edge_RL_LR (h0 : 0 ∉ K) (h : Admissible K (u ++ R :: L :: v)) :
    Edge (Admissible K) (u ++ R :: L :: v) (u ++ L :: R :: v) :=
  ⟨h, flip_RL_LR h0 h, Swap.mk u v R L (by simp)⟩

/-- **Paper II, Lemma 2.3.** With Paper II's standing hypothesis `K ⊆ {1, 2, …}`, a flip
that turns a factor `RL` of an admissible word into `LR` is admissible. The proof is
`flip_RL_LR` (Paper I, Lemma 2.4(a)). -/
theorem paper2_lemma_2_3 (hK : ∀ k ∈ K, 1 ≤ k) (h : Admissible K (u ++ R :: L :: v)) :
    Admissible K (u ++ L :: R :: v) :=
  flip_RL_LR (fun h0 => absurd (hK 0 h0) (by decide)) h

/-! ## Flips in skeleton coordinates -/

/-- A flip leaves the skeleton unchanged outside the two exchanged particles. -/
theorem skeleton_flip (u v : Word) (p q : Letter) (hq : q ≠ o) :
    skeleton (u ++ p :: q :: v) = skeleton u ++ skeleton [p] ++ q :: skeleton v := by
  rw [skeleton_append, show p :: q :: v = [p] ++ q :: v from rfl, skeleton_append]
  cases q <;> simp_all

/-- Two adjacent particles have gap `0` between them, and exchanging them does not change
the gap vector: `gaps (u ++ p :: q :: v) = gaps u ++ 0 :: gaps v` for particles `p, q`.
Since `|gaps u| = |skeleton u| + 1`, the entry `0` sits at index `i = |skeleton u| + 1`,
the paper's `z_i` for the flip at `i`. -/
theorem gaps_flip (u v : Word) (p q : Letter) (hp : p ≠ o) (hq : q ≠ o) :
    gaps (u ++ p :: q :: v) = gaps u ++ 0 :: gaps v := by
  rw [gaps_append_particle u (q :: v) p hp]
  cases q <;> simp_all

/-- Splitting coordinates at a zero gap between two particles:
`decode (x ++ p :: q :: y) (zA ++ 0 :: zB) = decode x zA ++ p :: q :: decode y zB`. -/
theorem decode_flip (x y : Word) (zA zB : List ℕ) (p q : Letter)
    (h : zA.length = x.length + 1) :
    decode (x ++ p :: q :: y) (zA ++ 0 :: zB) = decode x zA ++ p :: q :: decode y zB := by
  rw [decode_append p x (q :: y) zA (0 :: zB) h]
  simp [decode]

/-- **Flips in coordinates are adjacent transpositions.** For valid coordinates whose
skeleton is `x ++ p :: q :: y` and whose gap at index `i = |x| + 1` is `0`, the words
`decode (x ++ p :: q :: y) z` and `decode (x ++ q :: p :: y) z` (same gap vector, exchanged
`x_i x_{i+1}`) differ by exchanging the adjacent letters `p q`. -/
theorem flip_coords (x y : Word) (z : List ℕ) (p q : Letter)
    (hz : z.length = (x ++ p :: q :: y).length + 1) (h0 : z.getD (x.length + 1) 0 = 0) :
    ∃ u v, decode (x ++ p :: q :: y) z = u ++ p :: q :: v ∧
      decode (x ++ q :: p :: y) z = u ++ q :: p :: v := by
  have hlen : x.length + 1 < z.length := by simp at hz; omega
  have hsplit : z = z.take (x.length + 1) ++ 0 :: z.drop (x.length + 2) := by
    have h1 : z[x.length + 1] = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some] at h0
      exact h0
    conv_lhs => rw [← List.take_append_drop (x.length + 1) z]
    rw [List.drop_eq_getElem_cons hlen, h1]
  have htake : (z.take (x.length + 1)).length = x.length + 1 := by
    simp; omega
  obtain ⟨zA, zB, rfl, hA⟩ : ∃ zA zB, z = zA ++ 0 :: zB ∧ zA.length = x.length + 1 :=
    ⟨_, _, hsplit, htake⟩
  exact ⟨decode x zA, decode y zB, decode_flip x y zA zB p q hA, decode_flip x y zA zB q p hA⟩

/-- **Paper I, Lemma 2.4(a)** (skeleton form). Let `w` have skeleton `x ++ [R, L] ++ y`
and gap vector `zA ++ 0 :: zB` with `|zA| = |x| + 1` (so the flip is at `i = |x| + 1` and
`z_i = 0`). If `0 ∉ K` and `w` is admissible, then so is the word with skeleton
`x ++ [L, R] ++ y` and the same gap vector. -/
theorem flip_RL_LR_coords (x y : Word) (zA zB : List ℕ) (h0 : 0 ∉ K)
    (h : zA.length = x.length + 1)
    (hw : Admissible K (decode (x ++ R :: L :: y) (zA ++ 0 :: zB))) :
    Admissible K (decode (x ++ L :: R :: y) (zA ++ 0 :: zB)) := by
  rw [decode_flip x y zA zB R L h] at hw
  rw [decode_flip x y zA zB L R h]
  exact flip_RL_LR h0 hw

/-- **Paper I, Lemma 2.4(b)** (skeleton form). Let `w` have skeleton `x ++ [L, R] ++ y` and
gap vector `zA ++ 0 :: zB` (valid coordinates; the flip is at `i = |x| + 1`). If `w` is
admissible, the flip to skeleton `x ++ [R, L] ++ y` is admissible iff
(`x_{i-1} = L ⇒ z_{i-1} ∉ K`) and (`x_{i+2} = R ⇒ z_{i+1} ∉ K`), where
`x_{i-1}` is the last letter of `x`, `z_{i-1}` the last entry of `zA`,
`x_{i+2}` the first letter of `y` and `z_{i+1}` the first entry of `zB`. When `x` or `y` is
empty the corresponding condition is vacuous. -/
theorem flip_LR_RL_coords (x y : Word) (zA zB : List ℕ) (hx : o ∉ x) (hy : o ∉ y)
    (hA : zA.length = x.length + 1) (hB : zB.length = y.length + 1)
    (hw : Admissible K (decode (x ++ L :: R :: y) (zA ++ 0 :: zB))) :
    Admissible K (decode (x ++ R :: L :: y) (zA ++ 0 :: zB)) ↔
      (x.getLast? = some L → zA.getLastD 0 ∉ K) ∧ (y.head? = some R → zB.headD 0 ∉ K) := by
  rw [decode_flip x y zA zB L R hA] at hw
  rw [decode_flip x y zA zB R L hA, flip_LR_RL_iff hw, last_decode ⟨hx, hA⟩,
    trail_decode ⟨hx, hA⟩, first_decode ⟨hy, hB⟩, lead_decode ⟨hy, hB⟩]

/-! ## The inversion number under slides and flips (Paper I, Section 2.3) -/

/-- A slide preserves `inv`. -/
theorem inv_slide (h : Slide w w') : inv w = inv w' := by
  obtain ⟨u, v, p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;>
    cases p <;> simp_all [inv_append]

/-- A flip `RL → LR` decreases `inv` by exactly one; equivalently a flip `LR → RL`
increases it by exactly one. -/
theorem inv_RL_LR (u v : Word) : inv (u ++ R :: L :: v) = inv (u ++ L :: R :: v) + 1 := by
  simp [inv_append]
  ring

/-- A flip `LR → RL` increases `inv` by exactly one. -/
theorem inv_LR_RL (u v : Word) : inv (u ++ L :: R :: v) + 1 = inv (u ++ R :: L :: v) :=
  (inv_RL_LR u v).symm

/-- Every flip changes `inv` by exactly one. -/
theorem inv_flip (h : Flip w w') : inv w = inv w' + 1 ∨ inv w' = inv w + 1 := by
  obtain ⟨u, v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact Or.inr (inv_RL_LR u v)
  · exact Or.inl (inv_RL_LR u v)

end Flip
