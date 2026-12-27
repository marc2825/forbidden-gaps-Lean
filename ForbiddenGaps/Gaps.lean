import ForbiddenGaps.Words
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Skeleton, gap vector and inversion number

Paper I, Section 2.1 (and Paper II, Section 2.2): every word over `{L, o, R}` is written
uniquely as `w = o^{z_0} x_1 o^{z_1} x_2 ⋯ x_m o^{z_m}` with particles `x_i ∈ {L, R}`.
The *skeleton* is `x = x_1 ⋯ x_m` and the *gap vector* is `z = (z_0, …, z_m)`.

Encoding conventions used throughout the project:

* The skeleton is a `Word` (a list of letters) that contains no `o`; its list index `j`
  holds the paper's `x_{j+1}`.
* The gap vector is a `List ℕ` of length `m + 1`; its list index `i` holds the paper's
  `z_i` (here indices agree with the paper).
* `decode x z` is the word `o^{z_0} x_1 o^{z_1} ⋯ x_m o^{z_m}`; `Valid x z` says that
  `(x, z)` is a legitimate pair of coordinates (no `o` in `x`, and `|z| = |x| + 1`).
* The paper's bond `i ∈ {1, …, m-1}` (with `x_i x_{i+1} = L R`) is the list index
  `j = i - 1` of the skeleton with `x[j] = L`, `x[j+1] = R`, and its gap is `z[i] = z[j+1]`.

The inversion number `inv` counts pairs (an `R` before an `L`); see `inv_skeleton` for
the fact that it only depends on the skeleton, as in the paper's definition.
-/

namespace Gaps

open Words Words.Letter

/-- The skeleton: the subsequence of particles. -/
def skeleton : Word → Word
  | [] => []
  | L :: w => L :: skeleton w
  | o :: w => skeleton w
  | R :: w => R :: skeleton w

/-- Increase the first entry of a list by one. -/
def bump : List ℕ → List ℕ
  | [] => []
  | z :: zs => (z + 1) :: zs

/-- The gap vector `(z_0, …, z_m)`. -/
def gaps : Word → List ℕ
  | [] => [0]
  | L :: w => 0 :: gaps w
  | o :: w => bump (gaps w)
  | R :: w => 0 :: gaps w

/-- The word `o^{z_0} x_1 o^{z_1} ⋯ x_m o^{z_m}` with skeleton `x` and gap vector `z`. -/
def decode : Word → List ℕ → Word
  | [], z => List.replicate (z.headD 0) o
  | p :: x, z => List.replicate (z.headD 0) o ++ p :: decode x z.tail

/-- Legitimate coordinates: a skeleton without vacancies and one more gap than particles. -/
def Valid (x : Word) (z : List ℕ) : Prop := o ∉ x ∧ z.length = x.length + 1

/-- The inversion number: the number of pairs (an `R` before an `L`). On a skeleton this is
the paper's `inv(w) = #{i < j : x_i = R, x_j = L}` (Paper I, Section 2.3). -/
def inv : Word → ℕ
  | [] => 0
  | L :: w => inv w
  | o :: w => inv w
  | R :: w => w.count L + inv w

variable {K : Set ℕ} {u v w : Word} {x y : Word} {z z' zA zB : List ℕ}

/-- Computation rule: the empty word has the empty skeleton (`m = 0`). -/
@[simp] theorem skeleton_nil : skeleton [] = [] := rfl
/-- Computation rule: a leading `L` is the first letter of the skeleton. -/
@[simp] theorem skeleton_L (w : Word) : skeleton (L :: w) = L :: skeleton w := rfl
/-- Computation rule: vacancies do not appear in the skeleton. -/
@[simp] theorem skeleton_o (w : Word) : skeleton (o :: w) = skeleton w := rfl
/-- Computation rule: a leading `R` is the first letter of the skeleton. -/
@[simp] theorem skeleton_R (w : Word) : skeleton (R :: w) = R :: skeleton w := rfl
/-- Computation rule: the empty word has gap vector `(z_0) = (0)`. -/
@[simp] theorem gaps_nil : gaps [] = [0] := rfl
/-- Computation rule: a leading particle gives `z_0 = 0` followed by the gaps of the rest. -/
@[simp] theorem gaps_L (w : Word) : gaps (L :: w) = 0 :: gaps w := rfl
/-- Computation rule: a leading vacancy increases `z_0` by one. -/
@[simp] theorem gaps_o (w : Word) : gaps (o :: w) = bump (gaps w) := rfl
/-- Computation rule: a leading particle gives `z_0 = 0` followed by the gaps of the rest. -/
@[simp] theorem gaps_R (w : Word) : gaps (R :: w) = 0 :: gaps w := rfl
/-- Computation rule for `inv`: the empty word has no inversion. -/
@[simp] theorem inv_nil : inv [] = 0 := rfl
/-- Computation rule for `inv`: a leading `L` starts no pair (an `R` before an `L`). -/
@[simp] theorem inv_L (w : Word) : inv (L :: w) = inv w := rfl
/-- Computation rule for `inv`: vacancies are ignored. -/
@[simp] theorem inv_o (w : Word) : inv (o :: w) = inv w := rfl
/-- Computation rule for `inv`: a leading `R` forms a pair with every later `L`. -/
@[simp] theorem inv_R (w : Word) : inv (R :: w) = w.count L + inv w := rfl

/-! ## Basic properties -/

/-- The skeleton of a concatenation is the concatenation of the skeletons. -/
theorem skeleton_append : skeleton (u ++ v) = skeleton u ++ skeleton v := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp [ih]

/-- The skeleton contains no vacancy. -/
theorem o_not_mem_skeleton (w : Word) : o ∉ skeleton w := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp [ih]

/-- The skeleton has the same particles as the word. -/
theorem count_skeleton (w : Word) (p : Letter) (hp : p ≠ o) :
    (skeleton w).count p = w.count p := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> cases p <;> simp_all

/-- Increasing the first gap does not change the number of gaps. -/
theorem length_bump (z : List ℕ) : (bump z).length = z.length := by
  cases z <;> rfl

/-- Increasing the first gap increases the total by one. -/
theorem sum_bump (z : List ℕ) (hz : z ≠ []) : (bump z).sum = z.sum + 1 := by
  cases z with
  | nil => exact absurd rfl hz
  | cons a z => simp [bump]; omega

/-- The gap vector has `m + 1` entries. -/
theorem length_gaps (w : Word) : (gaps w).length = (skeleton w).length + 1 := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [length_bump, ih]

/-- A gap vector always has at least the entry `z_0`. -/
theorem gaps_ne_nil (w : Word) : gaps w ≠ [] := by
  intro h
  have := length_gaps w
  rw [h] at this
  simp at this

/-- The entries of the gap vector add up to the number of vacancies. -/
theorem sum_gaps (w : Word) : (gaps w).sum = w.count o := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [sum_bump _ (gaps_ne_nil w), ih]

/-- The number of particles `m = a + c`. -/
theorem length_skeleton (w : Word) : (skeleton w).length = w.count L + w.count R := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [ih] <;> omega

/-- The coordinates of a word are valid. -/
theorem valid_coords (w : Word) : Valid (skeleton w) (gaps w) :=
  ⟨o_not_mem_skeleton w, length_gaps w⟩

/-! ## Reconstruction and uniqueness -/

/-- Adding one to `z_0` prepends a vacancy to the decoded word. -/
theorem decode_bump (x : Word) (z : List ℕ) (hz : z ≠ []) :
    decode x (bump z) = o :: decode x z := by
  cases z with
  | nil => exact absurd rfl hz
  | cons a z => cases x <;> simp [decode, bump, List.replicate_succ]

/-- **Reconstruction.** A word is recovered from its skeleton and gap vector. -/
theorem decode_coords (w : Word) : decode (skeleton w) (gaps w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a
    · simp [decode, ih]
    · simp [decode_bump _ _ (gaps_ne_nil w), ih]
    · simp [decode, ih]

/-- Leading vacancies do not change the skeleton. -/
theorem skeleton_replicate_append (n : ℕ) (w : Word) :
    skeleton (List.replicate n o ++ w) = skeleton w := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- The word `o^n p w` (with `p` a particle) has gap vector `(n, gaps of w)`. -/
theorem gaps_replicate_append (n : ℕ) (p : Letter) (hp : p ≠ o) (w : Word) :
    gaps (List.replicate n o ++ p :: w) = n :: gaps w := by
  induction n with
  | zero => cases p <;> simp_all
  | succ n ih => simp [List.replicate_succ, ih, bump]

/-- A word of `n` vacancies has gap vector `(n)` and no particle. -/
theorem gaps_replicate (n : ℕ) : gaps (List.replicate n o) = [n] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih, bump]

/-- **Uniqueness.** Valid coordinates are the skeleton and gap vector of the decoded word.
So the representation `w = o^{z_0} x_1 ⋯ x_m o^{z_m}` is unique. -/
theorem coords_decode (h : Valid x z) : skeleton (decode x z) = x ∧ gaps (decode x z) = z := by
  obtain ⟨hx, hz⟩ := h
  induction x generalizing z with
  | nil =>
    match z, hz with
    | [n], _ => simp [decode, gaps_replicate,
        (by simpa using skeleton_replicate_append n [] : skeleton (List.replicate n o) = [])]
  | cons p x ih =>
    match z, hz with
    | n :: zs, hz =>
      have hp : p ≠ o := fun e => hx (e ▸ List.mem_cons_self)
      have hx' : o ∉ x := fun m => hx (List.mem_cons_of_mem _ m)
      obtain ⟨h1, h2⟩ := ih hx' (z := zs) (by simpa using hz)
      refine ⟨?_, ?_⟩
      · simp only [decode, List.headD_cons, List.tail_cons, skeleton_replicate_append]
        cases p <;> simp_all
      · simp only [decode, List.headD_cons, List.tail_cons]
        rw [gaps_replicate_append n p hp, h2]

/-- The decoding map is injective on valid coordinates. -/
theorem decode_injective {x' : Word} (h : Valid x z) (h' : Valid x' z')
    (e : decode x z = decode x' z') : x = x' ∧ z = z' := by
  have a := coords_decode h
  have b := coords_decode h'
  rw [e] at a
  exact ⟨a.1.symm.trans b.1, a.2.symm.trans b.2⟩

/-- A word equals `decode x z` for valid `(x, z)` iff `x` and `z` are its skeleton and
gap vector. -/
theorem eq_decode_iff (h : Valid x z) : w = decode x z ↔ skeleton w = x ∧ gaps w = z := by
  constructor
  · rintro rfl; exact coords_decode h
  · rintro ⟨rfl, rfl⟩; exact (decode_coords w).symm

/-! ## Concatenation in coordinates -/

/-- Splitting the skeleton at a particle splits the word:
`decode (x ++ p :: y) (zA ++ zB) = decode x zA ++ p :: decode y zB` when `|zA| = |x| + 1`. -/
theorem decode_append (p : Letter) (x y : Word) (zA zB : List ℕ)
    (h : zA.length = x.length + 1) :
    decode (x ++ p :: y) (zA ++ zB) = decode x zA ++ p :: decode y zB := by
  induction x generalizing zA with
  | nil =>
    match zA, h with
    | [n], _ => simp [decode]
  | cons q x ih =>
    match zA, h with
    | n :: zs, h =>
      simp only [List.cons_append, decode, List.headD_cons, List.tail_cons]
      rw [ih zs (by simpa using h)]
      simp

/-- Increasing the first entry commutes with appending entries on the right. -/
theorem bump_append (z z' : List ℕ) (hz : z ≠ []) : bump (z ++ z') = bump z ++ z' := by
  cases z with
  | nil => exact absurd rfl hz
  | cons a z => rfl

/-- Cutting a word just before a particle concatenates the gap vectors:
`gaps (u ++ p :: v) = gaps u ++ gaps v`. -/
theorem gaps_append_particle (u v : Word) (p : Letter) (hp : p ≠ o) :
    gaps (u ++ p :: v) = gaps u ++ gaps v := by
  induction u with
  | nil => cases p <;> simp_all
  | cons a u ih =>
    cases a
    · simp [ih]
    · simp [ih, bump_append _ _ (gaps_ne_nil u)]
    · simp [ih]

/-! ## Boundary data in coordinates -/

/-- The first particle is the first letter of the skeleton. -/
theorem first_eq (w : Word) : first w = (skeleton w).head? := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [ih]

/-- The leading vacancies are `z_0`. -/
theorem lead_eq (w : Word) : lead w = (gaps w).headD 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a
    · simp
    · cases hg : gaps w with
      | nil => exact absurd hg (gaps_ne_nil w)
      | cons n zs => simp [hg, bump] at ih ⊢; omega
    · simp

/-- The last particle is the last letter of the skeleton. -/
theorem last_eq (w : Word) : last w = (skeleton w).getLast? := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [last_cons, ih]
    cases a <;> simp [List.getLast?_cons]

/-- The trailing vacancies are `z_m`, the last gap. -/
theorem trail_eq (w : Word) : trail w = (gaps w).getLastD 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [trail_cons, last_eq, ih]
    have hl := length_gaps w
    cases hg : gaps w with
    | nil => exact absurd hg (gaps_ne_nil w)
    | cons n zs =>
      cases zs with
      | nil =>
        have hs : skeleton w = [] := by
          rw [hg] at hl; exact List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
        cases a <;> simp [hs, hg, bump]
      | cons k zs =>
        have hs : (skeleton w).getLast? ≠ none := by
          rw [hg] at hl
          intro h
          rw [List.getLast?_eq_none_iff] at h
          rw [h] at hl
          simp at hl
        cases a <;> simp [hs, hg, bump]

/-- Leading vacancies do not change the first particle. -/
theorem first_replicate_append (n : ℕ) (w : Word) :
    first (List.replicate n o ++ w) = first w := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- The first particle of `decode x z` is the first letter of the skeleton `x`. -/
theorem first_decode (h : Valid x z) : first (decode x z) = x.head? := by
  rw [first_eq, (coords_decode h).1]

/-- The leading vacancies of `decode x z` are `z_0`. -/
theorem lead_decode (h : Valid x z) : lead (decode x z) = z.headD 0 := by
  rw [lead_eq, (coords_decode h).2]

/-- The last particle of `decode x z` is the last letter of the skeleton `x`. -/
theorem last_decode (h : Valid x z) : last (decode x z) = x.getLast? := by
  rw [last_eq, (coords_decode h).1]

/-- The trailing vacancies of `decode x z` are `z_m`, the last gap. -/
theorem trail_decode (h : Valid x z) : trail (decode x z) = z.getLastD 0 := by
  rw [trail_eq, (coords_decode h).2]

/-! ## Admissibility in coordinates -/

/-- Increasing `z_0` leaves all other gaps unchanged. -/
theorem getElem?_bump_succ (z : List ℕ) (j : ℕ) : (bump z)[j + 1]? = z[j + 1]? := by
  cases z <;> rfl

/-- **Bonds.** A word is `K`-admissible iff every bond has an allowed gap: whenever
`x_i x_{i+1} = L R` (list indices `j = i - 1` and `j + 1`), the gap `z_i` (list index
`j + 1`) is not in `K`. Paper I, equation (3) and the sentence after it. -/
theorem admissible_iff_bonds (K : Set ℕ) (w : Word) :
    Admissible K w ↔ ∀ j, (skeleton w)[j]? = some L → (skeleton w)[j+1]? = some R →
      (gaps w).getD (j+1) 0 ∉ K := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [admissible_cons, ih]
    have hf : first w = (skeleton w)[0]? := by
      rw [first_eq]; cases skeleton w <;> rfl
    have hl : lead w = (gaps w).getD 0 0 := by
      rw [lead_eq]; cases gaps w <;> rfl
    cases a
    · -- `a = L`: the new possible bond is at list index 0.
      simp only [skeleton_L, gaps_L, forall_const, hf, hl]
      constructor
      · rintro ⟨h0, hrest⟩ j hj1 hj2
        cases j with
        | zero => simpa using h0 (by simpa using hj2)
        | succ j => simpa using hrest j (by simpa using hj1) (by simpa using hj2)
      · intro h
        refine ⟨fun hR => ?_, fun j hj1 hj2 => ?_⟩
        · simpa using h 0 rfl (by simpa using hR)
        · simpa using h (j + 1) (by simpa using hj1) (by simpa using hj2)
    · simp [getElem?_bump_succ]
    · simp only [skeleton_R, gaps_R]
      constructor
      · rintro ⟨-, hrest⟩ j hj1 hj2
        cases j with
        | zero => simp at hj1
        | succ j => simpa using hrest j (by simpa using hj1) (by simpa using hj2)
      · intro h
        refine ⟨by simp, fun j hj1 hj2 => ?_⟩
        simpa using h (j + 1) (by simpa using hj1) (by simpa using hj2)

/-! ## The inversion number -/

/-- `inv` of a concatenation: inversions inside each part plus (`R`s of `u`) times (`L`s of `v`). -/
theorem inv_append (u v : Word) : inv (u ++ v) = inv u + inv v + u.count R * v.count L := by
  induction u with
  | nil => simp
  | cons a u ih =>
    cases a <;> simp [ih, List.count_append]
    all_goals ring

/-- The number of pairs of positions `i < j` with an `R` at `i` and an `L` at `j`, written as
a double sum over positions (the literal form of the paper's definition of `inv`). -/
def pairCount (w : Word) : ℕ :=
  ∑ i ∈ Finset.range w.length, ∑ j ∈ Finset.range w.length,
    if i < j ∧ w[i]? = some R ∧ w[j]? = some L then 1 else 0

/-- The number of occurrences of a letter, written as a sum over positions. -/
theorem count_eq_sum (w : Word) (a : Letter) :
    w.count a = ∑ j ∈ Finset.range w.length, if w[j]? = some a then 1 else 0 := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.count_cons, ih]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      beq_iff_eq]

/-- The recursive `inv` counts exactly the pairs `i < j` with `w_i = R` and `w_j = L`. -/
theorem inv_eq_pairCount (w : Word) : inv w = pairCount w := by
  induction w with
  | nil => simp [pairCount]
  | cons a w ih =>
    unfold pairCount
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [Finset.sum_range_succ', List.getElem?_cons_succ, List.getElem?_cons_zero,
      Nat.lt_irrefl, Nat.not_lt_zero, false_and, if_false, add_zero, Nat.add_lt_add_iff_right,
      Nat.zero_lt_succ, true_and, Option.some.injEq]
    change inv (a :: w) = pairCount w + _
    rw [← ih]
    cases a
    · simp
    · simp
    · simp only [inv_R, true_and, count_eq_sum w L]
      omega

/-- `inv` only depends on the skeleton, as in the paper's definition. -/
theorem inv_skeleton (w : Word) : inv (skeleton w) = inv w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [ih, count_skeleton]

end Gaps
