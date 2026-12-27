import ForbiddenGaps.Flip

/-!
# The reflection `σ`

Paper I, Section 2.3 (and Paper II, Section 2.2): `σ(w)` is obtained from `w` by reversing
it and exchanging the letters `L` and `R`. "Since `σ` maps `F_K` to itself, it induces a
graph isomorphism `G_K(a,b,c) → G_K(c,b,a)` that preserves `inv` and maps bonds to bonds
with the same gaps (in reversed order)."

This module proves: `σ` is an involution (`sigma_sigma`), exchanges the numbers of `L` and
`R` (`content_sigma`), fixes every forbidden factor (`sigma_factor`), preserves
admissibility (`admissible_sigma`), `inv` (`inv_sigma`), adjacent transpositions, slides,
flips, edges and reachability (`swap_sigma`, `slide_sigma`, `flip_sigma`, `edge_sigma`,
`reach_sigma`), and acts on coordinates by `σ` on the skeleton and reversal on the gap
vector (`skeleton_sigma`, `gaps_sigma`). No hypothesis on `K` is needed.
See ForbiddenGaps.Reflection for the effect on walls and jam parameters.
-/

namespace Symmetry

open Words Words.Letter Gaps

/-- Exchange `L` and `R`, fix `o`. -/
def swapLR : Letter → Letter
  | L => R
  | o => o
  | R => L

/-- `σ(w)`: reverse `w` and exchange `L` and `R`. -/
def sigma (w : Word) : Word := (w.map swapLR).reverse

variable {K : Set ℕ} {u v w w' : Word}

/-- Computation rule: the exchange sends `L` to `R`. -/
@[simp] theorem swapLR_L : swapLR L = R := rfl
/-- Computation rule: the exchange fixes the vacancy `o`. -/
@[simp] theorem swapLR_o : swapLR o = o := rfl
/-- Computation rule: the exchange sends `R` to `L`. -/
@[simp] theorem swapLR_R : swapLR R = L := rfl

/-- Exchanging `L` and `R` twice is the identity. -/
@[simp] theorem swapLR_swapLR (a : Letter) : swapLR (swapLR a) = a := by cases a <;> rfl

/-- The exchange of `L` and `R` is injective. -/
theorem swapLR_injective : Function.Injective swapLR := fun a b h => by
  simpa using congrArg swapLR h

/-- `σ` fixes the empty word. -/
@[simp] theorem sigma_nil : sigma [] = [] := rfl

/-- `σ(a w) = σ(w) ++ [σ(a)]`: the first letter becomes the last. -/
theorem sigma_cons (a : Letter) (w : Word) : sigma (a :: w) = sigma w ++ [swapLR a] := by
  simp [sigma]

/-- `σ(u v) = σ(v) σ(u)`. -/
theorem sigma_append (u v : Word) : sigma (u ++ v) = sigma v ++ sigma u := by
  simp [sigma]

/-- `σ` is an involution. -/
@[simp] theorem sigma_sigma (w : Word) : sigma (sigma w) = w := by
  simp [sigma, List.map_reverse, Function.comp_def]

/-- `σ` is injective (being an involution). -/
theorem sigma_injective : Function.Injective sigma := fun u v h => by
  simpa using congrArg sigma h

/-- `σ(w)` has as many `L` as `w` has `R`. -/
theorem count_sigma_L (w : Word) : (sigma w).count L = w.count R := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [sigma_cons, ih]

/-- `σ(w)` has as many vacancies as `w`. -/
theorem count_sigma_o (w : Word) : (sigma w).count o = w.count o := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [sigma_cons, ih]

/-- `σ(w)` has as many `R` as `w` has `L`. -/
theorem count_sigma_R (w : Word) : (sigma w).count R = w.count L := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [sigma_cons, ih]

/-- `σ` maps content `(a, b, c)` to `(c, b, a)`. -/
theorem content_sigma (w : Word) :
    content (sigma w) = ((content w).2.2, (content w).2.1, (content w).1) := by
  simp [content, count_sigma_L, count_sigma_o, count_sigma_R]

/-- `σ` fixes words consisting of vacancies only. -/
theorem sigma_replicate_o (n : ℕ) : sigma (List.replicate n o) = List.replicate n o := by
  simp [sigma, List.map_replicate, swapLR]

/-- `σ` maps every forbidden factor `L o^k R` to itself. -/
theorem sigma_factor (k : ℕ) : sigma (factor k) = factor k := by
  simp [sigma, factor, List.map_replicate, swapLR]

/-- `σ` preserves the factor relation. -/
theorem IsInfix.sigma {u w : Word} (h : u <:+: w) : sigma u <:+: sigma w :=
  List.reverse_infix.mpr (h.map swapLR)

/-- `σ` preserves `K`-admissibility, for every `K`. -/
theorem admissible_sigma : Admissible K (sigma w) ↔ Admissible K w := by
  have key : ∀ w : Word, Admissible K w → Admissible K (sigma w) := by
    intro w hw k hk hf
    exact hw k hk (by simpa [sigma_factor] using IsInfix.sigma hf)
  exact ⟨fun h => by simpa using key _ h, key w⟩

/-- `σ` preserves the inversion number. -/
theorem inv_sigma (w : Word) : inv (sigma w) = inv w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [sigma_cons, inv_append, ih, count_sigma_R, swapLR]
    all_goals omega

/-- `σ` maps adjacent transpositions to adjacent transpositions. -/
theorem swap_sigma (h : Swap w w') : Swap (sigma w) (sigma w') := by
  obtain ⟨u, v, a, b, hab⟩ := h
  have e : ∀ c d : Letter, sigma (u ++ c :: d :: v) = sigma v ++ swapLR d :: swapLR c :: sigma u :=
    fun c d => by simp [sigma_append, sigma_cons]
  rw [e, e]
  exact Swap.mk _ _ _ _ (fun h' => hab (swapLR_injective h').symm)

/-- `σ` maps slides to slides. -/
theorem slide_sigma (h : Slide w w') : Slide (sigma w) (sigma w') := by
  obtain ⟨u, v, p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · refine ⟨sigma v, sigma u, swapLR p, by cases p <;> simp_all [swapLR], Or.inr ⟨?_, ?_⟩⟩ <;>
      simp [sigma_append, sigma_cons, swapLR]
  · refine ⟨sigma v, sigma u, swapLR p, by cases p <;> simp_all [swapLR], Or.inl ⟨?_, ?_⟩⟩ <;>
      simp [sigma_append, sigma_cons, swapLR]

/-- `σ` maps flips to flips. -/
theorem flip_sigma (h : Flip w w') : Flip (sigma w) (sigma w') := by
  obtain ⟨u, v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨sigma v, sigma u, Or.inl ⟨by simp [sigma_append, sigma_cons, swapLR],
      by simp [sigma_append, sigma_cons, swapLR]⟩⟩
  · exact ⟨sigma v, sigma u, Or.inr ⟨by simp [sigma_append, sigma_cons, swapLR],
      by simp [sigma_append, sigma_cons, swapLR]⟩⟩

/-- `σ` is an automorphism of the edge relation of `G_K` (combined with `content_sigma`,
a graph isomorphism `G_K(a,b,c) → G_K(c,b,a)`). -/
theorem edge_sigma : Edge (Admissible K) (sigma w) (sigma w') ↔ Edge (Admissible K) w w' := by
  have key : ∀ w w' : Word, Edge (Admissible K) w w' →
      Edge (Admissible K) (sigma w) (sigma w') := fun w w' h =>
    ⟨admissible_sigma.mpr h.1, admissible_sigma.mpr h.2.1, swap_sigma h.2.2⟩
  exact ⟨fun h => by simpa using key _ _ h, key w w'⟩

/-- `σ` preserves reachability in `G_K` (it maps components to components). -/
theorem reach_sigma : Reach (Admissible K) (sigma w) (sigma w') ↔ Reach (Admissible K) w w' := by
  have key : ∀ w w' : Word, Reach (Admissible K) w w' →
      Reach (Admissible K) (sigma w) (sigma w') := by
    intro w w' h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ e ih => exact ih.tail (edge_sigma.mpr e)
  exact ⟨fun h => by simpa using key _ _ h, key w w'⟩

/-- `σ` in coordinates: skeleton `σ(x)` and reversed gap vector. -/
theorem sigma_decode {x : Word} {z : List ℕ} (h : Valid x z) :
    sigma (decode x z) = decode (sigma x) z.reverse := by
  obtain ⟨hx, hz⟩ := h
  induction x generalizing z with
  | nil =>
    match z, hz with
    | [n], _ => simp [decode, sigma_replicate_o]
  | cons p x ih =>
    match z, hz with
    | n :: zs, hz =>
      have hx' : o ∉ x := fun m => hx (List.mem_cons_of_mem _ m)
      have hlen : zs.reverse.length = (sigma x).length + 1 := by
        simp [sigma]; simpa using hz
      simp only [decode, List.headD_cons, List.tail_cons, sigma_append, sigma_cons,
        sigma_replicate_o, List.reverse_cons]
      rw [decode_append (swapLR p) (sigma x) [] zs.reverse [n] hlen, ih hx' (by simpa using hz)]
      simp [decode]

/-- `σ` acts on the skeleton by `σ`. -/
theorem skeleton_sigma (w : Word) : skeleton (sigma w) = sigma (skeleton w) := by
  have hv := valid_coords w
  have hv' : Valid (sigma (skeleton w)) (gaps w).reverse := by
    refine ⟨?_, by simp [sigma, hv.2]⟩
    intro hm
    simp only [sigma, List.mem_reverse, List.mem_map] at hm
    obtain ⟨a, ha, e⟩ := hm
    cases a <;> simp_all [swapLR, o_not_mem_skeleton]
  conv_lhs => rw [← decode_coords w, sigma_decode hv]
  exact (coords_decode hv').1

/-- `σ` reverses the gap vector, so bonds go to bonds with the same gaps in reversed order. -/
theorem gaps_sigma (w : Word) : gaps (sigma w) = (gaps w).reverse := by
  have hv := valid_coords w
  have hv' : Valid (sigma (skeleton w)) (gaps w).reverse := by
    refine ⟨?_, by simp [sigma, hv.2]⟩
    intro hm
    simp only [sigma, List.mem_reverse, List.mem_map] at hm
    obtain ⟨a, ha, e⟩ := hm
    cases a <;> simp_all [swapLR, o_not_mem_skeleton]
  conv_lhs => rw [← decode_coords w, sigma_decode hv]
  exact (coords_decode hv').2

end Symmetry
