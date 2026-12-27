import ForbiddenGaps.ComponentCount

/-!
# Paper I, Lemma 3.3 on actual skeletons

Particle positions in the manuscript are one-based. A bond indexed i
uses particles i and i+1. The intervening gap is numbered i in Lean too.
-/
namespace PaperI
open Words Words.Letter Gaps Slides Reduction Classification Counting Packing
variable {K : Set ℕ} {w : Word} {h i a b c f l p q : ℕ}

/-- Exactly h adjacent LR blocks, without an initial or final run. -/
def pairs : ℕ → Word
  | 0 => []
  | h+1 => L :: R :: pairs h

/-- Each alternating block contributes two particles. -/
theorem pairs_length (h : ℕ) : (pairs h).length = 2*h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [pairs,ih]; omega

/-- Even zero-based positions in the repeated block are L. -/
theorem pairs_get (hi : i < 2*h) :
    (pairs h)[i]? = some (if i%2 = 0 then L else R) := by
  induction h generalizing i with
  | zero => omega
  | succ h ih =>
    rcases i with _|⟨_|i⟩
    · rfl
    · rfl
    · change (pairs h)[i]? = _
      rw [ih (by omega)]
      have e : (i+2)%2 = i%2 := by omega
      rw [e]

/-- Identify the three runs from an in-range test for the letter L. -/
theorem read_runs (len : (skeleton w).length = p+2*h+q)
    (test : ∀ i < (skeleton w).length, bits w (i+1) = true ↔
       i < p ∨ (i < p+2*h ∧ (i-p)%2 = 0)) :
    skeleton w = List.replicate p L ++ pairs h ++ List.replicate q R := by
  apply List.ext_getElem?
  intro j
  by_cases lt : j < (skeleton w).length
  · have left (t : j < p ∨ (j < p+2*h ∧ (j-p)%2 = 0)) :=
      (true_iff w j).mp ((test j lt).mpr t)
    have right (t : ¬ (j < p ∨ (j < p+2*h ∧ (j-p)%2 = 0))) :
        (skeleton w)[j]? = some R := by
      apply (false_iff lt).mp
      have ne := mt (test j lt).mp t
      cases e : bits w (j+1) <;> simp_all
    by_cases a : j < p+2*h
    · rw [List.getElem?_append_left (by simpa only
        [List.length_append,List.length_replicate,pairs_length] using a)]
      by_cases b : j < p
      · rw [List.getElem?_append_left (by simpa using b),left (.inl b)]
        simp [b]
      · rw [List.getElem?_append_right (by simp; omega),List.length_replicate,
          pairs_get (by omega)]
        split
        · exact left (by omega)
        · exact right (by omega)
    · rw [List.getElem?_append_right (by simp only
        [List.length_append,List.length_replicate,pairs_length]; omega),right (by omega)]
      simp [pairs_length,show j-(p+2*h) < q by omega]
  · rw [List.getElem?_eq_none (by omega : (skeleton w).length ≤ j),
      List.getElem?_eq_none (by simp only
        [List.length_append,List.length_replicate,pairs_length]; omega)]

/-- With no tight bonds, the sorted skeleton includes both degenerate cases. -/
theorem no_tight (con : Content a b c w) (fin : Final K w)
    (sorted : ∀ u v, 1 ≤ u → u < v → v ≤ (skeleton w).length →
      bits w u = false → bits w v = false) :
    skeleton w = List.replicate a L ++ List.replicate c R := by
  have len := con.size
  have test (i : ℕ) (hi : i < (skeleton w).length) : bits w (i+1) = true ↔ i < a := by
    by_cases empty : a = 0
    · have absent := List.count_eq_zero.mp ((count_skeleton w L (by decide)).trans
        (con.1.trans empty))
      rw [Reduction.true_iff]
      exact ⟨fun e => (absent (List.mem_of_getElem? e)).elim,fun t => by omega⟩
    by_cases right : c = 0
    · have absent := List.count_eq_zero.mp ((count_skeleton w R (by decide)).trans
        (con.2.2.trans right))
      have ne : bits w (i+1) ≠ false :=
        fun e => absent (List.mem_of_getElem? ((false_iff hi).mp e))
      cases e : bits w (i+1)
      · exact (ne e).elim
      · exact ⟨fun _ => by omega,fun _ => rfl⟩
    have mix : Mixed w := by unfold Mixed; rw [con.1,con.2.2]; omega
    obtain ⟨k,bond⟩ := terminal_bond mix fin
    have flat (j) (d : Down w j) : False := by
      obtain ⟨pos,lt,x,y⟩ := down_iff.mpr d
      have e := sorted j (j+1) pos (by omega) lt x
      simp [y] at e
    have pat := wall_pattern flat bond
    have count := pattern_count pat
    rw [con.1] at count
    exact (pat.2.2 (i+1) (by omega) hi).trans (by omega)
  have e := read_runs (p := a) (h := 0) (q := c) (w := w) (by omega)
    (fun i hi => (test i hi).trans (by omega))
  simpa [pairs] using e

end PaperI
