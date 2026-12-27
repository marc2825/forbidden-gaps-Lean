import ForbiddenGaps.GraphMass

/-!
# Paper I, full Proposition 1.5, finite counts

Use the stricter auxiliary rule requiring every LR gap to be zero.
Its entire j-th layer injects into the main component of the given rule.
The zero and one-species cases need no special conventions.
-/
namespace PaperI
open Words Gaps Slides Classification Counting
variable {K : Set ℕ} {a b c m j n E M : ℕ} {w : Word}

/-- Main vertices at a specified content, including all letters in the count. -/
def Inside (K : Set ℕ) (a b c : ℕ) (w : Word) :=
  Content a b c w ∧ Main K w

/-- The three counts are finite and the two parts form a disjoint partition. -/
theorem partition (K : Set ℕ) (a b c : ℕ) :
    ∃ M E, Sized (Inside K a b c) M ∧ Sized (Outside K a b c) E ∧
      Sized (Vertex K a b c) (M+E) := by
  have all := vertex_size K a b c
  obtain ⟨M,cm⟩ := all.subfamily (Q := Inside K a b c) fun _ h => ⟨h.1,h.2.1⟩
  obtain ⟨E,ce⟩ := all.subfamily (Q := Outside K a b c) fun _ h => h.1
  refine ⟨M,E,cm,ce,(cm.add ce (fun _ x y => y.2 x.2)).congr ?_⟩
  intro u
  constructor
  · exact fun h => h.elim (fun x => ⟨x.1,x.2.1⟩) And.left
  · intro g
    by_cases h : Main K u
    · exact .inl ⟨g.1,h⟩
    · exact .inr ⟨g,h⟩

/-- At most one full gap simplex is needed per positive exceptional layer. -/
theorem outside_upper (cnt : Sized (Outside K a b c) E) :
    E ≤ min a c * (a+b+c).choose b := by
  obtain ⟨e,h⟩ := exceptional_sizes K a b c
  have bound (i : ℕ) : e i ≤ (a+b+c).choose b := by
    have t := (exceptional_le (h i)).trans (W_le _ _ _ _)
    rw [W_zero,← Nat.choose_symm_add,show b+(a+c) = a+b+c by omega] at t
    exact t
  rw [cnt.unique (outside_size h)]
  generalize min a c = d
  induction d with
  | zero => simp [Mass.terms]
  | succ d ih =>
    rw [Mass.terms,Nat.succ_mul]
    exact Nat.add_le_add ih (bound _)

/-- Forcing the first j slots to be zero leaves all weak compositions
of b into the remaining m+1-j slots available. -/
theorem packed_slots (le : j ≤ m) (b : ℕ) :
    (m-j+b).choose b ≤ W {i | 0 < i} m b j := by
  let f : List ℕ → List ℕ := fun z => List.replicate j 0 ++ z
  have small := (parts (m-j) b).image f (fun _ _ _ _ eq => List.append_cancel_left eq)
  have big := (payload_size {i | 0 < i} m b j).image List.ofFn
    (fun _ _ _ _ eq => List.ofFn_injective eq)
  apply small.mono big
  rintro _ ⟨z,⟨len,sum⟩,rfl⟩
  have l : (f z).length = m+1 := by simp only [f,List.length_append,List.length_replicate,len]; omega
  obtain ⟨t,ht⟩ := as_tuple l
  refine ⟨t,⟨?_,?_⟩,ht⟩
  · rw [← List.sum_ofFn,ht]
    simp [f,sum]
  · intro k hk
    have lt := (Finset.mem_filter.mp hk).2
    have e : t k = 0 := by
      rw [← entry_tuple t k,ht,entry]
      unfold f
      rw [List.getElem?_append_left (by simpa using lt)]
      simp [lt]
    change ¬ 0 < t k
    omega

/-- Every fully packed word lies in the main component when zero is allowed. -/
theorem packed_inside (h0 : 0 ∉ K) (g : Admissible {i | 0 < i} w) : Main K w := by
  have gap (i) (h : IsBond w i) : gz w i = 0 :=
    Nat.eq_zero_of_not_pos (gz_not_mem g h)
  have ad : Admissible K w := legal fun i h => by rw [gap i h]; exact h0
  refine ⟨ad,fun e => ?_⟩
  obtain ⟨_,⟨i,bond⟩,none⟩ := (blocked_iff ad).mpr e
  apply none i
  exact ⟨bond,by rw [gap i bond]; exact SameBand.refl h0⟩

/-- Each two-run-choice factor and each free composition gives a different
main word. This includes j=0 and the empty word. -/
theorem inside_lower (h0 : 0 ∉ K) (cnt : Sized (Inside K a b c) M)
    (le : j ≤ min a c) :
    a.choose j * c.choose j * (a+b+c-j).choose b ≤ M := by
  have h := (layer_size {i | 0 < i} a b c j).mono cnt
    (fun _ p => ⟨p.1.1,packed_inside h0 p.1.2⟩)
  rw [show a+b+c-j = a+c-j+b by omega]
  exact (Nat.mul_le_mul_left _ (packed_slots (show j ≤ a+c by omega) b)).trans h

/-- Both finite inequalities of full Proposition 1.5, for the same actual
vertex sets, simultaneously for every admissible choice of j. -/
theorem dominance_counts (h0 : 0 ∉ K) (a b c : ℕ) :
    ∃ M E, Sized (Inside K a b c) M ∧ Sized (Outside K a b c) E ∧
      E ≤ min a c * (a+b+c).choose b ∧
      ∀ j ≤ min a c, a.choose j * c.choose j * (a+b+c-j).choose b ≤ M := by
  obtain ⟨m,e,x,y,_⟩ := partition K a b c
  exact ⟨m,e,x,y,outside_upper y,fun _ hj => inside_lower h0 x hj⟩

end PaperI
