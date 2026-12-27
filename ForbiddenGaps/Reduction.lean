import ForbiddenGaps.Transport

/-!
# Reducing words to terminal words

Paper I, Lemmas 3.2 and 3.3. Convert the one-based Boolean representation
to actual indices of a word, and prove that the descent reduction reaches a
terminal word. The reduction uses a whole-gap transport and one RL to LR
flip per iteration. Only the flip requires 0 outside K.
-/
namespace Reduction
open Words Words.Letter Gaps Slides Zero

variable {K : Set ℕ} {u v w : Word} {i j : ℕ}

/-- One-based Boolean particle coordinates, true for L. -/
def bits (w : Word) : Terminal.Skeleton :=
  fun i => decide ((skeleton w)[i-1]? = some L)

/-- An RL descent at paper index i. -/
def Down (w : Word) (i : ℕ) :=
  ∃ j, i = j+1 ∧ (skeleton w)[j]? = some R ∧ (skeleton w)[j+1]? = some L

/-- Terminality directly on words. Each descent has positive gap and is
the only free index in its compartment. -/
def Final (K : Set ℕ) (w : Word) :=
  ∀ i, Down w i → 0 < gz w i ∧ ∀ j, j ≤ (skeleton w).length →
    ¬ IsBond w j → Terminal.Same (IsTight K w) i j → j = i

/-- In range, false denotes R. Vacancies never occur in the skeleton. -/
theorem false_iff (h : j < (skeleton w).length) :
    bits w (j+1) = false ↔ (skeleton w)[j]? = some R := by
  have ne : (skeleton w)[j] ≠ o := by
    intro eq
    exact o_not_mem_skeleton w (eq ▸ List.getElem_mem h)
  simp only [bits,Nat.add_sub_cancel,List.getElem?_eq_getElem h]
  cases e : (skeleton w)[j] <;> simp_all

/-- True denotes L, with the index shifted by one. -/
theorem true_iff (w : Word) (j : ℕ) :
    bits w (j+1) = true ↔ (skeleton w)[j]? = some L := by simp [bits]

/-- The Boolean bond definition agrees exactly with an LR pair in the skeleton. -/
theorem bond_iff : Terminal.Bond (bits w) (skeleton w).length i ↔ IsBond w i := by
  constructor
  · rintro ⟨pos,lt,l,r⟩
    cases i with
    | zero => omega
    | succ j => exact ⟨j,rfl,(true_iff _ _).mp l,(false_iff lt).mp r⟩
  · rintro ⟨j,rfl,l,r⟩
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp r
    exact ⟨by omega,lt,(true_iff _ _).mpr l,(false_iff lt).mpr r⟩

/-- The Boolean descent definition agrees exactly with an RL pair. -/
theorem down_iff : Terminal.Descent (bits w) (skeleton w).length i ↔ Down w i := by
  constructor
  · rintro ⟨pos,lt,r,l⟩
    cases i with
    | zero => omega
    | succ j => exact ⟨j,rfl,(false_iff (by omega)).mp r,(true_iff _ _).mp l⟩
  · rintro ⟨j,rfl,r,l⟩
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp l
    exact ⟨by omega,lt,(false_iff (by omega)).mpr r,(true_iff _ _).mpr l⟩

/-- Tight bonds agree with the original slot predicate, including gap zero. -/
theorem tight_eq (w : Word) (K : Set ℕ) :
    Terminal.Tight (bits w) (skeleton w).length (gz w) (fun k => k ∉ K) = IsTight K w := by
  funext i
  apply propext
  simp [Terminal.Tight,bond_iff,IsTight]

/-- The two ways to state terminality coincide. -/
theorem final_iff :
    Final K w ↔ Terminal.Stuck (bits w) (skeleton w).length (gz w) (IsTight K w) := by
  simp only [Final,Terminal.Stuck,bond_iff,down_iff]

/-- Lemma 3.3 now applies to the skeleton and gaps of an actual terminal word. -/
theorem shape (h : Final K w) :
    Terminal.Shape (bits w) (skeleton w).length (gz w) (IsTight K w) := by
  rw [← tight_eq]
  apply Terminal.terminalShape
  rw [tight_eq]
  exact final_iff.mp h

/-- A descent cannot be a bond. -/
theorem Down.free (d : Down w i) : ¬ IsBond w i := by
  obtain ⟨j,rfl,r,_⟩ := d
  rintro ⟨k,e,l,_⟩
  have jk : j = k := by omega
  subst k; rw [r] at l; contradiction

/-- Descents are preserved by any change that keeps the skeleton. -/
theorem Down.congr (d : Down u i) (e : skeleton u = skeleton v) : Down v i := by
  unfold Down at *
  rwa [← e]

/-- Two consecutive known entries of a list split it at that exact index. -/
theorem split_pair {s : Word} {a b : Letter} (l : s[j]? = some a) (r : s[j+1]? = some b) :
    ∃ x y, s = x ++ a :: b :: y ∧ x.length = j := by
  obtain ⟨hl,el⟩ := List.getElem?_eq_some_iff.mp l
  obtain ⟨hr,er⟩ := List.getElem?_eq_some_iff.mp r
  refine ⟨s.take j,s.drop (j+2),?_,by simp [hl.le]⟩
  rw [← el,← er,List.getElem_cons_drop hr,List.getElem_cons_drop hl,List.take_append_drop]

/-- A descent with zero gap really gives an adjacent RL factor in the word. -/
theorem adjacent (d : Down w i) (h : gz w i = 0) : ∃ a b, w = a ++ R :: L :: b := by
  obtain ⟨j,rfl,r,l⟩ := d
  obtain ⟨x,y,e,len⟩ := split_pair r l
  have sz := length_gaps w
  rw [e] at sz
  obtain ⟨u,v,eq,_⟩ := Flip.flip_coords x y (gaps w) R L sz (by
    rw [len,List.getD_eq_getElem?_getD]; exact h)
  rw [← e,decode_coords] at eq
  exact ⟨u,v,eq⟩

/-- A slide path preserves inversion count and is also a path in the full graph. -/
theorem slide_facts (h : SlideReach K u v) : Reach (Admissible K) u v ∧ inv u = inv v := by
  induction h with
  | refl => exact ⟨.refl,rfl⟩
  | tail _ e ih =>
    exact ⟨ih.1.tail ⟨e.1,e.2.1,swap_iff.mpr (.inl e.2.2)⟩,ih.2.trans (Flip.inv_slide e.2.2)⟩

/-- Failure of terminality supplies a descent whose gap can be emptied. -/
theorem expose (hw : Admissible K w) (h : ¬ Final K w) :
    ∃ v i, SlideReach K w v ∧ Down v i ∧ gz v i = 0 := by
  by_contra no
  apply h
  intro i d
  constructor
  · exact Nat.pos_of_ne_zero fun e => no ⟨w,i,.refl,d,e⟩
  · intro j le free same
    by_contra ne
    obtain ⟨v,path,z⟩ := Transport.clear_gap hw (down_iff.mpr d).2.1.le le
      (Ne.symm ne) d.free free same
    exact no ⟨v,i,path,d.congr (slideReach_skeleton path),z⟩

/-- A nonterminal word can lose exactly one inversion by slides and one
admissible flip. -/
theorem decrease (h0 : 0 ∉ K) (hw : Admissible K w) (nf : ¬ Final K w) :
    ∃ v, Reach (Admissible K) w v ∧ inv w = inv v + 1 := by
  obtain ⟨u,i,p,d,z⟩ := expose hw nf
  obtain ⟨a,b,e⟩ := adjacent d z
  subst u
  obtain ⟨path,eq⟩ := slide_facts p
  exact ⟨_,path.tail (Flip.edge_RL_LR h0 (p.admissible hw)),eq.trans (Flip.inv_RL_LR a b)⟩

/-- Paper I, Lemma 3.2. Starting at any admissible word, reach a terminal
word of the same content with no larger inversion count. -/
theorem reduce (h0 : 0 ∉ K) (hw : Admissible K w) :
    ∃ v, Admissible K v ∧ Reach (Admissible K) w v ∧ w.Perm v ∧ Final K v ∧ inv v ≤ inv w := by
  suffices aux : ∀ n u, inv u ≤ n → Admissible K u →
      ∃ v, Reach (Admissible K) u v ∧ Final K v ∧ inv v ≤ inv u by
    obtain ⟨v,p,f,le⟩ := aux _ w le_rfl hw
    exact ⟨v,p.prop hw,p,p.perm,f,le⟩
  intro n
  induction n with
  | zero =>
    intro u le a
    by_cases h : Final K u
    · exact ⟨u,.refl,h,le_rfl⟩
    obtain ⟨_,_,e⟩ := decrease h0 a h
    omega
  | succ n ih =>
    intro u le a
    by_cases h : Final K u
    · exact ⟨u,.refl,h,le_rfl⟩
    obtain ⟨v,p,e⟩ := decrease h0 a h
    obtain ⟨x,q,f,b⟩ := ih v (by omega) (p.prop a)
    exact ⟨x,p.trans q,f,by omega⟩

end Reduction
