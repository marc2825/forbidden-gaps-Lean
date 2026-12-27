import ForbiddenGaps.ShortTransfer

/-!
# The standard component and a short route to contact

The proof first uses the local obstruction, independently of any component
classification. Nonterminal words expose a descent. In a terminal word
containing both species, the absence of the obstruction supplies a low bond.
These constructions give the slide and flip budget of Paper II, Lemma 3.1.
-/
namespace Classification
open Words Words.Letter Gaps Slides Zero Reduction Packing Compartments

variable {K : Set ℕ} {w u v : Word} {i : ℕ}

/-- Positive multiplicities of both particles. -/
def Mixed (w : Word) := 0 < w.count L ∧ 0 < w.count R

/-- A contact reached with at most 2b slides followed by at most one flip.
Edges include the admissibility of both endpoints. -/
def ShortContact (K : Set ℕ) (w : Word) :=
  ∃ v n, Steps (SlideEdge K) w v n ∧ n ≤ 2 * w.count o ∧
    (Contact v ∨ ∃ z, Edge (Admissible K) v z ∧ Words.Flip v z ∧ Contact z)

/-- Both species are present if there is a bond. -/
theorem mixed_of_bond (b : IsBond w i) : Mixed w := by
  obtain ⟨j,_,l,r⟩ := b
  unfold Mixed
  rw [← count_skeleton w L (by decide),← count_skeleton w R (by decide)]
  exact ⟨List.count_pos_iff.mpr (List.mem_of_getElem? l),
    List.count_pos_iff.mpr (List.mem_of_getElem? r)⟩

/-- A terminal word containing both species has an LR bond. Otherwise
all adjacent bits would agree, since every descent is bracketed. -/
theorem terminal_bond (mix : Mixed w) (f : Final K w) : ∃ i, IsBond w i := by
  by_contra no
  have same (i : ℕ) (hi : i < (skeleton w).length) : bits w (i+1) = bits w 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega)]
      cases a : bits w (i+1) <;> cases b : bits w (i+1+1)
      · rfl
      · have d : Down w (i+1) := down_iff.mp ⟨by omega,hi,a,b⟩
        exact absurd ⟨_,(sides f d).1.1⟩ no
      · exact absurd ⟨i+1,bond_iff.mp ⟨by omega,hi,a,b⟩⟩ no
      · rfl
  unfold Mixed at mix
  rw [← count_skeleton w L (by decide),← count_skeleton w R (by decide)] at mix
  obtain ⟨i,l⟩ := List.getElem?_of_mem (List.count_pos_iff.mp mix.1)
  obtain ⟨j,r⟩ := List.getElem?_of_mem (List.count_pos_iff.mp mix.2)
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp l
  obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp r
  have eq := (same i hi).trans (same j hj).symm
  rw [(true_iff w i).mpr l,(false_iff hj).mpr r] at eq
  contradiction

/-- Gap zero at an LR bond exposes the actual adjacent letters. -/
theorem bond_contact (b : IsBond w i) (h : gz w i = 0) : Contact w := by
  obtain ⟨j,rfl,l,r⟩ := b
  obtain ⟨x,y,e,len⟩ := split_pair l r
  have sz := length_gaps w
  rw [e] at sz
  obtain ⟨u,v,eq,_⟩ := Flip.flip_coords x y (gaps w) L R sz (by
    rw [len,List.getD_eq_getElem?_getD]; exact h)
  rw [← e,decode_coords] at eq
  exact ⟨u,v,eq⟩

/-- Once a descent gap is zero, a single flip creates a contact. -/
theorem flip_contact (h0 : 0 ∉ K) (hw : Admissible K w) {n : ℕ}
    (p : Steps (SlideEdge K) w v n) (le : n ≤ 2 * w.count o)
    (d : Down v i) (z : gz v i = 0) : ShortContact K w := by
  obtain ⟨a,b,rfl⟩ := adjacent d z
  have hv := SlideReach.admissible p.reach hw
  exact ⟨_,_,p,le,.inr ⟨_,Flip.edge_RL_LR h0 hv,⟨a,b,.inr ⟨rfl,rfl⟩⟩,a,b,rfl⟩⟩

/-- The local contact bound follows without assuming that the main
component has already been classified. -/
theorem short_of_unblocked (h0 : 0 ∉ K) (hw : Admissible K w) (mix : Mixed w)
    (h : ¬ Blocked K w) : ShortContact K w := by
  by_cases low : ∃ i, Low K w i
  · obtain ⟨i,lo⟩ := low
    obtain ⟨v,n,p,le,z⟩ := ShortTransfer.low_gap hw lo
    exact ⟨_,_,p,le,.inl (bond_contact (isBond_of_skeleton (slideReach_skeleton p.reach) lo.1) z)⟩
  by_contra no
  have f : Final K w := by
    intro i d
    constructor
    · exact Nat.pos_of_ne_zero fun e =>
        no (flip_contact h0 hw (.nil _) (by omega) d e)
    intro j le free same
    by_contra ne
    obtain ⟨k,hk,ne',fk,sk,dist⟩ := ShortTransfer.nearby d le ne free same
    obtain ⟨v,n,p,cost,z⟩ := ShortTransfer.empty hw (down_iff.mpr d).2.1.le hk ne' fk
      (fun b => absurd b d.free) sk dist
    exact no (flip_contact h0 hw p cost (d.congr (slideReach_skeleton p.reach)) z)
  exact h ⟨f,terminal_bond mix f,fun i b => low ⟨i,b⟩⟩

/-- Nonobstructed words always reach the standard word. This includes the
empty word and words with only one particle species. -/
theorem to_normal (h0 : 0 ∉ K) (hw : Admissible K w) (h : ¬ Blocked K w) :
    Path K w (normal w) := by
  by_cases mix : Mixed w
  · obtain ⟨v,_,p,_,c|⟨z,e,_,c⟩⟩ := short_of_unblocked h0 hw mix h
    · exact via_contact h0 hw (SlideClasses.as_edges p).reach c
    · exact via_contact h0 hw ((SlideClasses.as_edges p).reach.tail e) c
  · apply binary
    by_contra! present
    exact mix ⟨List.count_pos_iff.mpr present.1,List.count_pos_iff.mpr present.2⟩

/-- If both species occur, the standard word contains a contact. -/
theorem normal_contact (h : Mixed w) : Contact (normal w) := by
  obtain ⟨k,he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h.1)
  obtain ⟨q,hf⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h.2)
  refine ⟨copies o (w.count o) ++ copies L k,copies R q,?_⟩
  rw [normal,he,hf,show copies L (k+1) = copies L k ++ [L] from List.replicate_succ',
      show copies R (q+1) = R :: copies R q from List.replicate_succ]
  simp

/-- A blocked class cannot contain the standard word. -/
theorem not_standard (hu : Admissible K u) (h : Blocked K u) :
    ¬ Path K u (normal u) := by
  intro p
  obtain ⟨i,bi⟩ := h.2.1
  obtain ⟨a,b,eq⟩ := normal_contact (mixed_of_bond bi)
  have n := blocked_slide hu h (closed hu h p)
  have hn := p.prop hu
  rw [eq] at n hn
  obtain ⟨j,bj,z⟩ := contact_gap a b
  exact n.2.2 j ⟨bj,by rw [← z]; exact SameBand.refl (gz_not_mem hn bj)⟩

/-- Membership in the component of m₀ is equivalent to absence of
the local obstruction. -/
theorem standard_iff (h0 : 0 ∉ K) (hw : Admissible K w) :
    Reach (Admissible K) w (normal w) ↔ ¬ Blocked K w :=
  ⟨fun p h => not_standard hw h p,to_normal h0 hw⟩

/-- Paper II 3.1. The main component here is literally reachability to m₀. -/
theorem short_contact (h0 : 0 ∉ K) (hw : Admissible K w) (mix : Mixed w)
    (main : Reach (Admissible K) w (normal w)) : ShortContact K w :=
  short_of_unblocked h0 hw mix ((standard_iff h0 hw).mp main)

end Classification
