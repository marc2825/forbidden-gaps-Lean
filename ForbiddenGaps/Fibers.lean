import ForbiddenGaps.BondIndex
import ForbiddenGaps.Reindex

/-!
# The number W_j of words on each skeleton (Paper I, Theorem 1.5)

The constrained coordinates can be permuted to the first j slots.
The legal tuples at those positions are precisely the finite coefficient
count for D(y)^j / (1-y)^(m+1-j).
-/
namespace Counting
open Words Words.Letter Gaps Slides Classification Finset
variable {K : Set ℕ} {a b c m j : ℕ} {s w : Word}

/-- A vertex of the admissible graph of the given content. -/
def Vertex (K : Set ℕ) (a b c : ℕ) (w : Word) :=
  Content a b c w ∧ Admissible K w

/-- A gap vector on a skeleton with distinguished set S. -/
def Payload (K : Set ℕ) (b : ℕ) (S : Finset (Fin (m+1))) (z : Fin (m+1) → ℕ) :=
  (∑ k, z k) = b ∧ ∀ i ∈ S, z i ∉ K

/-- W_j, defined directly by enumerating gap vectors at the canonical slots. -/
noncomputable def W (K : Set ℕ) (m b j : ℕ) : ℕ := by
  classical
  exact ((tuples (m+1) b).filter (fun z => ∀ k ∈ standardSlots m j, z k ∉ K)).card

/-- The enumeration in W has exactly the intended membership condition. -/
theorem payload_size (K : Set ℕ) (m b j : ℕ) :
    Sized (Payload K b (standardSlots m j)) (W K m b j) := by
  classical
  unfold W
  refine ⟨_,fun z => ?_,rfl⟩
  rw [mem_filter,tuples,Finset.Nat.mem_antidiagonalTuple]; rfl

/-- A permutation transferring the constraint set preserves total and legality. -/
theorem payload_perm {S T : Finset (Fin (m+1))} (e : Equiv.Perm (Fin (m+1)))
    (matchSlots : ∀ k, k ∈ S ↔ e k ∈ T) (z : Fin (m+1) → ℕ) :
    Payload K b S (z ∘ e) ↔ Payload K b T z := by
  unfold Payload
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp e z]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h i hi
    obtain ⟨k,rfl⟩ := e.surjective i
    exact h k ((matchSlots k).mpr hi)
  · exact fun h i hi => h _ ((matchSlots i).mp hi)

/-- The number of legal vectors depends only on the number of constrained slots. -/
theorem slots_size (shape : Shapes a c j s) (K : Set ℕ) (b : ℕ) :
    Sized (Payload K b (slots (a+c) s)) (W K (a+c) b j) := by
  have le := tally_le shape
  have eq := (slots_card shape.length).trans shape.2.2.2
  obtain ⟨e,he⟩ := perm_slots (slots (a+c) s) (standardSlots (a+c) j)
    (eq.trans (standard_card (by omega)).symm)
  apply (payload_size K (a+c) b j).via (fun z => z ∘ e)
  · exact fun z p => (payload_perm e he z).mpr p
  · intro x y _ _ eq
    funext i
    obtain ⟨k,rfl⟩ := e.surjective i
    exact congrFun eq k
  · intro x p
    have inv : (x ∘ e.symm) ∘ e = x := by funext k; simp
    exact ⟨x ∘ e.symm,(payload_perm e he _).mp (by rwa [inv]),inv⟩

/-- W_0 counts all unrestricted gap vectors. -/
theorem W_zero (K : Set ℕ) (m b : ℕ) : W K m b 0 = (b+m).choose m := by
  classical
  simp [W,standardSlots,tuples,MassCount.card_antidiagonalTuple]

/-- Removing all slot constraints cannot decrease the number of vectors. -/
theorem W_le (K : Set ℕ) (m b j : ℕ) : W K m b j ≤ W K m b 0 := by
  apply (payload_size K m b j).mono (payload_size K m b 0)
  exact fun _ p => ⟨p.1,by simp [standardSlots]⟩

/-- Converting a word into a tuple preserves the slot constraints. -/
theorem vertex_payload (h : Vertex K a b c w) {z : Fin (a+c+1) → ℕ}
    (g : List.ofFn z = gaps w) : Payload K b (slots (a+c) (skeleton w)) z := by
  refine ⟨by rw [← List.sum_ofFn,g,sum_gaps,h.1.2.1],?_⟩
  intro k hk
  have val := gz_not_mem h.2 (pair_iff.mp ((slot_mem _ _).mp hk))
  change entry (gaps w) k.val ∉ K at val
  rwa [← g,entry_tuple] at val

/-- Decoding a legal payload on a prescribed skeleton gives an actual vertex. -/
theorem payload_vertex (shape : Shapes a c j s) {z : Fin (a+c+1) → ℕ}
    (p : Payload K b (slots (a+c) s) z) (sw : skeleton w = s) (g : gaps w = List.ofFn z) :
    Vertex K a b c w := by
  refine ⟨⟨?_,?_,?_⟩,legal ?_⟩
  · rw [← count_skeleton _ L (by decide),sw,shape.2.1]
  · rw [← sum_gaps,g,List.sum_ofFn,p.1]
  · rw [← count_skeleton _ R (by decide),sw,shape.2.2.1]
  · intro i hi
    have lt := (Reduction.bond_iff.mpr hi).2.1
    rw [sw,shape.length] at lt
    let k : Fin (a+c+1) := ⟨i,by omega⟩
    have mem : k ∈ slots (a+c) s := (slot_mem s k).mpr (by rw [← sw]; exact pair_iff.mpr hi)
    change entry (gaps w) k.val ∉ K
    rw [g,entry_tuple]
    exact p.2 k mem

/-- The exact cardinality W_j of the word family over any one such skeleton. -/
theorem fiber_size (shape : Shapes a c j s) (K : Set ℕ) (b : ℕ) :
    Sized (fun w => Vertex K a b c w ∧ skeleton w = s) (W K (a+c) b j) := by
  have e (z : Fin (a+c+1) → ℕ) := coords_decode
    (x := s) (z := List.ofFn z) ⟨shape.1,by rw [List.length_ofFn,shape.length]⟩
  apply (slots_size shape K b).via (fun z => decode s (List.ofFn z))
  · exact fun z p => ⟨payload_vertex shape p (e z).1 (e z).2,(e z).1⟩
  · intro x y _ _ eq
    have g := congrArg gaps eq
    rw [(e x).2,(e y).2] at g
    exact List.ofFn_injective g
  · rintro u ⟨v,rfl⟩
    obtain ⟨z,hz⟩ := as_tuple v.1.parts.1
    exact ⟨z,vertex_payload v hz,by rw [hz,decode_coords]⟩

/-- The exact size of the j-th layer of vertices. -/
theorem layer_size (K : Set ℕ) (a b c j : ℕ) :
    Sized (fun w => Vertex K a b c w ∧ tally (skeleton w) = j)
      (a.choose j * c.choose j * W K (a+c) b j) := by
  apply (shapes_size a c j).uniform skeleton
  · rintro w ⟨v,rfl⟩; exact v.1.shape
  · intro s shape
    apply (fiber_size shape K b).congr
    intro u
    exact ⟨fun h => ⟨⟨h.1,by rw [h.2,shape.2.2.2]⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

end Counting
