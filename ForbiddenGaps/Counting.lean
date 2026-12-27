import ForbiddenGaps.Coordinates
import ForbiddenGaps.MassCount

/-!
# Counting finite families of words by their gap lists

An explicit finite set with a membership equivalence avoids any assumption
that a family is finite. In particular an empty family cannot be confused
with an infinite one. The gap list enumerator uses the stars-and-bars result
of MassCount. Every image used to count words has a proved inverse on its image.
-/
namespace Counting
open Words Words.Letter Gaps Slides Classification
open Finset

/-- A finite enumeration without multiplicities, of the specified size. -/
def Sized {α : Type*} (P : α → Prop) (n : ℕ) :=
  ∃ s : Finset α, (∀ x, x ∈ s ↔ P x) ∧ s.card = n

variable {α β : Type*} {P Q : α → Prop} {T : β → Prop} {n m a b c i r s : ℕ}

/-- Extensionally equal predicates count the same objects. -/
theorem Sized.congr (h : Sized P n) (e : ∀ x, P x ↔ Q x) : Sized Q n := by
  obtain ⟨u,mem,card⟩ := h
  exact ⟨u,fun x => (mem x).trans (e x),card⟩

/-- Two exact finite counts of the same family coincide. -/
theorem Sized.unique (h : Sized P n) (k : Sized P m) : n = m := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact congrArg Finset.card (Finset.ext fun x => (hu x).trans (hv x).symm)

/-- The cardinality is positive exactly for inhabited families. -/
theorem Sized.positive (h : Sized P n) : 0 < n ↔ ∃ x, P x := by
  obtain ⟨u,hu,rfl⟩ := h
  rw [Finset.card_pos]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,(hu x).mp hx⟩,fun ⟨x,hx⟩ => ⟨x,(hu x).mpr hx⟩⟩

/-- Independent choices multiply the two finite counts. -/
theorem Sized.prod (h : Sized P n) (k : Sized T m) :
    Sized (fun p : α × β => P p.1 ∧ T p.2) (n*m) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact ⟨u ×ˢ v,fun p => by simp only [mem_product,hu,hv],card_product _ _⟩

/-- An injective and exhaustive parametrization transfers the exact count. -/
theorem Sized.via (h : Sized P n) (f : α → β)
    (sound : ∀ x, P x → T (f x))
    (inj : ∀ x y, P x → P y → f x = f y → x = y)
    (onto : ∀ y, T y → ∃ x, P x ∧ f x = y) : Sized T n := by
  classical
  obtain ⟨u,hu,rfl⟩ := h
  refine ⟨u.image f,?_,Finset.card_image_iff.mpr ?_⟩
  · intro y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact sound x ((hu x).mp hx)
    · intro hy
      obtain ⟨x,hx,eq⟩ := onto y hy
      exact ⟨x,(hu x).mpr hx,eq⟩
  · intro x hx y hy e
    exact inj x y ((hu x).mp hx) ((hu y).mp hy) e

/-- The family of all weak compositions of b into n slots. -/
def Parts (n b : ℕ) (z : List ℕ) := z.length = n ∧ z.sum = b

/-- A content predicate on the actual three-letter word. -/
def Content (a b c : ℕ) (w : Word) :=
  w.count L = a ∧ w.count o = b ∧ w.count R = c

/-- Read a consecutive interval as a list of the indicated length. -/
def segment (f : ℕ → ℕ) (p n : ℕ) := List.ofFn (fun i : Fin n => f (p+i.val))

/-- The number of entries depends only on the requested interval length. -/
@[simp] theorem length_segment (f : ℕ → ℕ) (p n : ℕ) : (segment f p n).length = n := by
  simp [segment]

/-- Lookup is by offset from the left boundary. -/
theorem segment_get (f : ℕ → ℕ) (p : ℕ) (hi : i < n) :
    (segment f p n)[i]? = some (f (p+i)) := by
  simp [segment,hi]

/-- Adjacent segments concatenate, including a zero-length piece. -/
theorem segment_append (f : ℕ → ℕ) (p m n : ℕ) :
    segment f p m ++ segment f (p+m) n = segment f p (m+n) := by
  apply List.ext_getElem?
  intro k
  by_cases h : k < m
  · rw [List.getElem?_append_left (by simpa using h),segment_get _ _ h,
      segment_get _ _ (show k < m+n by omega)]
  · rw [List.getElem?_append_right (by simp; omega),length_segment]
    by_cases le : k < m+n
    · rw [segment_get _ _ (by omega : k-m < n),segment_get _ _ le,
        show p+m+(k-m) = p+k by omega]
    · rw [List.getElem?_eq_none (by simp; omega : (segment f (p+m) n).length ≤ k-m),
        List.getElem?_eq_none (by simp; omega : (segment f p (m+n)).length ≤ k)]

/-- Segment coordinates recover a complete list from its zero-extended values. -/
theorem segment_list (z : List ℕ) :
    segment (fun i => (z[i]?).getD 0) 0 z.length = z := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < z.length
  · rw [segment_get _ _ hi,zero_add,List.getElem?_eq_getElem hi]; rfl
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi :
        (segment (fun i => (z[i]?).getD 0) 0 z.length).length ≤ i),
      List.getElem?_eq_none (Nat.le_of_not_lt hi)]

/-- The segment sum uses the usual paper indexing. -/
theorem segment_sum (f : ℕ → ℕ) (p n : ℕ) :
    (segment f p n).sum = ∑ i ∈ Finset.range n, f (p+i) := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [← segment_append,List.sum_append,ih,Finset.sum_range_succ]
    simp [segment,List.ofFn_succ]

/-- The first n gaps have total pre w n. -/
theorem prefix_sum (w : Word) (n : ℕ) : (segment (gz w) 0 n).sum = pre w n := by
  simp [segment_sum,pre]

/-- The entire gap list is the initial segment of its coordinate function. -/
theorem all_gaps (w : Word) : segment (gz w) 0 ((skeleton w).length+1) = gaps w := by
  rw [← length_gaps]; exact segment_list _

/-- Reading the first n entries of a concatenation recovers its left part. -/
theorem segment_left {w : Word} {x y : List ℕ} (h : gaps w = x ++ y) :
    segment (gz w) 0 x.length = x := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < x.length
  · rw [segment_get _ _ hk,zero_add,gz,h,List.getElem?_append_left hk,
        List.getElem?_eq_getElem hk]; rfl
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hk :
          (segment (gz w) 0 x.length).length ≤ k),
      List.getElem?_eq_none (Nat.le_of_not_lt hk)]

/-- A tuple whose sum is b is an element of the finite antidiagonal. -/
def tuples (n b : ℕ) := Finset.Nat.antidiagonalTuple n b

/-- All lists of a prescribed length are of the form List.ofFn. -/
theorem as_tuple {z : List ℕ} (h : z.length = n) :
    ∃ t : Fin n → ℕ, List.ofFn t = z := by
  subst n
  exact ⟨z.get,List.ofFn_get _⟩

/-- Stars and bars, for lists including the one-slot and zero-load cases. -/
theorem parts (m b : ℕ) : Sized (Parts (m+1) b) ((m+b).choose b) := by
  have h : Sized (fun t : Fin (m+1) → ℕ => ∑ i, t i = b) ((m+b).choose b) := by
    refine ⟨tuples _ _,fun _ => Finset.Nat.mem_antidiagonalTuple,?_⟩
    rw [tuples,MassCount.card_antidiagonalTuple,Nat.add_comm b m,Nat.choose_symm_add]
  apply h.via List.ofFn
  · intro t ht; exact ⟨List.length_ofFn,by rw [List.sum_ofFn]; exact ht⟩
  · exact fun _ _ _ _ e => List.ofFn_injective e
  · rintro z ⟨len,sum⟩
    obtain ⟨t,rfl⟩ := as_tuple len
    exact ⟨t,by rwa [List.sum_ofFn] at sum,rfl⟩

/-- Any two words with the specified counts are permutations. -/
theorem Content.perm {u v : Word} (x : Content a b c u) (y : Content a b c v) :
    u.Perm v := by
  apply List.perm_iff_count.mpr
  intro t
  cases t
  · exact x.1.trans y.1.symm
  · exact x.2.1.trans y.2.1.symm
  · exact x.2.2.trans y.2.2.symm

/-- The sum of the outer particle counts is the skeleton length. -/
theorem Content.size {w : Word} (h : Content a b c w) :
    (skeleton w).length = a+c := by rw [length_skeleton,h.1,h.2.2]

/-- A vertex with the fixed content has a gap list in the corresponding simplex. -/
theorem Content.parts {w : Word} (h : Content a b c w) : Parts (a+c+1) b (gaps w) :=
  ⟨by rw [length_gaps,h.size],by rw [sum_gaps,h.2.1]⟩

/-- Legal gap conditions may be checked only on actual LR bonds. -/
theorem legal {K : Set ℕ} {w : Word} (h : ∀ i, IsBond w i → gz w i ∉ K) :
    Admissible K w := by
  apply (admissible_iff_bonds _ _).mpr
  intro j a b
  rw [List.getD_eq_getElem?_getD]
  exact h _ ⟨j,rfl,a,b⟩

end Counting
