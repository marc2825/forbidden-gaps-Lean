import ForbiddenGaps.CellFactors

/-!
# Paper II, literal aligned factors in Lemma 4.5

Recover a single list of pairs of cells from the recursive Tandem
relation. Both outputs use this same list of cuts, the same packet,
and the common original length in the two cost bounds.
-/
namespace PaperII
open Words Words.Letter Compartments Gaps Metrics Classification Counting
variable {K I J : Set ℕ} {u v w : Word} {a b c n m s t p i j k d : ℕ}

open Partitioning Stocks Passage Symmetry Packing
variable {X Y : Letter}

/-- Literal endpoints and packed LR gaps for one cell. -/
def CellEnds (X : Letter) (p : ℕ) (u : Word) :=
  (∃ t, u = L :: t) ∧
  (X = R → ∃ a, u = a ++ L :: copies o p) ∧
  (X = o → ∃ a, u = a ++ [R]) ∧
  ∀ i, Slides.IsBond u i → Slides.gz u i = 0

/-- A paired cell as in the manuscript. Counts refer to the common
passive projection, and the upper alternative uses 5 and 4p+1. -/
def AlignedCell (X Y : Letter) (p : ℕ) (q : Word × Word) :=
  let s := erase X q.1
  s = erase X q.2 ∧ 2 ≤ s.count L ∧ p ≤ s.count Y ∧
    (s.count L ≤ 5 ∨ s.count Y ≤ 4*p+1) ∧
    CellEnds X p q.1 ∧ CellEnds X p q.2

/-- Convert the uniform cap into the two literal right-end conditions. -/
theorem cell_ends (f : Mode X Y) (h : Block X Y p i j u) : CellEnds X p u := by
  obtain ⟨z,e⟩ := h.ends
  refine ⟨h.begins,?_,?_,Scan.packed_iff.mp h.packed⟩
  · intro r
    have t : Y = o := by rcases f with ⟨s,_⟩|⟨_,s⟩ <;> simp_all
    exact ⟨z,by simpa [endWord,t] using e⟩
  · intro r
    have t : Y = R := by rcases f with ⟨_,s⟩|⟨s,_⟩ <;> simp_all
    exact ⟨z,by simpa [endWord,t] using e⟩

/-- The formal block inequalities imply the manuscript inequalities
on the projection itself, including the disjunctive upper bound. -/
theorem aligned_cell (f : Mode X Y) (h : Block X Y p i j u) (g : Block X Y p i j v) :
    AlignedCell X Y p (u,v) := by
  have c := Partitioning.counts f u
  have a := c.1.trans h.left
  have b := c.2.trans h.other
  have lo := h.large
  have hi := h.small
  refine ⟨h.fixed.trans g.fixed.symm,?_,?_,?_,cell_ends f h,cell_ends f g⟩ <;>
    simp only [a,b] <;> omega

/-- The list records the same number of factors on both sides.
Its concatenations reproduce the two middle words exactly. -/
theorem factors (f : Mode X Y) (h : Tandem X Y p u v) :
    ∃ qs : List (Word × Word), u = qs.flatMap Prod.fst ∧ v = qs.flatMap Prod.snd ∧
      ∀ q ∈ qs, AlignedCell X Y p q := by
  induction h with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | @cons i j x y u v a b _ ih =>
    obtain ⟨qs,rfl,rfl,h⟩ := ih
    refine ⟨(x,y)::qs,rfl,rfl,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|mem
    · exact aligned_cell f a b
    exact h _ mem

/-- The target with fixed prefix, paired cells, residual packet and
the reflected right end. -/
def cellWord (p : ℕ) (xs packet : Word) :=
  (Stocks.J p ++ H) ++ xs ++ packet ++ sigma (F p)

/-- Lemma 4.5. A single packet and common length work for both
wrapped inputs. The witness exposes every pair of aligned cells. -/
theorem lemma_4_5 (f : Mode X Y) (hp : 2 ≤ p) (h0 : 0 ∉ K)
    (mid : p ∉ K) (high : p+1 ∉ K) (q : u.Perm v)
    (gu : Admissible K u) (gv : Admissible K v) (same : erase X u = erase X v) :
    ∃ (qs : List (Word × Word)) (packet : Word),
      (∀ z ∈ qs, AlignedCell X Y p z) ∧
      (∃ w, packet = L :: w) ∧ (∃ w, packet = w ++ [R]) ∧
      Budget K (wrap p u) (cellWord p (qs.flatMap Prod.fst) packet)
        (rate p*(wrap p u).length) ∧
      Budget K (wrap p v) (cellWord p (qs.flatMap Prod.snd) packet)
        (rate p*(wrap p u).length) := by
  obtain ⟨x,y,t,c,l,r⟩ := Partitioning.lemma_4_5 f ⟨h0,mid,high⟩ hp gu gv same
  obtain ⟨qs,rfl,rfl,h⟩ := factors f t
  have len : (wrap p v).length = (wrap p u).length := by
    simp only [wrap,List.length_append,q.length_eq]
  rw [len] at r
  exact ⟨qs,residual Y p,h,c.begins,c.ends,l,r⟩

end PaperII
