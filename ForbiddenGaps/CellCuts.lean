import ForbiddenGaps.CellPlan

/-!
# Lifting passive cuts to literal left particles in Lemma 4.5, Paper II
-/
namespace Partitioning
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
variable {X Y : Letter} {d f g : Word}

/-- X moves and Y is the other passive letter besides L. -/
def Mode (X Y : Letter) := X = o ∧ Y = R ∨ X = R ∧ Y = o

/-- The two passive counts are read off the projection. -/
theorem counts (r : Mode X Y) (u : Word) :
    (erase X u).count L = u.count L ∧ (erase X u).count Y = u.count Y := by
  induction u with
  | nil => simp [erase]
  | cons a u ih =>
    unfold erase at *
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases a <;> simp [ih.1,ih.2]

/-- The fixed projection commutes with concatenation. -/
theorem project (X : Letter) (a b : Word) :
    erase X (a ++ b) = erase X a ++ erase X b := List.filter_append a b

/-- A leading block of the passive projection can be read without
taking any moving letters following the block. -/
theorem read_prefix (e : erase X u = s ++ t) :
    ∃ a b, u = a ++ b ∧ erase X a = s ∧ erase X b = t := by
  induction u generalizing s with
  | nil =>
    have h : s = [] ∧ t = [] := List.append_eq_nil_iff.mp e.symm
    exact ⟨[],[],rfl,h.1.symm,h.2.symm⟩
  | cons x u ih =>
    cases s with
    | nil => exact ⟨[],x :: u,rfl,rfl,e⟩
    | cons y s =>
      by_cases h : x = X
      · subst x
        rw [show erase X (X :: u) = erase X u by simp [erase]] at e
        obtain ⟨a,b,rfl,f,g⟩ := ih e
        exact ⟨X :: a,b,rfl,by rw [show erase X (X :: a) = erase X a by simp [erase],f],g⟩
      rw [show erase X (x :: u) = x :: erase X u by simp [erase,h],
        List.cons_append,List.cons.injEq] at e
      obtain ⟨a,b,rfl,f,g⟩ := ih e.2
      exact ⟨x :: a,b,rfl,by rw [show erase X (x :: a) = x :: erase X a by simp [erase,h],
        f,e.1],g⟩

/-- Move an entire run of X's before the first remaining L into
the preceding factor. This works for both choices of X. -/
theorem before_letter (e : erase X u = L :: t) :
    ∃ a b, u = a ++ L :: b ∧ erase X a = [] ∧ erase X (L :: b) = L :: t := by
  induction u with
  | nil => simp [erase] at e
  | cons x u ih =>
    by_cases h : x = X
    · subst x
      rw [show erase X (X :: u) = erase X u by simp [erase]] at e
      obtain ⟨a,b,rfl,f,g⟩ := ih e
      exact ⟨X :: a,b,rfl,by rw [show erase X (X :: a) = erase X a by simp [erase],f],g⟩
    have k := e
    rw [show erase X (x :: u) = x :: erase X u by simp [erase,h]] at k
    obtain ⟨rfl,_⟩ := List.cons.inj k
    exact ⟨[],u,rfl,rfl,e⟩

/-- Cut a raw word just before the physical L starting the next
group. For the empty passive suffix take the entire raw word. -/
theorem raw_cut (e : erase X u = s ++ t) (c : Start t) :
    ∃ a b, u = a ++ b ∧ erase X a = s ∧ erase X b = t ∧ Start b := by
  rcases c with rfl|⟨z,rfl⟩
  · exact ⟨u,[],by simp,by simpa using e,rfl,.inl rfl⟩
  obtain ⟨a,w,rfl,f,h⟩ := read_prefix e
  obtain ⟨b,d,rfl,g,i⟩ := before_letter h
  exact ⟨a ++ b,L :: d,by simp,by simp [project,f,g],i,.inr ⟨_,rfl⟩⟩

end Partitioning
