import ForbiddenGaps.Marker

/-!
# A direct proof of connectivity with a neutral letter

Starting with a marker at the left end, sweep a nonempty marker block
rightward. Its processed prefix is o^b R^c L^a. A new R is inserted
through a vacancy-free block. A new vacancy crosses first L's, then R's.
Every intermediate four-letter word is checked by Admissible4.
-/
namespace Neutral
open Words Letter4

variable {K : Set ℕ} {u v a b w : Word4} {p : Letter4}

/-- Words without R have no forbidden factor. -/
theorem no_right (h : R ∉ w) : Admissible4 K w :=
  fun _ _ f => h (f.subset (by simp [factor4]))

/-- If zero is allowed, every word without vacancies is admissible. -/
theorem no_gap (h0 : 0 ∉ K) (h : o ∉ w) : Admissible4 K w := by
  intro k hk f
  cases k with
  | zero => exact h0 hk
  | succ k => exact h (f.subset (by simp [factor4,List.replicate_succ]))

/-- Reorder a word all of whose permutations are legal. -/
theorem reorder_all (perm : u.Perm v) (legal : ∀ y, u.Perm y → Admissible4 K y) :
    Path4 K u v := by
  have z : ∀ y, u.Perm y → Admissible4 K ([] ++ y ++ []) := by simpa using legal
  simpa using Packing.reorder_general perm z

/-- The processed prefix has the descending particle order and all
vacancies at its left end. -/
def sorted4 (i j k : ℕ) := run o j ++ run R k ++ run L i

/-- This processed prefix is legal for every forbidden set. -/
theorem sorted_ok (K : Set ℕ) (i j k : ℕ) : Admissible4 K (sorted4 i j k) :=
  prefix_safe (by simp [run]) (no_right (by simp [run]))

/-- An appended R crosses the block of L's through vacancy-free words. -/
theorem insert_R (h0 : 0 ∉ K) (i j k : ℕ) :
    Admissible4 K (sorted4 i j k ++ [R]) ∧
      Path4 K (sorted4 i j k ++ [R]) (sorted4 i j (k+1)) := by
  have no : o ∉ run L i ++ [R] := by simp [run]
  have z : Path4 K (run L i ++ [R]) ([R] ++ run L i) :=
    reorder_all List.perm_append_comm (fun _ e => no_gap h0 (fun h => no (e.mem_iff.mpr h)))
  have inert : L ∉ run o j ++ run R k := by simp [run]
  have eq : run R (k+1) = run R k ++ [R] := List.replicate_succ'
  constructor
  · simpa [sorted4] using prefix_safe inert (no_gap h0 no)
  · simpa [sorted4,eq] using prefix_path inert z

/-- An appended vacancy crosses the L run and then the R run. It never
appears inside an LR bond. -/
theorem insert_o (K : Set ℕ) (i j k : ℕ) :
    Admissible4 K (sorted4 i j k ++ [o]) ∧
      Path4 K (sorted4 i j k ++ [o]) (sorted4 i (j+1) k) := by
  have no : R ∉ run L i ++ [o] := by simp [run]
  have z : Path4 K (run L i ++ [o]) ([o] ++ run L i) :=
    reorder_all List.perm_append_comm (fun _ e => no_right (fun h => no (e.mem_iff.mpr h)))
  have inert : L ∉ run o j ++ run R k := by simp [run]
  have move := reorder_prefix (u := run R k ++ [o]) (K := K) (by simp [run])
    List.perm_append_comm (b := run L i) (no_right (by simp [run]))
  have path := prefix_path (a := run o j) (by simp [run]) move
  have eq : run o (j+1) = run o j ++ [o] := List.replicate_succ'
  constructor
  · simpa [sorted4] using prefix_safe inert (no_right (K := K) no)
  · have first := prefix_path inert z
    simp only [sorted4,eq,List.append_assoc,List.cons_append,List.nil_append] at first path ⊢
    exact first.trans path

/-- Each non-marker can be appended legally and incorporated by a
path to a new sorted prefix. -/
theorem insert_particle (h0 : 0 ∉ K) (i j k : ℕ) (hp : p ≠ x) :
    Admissible4 K (sorted4 i j k ++ [p]) ∧
      ∃ r s t, Path4 K (sorted4 i j k ++ [p]) (sorted4 r s t) := by
  cases p with
  | L =>
    have e : sorted4 i j k ++ [L] = sorted4 (i+1) j k := by
      simp [sorted4,run,List.replicate_succ']
    rw [e]
    exact ⟨sorted_ok _ _ _ _,_,_,_,.refl⟩
  | R => exact ⟨(insert_R h0 i j k).1,_,_,_,(insert_R h0 i j k).2⟩
  | o => exact ⟨(insert_o K i j k).1,_,_,_,(insert_o K i j k).2⟩
  | x => contradiction

/-- Move a letter through a consecutive string of markers. The markers
separate the two sides until the very last swap. -/
theorem cross (hp : p ≠ x) (ha : Admissible4 K a) (hb : Admissible4 K (p :: b))
    (endOK : Admissible4 K (a ++ [p])) (n : ℕ) :
    Path4 K (a ++ run x n ++ p :: b) ((a ++ [p]) ++ run x n ++ b) := by
  induction n generalizing a with
  | zero => simp [run]; exact .refl
  | succ n ih =>
    have one : Admissible4 K ([] ++ [p]) := by
      simp [admissible4_cons,admissible4_nil,first4]
    have move := ih (a := []) admissible4_nil one
    simp only [List.nil_append,List.singleton_append] at move
    have e : run x (n+1) = x :: run x n := List.replicate_succ
    rw [e]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    have path := right_lift ha move
    apply path.tail
    have ok := ((admissible4_cons _ _).mp hb).2
    have suffix := (admissible4_replicate n x (by decide) _).mpr ok
    have before := (cut _ _).mpr ⟨ha,move.prop ((admissible4_replicate n x (by decide) _).mpr hb)⟩
    have after := (cut _ _).mpr ⟨endOK,suffix⟩
    exact ⟨before,by simpa [run] using after,Swap.mk _ _ _ _ (Ne.symm hp)⟩

/-- The sweep invariant. The number of unprocessed letters decreases
by one, including when the next letter joins the marker block. -/
theorem sweep (h0 : 0 ∉ K) (hb : Admissible4 K b) (i j k e : ℕ) :
    ∃ r s t n, Path4 K (sorted4 i j k ++ run x (e+1) ++ b) (sorted4 r s t ++ run x n) := by
  induction b generalizing i j k e with
  | nil => rw [List.append_nil]; exact ⟨_,_,_,_,.refl⟩
  | cons p b ih =>
    have ok := ((admissible4_cons _ _).mp hb).2
    by_cases h : p = x
    · subst p
      simpa [show run x (e+1+1) = run x (e+1) ++ [x] from List.replicate_succ']
        using ih ok i j k (e+1)
    obtain ⟨endOK,r,s,t,ins⟩ := insert_particle h0 i j k h
    have through := cross h (sorted_ok K i j k) hb endOK (e+1)
    have suffix := (admissible4_replicate e x (by decide) _).mpr ok
    have adjust : Path4 K ((sorted4 i j k ++ [p]) ++ run x (e+1) ++ b)
        (sorted4 r s t ++ run x (e+1) ++ b) := by
      simpa [run,List.replicate_succ] using left_lift suffix ins
    obtain ⟨r',s',t',n,rest⟩ := ih ok r s t e
    exact ⟨_,_,_,_,through.trans (adjust.trans rest)⟩

/-- The target is determined only by the four multiplicities. -/
def normal4 (w : Word4) :=
  sorted4 (w.count L) (w.count o) (w.count R) ++ run x (w.count x)

/-- The sorted four-letter representation is a fixed point of normalization. -/
theorem normal_sorted (i j k n : ℕ) :
    normal4 (sorted4 i j k ++ run x n) = sorted4 i j k ++ run x n := by
  simp [normal4,sorted4,run,List.count_replicate]

/-- Starting at any legal four-letter word containing x, reach the
same sorted representative of its entire content class. -/
theorem to_sorted (h0 : 0 ∉ K) (h : Admissible4 K w) (e : x ∈ w) :
    Path4 K w (normal4 w) := by
  obtain ⟨b,p,hb⟩ := front h0 h e
  obtain ⟨r,s,t,n,q⟩ := sweep h0 hb 0 0 0 0
  have path : Path4 K w (sorted4 r s t ++ run x n) := p.trans q
  have eq : normal4 w = normal4 (sorted4 r s t ++ run x n) := by
    unfold normal4
    rw [path.count_eq L,path.count_eq o,path.count_eq R,path.count_eq x]
  rw [eq,normal_sorted]
  exact path

/-- Paper I 1.4, first assertion. Any two admissible words of the same
content with at least one x are connected when 0 is allowed. -/
theorem connected (h0 : 0 ∉ K) (hu : Admissible4 K u) (hv : Admissible4 K v)
    (same : content4 u = content4 v) (e : 1 ≤ u.count x) :
    Reach (Admissible4 K) u v := by
  simp only [content4,Prod.mk.injEq] at same
  obtain ⟨l,g,r,m⟩ := same
  have eq : normal4 u = normal4 v := by unfold normal4; rw [l,g,r,m]
  have p := to_sorted h0 hu (List.count_pos_iff.mp e)
  rw [eq] at p
  rw [m] at e
  exact p.trans (to_sorted h0 hv (List.count_pos_iff.mp e)).symm

end Neutral
