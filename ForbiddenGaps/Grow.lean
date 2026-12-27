import ForbiddenGaps.PackingMoves

/-!
# Growing a mixed packed block

The length of the exterior words drops by one at each incorporation.
A same-species neighbor is always accessible. For the opposite species,
both exterior cuts are free, so the descending block can cross the gap.
Reflection handles incorporation from the right.
-/
namespace Packing
open Words Words.Letter Symmetry

variable {K : Set ℕ} {a b u v : Word} {p : Letter} {k q t : ℕ}

/-- A packed LR block with exterior words a and b. -/
def block (a : Word) (k q : ℕ) (b : Word) := a ++ copies L k ++ copies R q ++ b

/-- One successful incorporation, with a strict decrease in exterior length. -/
def Grow (K : Set ℕ) (a : Word) (k q : ℕ) (b : Word) :=
  ∃ c d i j, 0 < i ∧ 0 < j ∧ c.length + d.length < a.length + b.length ∧
    Path K (block a k q b) (block c i j d)

/-- The first particle can be exposed after an initial string of vacancies. -/
theorem first_split (e : first u = some p) : ∃ t v, u = copies o t ++ p :: v := by
  induction u with
  | nil => contradiction
  | cons x u ih =>
    cases x with
    | o =>
      obtain ⟨t,v,rfl⟩ := ih e
      exact ⟨t+1,v,by simp [copies,List.replicate_succ]⟩
    | L => simp at e; subst p; exact ⟨0,u,rfl⟩
    | R => simp at e; subst p; exact ⟨0,u,rfl⟩

/-- The last particle can be exposed before a final string of vacancies. -/
theorem last_split (e : last u = some p) : ∃ v t, u = v ++ [p] ++ copies o t := by
  obtain ⟨t,v,h⟩ := first_split (u := u.reverse) e
  exact ⟨v.reverse,t,by simpa [copies] using congrArg List.reverse h⟩

/-- Removing exterior vacancies preserves the identity of the last particle. -/
theorem last_pad (a : Word) (t : ℕ) : last (a ++ copies o t) = last a := by
  simp [last,copies,Gaps.first_replicate_append]

/-- Adding exterior vacancies does not change the first particle. -/
theorem first_pad (a : Word) (t : ℕ) : first (copies o t ++ a) = first a :=
  Gaps.first_replicate_append t a

/-- A neighboring L is absorbed on the left by moving it across only
vacancies. The next particle of the block is itself L. -/
theorem take_L (hk : 0 < k) (hq : 0 < q)
    (h : Admissible K (block (a ++ [L] ++ copies o t) k q b)) :
    Grow K (a ++ [L] ++ copies o t) k q b := by
  let y := copies L k ++ copies R q ++ b
  have h' : Admissible K (a ++ ([L] ++ copies o t) ++ y) := by
    simpa [block,y] using h
  obtain ⟨left,right,_⟩ := (admissible_append _ _).mp h'
  have cut : first y ≠ some R := by
    cases k with
    | zero => omega
    | succ k => simp [y,copies,List.replicate_succ]
  have path := left_only ((admissible_append _ _).mp left).1 right cut
    (u := [L] ++ copies o t) (by simp [copies]) List.perm_append_comm
  refine ⟨a ++ copies o t,b,k+1,q,by omega,hq,by simp,?_⟩
  simpa [block,y,copies,List.replicate_succ] using path

/-- A neighboring R is absorbed on the left after translating the
descending block. The right cut must be free. -/
theorem take_R (h0 : 0 ∉ K) (hk : 0 < k) (hq : 0 < q)
    (h : Admissible K (block (a ++ [R] ++ copies o t) k q b))
    (cb : first b ≠ some R) :
    Grow K (a ++ [R] ++ copies o t) k q b := by
  let c := a ++ [R]
  have h' : Admissible K ((c ++ copies o t) ++ (copies L k ++ copies R q) ++ b) := by
    simpa [block,c] using h
  obtain ⟨left,hb,_⟩ := (admissible_append _ _).mp h'
  have ha := ((admissible_append _ _).mp left).1
  have cut : last c ≠ some L := by simp [c,last]
  have ca : last (c ++ copies o t) ≠ some L := by rw [last_pad]; exact cut
  have p := packed h0 ha hb ca cb (u := copies L k ++ copies R q)
    (by simp [copies]) List.perm_append_comm
  have z := translate ((admissible_append _ _).mp ha).1 hb cut cb k q t
  have path : Path K (block (a ++ [R] ++ copies o t) k q b)
      (a ++ copies R (q+1) ++ copies L k ++ (copies o t ++ b)) := by
    have eq : copies R (q+1) = R :: copies R q := List.replicate_succ
    rw [eq]
    simp only [block,c,List.append_assoc,List.cons_append,List.nil_append] at p z ⊢
    exact p.trans z
  refine ⟨a,copies o t ++ b,k,q+1,hk,by omega,by simp; omega,?_⟩
  exact path.trans (sort h0 k (q+1) (path.prop h))

/-- Reflection exchanges L and R at the outside of a word. -/
theorem last_sigma (a : Word) : last (sigma a) = (first a).map swapLR := by
  simp only [last,sigma,List.reverse_reverse]
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp_all

/-- The first particle after reflection comes from the original last one. -/
theorem first_sigma (a : Word) : first (sigma a) = (last a).map swapLR := by
  have e := last_sigma (sigma a)
  rw [sigma_sigma] at e
  rw [e,Option.map_map]
  cases first (sigma a) <;> simp

/-- Reflection preserves ascending block order and exchanges the counts. -/
theorem sigma_block (a b : Word) (k q : ℕ) :
    sigma (block a k q b) = block (sigma b) q k (sigma a) := by
  simp [block,sigma,copies,List.map_replicate]

/-- Reflect an incorporation back to the original word. -/
theorem grow_back (h : Grow K (sigma b) q k (sigma a)) : Grow K a k q b := by
  obtain ⟨c,d,i,j,hi,hj,le,p⟩ := h
  refine ⟨sigma d,sigma c,j,i,hj,hi,?_,?_⟩
  · simp [sigma] at le ⊢
    omega
  · apply reach_sigma.mp
    simpa [sigma_block] using p

/-- If either exterior contains a particle, some side of the packed
block can grow. There is no restriction on the positive forbidden gaps. -/
theorem grow (h0 : 0 ∉ K) (hk : 0 < k) (hq : 0 < q)
    (h : Admissible K (block a k q b)) (outside : last a ≠ none ∨ first b ≠ none) :
    Grow K a k q b := by
  have mir := admissible_sigma.mpr h
  rw [sigma_block] at mir
  by_cases l : last a = some L
  · obtain ⟨c,t,rfl⟩ := last_split l
    exact take_L hk hq h
  by_cases r : first b = some R
  · have e : last (sigma b) = some L := by simp [last_sigma,r]
    obtain ⟨c,t,eq⟩ := last_split e
    apply grow_back
    rw [eq] at mir ⊢
    exact take_L hq hk mir
  rcases outside with left|right
  · have e : last a = some R := by
      have o' : last a ≠ some o := first_ne_o
      cases h : last a with
      | none => contradiction
      | some x => cases x <;> simp_all
    obtain ⟨c,t,rfl⟩ := last_split e
    exact take_R h0 hk hq h r
  · have e : last (sigma b) = some R := by
      have o' : first b ≠ some o := first_ne_o
      rw [last_sigma]
      cases e : first b with
      | none => contradiction
      | some x => cases x <;> simp_all
    have cut : first (sigma a) ≠ some R := by
      rw [first_sigma]
      cases e : last a with
      | none => simp
      | some x => cases x <;> simp_all
    obtain ⟨c,t,eq⟩ := last_split e
    apply grow_back
    rw [eq] at mir ⊢
    exact take_R h0 hq hk mir cut

end Packing
