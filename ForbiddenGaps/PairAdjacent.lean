import ForbiddenGaps.PairChambers

/-!
# From gap positions to word positions

Test adjacency in the three-letter word by counting occurrences of the
vacancy symbol before a consecutive pair.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}
variable {α : Type} {X Y Z : List α} {C : Nat → Prop} {xs ys ts ls rs : List Bool}
variable {U V W L R : Word}


/-- Adjacent vacancies k and k+1 in the projected word. -/
def Adjacent (W : Word) (k : Nat) :=
  ∃ L R, W = L ++ none :: none :: R ∧ k = L.count none + 1
/-- A common gap reads as two consecutive fillers at the claimed index. -/
theorem Inside.adjacent (h : Inside w k) : Adjacent (read w) k := by
  obtain ⟨l,a,r,rfl,p,q⟩ := h
  let i := k - load l - 1
  let j := a.z-i-2
  refine ⟨read l ++ holes i,holes j ++ (emit a.right ++ read r),?_,?_⟩
  · have e : holes a.z = holes i ++ none :: none :: holes j := by
      rw [show a.z = i + (j+2) by unfold j i; omega]
      unfold holes
      rw [← List.replicate_append_replicate,List.replicate_succ,List.replicate_succ]
    rw [read_cat,read_cons,e]
    simp
  · simp [holes,count_read,i]; omega
/-- Inserting one leading vacancy shifts an interior index by one. -/
theorem Inside.bumped (h : Inside w k) : Inside (bump w) (k+1) := by
  obtain ⟨l,a,r,rfl,e,f⟩ := h
  cases l with
  | nil => exact ⟨[],a.up,r,rfl,by omega,by simp [load,up] at *; omega⟩
  | cons b l =>
    simp only [load] at e f
    exact ⟨b.up :: l,a,r,rfl,by simp [load,up]; omega,by simp [load,up]; omega⟩
/-- A pair of consecutive vacancies belongs to a common scanned slot. -/
theorem scan_adjacent (L R : Word) (P : Option Bool) :
    Inside (scan P (L ++ none :: none :: R)) (L.count none + 1) := by
  induction L generalizing P with
  | nil =>
    refine ⟨[],_,_,rfl,by simp [load],?_⟩
    simp [load,lead]
  | cons x L ih =>
    cases x with
    | none =>
      rw [List.count_cons]
      exact (ih P).bumped
    | some x =>
      obtain ⟨l,a,r,e,f,d⟩ := ih x
      change Inside (g P x 0 :: scan x (L ++ none :: none :: R)) _
      rw [e]
      exact ⟨g P x 0 :: l,a,r,rfl,by simpa [load],by simpa [load]⟩
/-- Exact adjacency test on a base word. -/
theorem adjacent_iff : Adjacent U k ↔ Inside (code U) k := by
  constructor
  · rintro ⟨L,R,rfl,rfl⟩; exact scan_adjacent _ _ _
  · intro h; simpa [code,read_scan] using h.adjacent

end TwoRules
