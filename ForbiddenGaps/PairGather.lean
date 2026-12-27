import ForbiddenGaps.PairWings

/-!
# Packing the two clear wings

Clear subrows may be packed outward, so a zero LR gap between them
can be handled by ordinary swaps in the contiguous particle list.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}


/-- A clear left wing can be packed into its first slot by slides. -/
theorem gather (g : Good (one A) w) (c : Clear w) :
    ∃ u, Slides (one A) w u ∧ load u.tail = 0 := by
  obtain ⟨u,p,h⟩ := minimize g (fun v => load v.tail) false
  refine ⟨u,p,?_⟩
  have f : ∀ a ∈ u, free (one A) a := by
    intro a m
    obtain ⟨b,t,e⟩ := p.matching.symm.find m
    exact fun i => (e.allow_eq i).symm ▸ c.free A t i
  cases u with
  | nil => rfl
  | cons a u =>
    suffices ∀ b ∈ u, b.z = 0 by
      change load u = 0
      clear p h f
      induction u with
      | nil => rfl
      | cons b u ih =>
        rw [load,this _ (by simp),ih (fun d m => this d (by simp [m])),Nat.zero_add]
    intro b m
    obtain ⟨l,r,rfl,_⟩ := List.eq_append_cons_of_mem m
    have t := p.ends.2
    simp only [good_cons,good_cat] at t
    have s := emptyRight (f a (by simp)) (f b (by simp)) t.2.1
      (fun d n => (f d (by simp [n])).flexible)
    have q := s.post t.2.2.2
    simp only [List.cons_append,List.append_assoc] at q
    have e := h _ (p.join q)
    simp [load,put] at e <;> omega

/-- A clear right wing ends in an exterior slot. Packing there puts
all its fillers after all its particles. -/
theorem gather_right (g : Good (one A) w) (c : Clear w) (k : Linked P w) :
    ∃ u, Slides (one A) w u ∧ read u = (sk u).map some ++ holes (load u) := by
  have t : Clear (mirror w) := by
    intro a m
    obtain ⟨b,n,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
    exact fun e => c _ n ((turn_bond b).mp e)
  obtain ⟨u,p,h⟩ := gather g.mirror_ok t
  have f := p.reflect
  rw [mirror_mirror] at f
  refine ⟨_,f,?_⟩
  have linked := f.linked k
  cases u with
  | nil => rfl
  | cons a u =>
    have e : load (mirror u) = 0 := by
      change load u = 0 at h
      clear p f linked
      induction u with
      | nil => rfl
      | cons b u ih =>
        simp [load] at h
        simp [load,turn,h.1,ih h.2]
    rw [mirror_head] at linked ⊢
    have last := linked.final
    rw [read_cat,read_empty e,sk_cat,load_cat,e,read_cons]
    simp [last,emit,read,sk,load]

/-- With a unique contact bond, both wings can be packed outward. -/
theorem gather_zero (g : Good (one A) (l ++ B 0 :: r)) (k : Linked none (l ++ B 0 :: r))
    (c : Clear l) (d : Clear r) :
    ∃ u i j, ∃ s : List Bool, Slides (one A) (l ++ B 0 :: r) u ∧
      read u = holes i ++ (s.map some ++ holes j) := by
  have t : Linked false (B 0 :: r) := k.rest
  simp only [good_cat,good_cons] at g
  obtain ⟨u,p,h⟩ := gather g.1 c
  obtain ⟨v,q,m⟩ := gather_right g.2.2 d (linked_more.mp t).2
  have a := (p.post (good_cons.mpr g.2)).join ((q.keep g.2.1).pre p.ends.2)
  refine ⟨_,load u,load v,sk u ++ true :: sk v,a,?_⟩
  rw [read_cat,read_packed h,read_cons,m]
  simp [emit,holes]

end TwoRules
