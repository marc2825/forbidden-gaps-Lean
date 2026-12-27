import ForbiddenGaps.WalkBlocks

/-!
# The exact obstruction to moving a marker out of its block

Exhaust the adjacent pairs of a block, including a possible exchange
at its right boundary. The two equal vacancies of each separator and
the next locked gap then exclude exchanges at the other boundary.
-/
namespace NeutralWalk
universe u
variable {P : Type u}
open Letter
variable {C : Arcs P} {A : Rule P} {a b v w : Word P}

/-- A constrained gap of size one is a forbidden factor in any context. -/
theorem bad_one {p q : P} (c : C p q) (a b : Word P) :
    ¬ Legal C barrier (a ++ atom p :: o :: atom q :: b) :=
  fun ok => (ok p q 1 c ⟨a,b,by simp [factor,holes,List.replicate_succ]⟩).1 rfl

/-- A constrained gap of size three is also forbidden in every context. -/
theorem bad_three {p q : P} (c : C p q) (a b : Word P) :
    ¬ Legal C barrier (a ++ atom p :: o :: o :: o :: atom q :: b) :=
  fun ok => (ok p q 3 c ⟨a,b,by simp [factor,holes,List.replicate_succ]⟩).2 rfl

/-- The only legal exchange touching the first block reverses the
two central letters. This includes exchanges at a following separator. -/
theorem block_step {d : Quad P} (f : Follows C d) (i : Bool)
    (endGap : b = [] ∨ ∃ y, b = o :: y)
    (e : Exchange (block d i ++ b) w) (ok : Legal C barrier w) :
    w = block d (!i) ++ b ∨ ∃ v, Exchange b v ∧ w = block d i ++ v := by
  obtain ⟨pq,qr,rs⟩ := f
  change Exchange (atom d.p :: o :: o :: atom d.q :: mid i :: mid (!i) ::
    atom d.r :: o :: o :: atom d.s :: b) w at e
  cases e with
  | head => exact False.elim (bad_one pq [o] _ ok)
  | skip _ e =>
    cases e with
    | head _ _ _ ne => exact False.elim (ne rfl)
    | skip _ e =>
      cases e with
      | head => exact False.elim (bad_one pq [] _ ok)
      | skip _ e =>
        cases e with
        | head =>
          cases i
          · exact False.elim (bad_one qr [atom d.p,o,o,x] _ ok)
          · exact False.elim (bad_three pq [] _ ok)
        | skip _ e =>
          cases e with
          | head => left; cases i <;> rfl
          | skip _ e =>
            cases e with
            | head =>
              cases i
              · exact False.elim (bad_three rs [atom d.p,o,o,atom d.q,x] _ ok)
              · exact False.elim (bad_one qr [atom d.p,o,o] _ ok)
            | skip _ e =>
              cases e with
              | head => exact False.elim (bad_one rs
                  [atom d.p,o,o,atom d.q,mid i,mid (!i),o] _ ok)
              | skip _ e =>
                cases e with
                | head _ _ _ ne => exact False.elim (ne rfl)
                | skip _ e =>
                  cases e with
                  | head => exact False.elim (bad_one rs
                      [atom d.p,o,o,atom d.q,mid i,mid (!i)] _ ok)
                  | skip _ e =>
                    rcases endGap with rfl | ⟨v,rfl⟩
                    · cases e with
                      | skip _ e => cases e
                    · cases e with
                      | head => exact False.elim (bad_three rs
                          [atom d.p,o,o,atom d.q,mid i,mid (!i)] _ ok)
                      | skip _ e => exact .inr ⟨_,e,rfl⟩

/-- No legal exchange can move the leading particle of a block into
the preceding separator. Such a move creates a gap of size three. -/
theorem separator_step {d : Quad P} (f : Follows C d) (l : List Bool)
    (e : Exchange (sep l ++ train d l) w) (ok : Legal C barrier w) :
    ∃ v, Exchange (train d l) v ∧ Legal C barrier v ∧ w = sep l ++ v := by
  cases l with
  | nil => cases e
  | cons i l =>
    obtain ⟨t,g⟩ := begins d i l
    rw [g] at e ⊢
    change Exchange (o :: o :: atom d.p :: o :: o :: atom d.q :: t) w at e
    cases e with
    | head _ _ _ ne => exact False.elim (ne rfl)
    | skip _ e =>
      cases e with
      | head => exact False.elim (bad_three f.1 [o] _ ok)
      | skip _ e => exact ⟨_,e,ok.tail.tail,rfl⟩

/-- Adjacency of bit strings in a hypercube. One coordinate changes
and all coordinates before and after it agree. -/
inductive Toggle : List Bool → List Bool → Prop where
  | here (i : Bool) (l : List Bool) : Toggle (i :: l) ((!i) :: l)
  | later (i : Bool) {l m : List Bool} : Toggle l m → Toggle (i :: l) (i :: m)

/-- A change of one orientation preserves the dimension. -/
theorem Toggle.size {l m : List Bool} (t : Toggle l m) : l.length = m.length := by
  induction t with
  | here => rfl
  | later _ _ ih => simp [ih]

/-- A single legal exchange preserves the number of blocks and changes
only the orientation of a block. -/
theorem train_step {d : Quad P} (f : Follows C d) (l : List Bool)
    (e : Exchange (train d l) w) (ok : Legal C barrier w) :
    ∃ m, Toggle l m ∧ w = train d m := by
  induction l generalizing w with
  | nil => cases e
  | cons i l ih =>
    have endGap : sep l ++ train d l = [] ∨ ∃ y, sep l ++ train d l = o :: y := by
      cases l with
      | nil => exact .inl rfl
      | cons j l => exact .inr ⟨_,rfl⟩
    rcases block_step f i endGap e ok with eq | ⟨v,move,rfl⟩
    · exact ⟨(!i) :: l,.here i l,eq⟩
    · obtain ⟨u,step,legal,rfl⟩ := separator_step f l move
        (Legal.right (a := block d i) (b := v) ok)
      obtain ⟨m,t,rfl⟩ := ih step legal
      have len := t.size
      have s : sep (P := P) l = sep m := by cases l <;> cases m <;> simp_all [sep]
      exact ⟨i :: m,.later i t,by rw [train,s]⟩

/-- All paths leaving an encoded word remain within its family. -/
theorem enclosed {d : Quad P} (f : Follows C d) (h : Path C barrier v w) :
    ∀ l, v = train d l → ∃ m, m.length = l.length ∧ w = train d m := by
  induction h with
  | stay => exact fun l e => ⟨l,rfl,e⟩
  | edge _ ok step =>
    intro l e
    rw [e] at step
    obtain ⟨m,t,eq⟩ := train_step f l step ok
    exact ⟨m,t.size.symm,eq⟩
  | join _ _ ih jh =>
    intro l e
    obtain ⟨m,len,u⟩ := ih l e
    obtain ⟨n,len',t⟩ := jh m u
    exact ⟨n,len'.trans len,t⟩

end NeutralWalk
