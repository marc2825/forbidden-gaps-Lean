import ForbiddenGaps.PairSpread

/-!
# The common packed component

Admissibility of all packed permutations yields a path of adjacent
transpositions. Vacancies and particle content are read from the words.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}
variable {U V W L R : Word}

/-- Read the skeleton as a filtered word. -/
theorem sk_read (w : Row) : (read w).filterMap id = sk w := by
  have z (n : Nat) : (holes n).filterMap id = ([] : List Bool) := by
    induction n <;> simp [holes,List.replicate_succ, *]
  induction w with
  | nil => rfl
  | cons a r ih =>
    rw [read_cons,List.filterMap_append,z,List.filterMap_append,ih]
    cases a with
    | mk P Q n => cases Q <;> rfl

/-- Read total vacancies by the ordinary letter count. -/
theorem count_read (w : Row) : (read w).count none = load w := by
  induction w with
  | nil => rfl
  | cons a r ih =>
    rw [read_cons,List.count_append,List.count_append,ih,load]
    cases a with
    | mk P Q n => cases Q <;> simp [emit,holes]

/-- Equal content implies equal total load and equal skeleton multisets. -/
theorem stats (h : U.Perm V) :
    load (code U) = load (code V) ∧ (sk (code U)).Perm (sk (code V)) := by
  rw [← count_read,← count_read,← sk_read,← sk_read]
  simp only [code,read_scan]
  exact ⟨h.count_eq _,h.filterMap id⟩

/-- With zero total load a row reads as the particle list alone. -/
theorem read_empty (h : load w = 0) : read w = (sk w).map some := by
  induction w with
  | nil => rfl
  | cons a r ih =>
    simp [load] at h
    rw [read_cons,h.1,ih h.2]
    cases a with
    | mk P Q n => cases Q <;> rfl

/-- In a packed representative every vacancy precedes all particles. -/
theorem read_packed (g : load w.tail = 0) : read w = holes (load w) ++ (sk w).map some := by
  cases w with
  | nil => rfl
  | cons a r =>
    change load r = 0 at g
    rw [read_cons,read_empty g,load,g,Nat.add_zero]
    cases a with
    | mk P Q n => cases Q <;> rfl

/-- Ordinary particle lists require only contact legality. -/
theorem packed_legal (h : Contact F) (n : Nat) (l : List Bool) :
    Legal F (holes n ++ l.map some) := by
  rw [legal_more,(holes_stats _ _).2.2]
  induction l with
  | nil => exact good_nil
  | cons x l ih =>
    rw [List.map_cons,more,good_cons]
    have z : lead (l.map some) = 0 := by cases l <;> rfl
    rw [z]
    exact ⟨h.good _ _,ih⟩

/-- Sort a packed particle list by adjacent swaps after any fixed
particle prefix. Equal neighbors need no swap. -/
theorem packed_permute (h : Contact F) (n : Nat) {s t : List Bool}
    (e : s.Perm t) (l : List Bool) :
    Reach F (holes n ++ (l ++ s).map some) (holes n ++ (l ++ t).map some) := by
  induction e generalizing l with
  | nil => exact .stay (packed_legal h _ _)
  | cons x _ ih => simpa using ih (l ++ [x])
  | swap x y u =>
    by_cases a : x = y
    · subst x; exact .stay (packed_legal h _ _)
    apply Walk.edge (packed_legal h _ _) (packed_legal h _ _)
    simpa using (Swap.first (some y) (some x) (u.map some) (by simp [Ne.symm a])).pre
      (holes n ++ l.map some)
  | trans _ _ ih jh => exact .join (ih _) (jh _)

/-- A word of case (ii) reaches the packed word with its own particle
order, by first reaching some packed order and then permuting it. -/
theorem mobile_pack (g : Legal F U) (c : Contact F) (h : Fluid F) (m : Mobile F (code U)) :
    Reach F U (holes (load (code U)) ++ (sk (code U)).map some) := by
  obtain ⟨u,s,z⟩ := to_packed ((legal_code _).mp g) (scan_link _ _) c h m
  have t := s.reading (scan_link _ _)
  rw [code,read_scan,read_packed z,← s.total] at t
  exact t.join (packed_permute c _ s.content.symm [])

/-- All words of case (ii) with one content are connected. -/
theorem mobile_reach (c : Contact F) (h : Fluid F) (p : U.Perm V)
    (g : Legal F U) (t : Legal F V) (a : Mobile F (code U)) (b : Mobile F (code V)) :
    Reach F U V := by
  obtain ⟨z,k⟩ := stats p
  have e := mobile_pack t c h b
  rw [← z] at e
  exact ((mobile_pack g c h a).join (packed_permute c _ k [])).join e.back

end TwoRules
