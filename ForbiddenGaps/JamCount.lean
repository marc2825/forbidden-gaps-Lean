import ForbiddenGaps.JamParts

/-!
# Bijection for a jam of fixed content (Paper I, Lemma 3.1)

The forward construction decodes the entire gap list. The reverse direction
uses the frame of an arbitrary word with this key. Thus the count refers to
words and does not only count a space of numerical candidates.
-/
namespace Counting
open Words Words.Letter Gaps Slides Classification Reduction Compartments

variable {K : Set ℕ} {w : Word} {d e : JamKey} {a b c f l i : ℕ}
  {p q : List ℕ × List ℕ}

/-- Key equality includes equality of the entire padded middle. -/
theorem key_ext (h : d.h = e.h) (m : ∀ k, d.middle k = e.middle k)
    (r : d.r = e.r) (s : d.s = e.s) : d = e := by
  cases d; cases e
  have := funext m
  simp_all

/-- The reconstructed gap list has the required length and total. -/
theorem Exterior.parts (ex : Exterior a c d p) (fit : Fits a c d.h) (eq : weight d = b) :
    Parts (a+c+1) b (joinGaps d p) := by
  obtain ⟨hp,ha,hc⟩ := fit
  simp only [Parts,joinGaps,List.length_append,List.sum_append,ex.1.1,ex.1.2,ex.2.1,ex.2.2]
  refine ⟨?_,eq⟩
  rw [center,length_segment,width]
  omega

/-- Equality of full gap lists implies equality of both exterior lists. -/
theorem Exterior.inject (ex : Exterior a c d p) (ey : Exterior a c d q)
    (eq : joinGaps d p = joinGaps d q) : p = q := by
  unfold joinGaps at eq
  rw [List.append_assoc,List.append_assoc] at eq
  have x := List.append_inj_left eq (ex.1.1.trans ey.1.1.symm)
  rw [x] at eq
  exact Prod.ext x (List.append_cancel_left (List.append_cancel_left eq))

/-- The middle coordinates of a reconstructed word read back exactly. -/
theorem read_middle (g : gaps w = joinGaps d p) (hi : i < width d.h) :
    gz w (p.1.length+i) = d.middle i := by
  rw [gz,g,joinGaps,List.append_assoc,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left (by simpa [center] using hi),
    center,segment_get _ _ hi,zero_add]
  rfl

/-- Positive separators and isolated alternating gaps suffice for a frame. -/
theorem frame_of_middle (pat : Pattern w f l) (pos : 0 < f) (ok : ValidKey K d)
    (span : l-f+1 = width d.h)
    (read : ∀ k, k < width d.h → gz w (f+k) = d.middle k) : Frame K w f l := by
  have le := pat.1
  have par : (l-f)%2 = 0 := by unfold width at span; omega
  have body (j : ℕ) (lo : f ≤ j) (hi : j ≤ l) :
      0 < gz w j ∧ ((j-f)%2 = 0 → IsTight K w j) := by
    have lt : j-f < width d.h := by omega
    have eq := read (j-f) lt
    rw [show f+(j-f) = j by omega] at eq
    have val := ok.body _ lt
    refine ⟨by rw [eq]; exact val.1,fun ev => ⟨(pattern_bonds pat pos).mpr ⟨lo,hi,ev⟩,?_⟩⟩
    rw [eq]; exact val.2 ev
  refine ⟨(body f le_rfl le).2 (by omega),(body l le le_rfl).2 par,le,?_,?_,?_⟩
  · exact fun j hj hj' => (pat.2.2 j hj (hj'.trans (le.trans pat.2.1.le))).mpr (.inl hj')
  · intro j hj bound
    cases r : bits w j
    · rfl
    · have := (pat.2.2 j (by omega) bound).mp r
      omega
  · intro j lo hi
    refine ⟨(body j lo hi).1,?_⟩
    by_cases even : (j-f)%2 = 0
    · exact .inl ⟨(body j lo hi).2 even,even⟩
    · exact .inr ⟨(pattern_descents pat pos par).mpr ⟨lo,hi,by omega⟩,by omega⟩

/-- Building with arbitrary exterior compositions gives the specified jam. -/
theorem build_jam (ok : ValidKey K d) (fit : Fits a c d.h) (eq : weight d = b)
    (ex : Exterior a c d p) : JamWord K a b c d (build a c d.h (joinGaps d p)) := by
  let w := build a c d.h (joinGaps d p)
  let f := a-d.h+1
  let l := a+d.h-1
  have hz := ex.parts fit eq
  have con : Content a b c w := build_content fit hz
  have pat : Pattern w f l := build_chain fit hz.1
  have g : gaps w = joinGaps d p := (build_coords hz.1 d.h).2
  have span : l-f+1 = width d.h := by
    obtain ⟨_,ha,_⟩ := fit
    unfold f l width
    omega
  have read (k) (bound : k < width d.h) : gz w (f+k) = d.middle k := by
    have e : p.1.length = f := ex.1.1
    rw [← e]; exact read_middle g bound
  have fr := frame_of_middle pat (Nat.succ_pos _) ok span read
  have adm : Admissible K w := legal fun _ hb => (fr.bond hb).1.2.1
  refine ⟨con,adm,f,l,fr,key_ext ?_ ?_ ?_ ?_⟩
  · simp only [key]
    have := ok.pos
    unfold width at span
    omega
  · intro k
    simp only [key]
    split_ifs
    · exact (read k (by omega)).symm
    · exact ok.pad k (by omega)
  · change d.r = pre w f
    unfold joinGaps at g
    rw [List.append_assoc] at g
    rw [← prefix_sum,show f = p.1.length from ex.1.1.symm,segment_left g,ex.1.2]
  · change d.s = w.count o - pre w (l+1)
    have le := pat.1
    have len : (p.1 ++ center d).length = l+1 := by
      rw [List.length_append,show p.1.length = f from ex.1.1,center,length_segment]
      omega
    unfold joinGaps at g
    rw [con.2.1,← prefix_sum,← len,segment_left g,List.sum_append,ex.1.2]
    unfold weight at eq
    omega

/-- Paper I, Lemma 3.1. The exact product of binomials counts jam words. -/
theorem jam_size (ok : ValidKey K d) (fit : Fits a c d.h) (eq : weight d = b) :
    Sized (JamWord K a b c d)
      (((a-d.h+d.r).choose d.r) * ((c-d.h+d.s).choose d.s)) := by
  have ext : Sized (Exterior a c d) _ := (parts (a-d.h) d.r).prod (parts (c-d.h) d.s)
  apply ext.via (fun p => build a c d.h (joinGaps d p))
  · exact fun _ => build_jam ok fit eq
  · intro x y hx hy e
    have ge := congrArg gaps e
    rw [(build_coords (hx.parts fit eq).1 d.h).2,(build_coords (hy.parts fit eq).1 d.h).2] at ge
    exact hx.inject hy ge
  · rintro v ⟨con,_,f,l,fr,rfl⟩
    obtain ⟨_,pat,_,p,hp,g⟩ := decompose con fr
    exact ⟨p,hp,by rw [← g]; exact build_recover fit con pat⟩

/-- Paper I, Lemma 3.1. No compatibility assumption on the proposed key is
needed for the necessity direction. -/
theorem jam_nonempty_iff :
    (∃ w, JamWord K a b c d w) ↔ ValidKey K d ∧ Fits a c d.h ∧ weight d = b := by
  constructor
  · rintro ⟨v,con,_,f,l,fr,rfl⟩
    obtain ⟨fit,_,e,_⟩ := decompose con fr
    exact ⟨valid_key fr,fit,e⟩
  · rintro ⟨ok,fit,eq⟩
    exact (jam_size ok fit eq).positive.mp
      (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))

end Counting
