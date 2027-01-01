module

public import SymPlGH.Even.Direct.EndPieces

/-!
# The laws of the pieces of the joins

Lemma 14.37 with the interval calculation on the doubled ends: every value of
a piece of the joins of a recipe is the number of the partner of the end of the number (`Expr.joinPieces_agree`), and
every end off the rails with a partner lies in a piece (`Expr.joinPieces_cover`), when the addresses are distinct, the
tables read every place once and the partners keep the rails. At a table the clipped pieces of its source function are
joins between corresponding intervals of letters (`Expr.tableEndPieces_agree`, `Expr.tableEndPieces_cover`); at a
composite the target ends of the first arm and the source ends of the second are joined at equal indices
(`Expr.joinPartner_mid_left`, `Expr.joinPartner_mid_right`), with equal rails, so their ends off the rails are joined at
equal indices of the two lists of ends off the rails (`filter_index_of_index`, `index_of_filter_index`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

namespace Expr

variable {ws : WordProgram} {rail : Letter → Bool} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
  {TP : TablePieces listOne tsrc}

/-! ## Letters off the rails -/

/-- A position of an address of the recipe with an off-rail letter is retained. -/
theorem mem_retained_of {r0 : SymPlGH.Record.Direct.Expr} {w j : ℕ} (hw : w ∈ r0.addresses)
    (hj : j < (ws.word w).length) (hr : rail (letterOf ws (w, j)) = false) : (w, j) ∈ retained ws rail r0 := by
  rw [retained_eq]
  exact List.mem_flatMap.mpr ⟨w, hw, mem_offLetters.mpr ⟨rfl, hj, hr⟩⟩

/-- A retained position lies at an address of the recipe, in range, with an off-rail letter. -/
theorem retained_facts {r0 : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} (h : x ∈ retained ws rail r0) :
    x.1 ∈ r0.addresses ∧ x.2 < (ws.word x.1).length ∧ rail (letterOf ws x) = false := by
  rw [retained_eq] at h
  obtain ⟨w, hw, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨h1, h2, h3⟩ := mem_offLetters.mp hx
  exact ⟨h1 ▸ hw, h1 ▸ h2, h3⟩

/-- The coordinate of a retained end is its retained count, shifted by the retained total for the
second copy. -/
theorem endCoord_eq {r0 : SymPlGH.Record.Direct.Expr} {w j : ℕ} (b : Bool) (h : (w, j) ∈ retained ws rail r0) :
    endCoord ws rail r0 ((w, j), b) =
      (if b then (retained ws rail r0).length else 0) + retBefore ws rail r0 w j := by
  obtain ⟨h1, h2, h3⟩ := retained_facts h
  unfold endCoord
  rw [idxOf_retained h1 h2 h3]

/-- Positions of a sub-recipe are positions of the recipe. -/
theorem mem_positions_of_sub {r r0 : SymPlGH.Record.Direct.Expr} (hsub : ∀ w ∈ r.addresses, w ∈ r0.addresses)
    {x : ℕ × ℕ} (h : x ∈ positions ws r) : x ∈ positions ws r0 := by
  obtain ⟨w, hw, hx⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨w, hsub w hw, hx⟩

/-- The join partner of a retained end of a rail-preserving sub-recipe is retained. -/
theorem retained_of_partner {r r0 : SymPlGH.Record.Direct.Expr} (hsub : ∀ w ∈ r.addresses, w ∈ r0.addresses)
    (hrp : RailPres ws listOne tsrc rail r) {e e' : (ℕ × ℕ) × Bool} (he : e.1 ∈ retained ws rail r0)
    (hJ : joinPartner ws listOne tsrc r e = some e') : e'.1 ∈ retained ws rail r0 := by
  refine mem_retained.mpr ⟨mem_positions_of_sub hsub (joinPartner_mem ws listOne tsrc r hJ).2, ?_⟩
  rw [← hrp e e' hJ]
  exact (mem_retained.mp he).2

/-- Mirroring an index below `L` stays below `L`. -/
theorem revIdx_lt {L d : ℕ} (rv : Bool) (hd : d < L) : (if rv then L - 1 - d else d) < L := by
  cases rv
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hd
  · simp only [↓reduceIte]
    omega

/-- Mirroring an index twice gives it back. -/
theorem revIdx_revIdx {L d : ℕ} (rv : Bool) (hd : d < L) :
    (if rv then L - 1 - (if rv then L - 1 - d else d) else (if rv then L - 1 - d else d)) = d := by
  cases rv
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    omega

/-! ## The tables -/

/-- The join partner of an output end of a list-one coupon is its source input end. -/
theorem joinPartner_coupon_out {l s t j i : ℕ} (hl : listOne l = true) (hj : j < (ws.word t).length)
    (hi : tsrc l (ws.word s).length (ws.word t).length j = some i) :
    joinPartner ws listOne tsrc (.coupon l s t) ((t, j), false) =
      if i < (ws.word s).length then some ((s, i), true)
      else if i - (ws.word s).length < (ws.word t).length then some ((t, i - (ws.word s).length), false)
      else none := by
  simp only [joinPartner, hl, ↓reduceIte, true_and, hj, hi]

/-- The join partner of an input end of a list-one coupon is the output end it feeds. -/
theorem joinPartner_coupon_in {l s t i j : ℕ} (hl : listOne l = true) (hi : i < (ws.word s).length)
    (hj : j < (ws.word t).length) (htj : tsrc l (ws.word s).length (ws.word t).length j = some i)
    (huniq : ∀ j' < (ws.word t).length, tsrc l (ws.word s).length (ws.word t).length j' = some i → j' = j) :
    joinPartner ws listOne tsrc (.coupon l s t) ((s, i), true) = some ((t, j), false) := by
  simp only [joinPartner, hl, ↓reduceIte, Bool.true_eq_false, and_false, false_and, true_and, hi]
  rw [find?_range_eq hj htj huniq]
  rfl

/-- **The partner of an end at a table**: an output's false end with a source among the inputs and outputs, or an
input's true end continued by an output. -/
theorem joinPartner_coupon_ne_none {l s t : ℕ} {e : (ℕ × ℕ) × Bool}
    (hJ : joinPartner ws listOne tsrc (.coupon l s t) e ≠ none) :
    listOne l = true ∧
      ((e.1.1 = t ∧ e.2 = false ∧ e.1.2 < (ws.word t).length ∧ ∃ i,
          tsrc l (ws.word s).length (ws.word t).length e.1.2 = some i ∧
            i < (ws.word s).length + (ws.word t).length) ∨
        (e.1.1 = s ∧ e.2 = true ∧ e.1.2 < (ws.word s).length ∧ ∃ j < (ws.word t).length,
          tsrc l (ws.word s).length (ws.word t).length j = some e.1.2)) := by
  unfold joinPartner at hJ
  by_cases hl : listOne l = true
  · refine ⟨hl, ?_⟩
    rw [ite_eq_left hl] at hJ
    by_cases h1 : e.1.1 = t ∧ e.2 = false ∧ e.1.2 < (ws.word t).length
    · rw [ite_eq_left h1] at hJ
      refine Or.inl ⟨h1.1, h1.2.1, h1.2.2, ?_⟩
      cases hti : tsrc l (ws.word s).length (ws.word t).length e.1.2 with
      | none => rw [hti] at hJ; exact absurd rfl hJ
      | some i =>
          rw [hti] at hJ
          refine ⟨i, rfl, ?_⟩
          by_cases h2 : i < (ws.word s).length
          · omega
          · by_cases h3 : i - (ws.word s).length < (ws.word t).length
            · omega
            · simp only [h2, h3, ↓reduceIte] at hJ
              exact absurd rfl hJ
    · rw [ite_eq_right h1] at hJ
      by_cases h2 : e.1.1 = s ∧ e.2 = true ∧ e.1.2 < (ws.word s).length
      · rw [ite_eq_left h2] at hJ
        refine Or.inr ⟨h2.1, h2.2.1, h2.2.2, ?_⟩
        cases hf : (List.range (ws.word t).length).find?
            (fun j => decide (tsrc l (ws.word s).length (ws.word t).length j = some e.1.2)) with
        | none => rw [hf] at hJ; exact absurd rfl hJ
        | some j =>
            refine ⟨j, List.mem_range.mp (List.mem_of_find?_eq_some hf), ?_⟩
            simpa using List.find?_some hf
      · rw [ite_eq_right h2] at hJ
        exact absurd rfl hJ
  · rw [ite_eq_right hl] at hJ
    exact absurd rfl hJ

/-- **Every value of a piece of a table is the number of the partner of the end of the number.** -/
theorem tableEndPieces_agree {r0 : SymPlGH.Record.Direct.Expr} {l s t : ℕ} (hl : listOne l = true)
    (hs0 : s ∈ r0.addresses) (ht0 : t ∈ r0.addresses)
    (hT : TableOnce tsrc l (ws.word s).length (ws.word t).length)
    (hrp : RailPres ws listOne tsrc rail (.coupon l s t)) {p : Piece} (hp : p ∈ tableEndPieces ws rail TP r0 l s t)
    {x y : ℕ} (hxy : pieceAt x p = some y) :
    ∃ e e', e.1 ∈ retained ws rail r0 ∧ endCoord ws rail r0 e = x ∧
      joinPartner ws listOne tsrc (.coupon l s t) e = some e' ∧ endCoord ws rail r0 e' = y := by
  obtain ⟨p0, hp0, hpp⟩ := List.mem_flatMap.mp hp
  simp only [tablePieceEnds, List.mem_cons, List.not_mem_nil, or_false] at hpp
  rcases hpp with rfl | rfl | rfl
  · -- outputs joined to inputs
    generalize hq : inClip ws s t p0 = q at hxy
    obtain ⟨a, b, L, rv⟩ := q
    have hL : 0 < L := corrPiece_len_pos hxy
    obtain ⟨c1, -, c3, c4⟩ := clip_facts (p := p0) (q := (a, b, L, rv)) hq.symm hL
    simp only at c1 c3 c4
    have hpair : ∀ d < L, joinPartner ws listOne tsrc (.coupon l s t) ((t, a + d), false) =
        some ((s, b + if rv then L - 1 - d else d), true) := by
      intro d hd
      have hlt := revIdx_lt rv hd
      have htd := TP.agree l _ _ hl p0 hp0 (a + d) _ (c4 d hd) (by omega)
      rw [joinPartner_coupon_out hl (by omega) htd, ite_eq_left (by omega)]
    obtain ⟨j, hj1, hj2, hr, hx, hy⟩ := corrPiece_inv r0 ht0 (by omega) (by omega)
      (fun d hd => hrp _ _ (hpair d hd)) hxy
    have hjp := hpair (j - a) (by omega)
    rw [show a + (j - a) = j by omega] at hjp
    have hlt := revIdx_lt rv (show j - a < L by omega)
    have he : (t, j) ∈ retained ws rail r0 := mem_retained_of ht0 (by omega) hr
    have he' := retained_of_partner (fun w hw => by
      simp only [addresses, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hs0
      · exact ht0) hrp he hjp
    refine ⟨((t, j), false), _, he, ?_, hjp, ?_⟩
    · rw [endCoord_eq false he, hx]
      simp
    · rw [endCoord_eq true he', hy]
      simp
  · -- inputs joined to outputs
    generalize hq : inClip ws s t p0 = q at hxy
    obtain ⟨a, b, L, rv⟩ := q
    have hL : 0 < L := corrPiece_len_pos hxy
    obtain ⟨c1, -, c3, c4⟩ := clip_facts (p := p0) (q := (a, b, L, rv)) hq.symm hL
    simp only at c1 c3 c4
    have htsrc : ∀ d < L, tsrc l (ws.word s).length (ws.word t).length (a + d) =
        some (b + if rv then L - 1 - d else d) := fun d hd =>
      TP.agree l _ _ hl p0 hp0 (a + d) _ (c4 d hd) (by omega)
    have hpair : ∀ d < L, joinPartner ws listOne tsrc (.coupon l s t) ((t, a + d), false) =
        some ((s, b + if rv then L - 1 - d else d), true) := by
      intro d hd
      have hlt := revIdx_lt rv hd
      rw [joinPartner_coupon_out hl (by omega) (htsrc d hd), ite_eq_left (by omega)]
    have hcor : ∀ d < L, rail (letterOf ws (s, b + d)) = rail (letterOf ws (t, a + if rv then L - 1 - d else d)) := by
      intro d hd
      have hlt := revIdx_lt rv hd
      have := hrp _ _ (hpair _ hlt)
      rw [revIdx_revIdx rv hd] at this
      exact this.symm
    obtain ⟨i, hi1, hi2, hr, hx, hy⟩ := corrPiece_inv r0 hs0 (by omega) (by omega) hcor hxy
    have hlt := revIdx_lt rv (show i - b < L by omega)
    have hjt := htsrc _ hlt
    rw [revIdx_revIdx rv (show i - b < L by omega), show b + (i - b) = i by omega] at hjt
    have hin := joinPartner_coupon_in hl (by omega) (by omega) hjt (fun j' hj' h' => hT.1 j' hj' _ (by omega) i h' hjt)
    have he : (s, i) ∈ retained ws rail r0 := mem_retained_of hs0 (by omega) hr
    have he' := retained_of_partner (fun w hw => by
      simp only [addresses, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hs0
      · exact ht0) hrp he hin
    refine ⟨((s, i), true), _, he, ?_, hin, ?_⟩
    · rw [endCoord_eq true he, hx]
      simp
    · rw [endCoord_eq false he', hy]
      simp
  · -- outputs joined to outputs
    generalize hq : outClip ws s t p0 = q at hxy
    obtain ⟨a, b, L, rv⟩ := q
    simp only at hxy
    have hL : 0 < L := corrPiece_len_pos hxy
    obtain ⟨c1, c2, c3, c4⟩ := clip_facts (p := p0) (q := (a, b, L, rv)) hq.symm hL
    simp only at c1 c2 c3 c4
    have hpair : ∀ d < L, joinPartner ws listOne tsrc (.coupon l s t) ((t, a + d), false) =
        some ((t, b - (ws.word s).length + if rv then L - 1 - d else d), false) := by
      intro d hd
      have hlt := revIdx_lt rv hd
      have htd := TP.agree l _ _ hl p0 hp0 (a + d) _ (c4 d hd) (by omega)
      rw [joinPartner_coupon_out hl (by omega) htd, ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 3
      omega
    obtain ⟨j, hj1, hj2, hr, hx, hy⟩ := corrPiece_inv r0 ht0 (by omega) (by omega)
      (fun d hd => hrp _ _ (hpair d hd)) hxy
    have hjp := hpair (j - a) (by omega)
    rw [show a + (j - a) = j by omega] at hjp
    have he : (t, j) ∈ retained ws rail r0 := mem_retained_of ht0 (by omega) hr
    have he' := retained_of_partner (fun w hw => by
      simp only [addresses, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hs0
      · exact ht0) hrp he hjp
    refine ⟨((t, j), false), _, he, ?_, hjp, ?_⟩
    · rw [endCoord_eq false he, hx]
      simp
    · rw [endCoord_eq false he', hy]
      simp

/-- **Every end off the rails with a partner at a table lies in a piece of the table.** -/
theorem tableEndPieces_cover {r0 : SymPlGH.Record.Direct.Expr} {l s t : ℕ} {e : (ℕ × ℕ) × Bool}
    (he : e.1 ∈ retained ws rail r0)
    (hJ : joinPartner ws listOne tsrc (.coupon l s t) e ≠ none) :
    ∃ p ∈ tableEndPieces ws rail TP r0 l s t, InIv (endCoord ws rail r0 e) (p.1, p.2.2.1) := by
  obtain ⟨hl, hcase⟩ := joinPartner_coupon_ne_none hJ
  obtain ⟨⟨w, j⟩, b⟩ := e
  obtain ⟨-, hjw, hr⟩ := retained_facts he
  simp only at hjw hr hcase
  rcases hcase with ⟨hw, hb, hjt, i, hti, hin⟩ | ⟨hw, hb, hjs, j', hj', htj'⟩
  · rw [hw] at he hjw hr
    rw [hw, hb]
    obtain ⟨p0, hp0, hjp0⟩ := TP.cover l _ _ hl j hjt i hti hin
    obtain ⟨i', hi'⟩ := pieceAt_isSome hjp0
    have hii : i' = i := Option.some.inj ((TP.agree l _ _ hl p0 hp0 j i' hi' hjt).symm.trans hti)
    subst hii
    by_cases hlt : i' < (ws.word s).length
    · have hq : pieceAt j (inClip ws s t p0) = some i' := pieceAt_clipPiece.mpr ⟨hi', hjt, Nat.zero_le _, hlt⟩
      have hjq := (pieceAt_eq_some_iff.mp hq).1
      simp only [InIv] at hjq
      refine ⟨_, List.mem_flatMap.mpr ⟨p0, hp0, List.mem_cons_self⟩, ?_⟩
      obtain ⟨m1, m2⟩ := retBefore_mem_interval (ws := ws) (rail := rail) r0 hjq.1 hjq.2 hjw hr
      rw [endCoord_eq false he]
      simp only [corrPiece, InIv, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hq : pieceAt j (outClip ws s t p0) = some i' := pieceAt_clipPiece.mpr ⟨hi', hjt, by omega, hin⟩
      have hjq := (pieceAt_eq_some_iff.mp hq).1
      simp only [InIv] at hjq
      refine ⟨_, List.mem_flatMap.mpr ⟨p0, hp0,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩, ?_⟩
      obtain ⟨m1, m2⟩ := retBefore_mem_interval (ws := ws) (rail := rail) r0 hjq.1 hjq.2 hjw hr
      rw [endCoord_eq false he]
      simp only [corrPiece, InIv, Bool.false_eq_true, ↓reduceIte]
      omega
  · rw [hw] at he hjw hr
    rw [hw, hb]
    obtain ⟨p0, hp0, hjp0⟩ := TP.cover l _ _ hl j' hj' j htj' (by omega)
    obtain ⟨i', hi'⟩ := pieceAt_isSome hjp0
    have hii : i' = j := Option.some.inj ((TP.agree l _ _ hl p0 hp0 j' i' hi' hj').symm.trans htj')
    subst hii
    have hq : pieceAt j' (inClip ws s t p0) = some i' := pieceAt_clipPiece.mpr ⟨hi', hj', Nat.zero_le _, hjs⟩
    have him := mem_img_of_pieceAt hq
    simp only [InIv] at him
    refine ⟨_, List.mem_flatMap.mpr ⟨p0, hp0, List.mem_cons_of_mem _ List.mem_cons_self⟩, ?_⟩
    obtain ⟨m1, m2⟩ := retBefore_mem_interval (ws := ws) (rail := rail) r0 him.1 him.2 hjw hr
    rw [endCoord_eq true he]
    simp only [corrPiece, InIv, ↓reduceIte]
    omega

/-! ## The composites -/

/-- The join partner of an output of the left factor of a composite is the matching input of the
right factor. -/
theorem joinPartner_mid_left {f g : SymPlGH.Record.Direct.Expr} (hnd : (f.addresses ++ g.addresses).Nodup) {i : ℕ}
    (hA : i < (tgtEnds ws f).length) (hB : i < (srcEnds ws g).length) :
    joinPartner ws listOne tsrc (.comp f g) (tgtEnds ws f)[i] = some (srcEnds ws g)[i] := by
  have hndf := (List.nodup_append.mp hnd).1
  have hmem : (tgtEnds ws f)[i] ∈ tgtEnds ws f := List.getElem_mem hA
  have h1 : joinPartner ws listOne tsrc f (tgtEnds ws f)[i] = none :=
    joinPartner_boundary ws listOne tsrc f hndf _ (Or.inr hmem)
  have h2 : joinPartner ws listOne tsrc g (tgtEnds ws f)[i] = none :=
    joinPartner_eq_none_of_not_mem ws listOne tsrc
      (fun hg => disjoint_positions_append ws hnd (mem_positions_of_tgtEnds ws hmem) hg)
  rw [joinPartner_comp, h1, h2]
  simp only [Option.orElse]
  rw [ite_eq_left hmem, idxOf_getElem_of_nodup (tgtEnds_nodup ws f hndf) hA, List.getElem?_eq_getElem hB]

/-- The join partner of an input of the right factor of a composite is the matching output of the
left factor. -/
theorem joinPartner_mid_right {f g : SymPlGH.Record.Direct.Expr} (hnd : (f.addresses ++ g.addresses).Nodup) {i : ℕ}
    (hA : i < (tgtEnds ws f).length) (hB : i < (srcEnds ws g).length) :
    joinPartner ws listOne tsrc (.comp f g) (srcEnds ws g)[i] = some (tgtEnds ws f)[i] := by
  have hndg := (List.nodup_append.mp hnd).2.1
  have hmem : (srcEnds ws g)[i] ∈ srcEnds ws g := List.getElem_mem hB
  have hpos := mem_positions_of_srcEnds ws hmem
  have h1 : joinPartner ws listOne tsrc f (srcEnds ws g)[i] = none :=
    joinPartner_eq_none_of_not_mem ws listOne tsrc (fun hf => disjoint_positions_append ws hnd hf hpos)
  have h2 : joinPartner ws listOne tsrc g (srcEnds ws g)[i] = none :=
    joinPartner_boundary ws listOne tsrc g hndg _ (Or.inl hmem)
  have h3 : (srcEnds ws g)[i] ∉ tgtEnds ws f := fun hf =>
    disjoint_positions_append ws hnd (mem_positions_of_tgtEnds ws hf) hpos
  rw [joinPartner_comp, h1, h2]
  simp only [Option.orElse]
  rw [ite_eq_right h3, ite_eq_left hmem, idxOf_getElem_of_nodup (srcEnds_nodup ws g hndg) hB,
    List.getElem?_eq_getElem hA]

/-- A rail-preserving composite has a rail-preserving left factor. -/
theorem railPres_comp_left {f g : SymPlGH.Record.Direct.Expr}
    (h : RailPres ws listOne tsrc rail (.comp f g)) : RailPres ws listOne tsrc rail f :=
  fun e e' hJ => h e e' (by rw [joinPartner_comp, hJ]; rfl)

/-- A join partner inside the right factor is a join partner in the composite. -/
theorem joinPartner_comp_eq_some_of_right {f g : SymPlGH.Record.Direct.Expr}
    (hnd : (f.addresses ++ g.addresses).Nodup) {e e' : (ℕ × ℕ) × Bool}
    (hJ : joinPartner ws listOne tsrc g e = some e') :
    joinPartner ws listOne tsrc (.comp f g) e = some e' := by
  have hnf : joinPartner ws listOne tsrc f e = none := joinPartner_eq_none_of_not_mem ws listOne tsrc
    (fun hf => disjoint_positions_append ws hnd hf (joinPartner_mem ws listOne tsrc g hJ).1)
  rw [joinPartner_comp, hnf, hJ]
  rfl

/-- A join partner inside the right factor is a join partner in the tensor. -/
theorem joinPartner_tensor_eq_some_of_right {f g : SymPlGH.Record.Direct.Expr}
    (hnd : (f.addresses ++ g.addresses).Nodup) {e e' : (ℕ × ℕ) × Bool}
    (hJ : joinPartner ws listOne tsrc g e = some e') :
    joinPartner ws listOne tsrc (.tensor f g) e = some e' := by
  have hnf : joinPartner ws listOne tsrc f e = none := joinPartner_eq_none_of_not_mem ws listOne tsrc
    (fun hf => disjoint_positions_append ws hnd hf (joinPartner_mem ws listOne tsrc g hJ).1)
  rw [joinPartner_tensor, hnf, hJ]
  rfl

/-- A rail-preserving composite has a rail-preserving right factor. -/
theorem railPres_comp_right {f g : SymPlGH.Record.Direct.Expr} (hnd : (f.addresses ++ g.addresses).Nodup)
    (h : RailPres ws listOne tsrc rail (.comp f g)) : RailPres ws listOne tsrc rail g :=
  fun e e' hJ => h e e' (joinPartner_comp_eq_some_of_right hnd hJ)

/-- A rail-preserving tensor has a rail-preserving left factor. -/
theorem railPres_tensor_left {f g : SymPlGH.Record.Direct.Expr}
    (h : RailPres ws listOne tsrc rail (.tensor f g)) : RailPres ws listOne tsrc rail f :=
  fun e e' hJ => h e e' (by rw [joinPartner_tensor, hJ]; rfl)

/-- A rail-preserving tensor has a rail-preserving right factor. -/
theorem railPres_tensor_right {f g : SymPlGH.Record.Direct.Expr} (hnd : (f.addresses ++ g.addresses).Nodup)
    (h : RailPres ws listOne tsrc rail (.tensor f g)) : RailPres ws listOne tsrc rail g :=
  fun e e' hJ => h e e' (joinPartner_tensor_eq_some_of_right hnd hJ)

/-- The target ends of the first arm and the source ends of the second have equal rails at every common index. -/
theorem mid_marks {f g : SymPlGH.Record.Direct.Expr} (hnd : (f.addresses ++ g.addresses).Nodup)
    (h : RailPres ws listOne tsrc rail (.comp f g)) :
    ∀ i (hA : i < (tgtEnds ws f).length) (hB : i < (srcEnds ws g).length),
      (fun e : (ℕ × ℕ) × Bool => !rail (letterOf ws e.1)) (tgtEnds ws f)[i] =
        (fun e : (ℕ × ℕ) × Bool => !rail (letterOf ws e.1)) (srcEnds ws g)[i] := by
  intro i hA hB
  simp only [h _ _ (joinPartner_mid_left hnd hA hB)]

/-- An entry of a mapped list is the image of an entry. -/
theorem getElem?_map_eq_some {α β : Type} {f : α → β} {l : List α} {k : ℕ} {y : β} (h : (l.map f)[k]? = some y) :
    ∃ x, l[k]? = some x ∧ f x = y := by
  rw [List.getElem?_map] at h
  exact Option.map_eq_some_iff.mp h

/-- A member of the off-rail filter has an off-rail letter. -/
theorem off_of_mem_filter {e : (ℕ × ℕ) × Bool} {L : List ((ℕ × ℕ) × Bool)}
    (h : e ∈ L.filter fun e => !rail (letterOf ws e.1)) : rail (letterOf ws e.1) = false := by
  have := (List.mem_filter.mp h).2
  simpa using this

/-! ## The laws -/

/-- **Every value of a piece of the joins of a recipe is the number of the partner of the end of the number.** -/
theorem joinPieces_agree {r0 : SymPlGH.Record.Direct.Expr} : ∀ r : SymPlGH.Record.Direct.Expr,
    r.addresses.Nodup → r.TablesOnce ws listOne tsrc → (∀ w ∈ r.addresses, w ∈ r0.addresses) →
    RailPres ws listOne tsrc rail r →
    ∀ p ∈ joinPieces ws rail TP r0 r, ∀ x y, pieceAt x p = some y →
      ∃ e e', e.1 ∈ retained ws rail r0 ∧ endCoord ws rail r0 e = x ∧ joinPartner ws listOne tsrc r e = some e' ∧
        endCoord ws rail r0 e' = y
  | .coupon l s t, _, hT, hsub, hrp, p, hp, x, y, hxy => by
      simp only [joinPieces] at hp
      by_cases hl : listOne l = true
      · rw [ite_eq_left hl] at hp
        exact tableEndPieces_agree hl (hsub s (by simp [addresses])) (hsub t (by simp [addresses])) (hT hl) hrp hp hxy
      · rw [ite_eq_right hl] at hp
        exact absurd hp List.not_mem_nil
  | .identity _, _, _, _, _, p, hp, _, _, _ => absurd hp List.not_mem_nil
  | .cup _, _, _, _, _, p, hp, _, _, _ => absurd hp List.not_mem_nil
  | .cap _, _, _, _, _, p, hp, _, _, _ => absurd hp List.not_mem_nil
  | .comp f g, hnd, hT, hsub, hrp, p, hp, x, y, hxy => by
      have hnd' : (f.addresses ++ g.addresses).Nodup := hnd
      have hndf := (List.nodup_append.mp hnd').1
      have hndg := (List.nodup_append.mp hnd').2.1
      have hsubf : ∀ w ∈ f.addresses, w ∈ r0.addresses := fun w hw => hsub w (List.mem_append_left _ hw)
      have hsubg : ∀ w ∈ g.addresses, w ∈ r0.addresses := fun w hw => hsub w (List.mem_append_right _ hw)
      simp only [joinPieces, List.mem_append] at hp
      rcases hp with ((hp | hp) | hp) | hp
      · obtain ⟨e, e', he, hx, hJ, hy⟩ := joinPieces_agree f hndf hT.1 hsubf (railPres_comp_left hrp) p hp x y hxy
        exact ⟨e, e', he, hx, by rw [joinPartner_comp, hJ]; rfl, hy⟩
      · obtain ⟨e, e', he, hx, hJ, hy⟩ := joinPieces_agree g hndg hT.2 hsubg (railPres_comp_right hnd' hrp) p hp x y
          hxy
        exact ⟨e, e', he, hx, joinPartner_comp_eq_some_of_right hnd' hJ, hy⟩
      · obtain ⟨k, hk1, hk2, hxk, hyk⟩ := pairRuns_agree hp hxy
        rw [← tgtRuns_spec f hsubf] at hk1 hxk
        rw [← srcRuns_spec g hsubg] at hk2 hyk
        rw [List.length_map] at hk1 hk2
        obtain ⟨e, he1, rfl⟩ := getElem?_map_eq_some hxk
        obtain ⟨e', he1', rfl⟩ := getElem?_map_eq_some hyk
        obtain ⟨i, hA, hB, h1, h2⟩ := index_of_filter_index (fun e : (ℕ × ℕ) × Bool => !rail (letterOf ws e.1))
          _ _ (mid_marks hnd' hrp) k hk1 hk2
        rw [he1] at h1
        rw [he1'] at h2
        cases h1
        cases h2
        have hmem := List.mem_of_getElem? he1
        refine ⟨_, _, mem_retained.mpr ⟨mem_positions_of_sub hsubf (mem_positions_of_tgtEnds ws
          (List.mem_filter.mp hmem).1), off_of_mem_filter hmem⟩, rfl, joinPartner_mid_left hnd' hA hB, rfl⟩
      · obtain ⟨k, hk1, hk2, hxk, hyk⟩ := pairRuns_agree hp hxy
        rw [← srcRuns_spec g hsubg] at hk1 hxk
        rw [← tgtRuns_spec f hsubf] at hk2 hyk
        rw [List.length_map] at hk1 hk2
        obtain ⟨e, he1, rfl⟩ := getElem?_map_eq_some hxk
        obtain ⟨e', he1', rfl⟩ := getElem?_map_eq_some hyk
        obtain ⟨i, hA, hB, h1, h2⟩ := index_of_filter_index (fun e : (ℕ × ℕ) × Bool => !rail (letterOf ws e.1))
          _ _ (fun i hA hB => (mid_marks hnd' hrp i hB hA).symm) k hk1 hk2
        rw [he1] at h1
        rw [he1'] at h2
        cases h1
        cases h2
        have hmem := List.mem_of_getElem? he1
        refine ⟨_, _, mem_retained.mpr ⟨mem_positions_of_sub hsubg (mem_positions_of_srcEnds ws
          (List.mem_filter.mp hmem).1), off_of_mem_filter hmem⟩, rfl, joinPartner_mid_right hnd' hB hA, rfl⟩
  | .tensor f g, hnd, hT, hsub, hrp, p, hp, x, y, hxy => by
      have hnd' : (f.addresses ++ g.addresses).Nodup := hnd
      have hndf := (List.nodup_append.mp hnd').1
      have hndg := (List.nodup_append.mp hnd').2.1
      simp only [joinPieces, List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨e, e', he, hx, hJ, hy⟩ := joinPieces_agree f hndf hT.1
          (fun w hw => hsub w (List.mem_append_left _ hw)) (railPres_tensor_left hrp) p hp x y hxy
        exact ⟨e, e', he, hx, by rw [joinPartner_tensor, hJ]; rfl, hy⟩
      · obtain ⟨e, e', he, hx, hJ, hy⟩ := joinPieces_agree g hndg hT.2
          (fun w hw => hsub w (List.mem_append_right _ hw)) (railPres_tensor_right hnd' hrp) p hp x y hxy
        exact ⟨e, e', he, hx, joinPartner_tensor_eq_some_of_right hnd' hJ, hy⟩

/-- **Every end off the rails with a partner through a join of a recipe lies in a piece of the joins.** -/
theorem joinPieces_cover {r0 : SymPlGH.Record.Direct.Expr} : ∀ r : SymPlGH.Record.Direct.Expr,
    r.addresses.Nodup → (∀ w ∈ r.addresses, w ∈ r0.addresses) → RailPres ws listOne tsrc rail r →
    ∀ e, e.1 ∈ retained ws rail r0 → joinPartner ws listOne tsrc r e ≠ none →
      ∃ p ∈ joinPieces ws rail TP r0 r, InIv (endCoord ws rail r0 e) (p.1, p.2.2.1)
  | .coupon l s t, _, _, _, e, he, hJ => by
      have hl := (joinPartner_coupon_ne_none hJ).1
      simp only [joinPieces, hl, ↓reduceIte]
      exact tableEndPieces_cover he hJ
  | .identity _, _, _, _, _, _, hJ => absurd rfl hJ
  | .cup _, _, _, _, _, _, hJ => absurd rfl hJ
  | .cap _, _, _, _, _, _, hJ => absurd rfl hJ
  | .comp f g, hnd, hsub, hrp, e, he, hJ => by
      have hnd' : (f.addresses ++ g.addresses).Nodup := hnd
      have hndf := (List.nodup_append.mp hnd').1
      have hndg := (List.nodup_append.mp hnd').2.1
      have hsubf : ∀ w ∈ f.addresses, w ∈ r0.addresses := fun w hw => hsub w (List.mem_append_left _ hw)
      have hsubg : ∀ w ∈ g.addresses, w ∈ r0.addresses := fun w hw => hsub w (List.mem_append_right _ hw)
      have hoff : rail (letterOf ws e.1) = false := (mem_retained.mp he).2
      rw [joinPartner_comp] at hJ
      cases hf : joinPartner ws listOne tsrc f e with
      | some e' =>
          obtain ⟨p, hp, hin⟩ := joinPieces_cover f hndf hsubf (railPres_comp_left hrp) e he (by rw [hf]; simp)
          exact ⟨p, by simp only [joinPieces, List.mem_append]; exact Or.inl (Or.inl (Or.inl hp)), hin⟩
      | none =>
          rw [hf] at hJ
          cases hg : joinPartner ws listOne tsrc g e with
          | some e' =>
              obtain ⟨p, hp, hin⟩ := joinPieces_cover g hndg hsubg (railPres_comp_right hnd' hrp) e he
                (by rw [hg]; simp)
              exact ⟨p, by simp only [joinPieces, List.mem_append]; exact Or.inl (Or.inl (Or.inr hp)), hin⟩
          | none =>
              rw [hg] at hJ
              simp only [Option.orElse] at hJ
              by_cases hA : e ∈ tgtEnds ws f
              · rw [ite_eq_left hA] at hJ
                have hiA : (tgtEnds ws f).idxOf e < (tgtEnds ws f).length := List.idxOf_lt_length_iff.mpr hA
                have hiB : (tgtEnds ws f).idxOf e < (srcEnds ws g).length := by
                  by_contra hlt
                  exact hJ (List.getElem?_eq_none (by omega))
                have heA : (tgtEnds ws f)[(tgtEnds ws f).idxOf e] = e := List.getElem_idxOf hiA
                obtain ⟨k, hk1, hk2, e1, -⟩ := filter_index_of_index
                  (fun e : (ℕ × ℕ) × Bool => !rail (letterOf ws e.1)) _ _ (mid_marks hnd' hrp) _ hiA hiB
                  (by rw [heA]; simp [hoff])
                have hk1' : k < (runsList (tgtRuns ws rail r0 f)).length := by
                  rw [← tgtRuns_spec f hsubf, List.length_map]; exact hk1
                have hk2' : k < (runsList (srcRuns ws rail r0 g)).length := by
                  rw [← srcRuns_spec g hsubg, List.length_map]; exact hk2
                obtain ⟨p, hp, hpk⟩ := pairRuns_cover hk1' hk2'
                have hx : (runsList (tgtRuns ws rail r0 f))[k]? = some (endCoord ws rail r0 e) := by
                  rw [← tgtRuns_spec f hsubf, List.getElem?_map, e1, heA]
                  rfl
                rw [(List.getElem?_eq_some_iff.mp hx).2] at hpk
                exact ⟨p, by simp only [joinPieces, List.mem_append]; exact Or.inl (Or.inr hp),
                  (pieceAt_eq_some_iff.mp hpk).1⟩
              · rw [ite_eq_right hA] at hJ
                by_cases hB : e ∈ srcEnds ws g
                · rw [ite_eq_left hB] at hJ
                  have hiB : (srcEnds ws g).idxOf e < (srcEnds ws g).length := List.idxOf_lt_length_iff.mpr hB
                  have hiA : (srcEnds ws g).idxOf e < (tgtEnds ws f).length := by
                    by_contra hlt
                    exact hJ (List.getElem?_eq_none (by omega))
                  have heB : (srcEnds ws g)[(srcEnds ws g).idxOf e] = e := List.getElem_idxOf hiB
                  obtain ⟨k, hk1, hk2, e1, -⟩ := filter_index_of_index
                    (fun e : (ℕ × ℕ) × Bool => !rail (letterOf ws e.1)) _ _
                    (fun i hA hB => (mid_marks hnd' hrp i hB hA).symm) _ hiB hiA (by rw [heB]; simp [hoff])
                  have hk1' : k < (runsList (srcRuns ws rail r0 g)).length := by
                    rw [← srcRuns_spec g hsubg, List.length_map]; exact hk1
                  have hk2' : k < (runsList (tgtRuns ws rail r0 f)).length := by
                    rw [← tgtRuns_spec f hsubf, List.length_map]; exact hk2
                  obtain ⟨p, hp, hpk⟩ := pairRuns_cover hk1' hk2'
                  have hx : (runsList (srcRuns ws rail r0 g))[k]? = some (endCoord ws rail r0 e) := by
                    rw [← srcRuns_spec g hsubg, List.getElem?_map, e1, heB]
                    rfl
                  rw [(List.getElem?_eq_some_iff.mp hx).2] at hpk
                  exact ⟨p, by simp only [joinPieces, List.mem_append]; exact Or.inr hp,
                    (pieceAt_eq_some_iff.mp hpk).1⟩
                · rw [ite_eq_right hB] at hJ
                  exact absurd rfl hJ
  | .tensor f g, hnd, hsub, hrp, e, he, hJ => by
      have hnd' : (f.addresses ++ g.addresses).Nodup := hnd
      have hndf := (List.nodup_append.mp hnd').1
      have hndg := (List.nodup_append.mp hnd').2.1
      rw [joinPartner_tensor] at hJ
      cases hf : joinPartner ws listOne tsrc f e with
      | some e' =>
          obtain ⟨p, hp, hin⟩ := joinPieces_cover f hndf (fun w hw => hsub w (List.mem_append_left _ hw))
            (railPres_tensor_left hrp) e he (by rw [hf]; simp)
          exact ⟨p, by simp only [joinPieces, List.mem_append]; exact Or.inl hp, hin⟩
      | none =>
          rw [hf] at hJ
          obtain ⟨p, hp, hin⟩ := joinPieces_cover g hndg (fun w hw => hsub w (List.mem_append_right _ hw))
            (railPres_tensor_right hnd' hrp) e he hJ
          exact ⟨p, by simp only [joinPieces, List.mem_append]; exact Or.inr hp, hin⟩

end Expr

end SymPlGH.Record.Direct
