module

public import SymPlGH.Even.Direct.PieceShape
public import SymPlGH.Even.Direct.ReadEnd

/-!
# The pieces of cuts on programs of one shape are of one shape

See Lemma 14.34. A cut at a strand
start writes its three pieces as copies of the words written along its path (`pushCopy`), so on programs of one shape at
the start, and with empty words of one shape at the address of the empty word, the pieces are of one shape in the
programs after the cuts (`cutStart_shape_rel`, `cutStarts_shape_rel`). The end of a node, the orientation of the last
letter of its word, reads only the kinds along its descent, so nodes of one shape have one end (`ShapeRel.endNE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

namespace DecoProgram

/-- **Nodes of one shape have one end.** -/
theorem ShapeRel.endNE {ps ps' : DecoProgram} {a b : ℕ} (h : ShapeRel ps ps' a b) :
    DecoProgram.endNE ps a = DecoProgram.endNE ps' b := by
  induction h with
  | empty ha hb => rw [DecoProgram.endNE, DecoProgram.endNE, ha, hb]
  | letter ha hb => rw [DecoProgram.endNE, DecoProgram.endNE, ha, hb]
  | @cat a b l r l' r' ha hb hl hr _ _ ihl ihr =>
      rw [DecoProgram.endNE, DecoProgram.endNE, ha, hb]
      simp only
      have el : (if _hl : l < a then DecoProgram.endNE ps l else (false, false)) =
          (if _hl : l' < b then DecoProgram.endNE ps' l' else (false, false)) := by
        by_cases h : l < a
        · rw [dite_eq_left h, dite_eq_left (hl.mp h), ihl h]
        · rw [dite_eq_right h, dite_eq_right (fun h' => h (hl.mpr h'))]
      have er : (if _hr : r < a then DecoProgram.endNE ps r else (false, false)) =
          (if _hr : r' < b then DecoProgram.endNE ps' r' else (false, false)) := by
        by_cases h : r < a
        · rw [dite_eq_left h, dite_eq_left (hr.mp h), ihr h]
        · rw [dite_eq_right h, dite_eq_right (fun h' => h (hr.mpr h'))]
      rw [el, er]
  | @dual a b x x' ha hb hx _ ihx =>
      rw [DecoProgram.endNE, DecoProgram.endNE, ha, hb]
      simp only
      have ex : (if _hx : x < a then DecoProgram.endNE ps x else (false, false)) =
          (if _hx : x' < b then DecoProgram.endNE ps' x' else (false, false)) := by
        by_cases h : x < a
        · rw [dite_eq_left h, dite_eq_left (hx.mp h), ihx h]
        · rw [dite_eq_right h, dite_eq_right (fun h' => h (hx.mpr h'))]
      rw [ex]

/-- A copy of a node of one shape, pushed after both programs, is of one shape. -/
theorem shapeRel_pushCopy {ps ps' : DecoProgram} {q q' : DecoProgram × ℕ} (h : PieceSim ps ps' q q')
    (he : ∃ extra, q.1 = ps ++ extra) (he' : ∃ extra, q'.1 = ps' ++ extra) {z z' : ℕ} (hz : ShapeRel ps ps' z z')
    (hzl : z < ps.length) (hzl' : z' < ps'.length) :
    ShapeRel (pushCopy q.1 z q.2).1 (pushCopy q'.1 z' q'.2).1 (pushCopy q.1 z q.2).2 (pushCopy q'.1 z' q'.2).2 := by
  have l1 := le_length_of_ext he
  have l2 := le_length_of_ext he'
  rw [pushCopy_fst, pushCopy_fst, pushCopy_snd, pushCopy_snd]
  exact .cat (node_push_self _ _) (node_push_self _ _) ⟨fun _ => h.2.2.2.1, fun _ => h.2.2.1⟩
    ⟨fun _ => by omega, fun _ => by omega⟩ (fun _ => h.2.1.mono (ext_push _ _) (ext_push _ _) h.2.2.1 h.2.2.2.1)
    (fun _ => hz.mono (ext_push_of he _) (ext_push_of he' _) hzl hzl')

/-- **The pieces of a cut at a strand start lie in the program after the cut.** -/
theorem cutStart_lt (z : ℕ) (ps : DecoProgram) (A k : ℕ) :
    (cutStart z ps A k).2.1 < (cutStart z ps A k).1.length ∧ (cutStart z ps A k).2.2.1 < (cutStart z ps A k).1.length ∧
      (cutStart z ps A k).2.2.2 < (cutStart z ps A k).1.length := by
  unfold cutStart
  simp only [pushCopy_fst, pushCopy_snd]
  have e2 := (piece_spec ((piece ps A k true).1 ++ [DecoNode.cat (piece ps A k true).2 z]) A (k + 1) false).1
  generalize piece ((piece ps A k true).1 ++ [DecoNode.cat (piece ps A k true).2 z]) A (k + 1) false = p2 at e2 ⊢
  generalize piece ps A k true = p1 at e2 ⊢
  have e3 := (piece_spec (p2.1 ++ [DecoNode.cat p2.2 z]) A (k + 1) true).1
  generalize piece (p2.1 ++ [DecoNode.cat p2.2 z]) A (k + 1) true = p3 at e3 ⊢
  have e4 := (piece_spec p3.1 p3.2 k false).1
  generalize piece p3.1 p3.2 k false = p4 at e4 ⊢
  have l2 := le_length_of_ext e2
  have l3 := le_length_of_ext e3
  have l4 := le_length_of_ext e4
  simp only [List.length_append, List.length_singleton] at l2 l3 ⊢
  omega

/-- **The pieces of a cut at a strand start on programs of one shape are of one shape** in the programs after the cut,
the empty words at `z` and `z'` being of one shape. -/
theorem cutStart_shape_rel {ps ps' : DecoProgram} {A A' : ℕ} (h : ShapeRel ps ps' A A') (hA : A < ps.length)
    (hA' : A' < ps'.length) {z z' : ℕ} (hz : ShapeRel ps ps' z z') (hzl : z < ps.length) (hzl' : z' < ps'.length)
    (k : ℕ) :
    ShapeRel (cutStart z ps A k).1 (cutStart z' ps' A' k).1 (cutStart z ps A k).2.1 (cutStart z' ps' A' k).2.1 ∧
      ShapeRel (cutStart z ps A k).1 (cutStart z' ps' A' k).1 (cutStart z ps A k).2.2.1
        (cutStart z' ps' A' k).2.2.1 ∧
      ShapeRel (cutStart z ps A k).1 (cutStart z' ps' A' k).1 (cutStart z ps A k).2.2.2
        (cutStart z' ps' A' k).2.2.2 := by
  unfold cutStart
  dsimp only
  have s1 := piece_shape A ps ps' A' h hA hA' k true
  have e1 := (piece_spec ps A k true).1
  have e1' := (piece_spec ps' A' k true).1
  generalize piece ps A k true = p1 at s1 e1 ⊢
  generalize piece ps' A' k true = p1' at s1 e1' ⊢
  have c1 := shapeRel_pushCopy s1 e1 e1' hz hzl hzl'
  have f1 : ∃ extra, (pushCopy p1.1 z p1.2).1 = ps ++ extra := ext_trans e1 ⟨_, rfl⟩
  have f1' : ∃ extra, (pushCopy p1'.1 z' p1'.2).1 = ps' ++ extra := ext_trans e1' ⟨_, rfl⟩
  have l1 := le_length_of_ext f1
  have l1' := le_length_of_ext f1'
  have s2 := piece_shape A _ _ A' (h.mono f1 f1' hA hA') (by omega) (by omega) (k + 1) false
  have e2 := (piece_spec (pushCopy p1.1 z p1.2).1 A (k + 1) false).1
  have e2' := (piece_spec (pushCopy p1'.1 z' p1'.2).1 A' (k + 1) false).1
  generalize piece (pushCopy p1.1 z p1.2).1 A (k + 1) false = p2 at s2 e2 ⊢
  generalize piece (pushCopy p1'.1 z' p1'.2).1 A' (k + 1) false = p2' at s2 e2' ⊢
  have c2 := shapeRel_pushCopy s2 e2 e2' (hz.mono f1 f1' hzl hzl') (by omega) (by omega)
  have f2 : ∃ extra, (pushCopy p2.1 z p2.2).1 = ps ++ extra := ext_trans f1 (ext_trans e2 ⟨_, rfl⟩)
  have f2' : ∃ extra, (pushCopy p2'.1 z' p2'.2).1 = ps' ++ extra := ext_trans f1' (ext_trans e2' ⟨_, rfl⟩)
  have l2 := le_length_of_ext f2
  have l2' := le_length_of_ext f2'
  have s3 := piece_shape A _ _ A' (h.mono f2 f2' hA hA') (by omega) (by omega) (k + 1) true
  have e3 := (piece_spec (pushCopy p2.1 z p2.2).1 A (k + 1) true).1
  have e3' := (piece_spec (pushCopy p2'.1 z' p2'.2).1 A' (k + 1) true).1
  generalize piece (pushCopy p2.1 z p2.2).1 A (k + 1) true = p3 at s3 e3 ⊢
  generalize piece (pushCopy p2'.1 z' p2'.2).1 A' (k + 1) true = p3' at s3 e3' ⊢
  have s4 := piece_shape p3.2 p3.1 p3'.1 p3'.2 s3.2.1 s3.2.2.1 s3.2.2.2.1 k false
  have e4 := (piece_spec p3.1 p3.2 k false).1
  have e4' := (piece_spec p3'.1 p3'.2 k false).1
  generalize piece p3.1 p3.2 k false = p4 at s4 e4 ⊢
  generalize piece p3'.1 p3'.2 k false = p4' at s4 e4' ⊢
  have f4 : ∃ extra, p4.1 = ps ++ extra := ext_trans f2 (ext_trans e3 e4)
  have f4' : ∃ extra, p4'.1 = ps' ++ extra := ext_trans f2' (ext_trans e3' e4')
  have c3 := shapeRel_pushCopy s4 e4 e4' (hz.mono (ext_trans f2 e3) (ext_trans f2' e3') hzl hzl')
    (by have := le_length_of_ext (ext_trans f2 e3); omega) (by have := le_length_of_ext (ext_trans f2' e3'); omega)
  -- the three pieces in the program after the cut
  have g1 : ∃ extra, (pushCopy p4.1 z p4.2).1 = (pushCopy p1.1 z p1.2).1 ++ extra :=
    ext_trans (ext_trans e2 ⟨_, rfl⟩) (ext_trans (ext_trans e3 e4) ⟨_, rfl⟩)
  have g1' : ∃ extra, (pushCopy p4'.1 z' p4'.2).1 = (pushCopy p1'.1 z' p1'.2).1 ++ extra :=
    ext_trans (ext_trans e2' ⟨_, rfl⟩) (ext_trans (ext_trans e3' e4') ⟨_, rfl⟩)
  have g2 : ∃ extra, (pushCopy p4.1 z p4.2).1 = (pushCopy p2.1 z p2.2).1 ++ extra :=
    ext_trans (ext_trans e3 e4) ⟨_, rfl⟩
  have g2' : ∃ extra, (pushCopy p4'.1 z' p4'.2).1 = (pushCopy p2'.1 z' p2'.2).1 ++ extra :=
    ext_trans (ext_trans e3' e4') ⟨_, rfl⟩
  have b1 : (pushCopy p1.1 z p1.2).2 < (pushCopy p1.1 z p1.2).1.length := by
    rw [pushCopy_fst, pushCopy_snd]; simp
  have b1' : (pushCopy p1'.1 z' p1'.2).2 < (pushCopy p1'.1 z' p1'.2).1.length := by
    rw [pushCopy_fst, pushCopy_snd]; simp
  have b2 : (pushCopy p2.1 z p2.2).2 < (pushCopy p2.1 z p2.2).1.length := by
    rw [pushCopy_fst, pushCopy_snd]; simp
  have b2' : (pushCopy p2'.1 z' p2'.2).2 < (pushCopy p2'.1 z' p2'.2).1.length := by
    rw [pushCopy_fst, pushCopy_snd]; simp
  exact ⟨c1.mono g1 g1' b1 b1', c3, c2.mono g2 g2' b2 b2'⟩

/-- **The pieces of the cuts at a list of strand starts on programs of one shape are of one shape** in the programs
after the cuts. -/
theorem cutStarts_shape_rel (z z' : ℕ) (addr addr' : ℕ → ℕ) : ∀ (sts : List StrandStart) (ps ps' : DecoProgram),
    (∀ s ∈ sts, ShapeRel ps ps' (addr s.1) (addr' s.1) ∧ addr s.1 < ps.length ∧ addr' s.1 < ps'.length) →
    ShapeRel ps ps' z z' → z < ps.length → z' < ps'.length →
    List.Forall₂ (fun t t' => ShapeRel (cutStarts z addr ps sts).1 (cutStarts z' addr' ps' sts).1 t.1 t'.1 ∧
      ShapeRel (cutStarts z addr ps sts).1 (cutStarts z' addr' ps' sts).1 t.2.1 t'.2.1 ∧
      ShapeRel (cutStarts z addr ps sts).1 (cutStarts z' addr' ps' sts).1 t.2.2 t'.2.2)
      (cutStarts z addr ps sts).2 (cutStarts z' addr' ps' sts).2
  | [], _, _, _, _, _, _ => by simp [cutStarts]
  | s :: rest, ps, ps', h, hz, hzl, hzl' => by
      simp only [cutStarts]
      obtain ⟨hs, ha, ha'⟩ := h s List.mem_cons_self
      have c := cutStart_shape_rel hs ha ha' hz hzl hzl' s.2
      have e := (cutStart_ge z ps (addr s.1) s.2).1
      have e' := (cutStart_ge z' ps' (addr' s.1) s.2).1
      have r := cutStarts_shape_rel z z' addr addr' rest (cutStart z ps (addr s.1) s.2).1
        (cutStart z' ps' (addr' s.1) s.2).1 (fun s' hs' => by
          obtain ⟨h1, h2, h3⟩ := h s' (List.mem_cons_of_mem _ hs')
          exact ⟨h1.mono e e' h2 h3, lt_of_lt_of_le h2 (le_length_of_ext e),
            lt_of_lt_of_le h3 (le_length_of_ext e')⟩)
        (hz.mono e e' hzl hzl') (lt_of_lt_of_le hzl (le_length_of_ext e))
        (lt_of_lt_of_le hzl' (le_length_of_ext e'))
      have g := (cutStarts_ge z addr rest (cutStart z ps (addr s.1) s.2).1).1
      have g' := (cutStarts_ge z' addr' rest (cutStart z' ps' (addr' s.1) s.2).1).1
      obtain ⟨u1, u2, u3⟩ := cutStart_lt z ps (addr s.1) s.2
      obtain ⟨u1', u2', u3'⟩ := cutStart_lt z' ps' (addr' s.1) s.2
      exact List.Forall₂.cons ⟨c.1.mono g g' u1 u1', c.2.1.mono g g' u2 u2', c.2.2.mono g g' u3 u3'⟩ r

end DecoProgram

end SymPlGH.Record.Direct
