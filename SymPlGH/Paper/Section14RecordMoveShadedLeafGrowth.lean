module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafSize

/-!
# The growth of the record in the shaded doubled leaf (proof of Lemma 14.23, Table 14.count)

The pieces of the face `W` across the leaf that the operation of the shaded doubled leaf rotates and closes
(`Record.slY₀`, `Record.slA`, `Record.slBs`, `Record.slSegU`, `Record.slSegR`), the crossings that the normal forms
remove (`Record.slStubs`) and the closed tree of the leaf before its normal form (`Record.slTu₀`). The record after
the move extends the program of the normal forms and the expressions of the record by at most a fixed number of
nodes for each of these items (`shadedLeafOp_grows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

section Pieces

variable (r : Record) (d : ℕ)

/-- The face `W` across the two edges of the leaf. -/
def Record.slW : List ℕ × List (List RItem) × ℕ := r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)

/-- The entries of `W`, listed to end at `L d`. -/
def Record.slEn : List (List RItem) := (endAt r.program (r.slW d) (r.graph.L d)).2.1

/-- The items of `W` after `L d`, by which the content is rotated first. -/
def Record.slY₀ : List RItem := ((r.slW d).2.1.drop ((r.slW d).1.idxOf (r.graph.L d) + 1)).reverse.flatten

/-- The items of the stretch on the edge of `L d`. -/
def Record.slA : List RItem := stretchItemsOf ((r.stretches.lookup (r.graph.R (r.graph.L d))).getD [])

/-- The items of the stretch on the edge of `d`. -/
def Record.slBs : List RItem := stretchItemsOf ((r.stretches.lookup d).getD [])

/-- The white corner of the leaf in `W`. -/
def Record.slSegU : List RItem := ((r.slEn d).getLastD []).drop (r.slA d).length

/-- The white corner of the hub in `W`. -/
def Record.slSegR : List RItem := ((r.slEn d).getD ((r.slEn d).length - 2) []).drop (r.slBs d).length

/-- **The output list of the box of the closed tree of the leaf**: the strings of the stretches and of the trees of
the left side, entry by entry, as the face after the move reads them. -/
def Record.slCfine : List (ℕ × Bool) :=
  if r.graph.slSide d then
    stretchContour (((r.slParts d).J ++ (r.slParts d).I).filter fun f => !f.1) ++
      dualList (stretchContour (r.slParts d).I)
  else stretchContour (r.slParts d).I ++
    dualList (stretchContour (((r.slParts d).J ++ (r.slParts d).I).filter fun f => !f.1))

/-- The closed tree of the hub before its normal form (in the final digon). -/
def Record.slTh₀ : RTree :=
  closedWith (if r.graph.slSide d then (r.slParts d).vx else (r.slParts d).vy).1.2
    (if r.graph.slSide d then (r.slParts d).xg else (r.slParts d).yg)

/-- The crossings that the normal forms of the move remove. -/
def Record.slStubs : List (ℕ × ℕ × Bool) := NormStep.stubs (r.slParts d).steps

/-- The closed tree of the leaf before its normal form. -/
def Record.slTu₀ : RTree :=
  closedWith (if r.graph.slSide d then (r.slParts d).vy else (r.slParts d).vx).1.2
    (if r.graph.slSide d then (r.slParts d).yg else (r.slParts d).xg)

end Pieces

theorem Record.Grows.unpack {r₀ r₁ : Record} {a b A B : ℕ} (g : r₀.Grows r₁ a b) (ha : a ≤ A) (hb : b ≤ B) :
    (∃ more : WordProgram, r₁.program = r₀.program ++ more ∧ more.length ≤ A) ∧
      ∃ new : List ENode, r₁.exprs = r₀.exprs ++ new ∧ new.length ≤ B :=
  ⟨⟨g.1.choose, g.1.choose_spec.1, g.1.choose_spec.2.trans ha⟩, ⟨g.2.choose, g.2.choose_spec.1, g.2.choose_spec.2.trans hb⟩⟩

theorem dualList_length (l : List (ℕ × Bool)) : (dualList l).length = l.length := by
  simp [dualList]

section Grow

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The growth of the record in the shaded doubled leaf**: the program after the move extends the program of the
normal forms by at most `|Y₀| + |A| + 7 + |stubs|` nodes and two for each entry of the contour of the closed leaf
tree before its normal form and one for each entry of the output list of its box and of its contour, and then, in the final digon, `7 + |stubs|` and two for each entry of the contour of
the hub's closed tree, otherwise `|S_h| + |stubs|`; the expressions grow by at most `5|Y₀| + 5|A| + 9 + 2|stubs| + 11|contour| + 4(|output list| + |contour|)` nodes and
then `9 + 2|stubs| + 11|contour of the hub|`, respectively `5|S_h| + 2|stubs|`. -/
theorem shadedLeafOp_grows (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) {r r' : Record} {d : ℕ} (h : shadedLeafOpAt ops test scale r d = some r') :
    (∃ more : WordProgram, r'.program = r.slProgram d ++ more ∧
      more.length ≤ (r.slY₀ d).length + (r.slA d).length + 7 + (r.slStubs d).length + (r.slTu₀ d).contour.length +
        (r.slTu₀ d).contour.length + ((r.slCfine d).length + (r.slTu₀ d).contour.length) +
        (if r.graph.slFinal d then 7 + (r.slStubs d).length + (r.slTh₀ d).contour.length +
          (r.slTh₀ d).contour.length
        else (r.slSegR d).length + (r.slStubs d).length)) ∧
    ∃ new : List ENode, r'.exprs = r.exprs ++ new ∧
      new.length ≤ 5 * (r.slY₀ d).length + 5 * (r.slA d).length + 9 + 2 * (r.slStubs d).length +
        7 * (r.slTu₀ d).contour.length + 4 * (r.slTu₀ d).contour.length +
        4 * ((r.slCfine d).length + (r.slTu₀ d).contour.length) +
        (if r.graph.slFinal d then 9 + 2 * (r.slStubs d).length +
          7 * (r.slTh₀ d).contour.length +
            4 * (r.slTh₀ d).contour.length
        else 5 * (r.slSegR d).length + 2 * (r.slStubs d).length) := by
  have hfl : ∀ l : List RItem, (l.map r.slItemFlag).length = l.length := fun l => List.length_map _
  have hdrop : ∀ (l : List (ℕ × Bool)) (k : ℕ), (dualList (l.drop k)).length ≤ l.length := by
    intro l k; rw [dualList_length, List.length_drop]; omega
  have hcon : ∀ (t : RTree) (k : ℕ), (dualList (t.contour.drop k)).length ≤ t.contour.length := fun t k => hdrop _ _
  unfold shadedLeafOpAt at h
  dsimp only at h
  split at h
  · cases h
  · rename_i N hN
    split at h
    · rename_i hfin
      split at h
      · cases h
      · rename_i N' hN'
        cases h
        rw [_root_.if_pos hfin, _root_.if_pos hfin]
        refine Record.Grows.unpack (r₀ := { r with program := r.slProgram d })
          ((((Record.grows_slRotItems ops _ _).trans (Record.grows_slRotItems ops _ _)).trans
            ((Record.grows_slRetire ops scale _ _ _ _ _ _ _ _ _).trans
              (Record.grows_slRetire ops scale _ _ _ _ _ _ _ _ _)))) ?_ ?_
        · simp only [List.length_append, List.length_map, dualList_length, List.length_drop, List.length_take, Record.slOutLen, Record.slCfine, Record.slY₀, Record.slA, Record.slBs, Record.slSegU, Record.slSegR, Record.slStubs, Record.slTu₀, Record.slTh₀, Record.slEn, Record.slW]; omega
        · simp only [List.length_append, List.length_map, dualList_length, List.length_drop, List.length_take, Record.slOutLen, Record.slCfine, Record.slY₀, Record.slA, Record.slBs, Record.slSegU, Record.slSegR, Record.slStubs, Record.slTu₀, Record.slTh₀, Record.slEn, Record.slW]; omega
    · rename_i hfin
      cases h
      have hf : r.graph.slFinal d = false := by simpa using hfin
      rw [_root_.if_neg hfin, _root_.if_neg hfin]
      refine Record.Grows.unpack (r₀ := { r with program := r.slProgram d })
        ((((Record.grows_slRotItems ops _ _).trans (Record.grows_slRotItems ops _ _)).trans
          ((Record.grows_slRetire ops scale _ _ _ _ _ _ _ _ _).trans
            ((Record.grows_slRotItems ops _ _).trans ((Record.grows_slStubCloses _ _ _).mono
              (List.length_filter_le _ _) (Nat.mul_le_mul_left 2 (List.length_filter_le _ _))))))) ?_ ?_
      · simp only [List.length_append, List.length_map, dualList_length, List.length_drop, List.length_take, Record.slOutLen, Record.slCfine, Record.slY₀, Record.slA, Record.slBs, Record.slSegU, Record.slSegR, Record.slStubs, Record.slTu₀, Record.slTh₀, Record.slEn, Record.slW]; omega
      · simp only [List.length_append, List.length_map, dualList_length, List.length_drop, List.length_take, Record.slOutLen, Record.slCfine, Record.slY₀, Record.slA, Record.slBs, Record.slSegU, Record.slSegR, Record.slStubs, Record.slTu₀, Record.slTh₀, Record.slEn, Record.slW]; omega

end Grow

end SymPlGH.Paper.Section14Record
