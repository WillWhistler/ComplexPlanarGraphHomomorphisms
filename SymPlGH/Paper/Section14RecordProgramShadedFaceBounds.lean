module

public import SymPlGH.Paper.Section14RecordProgramShadedFaceSteps

/-!
# The bounds of the steps on a content of a face (proof of Lemma 14.23)

Two nodes written on the stored form of a content (`Record.faceTwo`) add at most two of width when the nodes have no
width (`faceTwo_width`), and write numbers below the numbers of the record, those of the nodes and the number of
expressions (`faceTwo_allLe`). So do the cups and the closings, the closing with one more node of the program
(`cupFace_bounds`, `sbClose_bounds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- **Two nodes on a content add at most two of width.** -/
theorem faceTwo_width (r : Record) (fi : ℕ) (mk : BVForm → ENode × ENode)
    (hw : ∀ fm, (mk fm).1.width = 0 ∧ (mk fm).2.width = 0) : (r.faceTwo fi mk).width ≤ r.width + 2 := by
  unfold Record.faceTwo
  split
  · omega
  · next fm _ =>
      obtain ⟨h1, h2⟩ := hw fm
      simp only [Record.setForm, Record.setContent, Record.pushExprs_eq, Record.width, Record.faceDarts,
        Record.faceEntries, Record.items, Record.programNodes, Record.exprNodes, Record.exprWidth, Record.treeNodes,
        Record.hangingTrees, List.length_map, List.length_append, List.map_append, List.sum_append,
        List.length_modify, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2, List.length_cons,
        List.length_nil]
      rw [map_modify_fixed (fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1, r.exprs.length + 1))
          (fun f => f.1.length) (fun _ => rfl),
        map_modify_fixed (fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1, r.exprs.length + 1))
          (fun f => f.2.1.length) (fun _ => rfl),
        map_modify_fixed (fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1, r.exprs.length + 1))
          (fun f => f.2.1.flatten.length) (fun _ => rfl)]
      omega

/-- **Two nodes on a content write numbers below those of the record, of the nodes and the expressions.** -/
theorem faceTwo_allLe {Y Z : ℕ} (hY : 4 ≤ Y) (r : Record) (fi : ℕ) (mk : BVForm → ENode × ENode)
    (hmk : ∀ fm ∈ r.forms, AllLe (Y + Z) (mk fm).1.code ∧ AllLe (Y + Z) (mk fm).2.code) (h : AllLe Y r.tokens) :
    AllLe (Y + Z + 2) (r.faceTwo fi mk).tokens := by
  unfold Record.faceTwo
  split
  · exact h.mono (by omega)
  · next fm hfm =>
      have hmem : fm ∈ r.forms := List.mem_of_find?_eq_some hfm
      obtain ⟨hm1, hm2⟩ := hmk fm hmem
      rw [tokens_allLe_iff] at h ⊢
      obtain ⟨hg, hv, hs, hf, hp, he, hb, hq⟩ := h
      rw [allLe_listCode] at hf he hb
      have hfm' : AllLe Y fm.code := hb.2 fm hmem
      obtain ⟨fn, fR, fL, fM⟩ := bvform_of_allLe hfm'
      simp only [Record.setForm, Record.setContent, Record.pushExprs_eq]
      refine ⟨hg.mono (by omega), hv.mono (by omega), hs.mono (by omega), ?_, hp.mono (by omega), ?_, ?_, by omega⟩
      · rw [allLe_listCode]
        refine ⟨by simp; omega, fun f hf' => ?_⟩
        rcases mem_modify_or _ _ _ _ hf' with hf₀ | ⟨f₀, hf₀, rfl⟩
        · exact (hf.2 f hf₀).mono (by omega)
        · have := hf.2 f₀ hf₀
          simp only [allLe_pairCode, allLe_natCode] at this ⊢
          exact ⟨this.1.mono (by omega), this.2.1.mono (by omega), by omega⟩
      · rw [allLe_listCode]
        refine ⟨by simp; omega, fun e he' => ?_⟩
        rcases List.mem_append.1 he' with he' | he'
        · exact (he.2 e he').mono (by omega)
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he'
          rcases he' with rfl | rfl
          · exact hm1.mono (by omega)
          · exact hm2.mono (by omega)
      · rw [allLe_listCode]
        refine ⟨by simp; omega, fun g hg' => ?_⟩
        obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg'
        split_ifs
        · exact bvform_allLe (by omega) _ (by simp; omega) (fun N hN => by have := fR N hN; omega)
            (fun N hN => by have := fL N hN; omega) (by simp; omega)
        · exact (hb.2 g₀ hg₀).mono (by omega)

/-- The tokens of a node of two numbers below `X`, of three numbers. -/
theorem node3_allLe {X : ℕ} (hX : 4 ≤ X) (e : ENode) (h : AllLe X e.fields.2.1) (hn : e.fields.2.1.length ≤ 4)
    (hs : e.fields.2.2.1 = []) (hg : e.fields.2.2.2.1 = []) (ht : e.fields.2.2.2.2 = none) (htag : e.fields.1 ≤ 15) :
    AllLe (X + 15) e.code := enode_allLe hX e h hn hs hg ht htag

/-- **The bounds of a cup**: at most two more of width, numbers below those of the record, the node, the letter and the
expressions. -/
theorem cupFace_bounds {Y : ℕ} (hY : 4 ≤ Y) (r : Record) (P fi pos : ℕ) (h : AllLe Y r.tokens) :
    (r.cupFace P fi pos).width ≤ r.width + 2 ∧ AllLe (Y + P + pos + 22) (r.cupFace P fi pos).tokens := by
  rw [cupFace_eq_faceTwo]
  refine ⟨faceTwo_width _ _ _ fun _ => ⟨rfl, rfl⟩, ?_⟩
  have := faceTwo_allLe (Z := P + pos + 20) hY r fi (fun fm => (.placeCup P fm.map pos, .placeCup P fm.node pos))
    (fun fm hfm => by
      have hb : AllLe Y fm.code := by
        rw [tokens_allLe_iff] at h; exact ((allLe_listCode _ _).1 h.2.2.2.2.2.2.1).2 fm hfm
      obtain ⟨fn, -, -, fM⟩ := bvform_of_allLe hb
      exact ⟨(node3_allLe (X := Y + P + pos + 5) (by omega) _ (by simp [ENode.fields, AllLe]; omega)
          (by simp [ENode.fields]) rfl rfl rfl (by simp [ENode.fields])).mono (by omega),
        (node3_allLe (X := Y + P + pos + 5) (by omega) _ (by simp [ENode.fields, AllLe]; omega)
          (by simp [ENode.fields]) rfl rfl rfl (by simp [ENode.fields])).mono (by omega)⟩) h
  exact this.mono (by omega)

/-- **The bounds of a closing**: at most three more of width, numbers below those of the record, the letter, the
node and the expressions. -/
theorem sbClose_bounds {Y : ℕ} (hY : 4 ≤ Y) (r : Record) (fi pos p : ℕ) (dual : Bool) (h : AllLe Y r.tokens) :
    (r.sbClose fi pos p dual).width ≤ r.width + 3 ∧
      AllLe (Y + p + p + pos + r.width + 40) (r.sbClose fi pos p dual).tokens := by
  rw [sbClose_eq_faceTwo]
  have hpw := program_length_le_width r
  have h₀ : (if dual then { r with program := r.program ++ [.dual p] } else r).width ≤ r.width + 1 ∧
      AllLe (Y + p + 8) (if dual then { r with program := r.program ++ [.dual p] } else r).tokens := by
    cases dual
    · exact ⟨by simp, h.mono (by omega)⟩
    · have hw := pushWord_width r (.dual p)
      have ht := pushWord_allLe (Z := p + 4) hY r (.dual p)
        (by intro y hy; simp [wordNodeCode, wordNodeFields, pairCode, natCode] at hy; omega) h
      exact ⟨by simp only [if_true]; exact hw.le, by simp only [if_true]; exact ht.mono (by omega)⟩
  obtain ⟨hw₀, ht₀⟩ := h₀
  refine ⟨(faceTwo_width _ _ _ fun _ => ⟨rfl, rfl⟩).trans (by omega), ?_⟩
  generalize hq : (if dual then r.program.length else p) = q
  have hq' : q ≤ r.width + p := by rw [← hq]; split_ifs <;> omega
  generalize hr₀ : (if dual then { r with program := r.program ++ [.dual p] } else r) = r₀ at ht₀ ⊢
  have := faceTwo_allLe (Z := p + pos + r.width + 30) (by omega) r₀ fi
    (fun fm => (.close fm.map pos q, .close fm.node pos q))
    (fun fm hfm => by
      have hb : AllLe (Y + p + 8) fm.code := by
        rw [tokens_allLe_iff] at ht₀; exact ((allLe_listCode _ _).1 ht₀.2.2.2.2.2.2.1).2 fm hfm
      obtain ⟨fn, -, -, fM⟩ := bvform_of_allLe hb
      exact ⟨(node3_allLe (X := Y + p + 8 + p + pos + r.width + 5) (by omega) _
          (by simp only [ENode.fields, allLe_cons, allLe_nil, and_true]; omega) (by simp [ENode.fields]) rfl rfl rfl
          (by simp [ENode.fields])).mono (by omega),
        (node3_allLe (X := Y + p + 8 + p + pos + r.width + 5) (by omega) _
          (by simp only [ENode.fields, allLe_cons, allLe_nil, and_true]; omega) (by simp [ENode.fields]) rfl rfl rfl
          (by simp [ENode.fields])).mono (by omega)⟩) ht₀
  exact this.mono (by omega)

end SymPlGH.Paper.Section14Record
