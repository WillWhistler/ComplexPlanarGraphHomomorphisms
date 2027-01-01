module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStart
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivTagged

/-!
# The runs of the shaded bigon: the expansion of the nested cups (proof of Lemma 14.23)

The pipeline of the merged content places the cups of the pieces of a string, nested, on the content of a face
(`Record.sbCupsP`): the cup of each piece in the middle of the cups before it. In a well-typed record that extends the
pipeline, the content after the cups expands to the old expansion with the placed cups one after the other, on the
target items cut where the cups go (`Record.sbCupsP_expAt`): the `k`-th cup is placed between the items before the
cut with the first `k` pieces and the duals of the first `k` pieces with the items after the cut
(`PlusCatalogue.cupDatas`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The node of a cup placed on a found content.** -/
theorem Record.cupFace_node {pr : Record} {fi : ℕ} (hF : pr.Found fi) (hfi : fi < pr.faces.length) (p pos : ℕ) :
    (pr.cupFace p fi pos).contentOf fi = pr.exprs.length + 1 ∧
      (pr.cupFace p fi pos).exprs[pr.exprs.length + 1]? = some (.placeCup p (pr.contentOf fi) pos) := by
  unfold Record.Found at hF
  unfold Record.cupFace
  cases hfm : pr.formOfNode (pr.contentOf fi) with
  | none => rw [hfm] at hF; cases hF
  | some fm =>
    have hnode := Record.find?_node_eq hfm
    simp only
    refine ⟨?_, ?_⟩
    · show ((pr.pushExprs [.placeCup p fm.map pos, .placeCup p fm.node pos]).setContent fi
        (pr.exprs.length + 1)).contentOf fi = _
      rw [Record.setContent_contentOf, if_pos ⟨rfl, by rw [pushExprs_faces]; exact hfi⟩]
    · show (pr.pushExprs [.placeCup p fm.map pos, .placeCup p fm.node pos]).exprs[pr.exprs.length + 1]? = _
      rw [pushExprs_getElem? pr _ 1 (.placeCup p fm.node pos) rfl, hnode]

theorem cupDatas_take_snoc (ws : WordProgram) (s : List Item × List Item) {pn Q : List ℕ} {p : ℕ} {l : List ℕ}
    (hpn : pn = Q ++ p :: l) :
    Cat.cupDatas ws s pn (Q.length + 1) = Cat.cupDatas ws s pn Q.length ++
      [(Cat.ports ws (s.1 ++ fwdItems Q), (Cat.flatAddr ws p, false), Cat.ports ws (dualRevItems Q ++ s.2))] := by
  rw [PlusCatalogue.cupDatas_succ]
  congr 2
  unfold PlusCatalogue.cupData
  have h1 : pn.take Q.length = Q := by rw [hpn]; simp
  have h2 : pn.getD Q.length 0 = p := by rw [hpn]; simp
  rw [h1, h2]

section Cups

variable {R : Record} (hT : R.WellTyped K)
include hT

/-- **The expansion of the nested cups of the pieces of a string**, from a stage `P` of the cups on. -/
theorem Record.sbCupsP_expAt_from {fi : ℕ} {ws : WordProgram} {x₀ : CExpr P.R.signature}
    (s : List Item × List Item) (pn : List ℕ) (hne : ∀ it ∈ s.1, it.word R.program ≠ []) :
    ∀ (l : List ℕ) (Pr : List ℕ) (pos : ℕ) (pr : Record),
    pn = Pr ++ l →
    (∀ h ∈ pr.forms, h.node < pr.exprs.length) → pr.Found fi → fi < pr.faces.length →
    (Record.sbCupsP fi ws l pos pr).Extends R →
    (∀ y ∈ l, R.program.word y = ws.word y ∧ y < R.program.length ∧ ws.word y ≠ []) →
    (∀ p ∈ Pr, (Item.node p false).word R.program ≠ []) →
    pos = (itemsWord R.program (s.1 ++ fwdItems Pr)).length →
    Record.ExpAt Cat K R (pr.contentOf fi) (Cat.chainE R.program x₀ (Cat.cupDatas R.program s pn Pr.length))
      (s.1 ++ fwdItems Pr ++ dualRevItems Pr ++ s.2) →
    Record.ExpAt Cat K R ((Record.sbCupsP fi ws l pos pr).contentOf fi)
      (Cat.chainE R.program x₀ (Cat.cupDatas R.program s pn pn.length))
      (s.1 ++ fwdItems pn ++ dualRevItems pn ++ s.2)
  | [], Pr, pos, pr, hpn, _, _, _, _, _, _, _, hx => by
    simp only [List.append_nil] at hpn
    subst hpn
    exact hx
  | p :: l, Pr, pos, pr, hpn, hn, hF, hfi, hR, hw, hPr, hpos, hx => by
    have hrw : Record.sbCupsP fi ws (p :: l) pos pr = Record.sbCupsP fi ws l (pos + (ws.word p).length)
        (pr.cupFace p fi pos) := rfl
    rw [hrw] at hR ⊢
    have S := Record.FaceStepE.cupFace (Cat := Cat) (K := K) hn p fi pos
    have KK := Record.FaceKeep.cupFace (s := pr) hfi p pos
    have hR₁ : (pr.cupFace p fi pos).Extends R :=
      (Record.FaceStepE.sbCupsP (Cat := Cat) (K := K) fi ws l _ S.nodes).ext.trans_mg hR
    obtain ⟨hcon, hex⟩ := Record.cupFace_node hF hfi p pos
    have hlt : pr.contentOf fi < pr.exprs.length + 1 := by have := Record.found_lt hn hF; omega
    obtain ⟨c₁, c₂, hsp, hlg, hpl⟩ := plusAt_placeCup (Cat := Cat) (K := K) hT (Extends.getElem?_mg hR₁ hex) hlt
      hx.1 hx.2
    have hyw := hw p List.mem_cons_self
    have hne' : ∀ it ∈ s.1 ++ fwdItems Pr, it.word R.program ≠ [] := by
      intro it hit
      rcases List.mem_append.mp hit with h | h
      · exact hne it h
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
        exact hPr q hq
    have hsp' : splitItems R.program pos (s.1 ++ fwdItems Pr ++ dualRevItems Pr ++ s.2) =
        some (s.1 ++ fwdItems Pr, dualRevItems Pr ++ s.2) := by
      rw [hpos, List.append_assoc (s.1 ++ fwdItems Pr)]
      exact splitItems_of_append _ _ _ hne'
    rw [hsp'] at hsp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
    have hpn' : pn = (Pr ++ [p]) ++ l := by rw [hpn]; simp
    have hwp : (Item.node p false).word R.program = ws.word p := hyw.1
    refine Record.sbCupsP_expAt_from s pn hne l (Pr ++ [p]) _ _ hpn' S.nodes (KK.found hF)
      (by rw [S.faces]; exact hfi) hR (fun z hz => hw z (List.mem_cons_of_mem _ hz))
      (fun q hq => by
        rcases List.mem_append.mp hq with hq | hq
        · exact hPr q hq
        · rw [List.mem_singleton.mp hq, hwp]; exact hyw.2.2) ?_ ?_
    · rw [hpos]
      simp only [fwdItems, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, itemsWord,
        List.flatMap_append, List.length_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hwp]
    · rw [hcon]
      refine ⟨?_, ?_⟩
      · rw [hpl, List.length_append, List.length_singleton, cupDatas_take_snoc (Cat := Cat) R.program s
          (pn := pn) (Q := Pr) (p := p) (l := l) hpn, PlusCatalogue.chainE_snoc]
      · rw [hlg]
        simp [fwdItems, dualRevItems, List.append_assoc]

/-- **The expansion of the nested cups of the pieces of a string**: the old expansion with the placed cups one after
the other, on the target items cut at the letter where the cups go. -/
theorem Record.sbCupsP_expAt {fi : ℕ} {ws : WordProgram} {x₀ : CExpr P.R.signature} {pr : Record}
    (l : List ℕ) (s : List Item × List Item) (hne : ∀ it ∈ s.1, it.word R.program ≠ [])
    (hn : ∀ h ∈ pr.forms, h.node < pr.exprs.length) (hF : pr.Found fi) (hfi : fi < pr.faces.length)
    (hR : (Record.sbCupsP fi ws l (itemsWord R.program s.1).length pr).Extends R)
    (hw : ∀ y ∈ l, R.program.word y = ws.word y ∧ y < R.program.length ∧ ws.word y ≠ [])
    (hx : Record.ExpAt Cat K R (pr.contentOf fi) x₀ (s.1 ++ s.2)) :
    Record.ExpAt Cat K R ((Record.sbCupsP fi ws l (itemsWord R.program s.1).length pr).contentOf fi)
      (Cat.chainE R.program x₀ (Cat.cupDatas R.program s l l.length))
      (s.1 ++ fwdItems l ++ dualRevItems l ++ s.2) := by
  have h := Record.sbCupsP_expAt_from (Cat := Cat) hT s l hne l [] _ pr (by simp) hn hF hfi
    hR hw (by simp) (by simp [fwdItems]) (by simpa [PlusCatalogue.cupDatas, PlusCatalogue.chainE, fwdItems,
      dualRevItems] using hx)
  simpa using h

end Cups

end SymPlGH.Paper.Section14Record
