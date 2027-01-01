module

public import SymPlGH.Paper.Section14RecordPlusRunsFormStepsAt
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeSteps
public import SymPlGH.Paper.Section14RecordPlusRunsFormSrcLetters
public import SymPlGH.Paper.Section14RecordPlusRunsGatherStarts
public import SymPlGH.Paper.Section14RecordPlusCloseNode
public import SymPlGH.Paper.Section14RecordEntranceRunInvExprs

/-!
# The runs of the form of a juxtaposition through the gathering map, on one record (proof of Lemma 14.23, `Boxes`)

At a record `R` whose nodes have their expansions, a juxtaposition of two forms writes the gathering map of the kit
(a fixed map at the node `g`), the tensor of the two maps and its composite with the gathering map. When the runs of
both maps follow their nodes (`Record.FormAtX`), so do the runs of the composite against the tensor of the two nodes
(`Record.formRunsX_gather_at`): the sources of the maps carry as many letters as the target of the gathering map, all
distinct (`Record.srcLetter_tensor_inj`), and the output legs of the gathering map start their runs as the starts of the
runs of the maps ask (`Record.gather_runStarts_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem pLen_eq_flatW {ws : WordProgram} (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    Cat.pLen ws (Cat.ports ws l) = (Cat.flatW (itemsWord ws l)).length := by
  rw [← PlusCatalogue.portWords_ports (Cat := Cat) l hl, List.length_flatMap]
  rfl

/-- **The runs of the composite of the gathering map with the tensor of two maps follow those of the tensor of their
nodes** (see the head of the file). -/
theorem Record.formRunsX_gather_at (hinj : Cat.LettersApart) (htr : Cat.TransColour) {R : Record}
    (hE : Record.ExpOK Cat K R)
    (hpos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length)
    {g t a₁ a₂ b₁ b₂ : ℕ} {A B : List ℕ} {k : Fin P.R.signature.coupons}
    (e0 : R.exprs[g]? = some (.fixedMap t A B)) (e1 : R.exprs[g + 1]? = some (.mtensor a₁ a₂))
    (e2 : R.exprs[g + 2]? = some (.mcomp g (g + 1))) (ha₁ : a₁ < g) (ha₂ : a₂ < g)
    (hk : Cat.fixed t (legWord R.program A) (legWord R.program B) = some k)
    (hcol : ∀ a ∈ Cat.flatW (legWord R.program B), Cat.isColour a = false)
    (X₁ : Record.FormAtX Cat K R a₁ b₁) (X₂ : Record.FormAtX Cat K R a₂ b₂) :
    ∃ back fwd bBack bFwd NewM NewC, FormRunsX Cat K R
      (.comp (Cat.wrapOcc R.program (Cat.legTag R.program g 0) k (Cat.flatW (legWord R.program A))
        (Cat.flatW (legWord R.program B)))
        (.tensor (Record.nodeTagged Cat K R a₁) (Record.nodeTagged Cat K R a₂)))
      (.tensor (Record.nodeTagged Cat K R b₁) (Record.nodeTagged Cat K R b₂)) back fwd bBack bFwd NewM NewC := by
  set W := Cat.plusProgram R.program with hW
  obtain ⟨⟨s₁, t₁, hm₁, hc₁⟩, _, _, _, _, _, nc₁, Y₁⟩ := X₁
  obtain ⟨⟨s₂, t₂, hm₂, hc₂⟩, _, _, _, _, _, nc₂, Y₂⟩ := X₂
  have hsome : ∀ j < g, Record.plusAt Cat (Cat.legTag R.program) K R j = some (Record.nodeTagged Cat K R j) := by
    intro j hj
    obtain ⟨hg, -⟩ := List.getElem?_eq_some_iff.mp e0
    obtain ⟨s, t, hl, -⟩ := hE.typed j (by omega)
    exact hE.plusAt hl
  -- the length of the source of the two maps
  have hlen : (runSrc W (.tensor (Record.nodeTagged Cat K R a₁) (Record.nodeTagged Cat K R a₂)) 0).length =
      (Cat.flatW (legWord R.program B)).length := by
    obtain ⟨hj1, hej1⟩ := List.getElem?_eq_some_iff.mp e1
    obtain ⟨hj2, hej2⟩ := List.getElem?_eq_some_iff.mp e2
    obtain ⟨hj0, hej0⟩ := List.getElem?_eq_some_iff.mp e0
    have hl1 : R.exprLegs K (g + 1) = some (s₁ ++ s₂, t₁ ++ t₂) := by
      rw [exprLegs_eq K R _ hj1, hej1]
      simp [ENode.legs, ha₁, ha₂, show a₁ < g + 1 by omega, show a₂ < g + 1 by omega, hm₁, hm₂]
    have hl0 : R.exprLegs K g = some (A.map (Item.node · false), B.map (Item.node · false)) := by
      rw [exprLegs_eq K R _ hj0, hej0]; rfl
    obtain ⟨s', t', hl2, -⟩ := hE.typed (g + 2) hj2
    have hw : itemsWord R.program (B.map (Item.node · false)) = itemsWord R.program (s₁ ++ s₂) := by
      rw [exprLegs_eq K R _ hj2, hej2] at hl2
      simp only [ENode.legs, show g < g + 2 by omega, show g + 1 < g + 2 by omega, ite_true, hl0, hl1,
        Option.bind_some] at hl2
      split at hl2
      · assumption
      · cases hl2
    obtain ⟨s'', t'', h'', -, -, hinp⟩ := hE.typed (g + 1) hj1
    rw [hl1] at h''
    cases h''
    have e₁ := (Record.nodeTagged_lengths hE.listed hE.old hE.typed hE.cov hm₁ 0).1
    have e₂ := (Record.nodeTagged_lengths hE.listed hE.old hE.typed hE.cov hm₂ (0 + leafCount
      (Record.nodeTagged Cat K R a₁))).1
    show (runSrc W (Record.nodeTagged Cat K R a₁) 0 ++ runSrc W (Record.nodeTagged Cat K R a₂)
      (0 + leafCount (Record.nodeTagged Cat K R a₁))).length = _
    rw [List.length_append, e₁, e₂, ← itemsWord_nodes R.program B, hw]
    rw [← pLen_eq_flatW (s₁ ++ s₂) (fun it h => hinp it (List.mem_append_left _ h))]
    simp [PlusCatalogue.ports, PlusCatalogue.pLen]
  have hnd : ∀ j < (Cat.flatW (legWord R.program B)).length, ∀ k' < (Cat.flatW (legWord R.program B)).length,
      srcLetter W (.tensor (Record.nodeTagged Cat K R a₁) (Record.nodeTagged Cat K R a₂)) j =
        srcLetter W (.tensor (Record.nodeTagged Cat K R a₁) (Record.nodeTagged Cat K R a₂)) k' → j = k' := by
    intro j hj k' hk' h
    rw [← hlen] at hj hk'
    exact Record.srcLetter_tensor_inj K R a₁ a₂ W j hj k' hk' h
  have hBs₁ : (runSrc W (Record.nodeTagged Cat K R b₁) 0).filter (keepP nc₁) = [] := by
    rw [(Record.runSrc_nodeTagged_nil hE.listed hE.old hE.typed hE.cov hc₁).1]; rfl
  have hBs₂ : (runSrc W (Record.nodeTagged Cat K R b₂) 0).filter (keepP nc₂) = [] := by
    rw [(Record.runSrc_nodeTagged_nil hE.listed hE.old hE.typed hE.cov hc₂).1]; rfl
  exact formRunsX_juxt Y₁ Y₂ hBs₁ hBs₂ (gatherShape_fixed R.program g t A B hk) hlen hnd
    (fun j hj => Record.gather_runStarts_iff hinj htr hE.listed hE.old hE.typed hE.cov e0 e1 e2 ha₁ ha₂ hsome hk
      hcol Y₁ Y₂ hlen hnd j hj) hpos
    (fun q hq _ β => fixedMap_noOcc R.program g A B hq (hpos q hq ‹_›) β)
    (fun q hq p x hx => by
      have hql : q < R.program.length := by
        obtain ⟨⟨c, o, hco, -⟩, -⟩ := hq
        by_contra hn
        rw [List.getD_eq_default _ _ (by omega)] at hco; cases hco
      exact fixedMap_noOccLetter R.program g A B hql (Nat.lt_of_le_of_lt (Nat.zero_le _) hx.1) p x hx)

end SymPlGH.Paper.Section14Record
