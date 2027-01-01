module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurnData
public import SymPlGH.Paper.Section14RecordPlusEntryValuesOracle
public import SymPlGH.Paper.Section14RecordPlusEntryTurnFit
public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables

/-!
# The public turn coordinates carry references (Section 14.10, Lemma 14.47; Lemma 14.37)

At the kit, every turn coordinate of `D⁺` carried by a letter has a reference datum (`plusTurnData_inl_kit`): it lies
among the turn coordinates of `D⁺`, and every value of the oracle table of `D⁺` has no explicit letter
(`turnDataL_inl`). This is the premise `hinl` of `hpub_of_data`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B) (K : RecordKit) (r : Record)
  {RT : RecordDatum (plusDataKit X B V).L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT (plusDataKit X B V).R.letters G) (tl : Letter → G → Letter)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (plusDataKit X B V).R.readerCount a)

/-- **Every turn coordinate of `D⁺` carried by a letter has a reference datum** at the kit (the premise `hinl` of
`hpub_of_data`), when every word node of `D⁺` has one datum per turn slot. -/
theorem plusTurnData_inl_kit (M : ℕ) (lifts : List (List G))
    (letterCup : ∀ a : Letter, OExpr (plusDataKit X B V).R.signature []
      [(plusDataKit X B V).X.letterOf a, (plusDataKit X B V).X.letterOf (dualLetter a)])
    (hfit : ∀ e ∈ wordNodesFrom (Record.plusD (plusCatalogue X B V) K r) 0 0,
      (nodeData TL (plusDataKit X B V).X.letterOf tl hreaders₀
        (renameMembers (· + M) (Record.plusTurnsR (plusCatalogue X B V) B.wl K r)) lifts
        (Record.plusP0R (plusCatalogue X B V) B.wl K r) e).length =
        nTurns (plusDataKit X B V).X (Record.tws (plusCatalogue X B V) K r) letterCup e.2.2)
    (hE : (CExpr.expandVars (plusDataKit X B V).X (Record.tws (plusCatalogue X B V) K r)
      (Record.plusD (plusCatalogue X B V) K r)).isSome)
    (x : ℕ × ℕ) (m₀ : ℕ)
    (hm : (x, m₀) ∈ turnLetters (plusDataKit X B V).X (Record.tws (plusCatalogue X B V) K r) letterCup plusTabTurns
      (Record.plusD (plusCatalogue X B V) K r) 0 0) :
    ∃ dl, (turnDataL TL (plusDataKit X B V).X.letterOf tl hreaders₀
      (renameMembers (· + M) (Record.plusTurnsR (plusCatalogue X B V) B.wl K r)) lifts
      (Record.plusP0R (plusCatalogue X B V) B.wl K r) (Record.plusD (plusCatalogue X B V) K r) 0)[m₀]? =
        some (.inl dl) := by
  have hb : ∀ e ∈ wordNodesFrom (Record.plusD (plusCatalogue X B V) K r) 0 0, ∀ x i,
      LeafTurn (Record.tws (plusCatalogue X B V) K r) plusTabTurns e.2.1 e.2.2 x i →
        i < nTurns (plusDataKit X B V).X (Record.tws (plusCatalogue X B V) K r) letterCup e.2.2 := by
    intro e he x i hl
    rcases hl with ⟨q, hq, hi, -⟩ | ⟨q, hq, hi, -⟩ | ⟨l, s, t, p, hq, hp, -, rfl⟩
    · rw [hq, nTurns_cup]
      rw [hq] at hi
      simpa [runTgt, lettersAt] using hi
    · have hcap : nTurns (plusDataKit X B V).X (Record.tws (plusCatalogue X B V) K r) letterCup (.cap q) =
          (portWordAt (Record.tws (plusCatalogue X B V) K r) q).length +
            (portWordAt (Record.tws (plusCatalogue X B V) K r) q).length := by
        simp only [nTurns, wordCoords, turnCoords]
        exact readSlots_wordCapAt_length _ _ _ _ (by
          cases (portWordAt (Record.tws (plusCatalogue X B V) K r) q) <;> simp [railWord])
      rw [hq, hcap]
      rw [hq] at hi
      simpa [runSrc, lettersAt] using hi
    · have hEe := expands_of_mem_wordNodes _ _ _ 0 0 hE _ he
      rw [hq] at hEe
      simp only [CExpr.expandVars, Option.isSome_map] at hEe
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hEe
      have hn : nTurns (plusDataKit X B V).X (Record.tws (plusCatalogue X B V) K r) letterCup (.table l s t) = 1 :=
        plus_nTurns_table X (routeTyping X) (kitExtra X B V) (Record.tws (plusCatalogue X B V) K r) letterCup he'
      rw [hq, hn]
      simp only [plusTabTurns, List.mem_singleton] at hp
      subst hp
      exact Nat.zero_lt_one
  obtain ⟨-, -, e, he, i, hi, hl⟩ := turnDataL_at TL (plusDataKit X B V).X.letterOf tl hreaders₀
    (plusDataKit X B V).X (Record.tws (plusCatalogue X B V) K r) letterCup plusTabTurns
    (renameMembers (· + M) (Record.plusTurnsR (plusCatalogue X B V) B.wl K r)) lifts
    (Record.plusP0R (plusCatalogue X B V) B.wl K r) (Record.plusD (plusCatalogue X B V) K r) 0 0 0 hfit hb x m₀ hm
  rw [Nat.sub_zero] at hi
  have hlt : i < (nodeData TL (plusDataKit X B V).X.letterOf tl hreaders₀
      (renameMembers (· + M) (Record.plusTurnsR (plusCatalogue X B V) B.wl K r)) lifts
      (Record.plusP0R (plusCatalogue X B V) B.wl K r) e).length := by
    rw [hfit e he]; exact hb e he x i hl
  have hsome : (turnDataL TL (plusDataKit X B V).X.letterOf tl hreaders₀
      (renameMembers (· + M) (Record.plusTurnsR (plusCatalogue X B V) B.wl K r)) lifts
      (Record.plusP0R (plusCatalogue X B V) B.wl K r) (Record.plusD (plusCatalogue X B V) K r) 0)[m₀]? =
      some (nodeData TL (plusDataKit X B V).X.letterOf tl hreaders₀
        (renameMembers (· + M) (Record.plusTurnsR (plusCatalogue X B V) B.wl K r)) lifts
        (Record.plusP0R (plusCatalogue X B V) B.wl K r) e)[i] := by
    rw [hi, List.getElem?_eq_getElem hlt]
  have hno : ∀ k, NoLitSel (((renameMembers (· + M) (Record.plusTurnsR (plusCatalogue X B V) B.wl K r)).lookup k).getD
      (.lit [])) := fun k => noLitSel_lookup_renameMembers _ _ _ _ _ k
  obtain ⟨dl, hdl⟩ := turnDataL_inl TL (plusDataKit X B V).X.letterOf tl hreaders₀
    (Record.plusP0R (plusCatalogue X B V) B.wl K r) _ lifts hno (Record.plusD (plusCatalogue X B V) K r) 0 _
    (List.mem_of_getElem? hsome)
  exact ⟨dl, by rw [hsome, hdl]⟩

end Kit

end SymPlGH.Paper.Section14Record
