module

public import SymPlGH.Paper.Section14RecordPlusEntryLive
public import SymPlGH.Paper.Section14RecordPlusEntryLiveWitnessChains

/-!
# The names carried by the runs of `D⁺` at a live labelling (Section 14.10, Lemma 14.46;
Lemma 14.37)

At a closed expansion of `D⁺` and a labelling consistent at the root lift with a nonzero record, the witnessed positions
(`plusPosWit`) give a value at every letter (`exists_witVals`), and at a letter reached by a chain of letters from the
reader of a text variable whose letter is not a colour, the value is the slot of the variable moved along the chain
(`witVal_chain`): the name carried by the run (`plusLive_letterVal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

/-- **The tables of `D⁺` pass their letters unsummed or summed alike**: a passed letter of the target of a table is
the letter of its source that it continues. -/
theorem plusCrossMask (ws : WordProgram) : ∀ (c : CExpr (plusRD X R ex).signature)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
    CExpr.expandVars (plusX X R ex) ws c = some (E, ps) →
    CrossMask (plusSm X R ex) (plusX X R ex) ws (plusPasses ws) c
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial
  | .table l s t, _, _, h => by
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      have he' : plusTableT X R ex l (portWordAt ws s) (portWordAt ws t) = some e := he
      obtain ⟨Y, A, A', hu, hv⟩ : ∃ (Y : Word) (A A' : Letter), portWordAt ws s = Y ++ [A] ∧
          portWordAt ws t = A' :: Y := by
        rcases (plusTableT_cases X R ex he').2 with hc | ⟨-, ht⟩
        · obtain ⟨s', Y, hu, hv, -⟩ := crossTable_shape X R ex hc
          exact ⟨Y, _, _, hu, hv⟩
        · obtain ⟨Y, N, hu, hv, -⟩ := transportTableAt_shape _ _ _ _ _ _ _ ht
          exact ⟨Y, _, _, hu, hv⟩
      intro j hj hp
      obtain ⟨hj0, hc⟩ := hp
      rw [hc]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [hv] at hj ⊢
      rw [hu, Nat.add_sub_cancel]
      simp only [List.length_cons] at hj
      rw [List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
  | .comp f g, _, _, h => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      exact ⟨plusCrossMask ws f hf, plusCrossMask ws g hg⟩
  | .tensor f g, _, _, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      exact ⟨plusCrossMask ws f hf, plusCrossMask ws g hg⟩

variable {d : ℕ} (code : (plusTDatum X R ex).Perms ↪ Fin d) (hr : ∀ a, (plusRD X R ex).readerCount a ≤ d)

/-- **The name carried by a run of `D⁺` at a live labelling** (Lemma 14.46; Lemma 14.37): at a
closed expansion of `D⁺` and a labelling consistent at the root lift, reading the text tuple `y` and the turn tuple
`t`, with a nonzero record, there are positions at the letters of the expansion, witnessed by the labelling, with the
facts of `WitFacts` (a letter carrying a turn coordinate carries the turn slot of the labelling), such that at every
letter reached by a chain of letters from the reader of a text variable read unsummed, the position is the slot of the
variable moved along the chain. -/
theorem plusLive_letterVal (ws : WordProgram) {c : CExpr (plusRD X R ex).signature}
    {e : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], e⟩, ps))
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a) e) (y t : List (Fin d))
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) 1 e ℓ)
    (hy : Agrees code hr e ℓ ps y)
    (hw : Agrees code hr e ℓ (wordCoords ws (plusX X R ex) (turnCoords (plusX X R ex) (by exact 𝐜𝐮) ws) c) t)
    (hne : plusRecord X R ex e ℓ ≠ 0) :
    ∃ v : ℕ × ℕ → Option ℕ, WitFacts (𝐓𝐋𝐔) (plusSm X R ex) code 𝐚𝐜𝐭 (EvenProg.inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
        (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws (by exact 𝐜𝐮) (plusPasses ws) plusTabTurns 1 c 0 0 0
        y t [] [] v ∧
      ∀ (x₀ x : ℕ × ℕ) (i : ℕ) (s : List (FlowStep × Bool)), (x₀, i) ∈ varLetters c 0 0 →
        TgtUnsummed (plusSm X R ex) (plusX X R ex) ws c 0 x₀ → LetterChainOK ws (plusPasses ws) c x₀ s x →
        v x = some (chainTransport (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (EvenProg.inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
          (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c y s (slotVal y i)) := by
  have hin : inLettersC (plusX X R ex) ws c = [] := (EvenProg.inLettersC_spec (plusX X R ex) ws c hE).symm
  have ht : t.length = nTurns (plusX X R ex) ws (by exact 𝐜𝐮) c := (List.Forall₂.length_eq hw).symm
  exact witVal_chain (plusSm_dual X R ex) c (letTyped_of_expandVars _ ws c hE)
    (plusTablesPassL X R ex ws (by exact 𝐜𝐮) c hE) (plusCapsReadC X R ex ws (by exact 𝐜𝐮) c)
    (plusCrossMask X R ex ws c hE) hin 1 y t (readsRange_of_agrees code hr (plusX X R ex) ws hE ℓ y hy) ht
    (plusPosWit X R ex code hr ws hE ℓ y t hc hy hw hne)

end SymPlGH.Paper.Section14Record
