module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootStrands
public import SymPlGH.Paper.Section14RecordPlusEntryFlowValues
public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterChains

/-!
# The outputs of the tables of the island cores of the private expression (Section 14.10; Lemma 14.37)

A leaf of an island core of the private expression, read at a turn tuple satisfying the private table clause (the
slots name its labels and sit on its diagonal, `LeafDiag`), outputs at its letter `j` the position of the letter
`j + 1` of its input (`privTabF_leaf_posOf`): the typed image of its entry has the links of a typed leaf (its output
`j` is its slot `4 j`), and on the diagonal its slot `4 j` reads the position of the letter `j + 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)


/-! ## The origins of a table read off its passes and its turn slots -/

section Pass

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

open Classical in
/-- The origin of the letter `k` of the target of a table read off its passes and its turn slots. -/
def origAtPass (l : ℕ) (s t : ℕ × Bool) (k : ℕ) : PosSrc :=
  match (tabTurns l s t).find? (fun p => p.1 == k) with
  | some p => if p.2 < nTurns X ws letterCup (.table l s t) then .turn p.2 else .occOut
  | none => if passes l s t k ∧ tableCont ws s (portWordAt ws s).length k < (portWordAt ws s).length then
      .inp (tableCont ws s (portWordAt ws s).length k) else .occOut

/-- **The origins of a table read off its passes and its turn slots**: at a letter of the target carrying a turn slot
(the first listed), that slot; at a letter it passes, the letter of the source it continues; elsewhere the output of an
occurrence (no origin). -/
def origOfPass (l : ℕ) (s t : ℕ × Bool) : List PosSrc :=
  (List.range (portWordAt ws t).length).map (origAtPass X ws letterCup passes tabTurns l s t)

theorem length_origOfPass (l : ℕ) (s t : ℕ × Bool) :
    (origOfPass X ws letterCup passes tabTurns l s t).length = (portWordAt ws t).length := by
  simp [origOfPass]

/-- **The origins read off the passes and the turn slots have the shape of the links of a table.** -/
theorem tableShape_origOfPass (l : ℕ) (s t : ℕ × Bool) :
    TableShape X ws letterCup (origOfPass X ws letterCup passes tabTurns) (fun _ _ _ => []) l s t := by
  refine ⟨length_origOfPass X ws letterCup passes tabTurns l s t, fun o ho => ?_, fun p hp => by simp at hp⟩
  simp only [origOfPass, List.mem_map, List.mem_range] at ho
  obtain ⟨k, -, rfl⟩ := ho
  unfold origAtPass
  split
  · split_ifs with h
    · exact h
    · trivial
  · split_ifs with h
    · exact h.2
    · trivial

end Pass

section PassVal

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  {d : ℕ}
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **A table passing its letters and carrying its turn slots has its values at the origins read off them**, when its
output carries the letters of its target. -/
theorem tableValL_of_tablePassL (l : ℕ) (s t : ℕ × Bool)
    (hP : TablePassL X ws letterCup tabC tabF passes tabTurns l s t)
    (hlet : ∀ (ρ : H) (τ : List (Fin d)) (σ : TSel R₀.readerCount),
      TSel.letters σ = (portWordAt ws s).map X.letterOf → τ.length = nTurns X ws letterCup (.table l s t) →
      tabC l s t ρ τ σ → TSel.letters (tabF l s t ρ τ σ) = (portWordAt ws t).map X.letterOf) :
    TableValL X ws letterCup tabC tabF (origOfPass X ws letterCup passes tabTurns) (fun _ _ _ => []) l s t := by
  refine ⟨tableShape_origOfPass X ws letterCup passes tabTurns l s t, fun ρ τ σ hσ hτ hC => ?_⟩
  obtain ⟨hpass, hturn⟩ := hP ρ τ σ hσ hτ hC
  refine ⟨hlet ρ τ σ hσ hτ hC, fun k hk ho => ?_, fun p hp => by simp at hp⟩
  have hget : (origOfPass X ws letterCup passes tabTurns l s t).getD k .occOut =
      origAtPass X ws letterCup passes tabTurns l s t k := by
    simp only [origOfPass, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
      Option.getD_some]
  rw [hget] at ho ⊢
  unfold origAtPass at ho ⊢
  cases hf : (tabTurns l s t).find? (fun p => p.1 == k) with
  | some p =>
      simp only [hf] at ho ⊢
      split_ifs at ho ⊢ with h
      · have hm := List.mem_of_find?_eq_some hf
        have hk' := List.find?_some hf
        simp only [beq_iff_eq] at hk'
        obtain ⟨-, -, hv⟩ := hturn p hm
        rw [← hk']
        exact hv
      · exact absurd rfl ho
  | none =>
      simp only [hf] at ho ⊢
      split_ifs at ho ⊢ with h
      · exact (hpass k hk h.1).2
      · exact absurd rfl ho

/-- **The tables of an expression passing their letters and carrying their turn slots have their values at the
origins read off them**, when every table outputs the letters of its target. -/
theorem tablesValL_of_tablesPassL
    (hlet : ∀ (l : ℕ) (s t : ℕ × Bool) (ρ : H) (τ : List (Fin d)) (σ : TSel R₀.readerCount),
      (∃ e, X.table l (portWordAt ws s) (portWordAt ws t) = some e) →
      TSel.letters σ = (portWordAt ws s).map X.letterOf → τ.length = nTurns X ws letterCup (.table l s t) →
      tabC l s t ρ τ σ → TSel.letters (tabF l s t ρ τ σ) = (portWordAt ws t).map X.letterOf) :
    ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → TablesPassL X ws letterCup tabC tabF passes tabTurns c →
      TablesValL X ws letterCup tabC tabF (origOfPass X ws letterCup passes tabTurns) (fun _ _ _ => []) c
  | .occ _, _, _, _, _ => trivial
  | .read _, _, _, _, _ => trivial
  | .select _, _, _, _, _ => trivial
  | .identity _, _, _, _, _ => trivial
  | .cup _, _, _, _, _ => trivial
  | .cap _, _, _, _, _ => trivial
  | .table l s t, _, _, h, hP => by
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      exact tableValL_of_tablePassL X ws letterCup tabC tabF passes tabTurns l s t hP
        (fun ρ τ σ => hlet l s t ρ τ σ ⟨e, he⟩)
  | .comp f g, _, _, h, hP => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      exact ⟨tablesValL_of_tablesPassL hlet f hf hP.1, tablesValL_of_tablesPassL hlet g hg hP.2⟩
  | .tensor f g, _, _, h, hP => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      exact ⟨tablesValL_of_tablesPassL hlet f hf hP.1, tablesValL_of_tablesPassL hlet g hg hP.2⟩

end PassVal

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey) (rail : Letter → Bool)
  (tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))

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
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail tbl

variable {X R ex rail tbl}

attribute [local irreducible] plusCore plusTD

theorem posOf_tsel_eq_pos {n : ℕ} {Rd : RecordDatum (routeLetters X).K} (σ : TSel (fun a => Rd.readerCount a))
    (j : ℕ) : Rd.posOf σ j = σ.pos j := rfl

/-- **A leaf of an island core of the private expression outputs at its letter `j` the position of the letter
`j + 1` of its input**, at a turn tuple satisfying the private table clause, when its entry is untwisted and has, at
every lift, the links of a typed leaf and is compatible on its diagonal. -/
theorem privTabF_leaf_posOf (leafL stripL : ℕ → Bool) (ws : WordProgram) {d : ℕ}
    (carriesT : Fin (plusTDatum X R ex).signature.coupons → Bool) {l : ℕ} {s t : ℕ × Bool}
    {e : OExpr (plusRD X R ex).signature ((portWordAt ws s).map (plusLo X R ex)) ((portWordAt ws t).map (plusLo X R ex))}
    (he : (𝐗).table l (portWordAt ws s) (portWordAt ws t) = some e) (hU : Expr.Untwisted (𝐓𝐋𝐔).σ e)
    (hlc : ∀ ρ : Equiv.Perm 𝐕,
      EntryLinks (plusTD_laws X R ex) (plusCouponOutS X R ex) carriesT
          (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e hU) (dlOrig (portWordAt ws t).length)
          (dlSteps (portWordAt ws t).length) ∧
        ∀ ℓ (σ : SelWord (plusTDatum X R ex)),
          σ.letters = (𝐓𝐋𝐔).word ((portWordAt ws s).map (plusLo X R ex))
            (leftLift (𝐓𝐋𝐔).σ ((portWordAt ws s).map (plusLo X R ex)) ρ) →
          (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex)
            (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e hU) ℓ →
          (∀ j < (portWordAt ws t).length, ∀ i < 4,
            (readVals (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e hU) ℓ).getD (4 * j + i) 0 =
              (plusTDatum X R ex).posOf σ (j + 1)) →
          ExprCompat (plusTD_laws X R ex) (plusCouponOutS X R ex) carriesT
            (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e hU) ℓ σ)
    (hleaf : leafL l = true) (hZ : ∀ y ∈ portWordAt ws t, plusSm X R ex (plusLo X R ex y) = false)
    (hsrc : ∀ j < (portWordAt ws t).length, ((portWordAt ws s).map (plusLo X R ex))[j + 1]? =
      ((portWordAt ws t).map (plusLo X R ex))[j]?)
    (ρ : Equiv.Perm 𝐕) (τ : List (Fin d)) (σ : TSel (fun a => (plusRD X R ex).readerCount a))
    (hσ : TSel.letters σ = (portWordAt ws s).map (plusLo X R ex))
    (hC : privTabC X R ex rail tbl leafL stripL ws l s t ρ τ σ) :
    TSel.letters (privTabF X R ex rail tbl ws l s t ρ τ σ) = (portWordAt ws t).map (plusLo X R ex) ∧
      ∀ k < (portWordAt ws t).length,
        (plusRD X R ex).posOf (privTabF X R ex rail tbl ws l s t ρ τ σ) k = (plusRD X R ex).posOf σ (k + 1) := by
  obtain ⟨hC1, hC2, -⟩ := hC
  simp only [he] at hC1
  split at hC1
  swap
  · rename_i hn; exact absurd hU hn
  rename_i hh
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp hC1
  have hdiag := hC2 hleaf hZ
  have hF : privTabF X R ex rail tbl ws l s t ρ τ σ =
      (𝐓𝐋𝐔).outSelL _ (𝐡𝐫𝐝) (plusCouponOutLS X R ex) ρ e ℓ σ := by
    unfold privTabF LiftedLetters.liftTabF LiftedLetters.liftEntryF
    simp only [he]
    split
    · rename_i h'
      simp only [hℓ]
      rfl
    · rename_i hn; exact absurd hU hn
  rw [hF]
  refine ⟨(𝐓𝐋𝐔).letters_outSelL (plusCouponOutLS_letters X R ex) ρ e ℓ σ hσ, fun k hk => ?_⟩
  -- the typed labels read from the slots
  unfold LiftedLetters.liftSlotLabels at hℓ
  obtain ⟨ℓT, hT, hℓT⟩ := Option.map_eq_some_iff.mp hℓ
  obtain ⟨hcn₀, hrv₀⟩ := slotLabels_spec (laws := plusTD_laws X R ex) hT
  have hrv : readVals (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e hh) ℓT = τ.map Fin.val := hrv₀
  have hcn : (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex)
      (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e hh) ℓT := hcn₀
  have e₁ : LiftedLetters.typedLabel (plusTypedImage X R ex) _ (𝐡𝐫𝐝) ρ e hh ℓ = ℓT := by
    rw [← hℓT]; exact Equiv.apply_symm_apply _ ℓT
  have hout := (𝐓𝐋𝐔).outSel_typedImage _ (𝐡𝐫𝐝) (plusTypedImage X R ex) (plusCouponOutS X R ex)
    (plusCouponOutLS X R ex) (plusCouponOutLS_spec X R ex) (plusCouponOutLS_letters X R ex) ρ e hh ℓ σ hσ
  rw [e₁] at hout
  set w := (𝐓𝐋𝐔).selWord _ (𝐡𝐫𝐝) σ (leftLift (𝐓𝐋𝐔).σ ((portWordAt ws s).map (plusLo X R ex)) ρ) with hw
  have hwl : w.letters = (𝐓𝐋𝐔).word ((portWordAt ws s).map (plusLo X R ex))
      (leftLift (𝐓𝐋𝐔).σ ((portWordAt ws s).map (plusLo X R ex)) ρ) :=
    (𝐓𝐋𝐔).letters_selWord _ (𝐡𝐫𝐝) σ _ hσ
  have hpos : (plusTDatum X R ex).posOf w = σ.pos := (𝐓𝐋𝐔).posOf_selWord _ (𝐡𝐫𝐝) σ _
  have hrd : ∀ j < (portWordAt ws t).length, ∀ i < 4,
      (readVals (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e hh) ℓT).getD (4 * j + i) 0 =
        (plusTDatum X R ex).posOf w (j + 1) := by
    intro j hj i hi
    rw [hrv, hpos]
    have hj1 : j + 1 < ((portWordAt ws s).map (plusLo X R ex)).length := by
      have := hsrc j hj
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at this
      exact absurd this.symm (by simp; omega)
    have hsm : plusSm X R ex ((portWordAt ws s).map (plusLo X R ex))[j + 1] = false := by
      have h1 := hsrc j hj
      rw [List.getElem?_eq_getElem hj1, List.getElem?_map, List.getElem?_eq_getElem hj] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      rw [h1]; exact hZ _ (List.getElem_mem hj)
    have := hdiag j hj hj1 hsm i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    unfold slotVal at this
    rw [← this]
  have hlc' := hlc ρ
  have hcomp : ExprCompat (plusTD_laws X R ex) (plusCouponOutS X R ex) carriesT
      (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e hh) ℓT w := hlc'.2 ℓT w hwl hcn hrd
  have hok : (dlOrig (portWordAt ws t).length).getD k .occOut = .turn (4 * k) := by
    simp [dlOrig, List.getD_eq_getElem?_getD, hk]
  have hL := (hlc'.1.2.2.2 ℓT w hwl hcn hcomp).1 k (by rw [LiftedLetters.length_word, List.length_map]; exact hk)
    (by rw [hok]; exact fun h => by cases h)
  rw [hok] at hL
  have hk' : (plusRD X R ex).posOf ((𝐓𝐋𝐔).outSelL _ (𝐡𝐫𝐝) (plusCouponOutLS X R ex) ρ e ℓ σ) k =
      (plusTDatum X R ex).posOf (outSel (plusCouponOutS X R ex)
        (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e hh) ℓT w) k := by
    rw [hw, hout, (𝐓𝐋𝐔).posOf_selWord _ (𝐡𝐫𝐝)]
    rfl
  rw [hk', hL]
  have := hrd k hk 0 (by omega)
  rw [Nat.add_zero] at this
  show (readVals _ _).getD (4 * k) 0 = _
  rw [this, hpos]
  rfl

/-- **A table of the private expression with an untwisted entry outputs the letters of its target**, at a turn tuple
satisfying the private table clause. -/
theorem privTabF_letters (leafL stripL : ℕ → Bool) (ws : WordProgram) {d : ℕ} {l : ℕ} {s t : ℕ × Bool}
    {e : OExpr (plusRD X R ex).signature ((portWordAt ws s).map (plusLo X R ex)) ((portWordAt ws t).map (plusLo X R ex))}
    (he : (𝐗).table l (portWordAt ws s) (portWordAt ws t) = some e) (hU : Expr.Untwisted (𝐓𝐋𝐔).σ e)
    (ρ : Equiv.Perm 𝐕) (τ : List (Fin d)) (σ : TSel (fun a => (plusRD X R ex).readerCount a))
    (hσ : TSel.letters σ = (portWordAt ws s).map (plusLo X R ex))
    (hC : privTabC X R ex rail tbl leafL stripL ws l s t ρ τ σ) :
    TSel.letters (privTabF X R ex rail tbl ws l s t ρ τ σ) = (portWordAt ws t).map (plusLo X R ex) := by
  obtain ⟨hC1, -, -⟩ := hC
  simp only [he] at hC1
  split at hC1
  swap
  · rename_i hn; exact absurd hU hn
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp hC1
  have hF : privTabF X R ex rail tbl ws l s t ρ τ σ =
      (𝐓𝐋𝐔).outSelL _ (𝐡𝐫𝐝) (plusCouponOutLS X R ex) ρ e ℓ σ := by
    unfold privTabF LiftedLetters.liftTabF LiftedLetters.liftEntryF
    simp only [he]
    split
    · simp only [hℓ]
      rfl
    · rename_i hn; exact absurd hU hn
  rw [hF]
  exact (𝐓𝐋𝐔).letters_outSelL (plusCouponOutLS_letters X R ex) ρ e ℓ σ hσ

end SymPlGH.Paper.Section14Record
