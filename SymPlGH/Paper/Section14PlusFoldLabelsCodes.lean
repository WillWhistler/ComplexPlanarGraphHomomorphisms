module

public import SymPlGH.Paper.Section14PlusFoldLabelMaps
public import SymPlGH.Even.Direct.Route.RouteRootTopCodes

/-!
# The codes of a tuple of `Inv` as a program (for Lemma 14.36)

The maps on `Inv` of the fold of Lemma 14.36 read the codes of a tuple (`plusCodes`). On `Inv` they are the decoded
blocks of the tuple (`tupleBlockCode`), computed by the program of the codes of a tuple of code legs
(`routeCodesProgram`) at the kinds of the variables of the text.

* `tupleBlockCode_of_decodes`: **the decoded blocks of a tuple are the codes it decodes into**;
* `plusCodes_eq_tupleBlockCode`: on `Inv` the codes of a tuple are its decoded blocks;
* `plusCodesP_run`: **on `Inv` the program of the codes reads the codes of the tuple**, when the program of the kinds
  lists the kinds of the variables of the text.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q d : ℕ}
  (CL : RecordCodeLegs R laws q) (code : R.Perms ↪ Fin d)

/-- **The decoded blocks of a tuple are the codes it decodes into.** -/
theorem tupleBlockCode_of_decodes {m : ℕ} (κ : Fin m → Fin (R.letters + 1)) (cz : Fin m → Fin d)
    (t : Fin (∑ j, CL.kindWidth (κ j)) → Fin q)
    (h : Decodes (fun j => CL.kindWidth (κ j)) (fun j => CL.kindBlocks code (κ j)) cz t) :
    tupleBlockCode CL code κ t = cz := by
  funext j
  unfold tupleBlockCode
  have hc : kindBlockList CL code (κ j) (cz j) = some (List.ofFn (Evaluation.Summation.blocksOf (fun j => CL.kindWidth (κ j)) t j)) := by
    simp [kindBlockList, h j]
  refine blockDecodeProgram_run _ _ _ _ hc (fun c' hc' => kindBlockList_inj CL code hc hc') ?_
  rw [List.length_ofFn]
  exact le_trans (kindWidth_le_max CL (κ j)) (Nat.le_succ _)

end Generic

section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex)

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}

/-- **On `Inv` the codes of a tuple are its decoded blocks.** -/
theorem plusCodes_eq_tupleBlockCode
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth}
    (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) :
    plusCodes ws hE z = tupleBlockCode (𝐂𝐋) (textLabelCode (plusTDatum X R ex))
      (fun j => ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE j)).kindIndex) z :=
  (tupleBlockCode_of_decodes (𝐂𝐋) (textLabelCode (plusTDatum X R ex)) _ _ z (plusCodes_names hz)).symm

variable {I : Type} {eI : BitEncoding I}

/-- **On `Inv` the program of the codes reads the codes of the tuple**, when the program of the kinds lists the kinds
of the variables of the text. -/
theorem plusCodesP_run
    (KDP : Program I (List (Fin ((plusTDatum X R ex).letters + 1))) eI (kindListBits (plusTDatum X R ex).letters))
    (x : I) (hKD : KDP.run x = List.ofFn fun j : Fin ps.length =>
      ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE j)).kindIndex)
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth}
    (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) :
    (routeCodesProgram (𝐂𝐋) (textLabelCode (plusTDatum X R ex)) KDP).run (x, List.ofFn z) =
      List.ofFn (plusCodes ws hE z) := by
  refine (routeCodesProgram_run_blocks (𝐂𝐋) (textLabelCode (plusTDatum X R ex)) KDP x _ hKD z).trans ?_
  rw [plusCodes_eq_tupleBlockCode hz]

end Plus

end SymPlGH.Paper.Section14Record
