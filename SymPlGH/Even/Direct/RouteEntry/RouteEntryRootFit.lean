module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessDataRoute
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLeafParts
public import SymPlGH.Even.Direct.Route.RouteNodesCores

/-!
# The conditions of the walk from the root at the oracles of the base of the route

Lemmas 14.36 and 14.37.

At a tuple of codes of the domain of an entry of the route, the condition of the walk with the strip oracle values at
the oracle of the base of the route (`routeBaseOr`) and its input oracle (`routeBaseIr`) holds at every node of the
text, outside the island cores without strip coupons (`route_root_at`, read without the agreement of the oracle of the
base with the oracle of the walk below the nodes).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Generic


open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

attribute [local instance] Classical.propDecidable

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂" => routeTD X (routeTyping X)
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "CR" ξ:max => cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
  (respellState (p ξ)) (TP ξ) (ss ξ) (rd ξ)
local notation "𝐏𝐟" => routeFamPf X p hpos TP ss rd S
local notation "𝐜𝐟" => routeFamCf X p hpos S
local notation "𝐦𝐤𝐟" => routeFamMk X p
local notation "𝐓𝐦𝐟" => routeFamTm X p hpos TP ss rd S
local notation "𝐖𝐬𝐟" => routeFamWs X p hpos TP ss rd
local notation "𝐖𝐨𝐟" => routeFamWo X p hpos TP ss rd S
local notation "𝐰𝐩𝐟" => routeFamWp X p hpos TP ss rd S
local notation "𝐃₀𝐟" => routeFamD₀ X p hpos
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo
local notation "𝐮𝐧" => routeUntyped X (routeTyping X)
local notation "𝐡𝐜𝐔" => routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜
local notation "𝐡𝐫₀" => routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)
local notation "𝐡𝐥𝐨" => routeWord_hlo X
local notation "𝐡𝐝𝐮" => routeWord_hdual X
local notation "𝐐𝐰" => fun ξ => StripPairW (eraseDecorated (𝐏𝐟 ξ)) (routeStripL X)
local notation "𝐡𝐟𝐢𝐭" => fun ξ => routeFam_hkind X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst
  ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hcaps := (hst ξ).hcaps) (hcups := (hst ξ).hcups) (hpos
    := hpos) (hS := (hst ξ).hS) (TP := TP ξ) (hss := (hst ξ).hss) (hrd := (hst ξ).hrd) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓)
      (hreaders₀ := 𝐡𝐫₀) (hdual := 𝐡𝐝𝐮) (hlo := 𝐡𝐥𝐨) (hE := hEf ξ)
local notation "𝐡𝐐𝐰" ξ:max => fun Y _ => by
  unfold routeFamPf
  exact routeStrips_stripPairW_route X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes)
    (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hs := (hst ξ).hshp) (hcups := (hst
    ξ).hcups) (hpos := hpos) (hS := (hst ξ).hS) (TP := TP ξ) (hss := (hst ξ).hss) (hrd := (hst ξ).hrd) (tl := 𝐭𝐥)
    (hdual := 𝐡𝐝𝐮) (hD := routeFamD₀_dualStarts X p hpos ξ Y _ _ _ _) (val := _)
local notation "XE" => datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X)
  (routeTableSide X).table
local notation "TT" => routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀
local notation "PTX" => typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
  (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide
    X).table).letterOf 𝐭𝐥 (𝐏𝐟 ξ)
local notation "DTX" Y => rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐥𝐨𝐓 𝐮𝐧
  𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) Y
local notation "RDX" Y => RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟
  𝐜).LiftNatural (routeTD_laws X (routeTyping X))
  (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X)
    𝐂₀).passage (routeTD_laws X (routeTyping X)))
  (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
    (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜)
    𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
  (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y
local notation "ORX" Y => rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
  𝐡𝐫₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y
local notation "𝐈𝐫" ξ:max => routeFamIr X (p ξ) hpos (CR ξ) (S ξ) 𝐡𝐫₀
local notation "𝐈𝐁" ξ:max Y:max => routeBaseIr X (𝐏𝐟 ξ) (𝐜𝐟 ξ) (routeFamInputMerged X (p ξ) hpos (CR ξ) (S ξ)) Y
local notation "𝔥𝔴𝔟" => routeFam_hwb X (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl))
local notation "𝐟𝐢𝐭𝐘" => fun ξ => rwOracleFits_strip (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (C₀ := 𝐂₀) (A :=
  routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X) (hreaders := routeTD_readerCount_lifted X
    (routeTyping X) _ _ (routePerm X)) (code := textLabelCode (routeTDatum X)) (X := 𝐗) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un :=
      𝐮𝐧) (hcount := 𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (hτ := routeSlotTwistR X) (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (mk := 𝐦𝐤𝐟 ξ)
        (Tm := 𝐓𝐦𝐟 ξ) (Ws := 𝐖𝐬𝐟 ξ) (Wo := 𝐖𝐨𝐟 ξ) (wp := 𝐰𝐩𝐟 ξ) (D₀ := 𝐃₀𝐟 ξ) (stripL := routeStripL X) (hE := hEf ξ)
          (hfit := 𝐡𝐟𝐢𝐭 ξ) (Dom := fun Y => RDX Y) (hQw := 𝐡𝐐𝐰 ξ)

local notation "𝐎𝐁" ξ:max Y:max => routeBaseOr X (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) leafFlag Y
local notation "QSE" Y => routeQtS (R₀ := 𝐂₀.datum 𝐟 𝐜) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X) 𝔞
  PTX (DTX Y) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table
  (eraseDecorated (𝐏𝐟 ξ)) trLabel hrd (textLabelCode (routeTDatum X)) (routeTwist X (routeTyping X)) 𝐥𝐨𝐓 𝐭𝐥 hrL
  (𝐰𝐩𝐟 ξ) (laws := routeTD_laws X (routeTyping X)) (mat := routeMat 𝐂₀ 𝐟 𝐜) (𝐎𝐁 ξ Y) (𝐈𝐁 ξ Y)
  (routeStripOracle Dᵢ (eraseDecorated (𝐏𝐟 ξ)) trLabel PTX (DTX Y) (𝐎𝐁 ξ Y))

attribute [local irreducible] respellState finalKt cutReadsOf CutReads.build KeyRuns.slpChains

/-- **The conditions of the walk from the root at the oracles of the base, at the data of the route**
(`route_root_at` at the oracle of the base `routeBaseOr` and its input oracle `routeBaseIr`): at a tuple of codes of
the domain, the condition of the walk with the strip oracle values at these oracles holds at every node of the text,
outside the island cores without strip coupons. The oracle of the base is the oracle of the walk at the offsets of
the word nodes (`routeOracleExt_of_lt`), and the input oracle has the references of the typed input values there
(`mixSel_map_ref`). -/
theorem routeRootFit_of
    (p : Input D → MacroState)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS)
    (ss : Input D → List CEnd)
    (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP)
    (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (closeL : ℕ → Bool)
    (leafFlag : ℕ → Bool)
    (trLabel : ℕ)
    {Bm : Equiv.Perm (ClassVariant D DL DR C) → Matrix (𝐂.datum 𝐟 𝐜).Reg (𝐂.datum 𝐟 𝐜).Reg (routeLetters X).K.K}
    {Tr : ReplayTable (routeLetters X).K.K}
    {NT : NodeTables (𝐂₀.datum 𝐟 𝐜).signature}
    {states : Set MacroState}
    (Dᵢ : RouteIslandC 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) Bm M (routeRail X) (routeTableSide
      X).table Tr NT states)
    (coreL : ℕ → Bool)
    (e₀f : (Input D) → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] [])
    (psf : (Input D) → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (hroot : ∀ ξ, ∀ Y, (RDX Y) → ∃ (e₀ : OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (ps : List ℕ), CExpr.expandVars XE
      (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀⟩, ps) ∧ ∃ ℓ : Expr.Labels (𝐂.datum 𝐟 𝐜).Perms (routeReaders
      X) e₀, (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TT).dim (TT).σ ((TT).passage
      (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 1 e₀ ℓ ∧
      Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ ps Y ∧ Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ
      (wordCoords (eraseDecorated (𝐏𝐟 ξ)) XE (𝐰𝐩𝐟 ξ) (𝐜𝐟 ξ)) (oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) (𝐜𝐟 ξ) 0))
    (hO : ∀ ξ, ∀ Y, (RDX Y) → RouteOracleTyped (R₀ := 𝐂₀.datum 𝐟 𝐜) TT PTX (DTX Y) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟)
      (conj := 𝐜)) (routeRail X) (routeTableSide X).table (eraseDecorated (𝐏𝐟 ξ)) trLabel 𝐥𝐨𝐓 𝐭𝐥 (ORX Y) ((𝐈𝐫 ξ) Y) 1
      (𝐜𝐟 ξ) 0)
    (hQs : ∀ ξ, ∀ Y, (RDX Y) → RouteStripFits Dᵢ (eraseDecorated (𝐏𝐟 ξ)) trLabel PTX (DTX Y) (ORX Y) (𝐂₀.lo_dual_datum
      (f := 𝐟) (conj := 𝐜)) (𝐜𝐟 ξ))
    (hcore : ∀ ξ, CExpr.CoreTablesIn coreL (isIslandC closeL) (𝐜𝐟 ξ))
    (hsc : ∀ l, Dᵢ.stripL l = true → coreL l = true)
    (ξ : Input D) (Y : List (Fin (textLabelCount (routeTDatum X)))) (hY : RDX Y) :
    NodesFitB (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) XE (eraseDecorated (𝐏𝐟 ξ))) (isIslandC closeL)
      (fun t y off ρ => (QSE Y) t y off ρ ∧ isStripT Dᵢ.stripL trLabel t = false) (QSE Y) (𝐜𝐟 ξ) Y 0 1 := by
  have hfY := 𝐟𝐢𝐭𝐘 ξ
  have h := route_root_at (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (laws := routeTD_laws X (routeTyping X))
    (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X)
    (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (code := textLabelCode (routeTDatum X))
    (hrd := hrd) (hrL := hrL) (M := M) (hd₀ := 𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (rail := routeRail X)
    (table₀ := (routeTableSide X).table) (closeL := closeL) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount := 𝐡𝐜𝐔)
    (hreaders₀ := 𝐡𝐫₀) (hτ := routeSlotTwistR X) (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (mk := 𝐦𝐤𝐟 ξ) (Tm := 𝐓𝐦𝐟 ξ) (Ws := 𝐖𝐬𝐟 ξ)
    (Wo := 𝐖𝐨𝐟 ξ) (wp := 𝐰𝐩𝐟 ξ) (D₀ := 𝐃₀𝐟 ξ) (trLabel := trLabel) (Ir := 𝐈𝐫 ξ) (Or := fun Y => 𝐎𝐁 ξ Y)
    (IrB := fun Y => 𝐈𝐁 ξ Y) (D := Dᵢ) (Qw := 𝐐𝐰 ξ)
    (hOr := fun Y k hk => routeOracleExt_of_lt 𝐂₀ 𝐟 𝐜 (routeRail X) (routeTableSide X).table
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐡𝐫₀ (eraseDecorated (𝐏𝐟 ξ)) (𝐏𝐟 ξ) (𝐓𝐦𝐟 ξ)
      (fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐨𝐟 ξ)
        (liftLeaf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X))
          (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) XE (eraseDecorated (𝐏𝐟 ξ)))
          (𝐜𝐟 ξ) Y) m).left) leafFlag (𝐜𝐟 ξ) hk)
    (hIr := fun Y k hk _ _ _ h => mixSel_map_ref (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
      (routeEx X).letterOf 𝐡𝐫₀ (𝐏𝐟 ξ) (routeEx X) (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ)
      (routeFamInputMerged X (p ξ) hpos (CR ξ) (S ξ)).1
      (fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul
        (routeFamInputMerged X (p ξ) hpos (CR ξ) (S ξ)).2
        (liftLeaf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X))
          (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeEx X)
            (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) m).left) k hk h)
    (hwb := 𝔥𝔴𝔟 ξ) (hroot := hroot ξ) (hfit := by kernel_exact hfY)
    (hO := hO ξ) (hQs := hQs ξ) (hcore := hcore ξ) (hsc := hsc) Y hY
  refine nodesFitB_mono_cores _ _ _ _ _ _ _ _ _ ?_
    (nodesFitB_mono_left _ _ _ _ _ ?_ _ _ _ _ h)
  · intro _ _ _ _ _ _ _ _ hq
    exact hq.1
  · intro _ _ _ _ hq
    exact hq.1

end Generic

section RouteAt

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

attribute [local instance] Classical.propDecidable

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂" => routeTD X (routeTyping X)
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
local notation "𝐩" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "𝐡𝐩" => routeReaders_pos X (routeML X)
local notation "𝐓𝐏" => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (routeTableSide X).NT.listOne
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo
local notation "𝐮𝐧" => routeUntyped X (routeTyping X)
local notation "𝐡𝐜𝐔" => routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜
local notation "𝐡𝐫₀" => routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)
local notation "XE" => datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))
  (routeRail X) (routeTableSide X).table
local notation "TT" => routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀
local notation "𝐃ᵢ" => routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
    (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
    x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)
local notation "𝐏𝐟" => routeFamPf X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)
local notation "𝐜𝐟" => routeFamCf X 𝐩 𝐡𝐩 (routeEnvS X d Cp finite)
local notation "𝐦𝐤𝐟" => routeFamMk X 𝐩
local notation "𝐓𝐦𝐟" => routeFamTm X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)
local notation "𝐖𝐬𝐟" => routeFamWs X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
local notation "𝐖𝐨𝐟" => routeFamWo X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)
local notation "𝐰𝐩𝐟" => routeFamWp X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)
local notation "𝐃₀𝐟" => routeFamD₀ X 𝐩 𝐡𝐩
local notation "𝐂𝐑" ξ:max => cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (𝐩 ξ)) 𝐡𝐩 (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
  (respellState (𝐩 ξ)) 𝐓𝐏 (routeEnvSs X d Cp finite ξ) (routeEnvRd X d Cp finite ξ)
local notation "𝐑𝐃" Y:max => RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => ((𝐂).datum (𝐟)
    (𝐜)).LiftNatural (routeTD_laws X (routeTyping X)) (routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)).dim (routeLiftedU
    (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)).σ ((routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)).passage (routeTD_laws X
    (routeTyping X))) (routeMat (𝐂₀) (𝐟) (𝐜)) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU (𝐂)
    (𝐟) (𝐜) (routePerm X) (𝐂₀)) (datumExpansionAt (R := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj
    := 𝐜)) (routeRail X) ((routeTableSide X).table)) (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) Y
local notation "𝐎𝐄" Y:max => routeBaseOr X (𝐏𝐟 x) (𝐜𝐟 x) (𝐓𝐦𝐟 x) (𝐖𝐨𝐟 x) (fun l => ET.leafFlagP.run l) Y
local notation "𝐈𝐄" Y:max => routeBaseIr X (𝐏𝐟 x) (𝐜𝐟 x) (routeFamInputMerged X (𝐩 x) 𝐡𝐩 (𝐂𝐑 x) (routeEnvS X d Cp
    finite x)) Y
local notation "𝐐𝐄" Y:max => routeQtS (R₀ := (𝐂₀).datum (𝐟) (𝐜)) (routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀))
    (routeReaders X) (𝔞) (typedDecoProgram (routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)) (datumExpansionAt (R :=
    (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide
    X).table)).letterOf (𝐭𝐥) (𝐏𝐟 x)) (rwDT (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀) (routeTwist X (routeTyping X)) (𝔞)
    (routeReaders X) (𝐡𝐫₀) (textLabelCode (routeTDatum X)) (datumExpansionAt (R := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo
    (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide X).table)) (𝐥𝐨𝐓) (𝐮𝐧) (𝐡𝐜𝐔)
    (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐃₀𝐟 x) Y) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))
    (routeRail X) ((routeTableSide X).table) (eraseDecorated (𝐏𝐟 x)) ((routeTable X (routeTyping X)).transportLabel)
    (readerCount_le_textLabelCount (routeTDatum X)) (textLabelCode (routeTDatum X)) (routeTwist X (routeTyping X))
    (𝐥𝐨𝐓) (𝐭𝐥) (routeReaders_le_textLabelCount X) (𝐰𝐩𝐟 x) (laws := (routeTD_laws X (routeTyping X))) (mat := routeMat
    (𝐂₀) (𝐟) (𝐜)) (𝐎𝐄 Y) (𝐈𝐄 Y) (routeStripOracle (𝐃ᵢ) (eraseDecorated (𝐏𝐟 x)) ((routeTable X (routeTyping
    X)).transportLabel) (typedDecoProgram (routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)) (datumExpansionAt (R :=
    (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide
    X).table)).letterOf (𝐭𝐥) (𝐏𝐟 x)) (rwDT (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀) (routeTwist X (routeTyping X)) (𝔞)
    (routeReaders X) (𝐡𝐫₀) (textLabelCode (routeTDatum X)) (datumExpansionAt (R := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo
    (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide X).table)) (𝐥𝐨𝐓) (𝐮𝐧) (𝐡𝐜𝐔)
    (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐃₀𝐟 x) Y) (𝐎𝐄 Y))

attribute [local irreducible] routeFamPf routeFamCf CExpr.AddrsIn CExpr.PortsMoved
  SymPlGH.Complexity.Structured.Program.restrictInput SymPlGH.Record.fieldedCheckerboardReplayProgram

/-- **The conditions of the walk from the root at the oracles of the base of an entry of the route**
(Lemmas 14.36 and 14.37; `routeRootFit_of` at the final states of the replay of the design of the route, the leaf
flags of the tables of the environment `ET`): at a tuple of codes of the domain at an input, the condition of the
walk with the strip oracle values at the oracle of the base (`routeBaseOr`) and its input oracle (`routeBaseIr`)
holds at every node of the text, outside the island cores without strip coupons. -/
theorem routeEntry_rootFit (ET : RouteEnvTables X) (x : Input D) (Y : List (Fin (textLabelCount (routeTDatum X))))
    (hY : 𝐑𝐃 Y) :
    NodesFitB (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (isIslandC (coreCloseL (routeIslandKinds X)))
      (fun t y off ρ => (𝐐𝐄 Y) t y off ρ ∧ isStripT (𝐃ᵢ).stripL ((routeTable X (routeTyping X)).transportLabel) t =
        false) (𝐐𝐄 Y) (𝐜𝐟 x) Y 0 1 :=

  routeRootFit_of X (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos := routeReaders_pos X
    (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
    X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
    X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd X d Cp finite)
    (S := routeEnvS X d Cp finite) (hrd := readerCount_le_textLabelCount (routeTDatum X)) (hrL :=
    routeReaders_le_textLabelCount X) (M := routeML X) (closeL := coreCloseL (routeIslandKinds X)) (leafFlag := fun l
    => ET.leafFlagP.run l) (trLabel := (routeTable X (routeTyping X)).transportLabel) (Dᵢ := routeIslandCReplayOld X
    (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
    finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X
    d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l => decide (l ≠ (routeTable X (routeTyping
    X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose) (psf := fun x => (routeEnv_closed
    X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)
    (hst := routeFamStates_env X d Cp finite) (hroot := routeOpen_hroot X (st := (fun x => respellState
    ((routeDesignAt X d Cp finite).replay.run x).1)) (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1))
    (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
    (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
    X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd X d Cp finite)
    (S := routeEnvS X d Cp finite) (hrd := readerCount_le_textLabelCount (routeTDatum X)) (hrL :=
    routeReaders_le_textLabelCount X) (M := routeML X) (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X
    d Cp finite x).choose) (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x =>
    (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X)))
    (hst := routeFamStates_env X d Cp finite) (hc := routeEnv_hc X d Cp finite) (htm := routeWitnessOpen_htm X (fun x
    => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
    letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
    (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
    (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
    finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
    x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (hsplit :=
    routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML
    X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
    routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
    X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
    (routeFamStates_env X d Cp finite)) (hlifts := routeWitnessOpen_hlifts X (fun x => ((routeDesignAt X d Cp
    finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
    (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
    X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
    finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
    x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
    finite x).choose_spec.choose_spec)) (Xf := fun _ => routeExtraction X) (hshapes := route_shapes_at X d Cp finite)
    (hcapR := fun ξ _ _ r _ => routeCapsRead X ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ =>
    routeInputUnitG X _ (routeFinal_terminal X d Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d
    Cp finite ξ) (routeFinal_ownerLabels X d Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc :=
    routeWitnessOpen_hanc)
    (hfree := fun {_} hT typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp :=
    stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
    (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (RouteCurTD X) (routeM₀ X)) (Q := RouteTransportQ X)
    (natural := natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M =>
    routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X (routeTyping
    X)) (routeM₀_mem X) x hx M))) (hO := routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run
    x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
    (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
    X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS
    X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
    (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
    x).choose_spec.choose_spec)) (hQs := routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run
    x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
    (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
    X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS
    X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
    (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
    x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
    (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
    Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite))
    (routeIslandCReplayOld_stripL X)) (hcore := fun ξ => by
      unfold routeFamCf
      exact routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite
    ξ) (route_shapes_at X d Cp finite ξ) _ _) (hsc := fun _ h => routeStripL_ne_transport X h) x Y hY


end RouteAt

end SymPlGH.Record.Direct
