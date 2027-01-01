module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveLeafLinks

/-!
# The tables of the private expression at the kit carry their turn slots (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

The leaf entries of the island table of `D⁺` at the kit have the links of a leaf and are compatible on the diagonal
(`plusIslandTableI_leaf_linksCompat`), so the tables of the private expression pass their letters and carry their turn
slots (`privTablesPassL_kit`) when the leaf tables of the expression are on the words of the leaves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))

variable {X B V}

set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (𝐑) (𝐱)) ((plusCore X (𝐑) (𝐱)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X B V)
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))

/-- **The tables of the private expression at the kit pass their letters and carry their turn slots**
(`TablesPassL`), when the leaf tables of the expression are on the words of the leaves. -/
theorem privTablesPassL_kit (rail : Letter → Bool) (ws : WordProgram) {d : ℕ}
    (cr : Fin (plusRD X (𝐑) (𝐱)).signature.coupons → Bool) (c : CExpr (plusRD X (𝐑) (𝐱)).signature)
    {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws c = some (E, ps))
    (hLN : LeafNodesAt (coreLeafL (𝐤)) (plusIslandI_Zs X B) ws c) :
    TablesPassL (𝐗) ws (𝐜𝐮) (privTabC X (𝐑) (𝐱) rail (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws (d
        := d))
      (privTabF X (𝐑) (𝐱) rail (plusIslandTableI X B V) ws) (privPasses X (𝐑) (coreLeafL (𝐤)) ws)
      (privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws) c :=
  privTablesPassL rail ws (carriesT := plusCarriesT X (𝐑) (𝐱) cr (plusSmT X (𝐑) (𝐱)))
    (fun l _ _ _ hlf he hZ hU ρ => by
      obtain ⟨sh, hsh⟩ := exists_dl_of_coreLeafL hlf
      exact plusIslandTableI_leaf_linksCompat X B V cr hsh he ρ hU hZ) c hE (leafNodes_facts rail ws c hE hLN)

end Kit

end SymPlGH.Paper.Section14Record
