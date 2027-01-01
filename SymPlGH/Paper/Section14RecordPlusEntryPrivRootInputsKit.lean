module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootLiveKit
public import SymPlGH.Paper.Section14RecordPlusEntryLiveChainsShareMasked
public import SymPlGH.Paper.Section14RecordPlusEntryFlowInputsMasked
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootGate
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveLeavesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTabOrigKit

/-!
# The inputs of the root of a private entry of `D⁺` at the kit (Section 14.10, Lemma 14.46;
Lemma 14.37)

At a closed expansion of the private expression of the kit with its leaf tables on the words of the leaves, the
tables pass their letters, carry their turn slots and have their values (`privTablesPassL_kit`,
`privTablesValL_kit`), its caps read their slots or have summed letters only, and its crossings pass unsummed letters.
So every compatible turn tuple is the turn tuple of a family of chains with share steps with unsummed starts, and
inside the gate of the carried positions (`ZStarCL`) the turn tuple of the oracle, when it is that turn tuple, is
compatible with the text tuple (`privRoot_hcomp`). A compatible reading carries the given inputs into its transports
(`privRoot_hinp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝐑" => routeTyping X


variable (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X B V)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐜𝐚" => letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
  ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)

variable {d : ℕ} (code : (plusTDatum X 𝐑 𝐱).Perms ↪ Fin d) (hr : ∀ a, (plusRD X 𝐑 𝐱).readerCount a ≤ d)
  (ws : WordProgram)


set_option hygiene false in
local notation "𝐓𝐂" => privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws (d := d)
set_option hygiene false in
local notation "𝐓𝐅" => privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) ws (d := d)
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐈𝐏" => EvenProg.inPC (𝐓𝐋𝐔) (𝐗) ws
set_option hygiene false in
local notation "𝐎𝐏" => EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws

/-- **Inside the gate of the carried positions the turn tuple of the oracle is compatible at the root of a private
entry of the kit**: at a closed expansion of the private expression of the kit with its
leaf tables on the words of the leaves, at a text tuple in range, when the oracle turn tuple `t₀` is the turn tuple of
a family of chains with share steps of the turn coordinates with unsummed starts and some turn tuple is compatible
with the text tuple, `t₀` is compatible with it. -/
theorem privRoot_hcomp {c : CExpr (plusRD X 𝐑 𝐱).signature} {e : OExpr (plusRD X 𝐑 𝐱).signature [] []}
    {ps : List ℕ} (h : CExpr.expandVars (𝐗) ws c = some (⟨[], [], e⟩, ps))
    (hLN : LeafNodesAt (coreLeafL (𝐤)) (plusIslandI_Zs X B) ws c)
    (Ch : ℕ → ℕ × List (Option FlowStep × Bool)) (hCh : ChainsOKS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) c Ch)
    (hvar : StartsUnsummedS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) c Ch) (y : List (Fin d)) (hy : ReadsRange c y)
    (t₀ : List (Fin d)) (hO : t₀ = flowTurnsS (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) 1 c Ch y)
    (hZ : (𝐓𝐋𝐔).ZStarCL (𝐡𝐫𝐝) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱) (fun _ => false) (𝐓𝐂) (𝐓𝐅)
      1 c y) :
    (𝐓𝐋𝐔).StrandCompatibleCL (𝐡𝐫𝐝) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱) (fun _ => false) (𝐓𝐂)
      (𝐓𝐅) 1 c y t₀ [] := by
  have hP := privTablesPassL_kit (routeRail X) ws (d := d) (fun _ => false) c h hLN
  have hV := privTablesValL_kit (routeRail X) ws (d := d) c h hP
  have hin : inLettersC (𝐗) ws c = [] := (EvenProg.inLettersC_spec (𝐗) ws c h).symm
  have hout : outLettersC (𝐗) ws c = [] := (outLettersC_spec (𝐗) ws c h).symm
  exact compat_turns_of_zstar _ t₀ 1 c y hO hZ fun t hl hc =>
    eq_flowTurnsS_of_compatibleSm (plusCouponOutLS_letters X 𝐑 𝐱) (plusSm_dual X 𝐑 𝐱) c
      (letTyped_of_expandVars (𝐗) ws c h) hV hP (privCapsReadSm X 𝐑 𝐱 (plusIslandTableI X B V) ws c)
      (privCrossMask_kit (routeRail X) ws c h) hin hout 1 Ch hCh hvar y t hy hl hc

/-- **A compatible reading of the root of a private entry of the kit carries the given inputs into its transports**
(Lemma 14.46): `flowInputsL_root_of_compatT` at the tables of the private expression of the
kit, when the given inputs have at every transport node the letters of its source and the positions at the letters of
the expression there. -/
theorem privRoot_hinp {c : CExpr (plusRD X 𝐑 𝐱).signature} {e : OExpr (plusRD X 𝐑 𝐱).signature [] []}
    {ps : List ℕ} (h : CExpr.expandVars (𝐗) ws c = some (⟨[], [], e⟩, ps))
    (hLN : LeafNodesAt (coreLeafL (𝐤)) (plusIslandI_Zs X B) ws c) (trLabel : ℕ)
    (inp : ℕ → TSel (fun a => (plusRD X 𝐑 𝐱).readerCount a)) (y t : List (Fin d)) (hR : ReadsRange c y)
    (ht : t.length = nTurns (𝐗) ws (𝐜𝐮) c)
    (hc : (𝐓𝐋𝐔).StrandCompatibleCL (𝐡𝐫𝐝) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱) (fun _ => false)
      (𝐓𝐂) (𝐓𝐅) 1 c y t [])
    (hI : ∀ u o l s t', (u, o, CExpr.table l s t') ∈ wordNodesFrom c 0 0 → l = trLabel →
      TSel.letters (inp u) = (portWordAt ws s).map (𝐗).letterOf ∧
        ∀ k < (portWordAt ws s).length, ((o, k), (inp u).pos k) ∈
          letterVals (𝐓𝐋𝐔) (𝐡𝐫𝐝) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱) (𝐓𝐅) 1 c 0 0 0 y t []) :
    (𝐓𝐋𝐔).FlowInputsL (𝐡𝐫𝐝) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱) (fun _ => false) (𝐓𝐅) trLabel
      inp 1 c y t 0 [] := by
  have hP := privTablesPassL_kit (routeRail X) ws (d := d) (fun _ => false) c h hLN
  have hV := privTablesValL_kit (routeRail X) ws (d := d) c h hP
  have hin : inLen ws c = 0 := by
    rw [← length_inLettersC (𝐗) ws c, ← EvenProg.inLettersC_spec (𝐗) ws c h]
    rfl
  exact flowInputsL_root_of_compatT (plusCouponOutLS_letters X 𝐑 𝐱) trLabel inp c
    (letTyped_of_expandVars (𝐗) ws c h) hV hP 1 y t hin hR ht hc hI

end SymPlGH.Paper.Section14Record
