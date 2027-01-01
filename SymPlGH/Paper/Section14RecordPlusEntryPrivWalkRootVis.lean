module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootPortsKit
public import SymPlGH.Paper.Section14RecordPlusEntryLive
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenLeaf

/-!
# The reached leaves of the private walk of an entry of `D⁺` at the kit (Section 14.10; Lemma 14.37)

At the kit, every leaf of the evaluator reached by the walk of the private expression keeps the selected parts at the
lifts and has port words of line letters (`privRoot_hvis`, the field `hvis` of the root data), with no occurrence
carrying positions: the island-aware condition of the occurrences, the island cores of the enlarged form with decoder
legs on the colours and the boundary words outside the island cores lines off the colours (`kit_portsCoresC`); the
coupons carrying positions keep them off the colours, the typed entries of the island table of `D⁺` keep the selected
parts (`plusIslandI_keeps`), and so do the read cups (`routeWalk_hleafS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B) (K : RecordKit)

set_option hygiene false in
local notation "𝐂𝐚𝐭" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐄𝐯" => kitEvalData X B V
set_option hygiene false in
local notation "𝐑" => routeTyping X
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
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X B V)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
  ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)
set_option hygiene false in
local notation "𝐦𝐚𝐭𝐞" => tablePerm_dual D DL DR C X.fixed X.finite

/-- **Every leaf reached by the private walk of an entry of `D⁺` at the kit keeps the selected parts at the lifts
and has port words of line letters** (the field `hvis` of the root data,
Lemma 14.37), on a program extending the program of the evaluation of a covered record with old flattened words, no
occurrence carrying positions, when the occurrences of the evaluation expression have the island-aware condition. -/
theorem privRoot_hvis (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws : WordProgram) (hws : ∃ m, ws = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    (hOI : CExpr.OccReadOI (fun _ => false) (isIslandC (coreCloseL 𝐤))
      (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2) :
    ∀ g, RouteWalkNode (fun _ => false) (isIslandC (coreCloseL 𝐤))
        (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2 g →
      IsEvalLeaf (fun _ => false) (isIslandC (coreCloseL 𝐤)) g →
      ∀ {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {qs : List ℕ}, CExpr.expandVars 𝐗 ws g = some (E, qs) →
        (CExpr.OccReadOI (fun _ => false) (isIslandC (coreCloseL 𝐤)) g →
          (𝐓𝐋𝐔).KeepsSelL (fun a => (plusRD X 𝐑 𝐱).readerCount a) (𝐡𝐫𝐝) (plusCouponOutLS X 𝐑 𝐱)
            (plusTD_laws X 𝐑 𝐱) (routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜) (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱) E.2.2) ∧
          (∀ a ∈ E.1, ∀ l, (plusML X 𝐑 𝐱).isLine ((𝐓𝐋𝐔).lo l a)) ∧
            ∀ a ∈ E.2.1, ∀ l, (plusML X 𝐑 𝐱).isLine ((𝐓𝐋𝐔).lo l a) := by
  intro g hg hev E qs hE
  obtain ⟨hports, hcores⟩ := kit_portsCoresC X B V K 𝐗 rfl r hcov hold hin sel starts ws hws
  have h := routeWalk_hleafS (T := 𝐓𝐋𝐔) (sm := plusSm X 𝐑 𝐱) (smT := plusSmT X 𝐑 𝐱) (hsm := plusSmT_lo X 𝐑 𝐱)
    (I := plusTypedImage X 𝐑 𝐱) (M := plusML X 𝐑 𝐱) (hreaders := 𝐡𝐫𝐝) (A := plusTwist X 𝐑 𝐱)
    (act := plusAct X 𝐑 𝐱) (couponOutT := plusCouponOutS X 𝐑 𝐱) (couponOutL := plusCouponOutLS X 𝐑 𝐱)
    (closeL := coreCloseL 𝐤) (localL := coreLocalL 𝐤) (stripL := coreStripL 𝐤) (leafL := coreLeafL 𝐤)
    (hA1 := plusTwist_unit X 𝐑 𝐱) (hact := fun g => copySlotConj_one _ _ g) (hA := plusTwist_laws X 𝐑 𝐱)
    (hT := plusTwistsLetters X 𝐑 𝐱) (hR := plusTwistsReaders X 𝐑 𝐱) (hco := plusCouponOutLS_spec X 𝐑 𝐱)
    (couponLettersL := plusCouponOutLS_letters X 𝐑 𝐱) (couponSelS := plusCouponSel X 𝐑 𝐱)
    (hXU := plusIslandI_untwistedAll X B V) (hXK := plusIslandI_keeps X B V)
    (hcupK := fun W e he => by
      have he' : some (readCup (plusLo X 𝐑 𝐱) (letterCupOf (R := plusRD X 𝐑 𝐱) (plusLo X 𝐑 𝐱)
          ((plusCore X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜))) W) = some e := he
      obtain rfl := Option.some.inj he'
      exact ⟨plusCupU X 𝐑 𝐱 W, fun ρ => LiftedLetters.keepsSelS_typedReadCup (R₀ := plusRD X 𝐑 𝐱)
        (plusTypedImage X 𝐑 𝐱) (plusTD_laws X 𝐑 𝐱) (lo_routeTypedLetter (plusTD X 𝐑 𝐱) 𝐟 𝐜 (routePerm X) (plusCore X 𝐑 𝐱))
        (routeLifted_σ_lo_dual (plusTD X 𝐑 𝐱) 𝐟 𝐜 (routePerm X) (plusCore X 𝐑 𝐱) (𝐦𝐚𝐭𝐞))
        (routeTypedLetter_dual (plusTD X 𝐑 𝐱) 𝐟 𝐜 (routePerm X) (plusCore X 𝐑 𝐱) (𝐦𝐚𝐭𝐞))
        ((plusCore X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) ((plusTD X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜))
        (plusHcupT X 𝐑 𝐱) (plusSmT X 𝐑 𝐱) (plusCouponOutS_letters X 𝐑 𝐱) W ρ (plusCupU X 𝐑 𝐱 W)⟩)
    (hk := plusCouponFlowLS X 𝐑 𝐱) (hOI := hOI) (hS := fun _ _ h => absurd h Bool.false_ne_true)
    (hcores := hcores) (hports := hports) g hg hev hE
  exact ⟨fun _ => h.1, h.2⟩

end SymPlGH.Paper.Section14Record
