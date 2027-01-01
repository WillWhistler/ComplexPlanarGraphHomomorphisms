module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarNode

/-! # The root label producer for a rotation at the actual node keys -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

section Root

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
attribute [local instance] Classical.propDecidable


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The keys of the expansion of the record. -/
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r

/-- The keys of the disc of the node `root` of the family with the seams. -/
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) r.rootNode

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
  (plusTD_laws X (routeTyping X) (concExtra X))


local notation "𝐊𝐒" => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
local notation "𝐅" Δ:arg => flatten (concreteCat X) r.program (Disc.term (plusKinds (concreteCat X) r.program) Δ)


local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐥" => Record.discLeg (concreteCat X) 𝐊 r
local notation "𝐤𝐩" => Record.keyPartsAt (concreteCat X) 𝐊 cands r 𝐊𝐒
local notation "𝐏" => plusDataKit X (routeBlocks X) (routeBanks X)
local notation "𝐝" => rotDisc' (concreteCat X) r.program oR oL ss c₁ c₂ dJ
local notation "𝐌" => 𝐅 (rotMidDisc (concreteCat X) r.program oR oL ss (rotPorts (concreteCat X) r.program c₁) dJ)

set_option maxHeartbeats 2000000 in
theorem rotTopLabels_root_keys (cands : Bool → List Letter) {r : Record} (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands r.rootNode)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (hfill : ∀ (z : plusTextTupleOf t.hE) (v : Fin tD.ps.length) (i j : ℕ),
      𝐤𝐃[v.val]? = some (.rot i j none) →
        (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
            ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1) =
          some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v))
    (z : plusTextTupleOf t.hE)
    (cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
    (hn : PlusNames (runWs X Cp r) tD.hE ((keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃 fill ok).tuple z) cz')
    {i tR tL j k : ℕ} {dJ : Disc Letter (Section14Composite.Piece 𝐏)}
    {oR oL : Option (Section14Composite.RotSide 𝐏)}
    {ss : List (Option (Section14Composite.RotSide 𝐏) × Option (Section14Composite.RotSide 𝐏))}
    {c₁ c₂ : List Item}
    (he : r.exprs[i]? = some (.rotMap tR tL j k)) (hj : j < i)
    (hJ : (Record.partsAt' (concreteCat X) 𝐥 cands 𝐊 r j).disc = some dJ)
    (hΔ : (Record.partsAt' (concreteCat X) 𝐥 cands 𝐊 r i).disc = some 𝐝)
    (w : ℕ) (hks : KeysAt 𝐤𝐃 w (𝐤𝐩 i).disc) :
    RotTopLabels (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) 𝐌.varKinds
      (List.ofFn cz') w (nVars 𝐌 - nVars (𝐅 dJ)) := by
  have hF := discRotNone_root' (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) cands r.rootNode tD.Δ hroot
  have hlen : tD.ps.length = (plusVarLeaves (flatten (concreteCat X) r.program
      (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length := by
    rw [plusVarCount_expandVars _ _ _ tD.hE]
    exact plusVarCount_eq_length _
  have hN : 𝐤𝐃.length ≤ tD.ps.length := by rw [hF.length_eq, hlen]
  exact rotTopLabels_at_keys (Cat := concreteCat X) (K := 𝐊) (r := r) (cands := cands)
    (oR := oR) (oL := oL) (ss := ss) (c₁ := c₁) (c₂ := c₂) (dJ := dJ)
    he hj hJ hΔ cz' hN
    (fun v i' j' hv => rotOne_tuple cands r.rootNode t tD fill ok hfill z v i' j' hv cz' hn) w hks


end Root

end SymPlGH.Paper.Section14Record
