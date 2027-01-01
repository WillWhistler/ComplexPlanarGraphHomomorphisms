module

public import SymPlGH.Paper.Section14PlusKeyVar4
public import SymPlGH.Paper.Section14PlusRotFillBlocks

/-!
# The reader variables of a second text, with the filling of the key program (Lemma 14.54, proof of Lemma 14.36)

When all keyed reader lifts agree no copy condition is needed (`keyReaderCopy4_of_equal`), and the fixed filling of
the key program supplies the blocks at the variables without keys, so no decoding hypothesis on the second text is
needed (`keyBridgeL_readerCodes4_fill`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

section Plus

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

/-- The codes of the labels of the expansion. -/
local notation "𝐂𝐨" => Fin (textLabelCount (plusTDatum X R ex))

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
  {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}
  {keysT keysD : List PlusVarKey}

local notation "𝐃" => plusTDatum X R ex
local notation "𝐬𝐥" => Fin (𝐃).slotWidth
variable {op : 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥} {words : List GroupWordNode}

local notation "𝐥𝐃" v => coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get v)
local notation "𝐥𝐓" v => coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v)
local notation "𝛕" v "," v' => plusTau X R ex ((𝐥𝐃 v)⁻¹ * (𝐥𝐓 v'))

local notation "𝐈" => plusInv (le_refl _) (plusX X R ex) wsT hT words
local notation "𝐁" => keyBridgeL hT hD keysT keysD (fun _ => plusFillTuple hD c₀ s₀) ok

/-- If all keyed reader lifts agree, no copy compatibility is required. -/
theorem keyReaderCopy4_of_equal
    (h : ∀ v v' (a : Fin (𝐃).letters), keyVarMap (psT := psT) keysT keysD v = some v' →
      (𝐓𝐋𝐔).kindAt 1 ED (psD.get v) = .reader a → (𝐥𝐃 v) = (𝐥𝐓 v')) :
    KeyReaderCopy4 hT hD keysT keysD op :=
  fun v v' a _ hv ha _ hne => False.elim (hne (h v v' a hv ha))

set_option maxHeartbeats 1500000 in
/-- The fixed filling from the key program always supplies blocks at unkeyed variables,
so no decoding premise on the second text is needed. -/
theorem keyBridgeL_readerCodes4_fill (c₀ : Fin psD.length → Option 𝐂𝐨) (s₀ : 𝐬𝐥)
    (ok : plusTextTupleOf hT → Prop)
    (hpair : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' →
      (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']? ∨ ReaderPairOK hT hD keysT keysD v v')
    (hcopy : KeyReaderCopy4 hT hD keysT keysD op) (hmal : IsMalTsev op)
    (hfam : PlusFamilyOp X R ex (le_refl _) op) {z₁ z₂ z₃ : plusTextTupleOf hT}
    (h₁ : (𝐈) z₁) (h₂ : (𝐈) z₂) (h₃ : (𝐈) z₃) (v : Fin psD.length)
    (a : Fin (𝐃).letters) (ha : (𝐓𝐋𝐔).kindAt 1 ED (psD.get v) = .reader a) :
    ReaderCodes4 (𝐃) op a (plusCodes wsD hD ((𝐁).tuple z₁) v).val (plusCodes wsD hD ((𝐁).tuple z₂) v).val
      (plusCodes wsD hD ((𝐁).tuple z₃) v).val (plusCodes wsD hD ((𝐁).tuple (combineTuple op z₁ z₂ z₃)) v).val := by
  refine keyBridgeL_readerCodes4 (plusFillTuple hD c₀ s₀) ok hpair ?_ hcopy hmal hfam h₁ h₂ h₃ v a ha
  have hlab : (𝐁).LabMaps := keyBridgeL_labMaps _ _ hpair (fun _ _ _ u _ => plusFillTuple_blocks hD c₀ s₀ u)
  intro u hu
  obtain ⟨cz, hcz⟩ := plusLab_isSome wsT hT words hu
  obtain ⟨cz', hcz', -⟩ := hlab u cz hcz
  exact Option.isSome_iff_exists.mpr ⟨cz', hcz'⟩

end Plus


end SymPlGH.Paper.Section14Record
