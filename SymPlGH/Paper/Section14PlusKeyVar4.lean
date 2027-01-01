module

public import SymPlGH.Paper.Section14PlusVarCodes4
public import SymPlGH.Paper.Section14PlusTextDiscHrel

/-!
# The reader variables of a second text preserve the operation (Lemma 14.54, proof of Lemma 14.36)

Only the copy permutation on the source sort of a reader whose lift changes must preserve the graph of the operation
(`KeyReaderCopy4`); then, on the invariant domain of the first text, the reader variables of the second text preserve
the operation, the positions without keys being filled by a constant (`keyBridgeL_readerCodes4`).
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

/-- Only the copy permutation on the source sort of a reader whose lift changes
has to preserve the graph of the operation. -/
def KeyReaderCopy4
    (_hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT))
    (_hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD))
    (keysT keysD : List PlusVarKey) (op : 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥) : Prop :=
  ∀ (v : Fin psD.length) (v' : Fin psT.length) (a a' : Fin (𝐃).letters),
    keyVarMap (psT := psT) keysT keysD v = some v' →
    (𝐓𝐋𝐔).kindAt 1 ED (psD.get v) = .reader a →
    (𝐓𝐋𝐔).kindAt 1 ET (psT.get v') = .reader a' →
    (𝐥𝐃 v) ≠ (𝐥𝐓 v') →
    ∀ i₁ i₂ i₃ i : Fin ((𝐃).slots ((𝐃).letterSort a')),
      (𝐃).globalSlot ⟨(𝐃).letterSort a',i⟩ = op ((𝐃).globalSlot ⟨(𝐃).letterSort a',i₁⟩) ((𝐃).globalSlot ⟨(𝐃).letterSort a',i₂⟩) ((𝐃).globalSlot ⟨(𝐃).letterSort a',i₃⟩) →
      (𝐃).globalSlot ((𝛕 v,v') ⟨(𝐃).letterSort a',i⟩) = op ((𝐃).globalSlot ((𝛕 v,v') ⟨(𝐃).letterSort a',i₁⟩))
        ((𝐃).globalSlot ((𝛕 v,v') ⟨(𝐃).letterSort a',i₂⟩)) ((𝐃).globalSlot ((𝛕 v,v') ⟨(𝐃).letterSort a',i₃⟩))

local notation "𝐈" => plusInv (le_refl _) (plusX X R ex) wsT hT words
local notation "𝐁" => keyBridgeL hT hD keysT keysD (fun _ => F) ok

set_option maxHeartbeats 3000000 in
/-- On the first text's invariant domain the reader variables of the second text
preserve the operation, with a constant filling for the positions without keys. -/
theorem keyBridgeL_readerCodes4 (F : plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop)
    (hpair : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' →
      (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']? ∨ ReaderPairOK hT hD keysT keysD v v')
    (hlab : ∀ u, (𝐈) u → (plusLab wsD hD ((𝐁).tuple u)).isSome)
    (hcopy : KeyReaderCopy4 hT hD keysT keysD op) (hmal : IsMalTsev op)
    (hfam : PlusFamilyOp X R ex (le_refl _) op) {z₁ z₂ z₃ : plusTextTupleOf hT}
    (h₁ : (𝐈) z₁) (h₂ : (𝐈) z₂) (h₃ : (𝐈) z₃) (v : Fin psD.length)
    (a : Fin (𝐃).letters) (ha : (𝐓𝐋𝐔).kindAt 1 ED (psD.get v) = .reader a) :
    ReaderCodes4 (𝐃) op a (plusCodes wsD hD ((𝐁).tuple z₁) v).val (plusCodes wsD hD ((𝐁).tuple z₂) v).val
      (plusCodes wsD hD ((𝐁).tuple z₃) v).val (plusCodes wsD hD ((𝐁).tuple (combineTuple op z₁ z₂ z₃)) v).val := by
  let z := combineTuple op z₁ z₂ z₃
  have hz : (𝐈) z := plusInv_combine wsT hT hmal hfam words h₁ h₂ h₃
  have hn (u : plusTextTupleOf hT) (hu : (𝐈) u) :
      PlusNames wsD hD ((𝐁).tuple u) (plusCodes wsD hD ((𝐁).tuple u)) := by
    obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp (hlab u hu)
    unfold plusCodes
    rw [hℓ]
    exact (plusLab_eq_some_iff wsD hD _ _).mp hℓ
  refine readerCodes4_of_plusNames (hn _ h₁) (hn _ h₂) (hn _ h₃) (hn _ hz) ha (fun i => ?_)
  cases hv : keyVarMap (psT := psT) keysT keysD v with
  | none =>
    have he (u : plusTextTupleOf hT) : (𝐁).tuple u (finSigmaFinEquiv ⟨v,i⟩) = F (finSigmaFinEquiv ⟨v,i⟩) :=
      PlusTextBridge.keyBridge_tuple_blocks_none u hv i
    rw [he, he, he, he]
    exact (malTsev_idem hmal _).symm
  | some v' =>
    have hp := hpair v v' hv
    obtain ⟨hc, a', ha'⟩ := reader_pair_source4 ha hp
    have hw := plusVarWidth_of_pair hp
    let j := Fin.cast hw i
    let u : Fin (plusTextArityOf hT) := finSigmaFinEquiv ⟨v',j⟩
    let π := (Fintype.equivFin (Σ s, Fin ((𝐃).slots s))).permCongr (𝛕 v,v')
    have he (t : plusTextTupleOf hT) : (𝐁).tuple t (finSigmaFinEquiv ⟨v,i⟩) = π (t u) := by
      have he' : (𝐁).tuple t (finSigmaFinEquiv ⟨v,i⟩) =
          keySlotPerm hT hD keysT keysD (finSigmaFinEquiv ⟨v,i⟩) (t u) :=
        PlusTextBridge.keyBridge_tuple_blocks t hv hw i
      rw [keySlotPerm_of_reader hv hc i] at he'
      exact he'
    rw [he, he, he, he]
    by_cases hEq : (𝐥𝐃 v) = (𝐥𝐓 v')
    · have heq : π = 1 := by
        unfold π
        rw [hEq, inv_mul_cancel, (plusSlotTwist X R ex).one]
        ext1 y
        rw [Equiv.permCongr_apply, Equiv.Perm.one_apply, Equiv.apply_symm_apply]
        rfl
      rw [heq]
      rfl
    obtain ⟨i₁, -, e₁⟩ := plusCode_reader_position (plusCodes_names h₁) ha' j
    obtain ⟨i₂, -, e₂⟩ := plusCode_reader_position (plusCodes_names h₂) ha' j
    obtain ⟨i₃, -, e₃⟩ := plusCode_reader_position (plusCodes_names h₃) ha' j
    obtain ⟨i₀, -, e₀⟩ := plusCode_reader_position (plusCodes_names hz) ha' j
    have hor : z u = op (z₁ u) (z₂ u) (z₃ u) := rfl
    unfold u at hor ⊢
    rw [e₀, e₁, e₂, e₃] at hor ⊢
    have hgraph := hcopy v v' a a' hv ha ha' hEq _ _ _ _ hor
    unfold π RecordDatum.globalSlot
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact hgraph

end Plus


end SymPlGH.Paper.Section14Record
