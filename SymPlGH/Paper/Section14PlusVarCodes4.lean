module

public import SymPlGH.Paper.Section14PlusTextDiscLiftsE2
public import SymPlGH.Paper.Section14PlusReaderCodes4

/-!
# The reader codes of four tuples of a text (Lemma 14.54, proof of Lemma 14.36)

Every position in a reader block names the same global slot (`plusCode_reader_position`), so the four reader codes of
a text respect the operation when their four tuples combine on the reader block (`readerCodes4_of_plusNames`,
`reader_pair_source4`).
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
variable {op : 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥}

set_option maxHeartbeats 1000000 in
/-- Every position in a reader block names the same global slot. -/
theorem plusCode_reader_position {z : plusTextTupleOf hD} (hz : PlusNames wsD hD z (plusCodes wsD hD z))
    {v : Fin psD.length} {a : Fin (𝐃).letters} (ha : (𝐓𝐋𝐔).kindAt 1 ED (psD.get v) = .reader a)
    (i : Fin (plusVarWidth hD v)) :
    ∃ j : Fin ((𝐃).readerCount a), (plusCodes wsD hD z v).val = j.val ∧
      z (finSigmaFinEquiv ⟨v, i⟩) = (𝐃).globalSlot ⟨(𝐃).letterSort a, (𝐃).readerSlot a j⟩ := by
  have hσ := ((𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt 1 ED _).trans ((plusText_liftKindAt_select hD v).trans ha)
  obtain ⟨h, hp⟩ := (plusAtom_reader hσ (plusCodes wsD hD z v) _).mp (hz v)
  exact ⟨⟨_, h⟩, rfl, hp i⟩

set_option maxHeartbeats 1000000 in
/-- The four reader codes of a text respect the operation if their four tuples combine on the reader block. -/
theorem readerCodes4_of_plusNames {z₁ z₂ z₃ z : plusTextTupleOf hD}
    (h₁ : PlusNames wsD hD z₁ (plusCodes wsD hD z₁)) (h₂ : PlusNames wsD hD z₂ (plusCodes wsD hD z₂))
    (h₃ : PlusNames wsD hD z₃ (plusCodes wsD hD z₃)) (h : PlusNames wsD hD z (plusCodes wsD hD z))
    {v : Fin psD.length} {a : Fin (𝐃).letters} (ha : (𝐓𝐋𝐔).kindAt 1 ED (psD.get v) = .reader a)
    (hg : ∀ i : Fin (plusVarWidth hD v),
      z (finSigmaFinEquiv ⟨v, i⟩) = op (z₁ (finSigmaFinEquiv ⟨v, i⟩))
        (z₂ (finSigmaFinEquiv ⟨v, i⟩)) (z₃ (finSigmaFinEquiv ⟨v, i⟩))) :
    ReaderCodes4 (𝐃) op a (plusCodes wsD hD z₁ v).val (plusCodes wsD hD z₂ v).val
      (plusCodes wsD hD z₃ v).val (plusCodes wsD hD z v).val := by
  have hw : plusVarWidth hD v = 1 := by
    rw [plusVarWidth_eq_legWidth hD, ha]
    exact (RecordDatum.PrincipalReaders.onPrincipal (R := 𝐃) a).length_w
  let i : Fin (plusVarWidth hD v) := ⟨0, by omega⟩
  obtain ⟨j₁, hj₁, e₁⟩ := plusCode_reader_position h₁ ha i
  obtain ⟨j₂, hj₂, e₂⟩ := plusCode_reader_position h₂ ha i
  obtain ⟨j₃, hj₃, e₃⟩ := plusCode_reader_position h₃ ha i
  obtain ⟨j, hj, e⟩ := plusCode_reader_position h ha i
  exact ⟨j₁, j₂, j₃, j, hj₁, hj₂, hj₃, hj, by rw [← e, ← e₁, ← e₂, ← e₃]; exact hg i⟩

theorem reader_pair_source4 {v : Fin psD.length} {v' : Fin psT.length} {a : Fin (𝐃).letters}
    (ha : (𝐓𝐋𝐔).kindAt 1 ED (psD.get v) = .reader a)
    (hpair : (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']? ∨ ReaderPairOK hT hD keysT keysD v v') :
    Expr.coordCoupon ED (psD.get v) = none ∧ ∃ a', (𝐓𝐋𝐔).kindAt 1 ET (psT.get v') = .reader a' := by
  have hr : ∃ aD aT : Fin (plusRD X R ex).letters, (Expr.kindIdx ED)[psD.get v]? = some aD.succ ∧
      (Expr.kindIdx ET)[psT.get v']? = some aT.succ := by
    rcases hpair with h | ⟨aD, aT, hd, ht, -⟩
    · obtain ⟨k, hk⟩ := exists_kindIdx hD v
      revert hk
      refine Fin.cases ?_ (fun b hb => ⟨b, b, hb, h.symm.trans hb⟩) k
      intro h0
      rw [kindAt_of_kindIdx (𝐓𝐋𝐔) h0] at ha
      cases ha
    · exact ⟨aD, aT, hd, ht⟩
  obtain ⟨aD, aT, hd, ht⟩ := hr
  refine ⟨coordCoupon_of_kindIdx_reader ED _ aD hd, ?_⟩
  rw [kindAt_of_kindIdx (𝐓𝐋𝐔) ht]
  exact ⟨_, rfl⟩

end Plus

end SymPlGH.Paper.Section14Record
