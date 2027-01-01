module

public import SymPlGH.Paper.Section14PlusKeyFrontVars

/-!
# The start of a reader variable of the text at a tuple of `Inv` (Lemmas 13.27, 14.32)

On `Inv` the block of a reader variable of the text names one slot of its reader (`Decodes`), and the layout reads
the start of the variable at that slot (`textStart_of_decodes`): the global slot of the start of the reader variable
`v` at a tuple of `Inv` is the slot of its reader named by the code of the tuple at `v` (`plusStart_slot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

attribute [local instance] Classical.propDecidable

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations
open Matrix SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

section Generic

variable {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}

/-- The twists of the occurrences of the text. -/
local notation "𝐎𝐓" => plusOccTwist (plusX X R ex) ws hE
/-- The sort permutations of the twists of the occurrences. -/
local notation "𝐏𝐈" => fun g => plusPi X R ex (plusOccTwist (plusX X R ex) ws hE g)
/-- The permitted lists of the occurrences. -/
local notation "𝐆𝐆" => occPermitted (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) hE
  (plusML X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)

/-- **The start of a reader variable at a tuple of `Inv` is the slot named by its code** (Lemmas 13.27, 14.32): at
the reader variable `v` of the text, of reader `b`, the global slot of its start in the layout, read at a tuple of
`Inv`, is the slot of `b` numbered by the code of the tuple at `v`. -/
theorem plusStart_slot {v : ℕ} (hv : v < ps.length) {b : Fin (plusTDatum X R ex).letters}
    (hk : (𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE ⟨v, hv⟩) = .reader b) {z : 𝒵}
    (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) :
    ∃ hb : (plusCodes ws hE z ⟨v, hv⟩).val < (plusTDatum X R ex).slots ((plusTDatum X R ex).letterSort b),
      (plusTDatum X R ex).sortFrameSlot (le_refl _) Finset.univ
          ⟨(plusLayout (le_refl _) (plusX X R ex) ws hE words).code
              (Fintype.equivFin ((𝐓𝐋𝐔).RdVar E (CExpr.selectOf (plusX X R ex) ws hE)) ⟨⟨v, hv⟩, b, hk⟩),
            (plusLayout (le_refl _) (plusX X R ex) ws hE words).decodedPos z dflt
              (Fintype.equivFin ((𝐓𝐋𝐔).RdVar E (CExpr.selectOf (plusX X R ex) ws hE)) ⟨⟨v, hv⟩, b, hk⟩)⟩ =
        ⟨(plusTDatum X R ex).letterSort b, ⟨(plusCodes ws hE z ⟨v, hv⟩).val, hb⟩⟩ := by
  set rv := Fintype.equivFin ((𝐓𝐋𝐔).RdVar E (CExpr.selectOf (plusX X R ex) ws hE)) ⟨⟨v, hv⟩, b, hk⟩ with hrv
  have hri : (𝐓𝐋𝐔).rdIdx E (CExpr.selectOf (plusX X R ex) ws hE) rv = ⟨v, hv⟩ := by
    unfold LiftedLetters.rdIdx
    rw [hrv, Equiv.symm_apply_apply]
  have hrx : (𝐓𝐋𝐔).rdLetter E (CExpr.selectOf (plusX X R ex) ws hE) rv = b := by
    have h1 := (𝐓𝐋𝐔).liftKindAt_rdIdx E (CExpr.selectOf (plusX X R ex) ws hE) rv
    rw [hri] at h1
    exact (LabShape.reader.inj (hk.symm.trans h1)).symm
  have hz' := hz
  unfold plusInv at hz'
  obtain ⟨⟨lists, pos, hR, -, -⟩, -, -⟩ := hz'
  obtain ⟨is, hc, hst⟩ := (𝐓𝐋𝐔).textStart_of_decodes (plusTD_laws X R ex) (le_refl _) E
    (CExpr.selectOf (plusX X R ex) ws hE) Finset.univ (plusTau X R ex) (𝐎𝐓) (𝐏𝐈)
    (fun g y => plusPi_spec X R ex _ y) (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (𝐆𝐆)
    (fun _ => Finset.mem_univ _) words dflt hR (textLabelCode (plusTDatum X R ex)) (plusCodes_names hz) rv
  rw [hri] at hc
  unfold LiftedLetters.textStart at hst
  revert is hc hst
  rw [hrx]
  intro is hc hst
  have hb : (plusCodes ws hE z ⟨v, hv⟩).val < (plusTDatum X R ex).slots ((plusTDatum X R ex).letterSort b) := by
    rw [hc]
    exact ((plusTDatum X R ex).readerSlot b is).isLt
  refine ⟨hb, ?_⟩
  erw [hst]
  congr 1
  exact Fin.ext hc.symm

end Generic

end SymPlGH.Paper.Section14Record
