module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of two codes on one word through the wire letters, on maps lying on the smaller projection

Lemma 15.17 (the passages of a word through the letters `W`, `Wᵛ`; the copies of the centre lie
on the projection of the host) and Lemma 15.16.

Two codes on the same word of the cell with the same passages of the word through the wire letters, whose
projections satisfy `e₂ e₁ = e₂`: the cut passage of the second is that of the first after `e₂ ⊗ 1`
(`cellPassMap_of_proj`, from `cutLetterPass_of_proj`), so its realization is that of the first after the realized
`e₂ ⊗ 1` (`cellHostWirePass_of_proj`); on a bimodule map `c` lying on the realized `e₂`, the two realized passages
agree (`cellHostWirePass_otensor_of_proj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### A passage cut by a projection -/

section CutPassageProj

variable {Cc : Type*} [Category Cc] [MonoidalCategory Cc] [Preadditive Cc] [Linear ℂ Cc] {d : MonoidalDagger Cc}
  {A Lt : Cc} {e₁ e₂ : A ⟶ A}

/-- **A passage cut by a smaller projection** is the passage cut by the larger one after the smaller projection
beside the letter. -/
theorem cutLetterPass_of_proj (p₁ p₂ : Structure.Passage d A Lt) (hp : p₁.map = p₂.map) (he : e₂ ≫ e₁ = e₂) :
    (e₂ ▷ Lt) ≫ p₂.map = (e₂ ⊗ₘ 𝟙 Lt) ≫ (e₁ ▷ Lt) ≫ p₁.map := by
  rw [MonoidalCategory.tensorHom_id, ← MonoidalCategory.comp_whiskerRight_assoc, he, hp]

end CutPassageProj

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw


variable {U : Detectors.Alpha.AWords (LObjY)} {e₁ e₂ : U ⟶ U} {mu₁ mu₂ : U ⊗ U ⟶ U}
  {u₁ u₂ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K₁ : CellWordCode Y U e₁ mu₁ u₁) (K₂ : CellWordCode Y U e₂ mu₂ u₂)
  {Pi₁ Pi₂ : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp₁ : LetterPasses (AlphY) U e₁.hom Pi₁ mu₁.hom u₁.hom) (Pp₂ : LetterPasses (AlphY) U e₂.hom Pi₂ mu₂.hom u₂.hom)

/-- **The cut passage of a code with a smaller projection** is the cut passage of the other after its projection
beside the letter, when the passages of the word agree. -/
theorem cellPassMap_of_proj (hpass : ∀ b, (Pp₁.pass b).map = (Pp₂.pass b).map) (he : e₂.hom ≫ e₁.hom = e₂.hom)
    (b : Bool) : cellPassMap Y Pp₂ b = (e₂ ⊗ₘ 𝟙 (wireLetterWord Y b)) ≫ cellPassMap Y Pp₁ b :=
  InducedCategory.hom_ext (cutLetterPass_of_proj (Pp₁.pass b) (Pp₂.pass b) (hpass b) he)

/-- **The realized passage of a code with a smaller projection** is the realized passage of the other after the
realized projection beside the letter. -/
theorem cellHostWirePass_of_proj (hpass : ∀ b, (Pp₁.pass b).map = (Pp₂.pass b).map) (he : e₂.hom ≫ e₁.hom = e₂.hom)
    (b : Bool) :
    cellHostWirePass Y N R' X E hK hO K₂ Pp₂ b =
      RecordDatum.ocomp (RLaws) (cellHostWirePass Y N R' X E hK hO K₁ Pp₁ b)
        (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K₂)
          (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireLetterWord Y b)))) := by
  have h1 : InducedCategory.Hom.hom (𝟙 (wireLetterWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have hT := actual_tensorHom_cell Y (CellWordCode.he K₂) h1
  have hE : RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K₂)
      (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireLetterWord Y b))) =
      realNatAt Y N R' X E hK hO (e₂ ⊗ₘ 𝟙 (wireLetterWord Y b)) hT (passSrcIdx Y N R' X E U b)
        (passSrcIdx Y N R' X E U b) :=
    (congrArg (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K₂))
      (realNat_id_wireLetter Y N R' X E hK hO b h1)).symm.trans
      (otensor_realNat_eq_realNatAt Y N R' X E hK hO (CellWordCode.he K₂) h1)
  rw [hE]
  unfold cellHostWirePass
  refine Eq.trans ?_ (ocomp_realNatAt Y N R' X E hK hO hT (cellPassMap_actual Y K₁ Pp₁ b) _ _ _).symm
  exact realNatAt_congr Y N R' X E hK hO (cellPassMap_of_proj Y Pp₁ Pp₂ hpass he b) _ _ _ _

/-- **On a bimodule map lying on the smaller projection the realized passages of the two codes agree.** -/
theorem cellHostWirePass_otensor_of_proj (hpass : ∀ b, (Pp₁.pass b).map = (Pp₂.pass b).map)
    (he : e₂.hom ≫ e₁.hom = e₂.hom)
    (b : Bool) {w : List (Fin (Rn).letters)} {c : (Rn).OMap w (cellHostWord Y N R' X E U)}
    (hc : (Rn).OBimod (RLaws) c)
    (hce : RecordDatum.ocomp (RLaws) (cellHostE Y N R' X E hK hO K₂) c = c) :
    RecordDatum.ocomp (RLaws) (cellHostWirePass Y N R' X E hK hO K₁ Pp₁ b)
        (RecordDatum.otensor (RLaws) c (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireLetterWord Y b)))) =
      RecordDatum.ocomp (RLaws) (cellHostWirePass Y N R' X E hK hO K₂ Pp₂ b)
        (RecordDatum.otensor (RLaws) c (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireLetterWord Y b)))) := by
  rw [cellHostWirePass_of_proj Y N R' X E hK hO K₁ K₂ Pp₁ Pp₂ hpass he b, ← RecordDatum.ocomp_assoc,
    ← RecordDatum.otensor_ocomp_oid _ _ hc, hce]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
