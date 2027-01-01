module

public import SymPlGH.Evaluation.Odd.Record.PinSumMovedGeneral
public import SymPlGH.Evaluation.Odd.Record.PinReferenceRow
public import SymPlGH.Evaluation.Odd.Record.BendSlotActionAlpha
public import SymPlGH.Evaluation.Odd.Record.PartLandingIdem
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinned
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinFactorOrth
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned sum of the centre images at the moved slot of a block (Lemma 15.17)

Lemma 15.17.

At a copy of the centre the twisted pinned sum is read at the slot of the block itself (`centre_pin_moved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

open scoped Notation.LObjY Notation.AlphY Notation.YB

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)


open scoped Notation.Rn Notation.RLaws Notation.Cfc


variable {zs : N.τ} {hZ : N.G.code zs = K.codeR}

open scoped Notation.Rb_3

set_option hygiene false in
local notation "jk" => (RecordDatum.sortLabels (R := Rb) (Sum.inr zs)).act g⁻¹ k

set_option maxHeartbeats 1500000 in
/-- The pinned sum of the centre images at the moved slot of a block. -/
theorem centre_pin_moved {T Z : Type} [Fintype T]
    (hF : CentreCopyField Y N R' K zs hZ X) (g : (Rb).Perms) (k : Fin ((Rb).slots (Sum.inr zs)))
    (F : T → Matrix (Fin k') (Fin k') ℂ) (W : K.codeR.H → T → Matrix Z Z ℂ) :
    let α : Matrix (Fin k') (Fin k') ℂ := ((Rb).slotAction g).map X.L.complexEmbedding
    let β : Matrix (Fin k') (Fin k') ℂ := ((Rb).slotAction g⁻¹).map X.L.complexEmbedding
    let d := Equiv.cast (centreH_eq Y N K zs hZ).symm
    (∑ t, ∑ h, (F t * (α * ((show Matrix (Fin k') (Fin k') ℂ from
        (((Rn).rightMul (fun i => (hF.image (jk) h i).choose)).map
        X.L.complexEmbedding))) * β)) ⊗ₖ W h t) =
      ∑ t, ∑ z, (F t * (show Matrix (Fin k') (Fin k') ℂ from rightMulM X.mB (R'.copyImage (Sum.inr zs) k z))) ⊗ₖ
        W (d.symm z) t := by
  intro α β d
  refine ResolvedChargedData.pin_sum_at_moved_slot_general (N₀ := N) X g (jk) k
    (RecordDatum.centre_slot_after_shift (R := Rb) (Sum.inr zs) g k) d α β F
    (fun h => ((Rn).rightMul (fun i => (hF.image (jk) h i).choose)).map X.L.complexEmbedding) W
    (X.bendWire_slotAction_map_eq_αB E g) (X.bendWire_slotAction_map_eq_αB E g⁻¹) ?_
  intro h
  exact ResolvedChargedData.adjoinWire_rightMul_map_copyImage R' X E false (Sum.inr zs) (jk) (d h)
    (fun i => (hF.image (jk) h i).choose) (fun i => (hF.image (jk) h i).choose_spec)

end SymPlGH.Evaluation.Odd.Record.RNatCell
