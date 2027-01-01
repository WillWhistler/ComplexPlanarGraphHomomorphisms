module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBimod
public import SymPlGH.Evaluation.Odd.Fine.RefChainNaturalGen
public import SymPlGH.Evaluation.Odd.Record.LineRealized
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The naturality of the realized transport at the cell from the new-code generators (Lemma 15.16)

Lemmas 13.19, 15.16 and 15.17.

A map of opened carriers over the whole reference commutes with the right actions through the passages of the two
carriers (`OpenedCarrierData.openedRight_comm_cornerOne`); so the transport of a map over the alphabet of the cell is
natural for the compressed passages of the old frame through the carriers of its base words (`cellTransport_right_old`).
The compressed passage of the regular frame through the carrier of an extra word is tied by the chain to the passage of
the old frame through the carrier of its base word (`chainK_pass_wireWord`), so the realized transport is natural for
the images of the old reference, and it is natural for the passages of the extra words (`CellNatural`) as soon as it is
natural on the range of the chain for a set of elements generating the regular frame together with these images
(`cellNatural_of_generators`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine.OpenedCarrierData

open CategoryTheory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {S : F.SlotResolution sort k}
  {std : ∀ a, (S.unitColᴴ * a) () () = (frobeniusLeftAction (F.compMulOf sort S.ι) a).trace}
  {D₁ D₂ : OpenedCarrierData S.specialDaggerFrobenius std (corner_one S) (one_mem_refAlg' S)}

/-- **A map of opened carriers over the whole reference commutes with the right actions through the passages.** -/
theorem openedRight_comm_cornerOne (f : D₁.letter ⟶ D₂.letter) {T : Matrix (Fin k) (Fin k) ℂ}
    (hT : T ∈ regularAlg (F.compMulOf sort S.ι) S.specialDaggerFrobenius) :
    openedMat f * openedRight (F.compMulOf sort S.ι) S.unitCol D₁.c T =
      openedRight (F.compMulOf sort S.ι) S.unitCol D₂.c T * openedMat f := by
  have h := (isBimMat_uncompress f).2 T hT
  unfold OpenedCarrierData.W at h
  rw [one_kronecker_one, one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
  exact h

end SymPlGH.Evaluation.Odd.Fine.OpenedCarrierData

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.cw Notation.PcY

/-- **The transport of a map over the alphabet of the cell is natural for the compressed passages of the old frame**
through the carriers of the base words of its source and target. -/
theorem cellTransport_right_old {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W)
    (s : regularAlg (S.outer.compMulOf Y.O.sort Y.O.res.ι) Y.O.res.specialDaggerFrobenius) :
    (CTY) g * openedRight (S.outer.compMulOf Y.O.sort Y.O.res.ι) Y.O.res.unitCol
        (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) U)) Y.O.sort Y.O.res.ι) (s : Matrix _ _ ℂ) =
      openedRight (S.outer.compMulOf Y.O.sort Y.O.res.ι) Y.O.res.unitCol
        (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) W)) Y.O.sort Y.O.res.ι) (s : Matrix _ _ ℂ) * (CTY) g :=
  Fine.OpenedCarrierData.openedRight_comm_cornerOne
    (Fine.wordTransport Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _ _
      (ReadWords.extHom (fun a => ((RngY) a).j) ((AlphY).realize g.hom)).hom) s.2

/-- **The realized transport is natural for the passages of the extra words from generators** (Lemma 15.16): it is
natural as soon as it is natural on the range of the chain for a set of elements generating the regular frame together
with the images of the old reference. -/
theorem cellNatural_of_generators {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (Sg : Set (regularAlg (Cd.compMul R'.ι) (Cfc).laws))
    (hgen : Algebra.adjoin ℂ (Set.range (Cfc).oldImage ∪ Sg) = ⊤)
    (hS : ∀ t ∈ Sg, (Cfc).realizeMat ((CTY) g) * openedRight (Cd.compMul R'.ι) (Cd.compUnit R'.ι)
        (cellWirePass Y N R' X E ((AlphY).rword U)) (t : Matrix (Fin k') (Fin k') ℂ) *
        ((Cfc).K ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ)) =
      openedRight (Cd.compMul R'.ι) (Cd.compUnit R'.ι) (cellWirePass Y N R' X E ((AlphY).rword W))
        (t : Matrix (Fin k') (Fin k') ℂ) *
        ((Cfc).K ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)) * (CTY) g) :
    CellNatural Y N R' X E g :=
  (Cfc).natural_of_generators (FrobCodeFamily.Coords.FrameResolution.carrierPass_unitary R' _).1
    (FrobCodeFamily.Coords.FrameResolution.carrierPass_unitary R' _).2
    (fun y' v x y'' y => FrobCodeFamily.Coords.FrameResolution.carrierPass_mul R' _ y' v x y y'')
    (FrobCodeFamily.Coords.FrameResolution.carrierPass_unitary R' _).1
    (FrobCodeFamily.Coords.FrameResolution.carrierPass_unitary R' _).2
    (fun y' v x y'' y => FrobCodeFamily.Coords.FrameResolution.carrierPass_mul R' _ y' v x y y'')
    (realNat_leftLin Y hg) (Y.O.res.compPass_unitary' _).2 (Y.O.res.compPass_unitary' _).2
    (chainK_pass_wireWord Y N R' X E ((AlphY).rword U)) (chainK_pass_wireWord Y N R' X E ((AlphY).rword W))
    (fun s => cellTransport_right_old Y g s) Sg hgen hS

end RNatCell

end SymPlGH.Evaluation.Odd.Record
