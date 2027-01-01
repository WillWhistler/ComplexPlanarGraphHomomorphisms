module

public import SymPlGH.Problem.NativeFine.NativeFineCodeCable
public import SymPlGH.Core.GroupedReferenceProductSupport
public import SymPlGH.Core.OldCarrierProbeNaturality
public import SymPlGH.Core.ProbeHalfBraidCableNaturality

/-!
# Naturality of the actual fine host product

Read the same mixed braid with the right probe on the other
side of the two host legs. The grouped COPY identity then
gives the product square by taking its adjoint.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open Matrix
open scoped Classical Matrix Kronecker

namespace SymPlGH.CopyPartition

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

end SymPlGH.CopyPartition

namespace SymPlGH.TwoSorted.NativeNeutralProbeFamily

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Z : Type} {V : Z → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Nonempty (V i)] (F : NativeNeutralProbeFamily R V)

local notation "emb" => P.field.complexEmbedding

/-- The mixed braid on the actual fine probes gives the
product square for the original right probe and the two
occupants in right-then-left host order. -/
theorem rightPassage_natural_groupedProduct (right left : Z)
    (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left_mirror : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right_mirror : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (keep : ∀ t, emb (conj t) = star (emb t))
    (finite : ∀ {n : ℕ} (w : Fin n → Bool), (ResidueBoundaryGadget.rays R w).Finite) :
    let A := (F.exchange right right).exchange
    let B := (F.exchange right left).exchange
    let T := (F.exchange left right).exchange
    let Q := successiveCarrierPassage A B
    let I := (1 : Matrix (V right) (V right) ℂ)
    let m := (groupedReferenceCopy (coordinateCopy (C := V right)) (coordinateCopy (C := V left)) Tᴴ)ᴴ
    Q * (I ⊗ₖ m) = (m ⊗ₖ I) * successiveCarrierPassage Q Q := by
  intro A B T Q I m
  have braid := F.half_braid right left right M edge left_mirror right_mirror conj keep finite
  have exchange := (probeHalfBraid_iff_cableNatural B A T).mp braid
  have slide := (oldCarrier_slide_iff_probeNatural T B A A).mpr exchange
  have middle : MatrixPassNatural (successiveCablePassage Aᴴ Bᴴ)
      (successiveCablePassage Bᴴ Aᴴ) Tᴴ := by
    simpa only [MatrixPassNatural,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,successiveCarrierPassage_adjoint] using
      (congrArg Matrix.conjTranspose slide).symm
  have copy (i : Z) :
      let X := (F.exchange right i).exchangeᴴ
      MatrixPassNatural X (successiveCablePassage X X) (coordinateCopy (C := V i)) := by
    let X := (F.exchange right i).inverse M conj keep edge left_mirror right_mirror
    change MatrixPassNatural X.exchange (successiveCablePassage X.exchange X.exchange) _
    have cable := successiveCablePassage_unitary X.exchange X.exchange X.iso X.coiso X.iso X.coiso
    simpa only [Matrix.conjTranspose_conjTranspose] using X.copyLeft.adjoint cable.2 X.iso
  let S := successiveCablePassage Aᴴ Bᴴ
  let Δ := groupedReferenceCopy (coordinateCopy (C := V right)) (coordinateCopy (C := V left)) Tᴴ
  have copied := groupedReferenceCopy_natural (copy right) (copy left) middle
  change MatrixPassNatural S (successiveCablePassage S S) Δ at copied
  have qAdj : Qᴴ = S := successiveCarrierPassage_adjoint A B
  have read : successiveCarrierPassage Q Q = (successiveCablePassage S S)ᴴ := by
    change (successiveCablePassage Qᴴ Qᴴ)ᴴ = _
    rw [qAdj]
  rw [read]
  change Sᴴ * (I ⊗ₖ Δᴴ) = (Δᴴ ⊗ₖ I) * (successiveCablePassage S S)ᴴ
  simpa only [MatrixPassNatural,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose] using
    (congrArg Matrix.conjTranspose copied).symm

end SymPlGH.TwoSorted.NativeNeutralProbeFamily
