module

public import SymPlGH.Problem.ExactHorizontalReferenceSupport
public import SymPlGH.Core.OpenReferenceCarrierWord
public import SymPlGH.Core.CarrierPassageUnitChart

/-!
# Exact passages at the original reference input ports

A passage has a fixed table in the source numbering. Its
unitary and naturality laws are read in the same exact
presentation. Ordered products retain these laws.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.CopyPartition Matrix
open scoped Matrix Kronecker

variable {U : Type*} [Fintype U] [DecidableEq U] (F : ExactFieldPresentation)
    (support : Matrix U U F.K) (unit : Matrix U Unit F.K)

local notation "emb" => F.complexEmbedding

/-- The exact carrier passage and the laws used by the
open reference completion. -/
structure ExactReferencePort (X : Type*) [Fintype X] [DecidableEq X] where
  table : Matrix (X × U) (U × X) F.K
  supportNatural : MatrixPassNatural (table.map emb) (table.map emb) (support.map emb)
  unitNatural : MatrixPassNatural unitCarrierPassage (table.map emb) (unit.map emb)
  isometry : (table.map emb)ᴴ * table.map emb = 1
  coisometry : table.map emb * (table.map emb)ᴴ = 1

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq U] in
/-- The ordered word in the exact field reads the literal
successive passage over the two original factors. -/
theorem referenceCarrierWordPass_map (left : Matrix (X × U) (U × X) F.K)
    (right : Matrix (Y × U) (U × Y) F.K) :
    (referenceCarrierWordPass left right).map emb =
      successiveCarrierPassage (left.map emb) (right.map emb) := by
  rw [← referenceCarrierWordPass_eq]
  simp only [referenceCarrierWordPass, referenceTrailingIdentity, Matrix.map_mul,
    exactOpening_map_kronecker, exactOpening_map_submatrix, exactOpening_map_one]

namespace ExactReferencePort

variable {F support unit}

/-- Crossing the first carrier and then the second leaves the
ordered word in its original product numbering. -/
def pair (left : ExactReferencePort F support unit X) (right : ExactReferencePort F support unit Y) :
    ExactReferencePort F support unit (X × Y) where
  table := referenceCarrierWordPass left.table right.table
  supportNatural := by
    rw [referenceCarrierWordPass_map]
    exact left.supportNatural.successiveCarrier right.supportNatural
  unitNatural := by
    rw [referenceCarrierWordPass_map]
    let I : Matrix (X × Y) (X × Y) ℂ := 1
    have transported := transportCodePassage_successiveUnit I (by simp [I])
      (left.table.map emb) (right.table.map emb) (unit.map emb) left.unitNatural right.unitNatural
    unfold transportCodePassage at transported
    simpa only [I, Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one] using transported
  isometry := by
    rw [referenceCarrierWordPass_map]
    exact (successiveCarrierPassage_unitary _ _ left.isometry left.coisometry right.isometry right.coisometry).1
  coisometry := by
    rw [referenceCarrierWordPass_map]
    exact (successiveCarrierPassage_unitary _ _ left.isometry left.coisometry right.isometry right.coisometry).2

/-- Restrict the forward passage only on the reference. -/
def forward (port : ExactReferencePort F support unit X) : Matrix (X × U) (U × X) F.K :=
  exactProjectedReferencePassage F support port.table

/-- The adjoint of the same supported passage. -/
def backward (port : ExactReferencePort F support unit X) (conj : F.K →+* F.K) :
    Matrix (U × X) (X × U) F.K :=
  exactOpeningAdjoint F conj port.forward

/-- Complete an arbitrary coupon between the two supplied
ordered carrier coordinates. -/
def complete (source : ExactReferencePort F support unit X)
    (target : ExactReferencePort F support unit Y) (conj : F.K →+* F.K)
    (product : Matrix U (U × U) F.K) (table : Matrix Y X F.K) :
    Matrix (U × Y) (U × (U × X)) F.K :=
  openReferenceCompletion product source.forward (target.backward conj) table

end ExactReferencePort

end SymPlGH.Record
