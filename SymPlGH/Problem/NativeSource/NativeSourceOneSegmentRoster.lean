module

public import SymPlGH.Problem.NativeSource.NativeSourcePathIdentity
public import SymPlGH.Problem.NativeSource.NativeSourceOneDualMenu

/-!
# The original source-one encoding and comparison slots

A finite list of original segment packets determines the encoding
slots. Comparison slots keep the original old cut in common, even
when both incidences use the same encoding. Their exact units are
products of the original mark coefficients.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.NativeEndpointVacuum SymPlGH.TwoSorted.NativeBankShoreData
open scoped Matrix Kronecker

variable {l r n m k : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I X Y Z : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {leftColour rightColour : I ↪ Fin l ⊕ Fin r}
  {U : Type} {source : U → PlacedCheckerboardSource (P := P) (I := I) R false true leftColour rightColour embed}
  {u : Fin n → Bool} {v : Fin m → Bool} {w : Fin k → Bool}
  {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent} {t : Fin k → R.PortCurrent}

/-- An exact occurrence of a source-one encoding of one original cut. -/
structure NativeSourceOneEncoding {a b : U} (one : U)
    (original : NativeMarkedSourcePacket source a b v q Y) where
  arity : ℕ
  word : Fin arity → Bool
  currents : Fin arity → R.PortCurrent
  Index : Type
  [finiteIndex : Fintype Index]
  [decidableIndex : DecidableEq Index]
  encoded : NativeMarkedSourcePacket source one one word currents Index
  inclusion : Matrix Index Y ℂ
  write : original.cut.PaidMap encoded.cut inclusion
  read : encoded.cut.PaidMap original.cut inclusionᴴ
  isometry : inclusionᴴ * inclusion = 1
  leftNatural : encoded.left.operator * ((1 : Matrix I I ℂ) ⊗ₖ inclusion) =
    (inclusion ⊗ₖ (1 : Matrix I I ℂ)) * original.left.operator

attribute [instance] NativeSourceOneEncoding.finiteIndex NativeSourceOneEncoding.decidableIndex

namespace NativeSourceOneEncoding

/-- The original source-one segment keeps its actual identity slot. -/
def based {one : U} (P₀ : NativeMarkedSourcePacket source one one v q Y) :
    NativeSourceOneEncoding one P₀ where
  arity := m
  word := v
  currents := q
  Index := Y
  encoded := P₀
  inclusion := 1
  write := NativePacketCut.PaidMap.identity P₀.cut
  read := by simpa only [Matrix.conjTranspose_one] using NativePacketCut.PaidMap.identity P₀.cut
  isometry := by simp
  leftNatural := by rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

/-- Insert the original right identity currents at both ends of
an arbitrary marked segment. The new packet passes at source one. -/
def pad {one a b : U}
    (leftHost : CheckerboardEncoderControl R false leftColour embed)
    (rightHost : CheckerboardEncoderControl R true rightColour embed)
    {A : NativeMarkedSourcePacket source one a u p X}
    (original : NativeMarkedSourcePacket source a b v q Y)
    {B : NativeMarkedSourcePacket source b one w t Z}
    (first : NativeEndpointVacuum A) (last : NativeEndpointVacuum B) :
    NativeSourceOneEncoding one original where
  arity := n + (m + k)
  word := Fin.append u (Fin.append v w)
  currents := Fin.append p (Fin.append q t)
  Index := X × (Y × Z)
  encoded := A.enclose leftHost rightHost original B
  inclusion := checkerboardPacketInsert first.vacuum last.vacuum
  write := first.encloseStatePay original last
  read := first.encloseCapPay original last
  isometry := by
    rw [insert_adjoint]
    exact checkerboardPacketProject_insert _ _ _ _ first.norm last.norm
  leftNatural := checkerboardPacketInsert_natural _ _ _ _ _ first.transparent last.transparent

variable {one a b c d : U}
  {O : NativeMarkedSourcePacket source a b v q Y}
  {T : NativeMarkedSourcePacket source c d w t Z}

/-- Change an encoded incidence on the same original segment.
Using the same incidence at both ends retains its occupied projection. -/
def compare (E F : NativeSourceOneEncoding one O) :
    E.encoded.cut.PaidMap F.encoded.cut (F.inclusion * E.inclusionᴴ) :=
  E.read.series F.write

/-- A comparison has the product of the write and read scales. -/
@[simp]
theorem compare_scale (E F : NativeSourceOneEncoding one O) :
    (E.compare F).scale = F.write.scale * E.read.scale := rfl

/-- Pay the whole original coupon with precisely its selected
input and output encodings. -/
def encodeCoupon (E : NativeSourceOneEncoding one O) (F : NativeSourceOneEncoding one T)
    {f : Matrix Z Y ℂ} (paid : O.cut.PaidMap T.cut f) :
    E.encoded.cut.PaidMap F.encoded.cut (F.inclusion * (f * E.inclusionᴴ)) :=
  (E.read.series paid).series F.write

/-- An encoded coupon has the product of the write, coupon and read scales. -/
@[simp]
theorem encodeCoupon_scale (E : NativeSourceOneEncoding one O) (F : NativeSourceOneEncoding one T)
    {f : Matrix Z Y ℂ} (paid : O.cut.PaidMap T.cut f) :
    (E.encodeCoupon F paid).scale = F.write.scale * (paid.scale * E.read.scale) := rfl

end NativeSourceOneEncoding

/-- One fixed signed original segment, including the actual boundary
currents and the exact end sources of its physical square. -/
structure NativeOriginalSegment
    (source : U → PlacedCheckerboardSource (P := P) (I := I) R false true leftColour rightColour embed) where
  first : U
  last : U
  arity : ℕ
  word : Fin arity → Bool
  currents : Fin arity → R.PortCurrent
  Index : Type
  [finiteIndex : Fintype Index]
  [decidableIndex : DecidableEq Index]
  packet : NativeMarkedSourcePacket source first last word currents Index

attribute [instance] NativeOriginalSegment.finiteIndex NativeOriginalSegment.decidableIndex

variable [Nonempty I]
  {L : NativeUniformCodeModel R false leftColour embed} {N : NativeUniformCodeModel R true rightColour embed}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
  (one : U)

include DL DR in
/-- A segment at source one keeps the old cut. Every other segment
uses the marked right bank's identity at its two named endpoints. -/
def NativeOriginalSegment.encode [DecidableEq U] (O : NativeOriginalSegment source) :
    NativeSourceOneEncoding one O.packet := by
  rcases O with ⟨a,b,n,u,p,D,A⟩
  change NativeSourceOneEncoding one A
  by_cases based : a = one ∧ b = one
  · rcases based with ⟨rfl,rfl⟩
    exact NativeSourceOneEncoding.based A
  · let first := rightIdentitySourcePath DR DL.control source one a
    let last := rightIdentitySourcePath DR DL.control source b one
    exact NativeSourceOneEncoding.pad DL.control DR.control A first.2 last.2

/-- Fixed entrance data on the finite set of original packet kinds.
`Slot` records the finitely many permitted incidences of these kinds. -/
structure NativeSourceOneRoster {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
    (original : Kind → NativeOriginalSegment source) (kind : Slot → Kind) where
  encoding : ∀ s, NativeSourceOneEncoding one (original (kind s)).packet
  duals : SourceOneDualMenu DL DR (source one)

/-- Select all source-one encoding slots together with the existing
genuine dual menu of the same two banks. -/
def placedSourceOneRoster [DecidableEq U] {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
    (original : Kind → NativeOriginalSegment source) (kind : Slot → Kind) :
    NativeSourceOneRoster DL DR one original kind where
  encoding s := (original (kind s)).encode DL DR one
  duals := placedSourceOneDualMenu DL DR (source one)

namespace NativeSourceOneRoster

variable {DL DR one}

variable {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind)

/-- Compare two slots naming the same original segment kind,
including a self-comparison. -/
def comparison (i j : Slot) (same : kind i = kind j) :
    Σ F : NativeSourceOneEncoding one (original (kind i)).packet,
      (roster.encoding i).encoded.cut.PaidMap F.encoded.cut
        (F.inclusion * (roster.encoding i).inclusionᴴ) := by
  let F := same.symm ▸ roster.encoding j
  exact ⟨F,(roster.encoding i).compare F⟩

end NativeSourceOneRoster
end SymPlGH.TwoSorted
