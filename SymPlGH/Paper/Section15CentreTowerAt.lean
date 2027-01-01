module

public import SymPlGH.Paper.Section15CentreTowerFine
public import SymPlGH.Paper.Section15NativeCentre
public import SymPlGH.Evaluation.Odd.Fine.LabelHost
public import SymPlGH.Evaluation.Odd.Fine.FineLabelOpening
public import SymPlGH.Evaluation.Odd.Fine.NaturalLetter
public import SymPlGH.Evaluation.Odd.Fine.UnitLetter
public import SymPlGH.Evaluation.Frames.CompressTensor
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening

@[expose] public section

attribute [local simp] Function.swap

/-!
# The centre wire of a component of the fine opening

The native centre of a component `c` of the fine opening, read on `Fin (zDim c)` (`zMul`, `zUnit`,
`zSelf`, `zEmb`), carries the algebra laws, the symmetric self-passage and the map into the host of a
centre wire. The host of the cut is a letter of the fine reference (`fineHostLetter`): the compressed
passage of the tensor carrier of the two strands, with the product of the fine host. The remaining
data of a centre wire (`FineCentreWireRest`) are the standard form of the centre, its passage through
the fine reference, the passages of the fine strands through it, and the naturality of their successive
passage for the coproduct of the host; the passage of the host through the centre and its other laws
follow (`FineCentreWireRest.hostStrand_*`), and `FineCut.centreWireOf` assembles the centre wire.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL}

section Host

variable (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

theorem hostUnitMat_eq_hostLabelUnit :
    FineCodeData.hostUnitMat S T = FineCodeData.hostLabelUnit (S := S) (T := T) := by
  ext ⟨a, b⟩ u
  simp only [FineCodeData.hostUnitMat, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, onesCol, of_apply,
    conjTranspose_apply, CodeFamily.Carrier.rightUnitorMat, mul_one, Fintype.sum_prod_type, columnTensor_apply]
  simp

/-- **The host of the cut is a letter of the fine reference**: the labels of both strands with the
compressed passage of their tensor carrier, the product of the fine host (the two coordinate products
joined by the exchange of the strands) and the column of ones. -/
def fineHostLetter : ReferenceLetter (fineRefMul c) c.R.unitCol where
  Y := fineHost c
  c := d.codeFamily.compPass ((d.strandCarrier true).tensor (d.strandCarrier false)) c.sort c.R.ι
  cu := (d.codeFamily.compPass_unitary _ c.sort c.R.ι c.R.iso (c.R.comm _)).1
  cu' := (d.codeFamily.compPass_unitary _ c.sort c.R.ι c.R.iso (c.R.comm _)).2
  natRef := compPass_natK c.R _
  unitRef := compPass_unitK c.R _
  μ := d.hostProductMat
  v := FineCodeData.hostLabelUnit (S := S) (T := T)
  laws := d.labelHost_laws
  natLetter := compPass_coproductNatural_of_hom c.R _ d.hostProduct_hom
  unitLetter := by
    have h := d.hostUnitMat_hom
    rw [hostUnitMat_eq_hostLabelUnit] at h
    exact compPass_unitNatural c.R _ h

end Host

/-- **The data of a centre wire beyond the native centre**: the standard form of the centre; its
passage through the fine reference with the laws of a passed algebra and the Yang–Baxter relation with
the self-passage; the passages of the fine strands through it; and the host letter (on the labels of
both strands) with its passage through the centre. -/
structure FineCentreWireRest (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) where
  std : ∀ a, ((FineCut.zUnit c)ᴴ * a) () () = (frobeniusLeftAction (FineCut.zMul c) a).trace
  ref : Matrix (Fin (FineCut.zDim c) × Fin c.k) (Fin c.k × Fin (FineCut.zDim c)) ℂ
  ref_u : refᴴ * ref = 1
  ref_u' : ref * refᴴ = 1
  ref_passMul : MatrixPassNatural ref (successiveCablePassage ref ref) (fineRefMul c)ᴴ
  ref_natMul : MatrixPassNatural refᴴ (successiveCablePassage refᴴ refᴴ) (FineCut.zMul c)ᴴ
  ref_natUnit : MatrixPassNatural unitCarrierPassage refᴴ (FineCut.zUnit c)
  ref_refUnit : MatrixPassNatural unitCarrierPassage ref c.R.unitCol
  self_braid : MatrixPassNatural (successiveCablePassage ref (FineCut.zSelf c))
    (successiveCablePassage (FineCut.zSelf c) ref) ref
  strand : ∀ p : Bool,
    Matrix (FineProbeLabel S T p × Fin (FineCut.zDim c)) (Fin (FineCut.zDim c) × FineProbeLabel S T p) ℂ
  strand_u : ∀ p, (strand p)ᴴ * strand p = 1
  strand_u' : ∀ p, strand p * (strand p)ᴴ = 1
  strand_natMul : ∀ p, MatrixPassNatural (strand p) (successiveCablePassage (strand p) (strand p))
    (FineCut.zMul c)ᴴ
  strand_natUnit : ∀ p, MatrixPassNatural unitCarrierPassage (strand p) (FineCut.zUnit c)
  strand_natLetter : ∀ p, MatrixPassNatural (strand p)ᴴ
    (successiveCablePassage (strand p)ᴴ (strand p)ᴴ) (coordinateCopy (C := FineProbeLabel S T p))
  strand_unitLetter : ∀ p, MatrixPassNatural unitCarrierPassage (strand p)ᴴ (onesCol (FineProbeLabel S T p))
  strand_braid : ∀ p, MatrixPassNatural (successiveCablePassage (d.strandPassages c.R p) (strand p))
    (successiveCablePassage (strand p) (d.strandPassages c.R p)) ref
  strand_YB : ∀ p, MatrixPassNatural (successiveCablePassage (strand p) (strand p))
    (successiveCablePassage (strand p) (strand p)) (FineCut.zSelf c)
  /-- The passage of the host through the centre (the two strands in succession) carries the
  coproduct of the host. -/
  host_natLetter : MatrixPassNatural (successiveCarrierPassage (strand true) (strand false))ᴴ
    (successiveCablePassage (successiveCarrierPassage (strand true) (strand false))ᴴ
      (successiveCarrierPassage (strand true) (strand false))ᴴ) d.hostProductMatᴴ

namespace FineCentreWireRest

variable {c : SymPlGH.Evaluation.Odd.Fine.FineCut d} (P : FineCentreWireRest c)

/-- The passage of the host through the centre: the two strands in succession. -/
abbrev hostStrand : Matrix (fineHost c × Fin (FineCut.zDim c)) (Fin (FineCut.zDim c) × fineHost c) ℂ :=
  successiveCarrierPassage (P.strand true) (P.strand false)

theorem hostStrand_unitary : P.hostStrandᴴ * P.hostStrand = 1 ∧ P.hostStrand * P.hostStrandᴴ = 1 :=
  successiveCarrierPassage_unitary _ _ (P.strand_u true) (P.strand_u' true) (P.strand_u false) (P.strand_u' false)

theorem hostStrand_natMul :
    MatrixPassNatural P.hostStrand (successiveCablePassage P.hostStrand P.hostStrand) (FineCut.zMul c)ᴴ := by
  have h := (P.strand_natMul true).successiveCarrier (P.strand_natMul false)
  rwa [successiveCarrierPassage_successiveCablePassage] at h

theorem hostStrand_natUnit : MatrixPassNatural unitCarrierPassage P.hostStrand (FineCut.zUnit c) :=
  unitPoint_successiveCarrier (P.strand_natUnit true) (P.strand_natUnit false)

theorem hostStrand_unitLetter :
    MatrixPassNatural unitCarrierPassage P.hostStrandᴴ (FineCodeData.hostLabelUnit (S := S) (T := T)) := by
  have h := MatrixPassNatural.joint_transparent_point _ _ _ _ (P.strand_unitLetter true) (P.strand_unitLetter false)
  rwa [← conjTranspose_conjTranspose (successiveCablePassage (P.strand true)ᴴ (P.strand false)ᴴ)] at h

theorem hostStrand_braid : MatrixPassNatural (successiveCablePassage (fineHostLetter c).c P.hostStrand)
    (successiveCablePassage P.hostStrand (fineHostLetter c).c) P.ref := by
  refine (probeHalfBraid_iff_cableNatural _ _ _).mp ?_
  change ProbeHalfBraid P.ref (d.codeFamily.compPass ((d.strandCarrier true).tensor (d.strandCarrier false))
    c.sort c.R.ι) P.hostStrand
  rw [CodeFamily.compPass_tensor]
  exact ((probeHalfBraid_iff_cableNatural _ _ _).mpr (P.strand_braid true)).successiveCarrier
    ((probeHalfBraid_iff_cableNatural _ _ _).mpr (P.strand_braid false))

theorem hostStrand_YB : MatrixPassNatural (successiveCablePassage P.hostStrand P.hostStrand)
    (successiveCablePassage P.hostStrand P.hostStrand) (FineCut.zSelf c) :=
  (probeHalfBraid_iff_cableNatural _ _ _).mp
    (((probeHalfBraid_iff_cableNatural _ _ _).mpr (P.strand_YB true)).successiveCarrier
      ((probeHalfBraid_iff_cableNatural _ _ _).mpr (P.strand_YB false)))

end FineCentreWireRest

/-- **The multiplicative embedding of the centre into the host**: the isometry onto the centre,
scaled by `k √dB` so that it carries the product and the unit of the centre to those of the host. -/
def FineCut.centreHostEmb (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) :
    Matrix (fineHost c) (Fin (FineCut.zDim c)) ℂ :=
  ((c.vacuum.k : ℂ) * ((Real.sqrt (FineCut.vacBlocks c).dB : ℝ) : ℂ)) • FineCut.zEmb c

/-- **The centre wire of a component** from the native centre and the remaining data. -/
def FineCut.centreWireOf (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) (P : FineCentreWireRest c) :
    FineCentreWire c where
  z := FineCut.zDim c
  z_pos := FineCut.zDim_pos c
  mul := FineCut.zMul c
  unit := FineCut.zUnit c
  laws := FineCut.z_laws c
  std := P.std
  ref := P.ref
  ref_u := P.ref_u
  ref_u' := P.ref_u'
  ref_passMul := P.ref_passMul
  ref_natMul := P.ref_natMul
  ref_natUnit := P.ref_natUnit
  ref_refUnit := P.ref_refUnit
  self := FineCut.zSelf c
  self_u := (FineCut.zSelf_unitary c).1
  self_u' := (FineCut.zSelf_unitary c).2
  self_natMul := FineCut.zSelf_natMul c
  self_natUnit := FineCut.zSelf_natUnit c
  self_natLetter := FineCut.zSelf_natLetter c
  self_unitLetter := FineCut.zSelf_unitLetter c
  self_braid := P.self_braid
  self_YB := FineCut.zSelf_YB c
  self_sq := FineCut.zSelf_sq c
  mul_self := FineCut.zMul_zSelf c
  strand := P.strand
  strand_u := P.strand_u
  strand_u' := P.strand_u'
  strand_natMul := P.strand_natMul
  strand_natUnit := P.strand_natUnit
  strand_natLetter := P.strand_natLetter
  strand_unitLetter := P.strand_unitLetter
  strand_braid := P.strand_braid
  strand_YB := P.strand_YB
  host := fineHostLetter c
  hostStrand := P.hostStrand
  hostStrand_u := P.hostStrand_unitary.1
  hostStrand_u' := P.hostStrand_unitary.2
  hostStrand_natMul := P.hostStrand_natMul
  hostStrand_natUnit := P.hostStrand_natUnit
  hostStrand_natLetter := P.host_natLetter
  hostStrand_unitLetter := P.hostStrand_unitLetter
  hostStrand_braid := P.hostStrand_braid
  hostStrand_YB := P.hostStrand_YB
  emb := FineCut.centreHostEmb c

end SymPlGH.Paper.Section15
