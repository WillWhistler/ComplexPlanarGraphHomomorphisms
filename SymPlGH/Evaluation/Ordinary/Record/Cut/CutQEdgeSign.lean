module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQLineSign
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionLines
public import SymPlGH.Evaluation.Ordinary.FermionPairNeutralAlg
public import SymPlGH.Evaluation.Ordinary.NeutralFrame
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The twists of the odd generator at the edges on the blocks

See Lemma 17.20.

Let `φ` be a central even element of the strand of the unit grade whose square is minus the unit, as the twist
`Ψ(u) ⋆ u` of the odd generator at an edge is: `Ψ` reverses products with the sign of the parities, so `Ψ(u)` is odd,
central and squares to minus the unit. Then `-i φ` is a central even involution of the unit grade
(`edgeHalf`, `edgeHalf_cen`, `edgeHalf_sq`), and the bit of `φ` at a block (`CutRecordCore.edgeBit`) is the bit of
`-i φ` (`edgeBit_eq_blockBit`). So the part of `φ` under the left unit of a block is `i(-1)^{u'}` times the part of
the unit (`blkUnitL_mulVec_edge`), the left multiplication by `φ` on `A` is the sum of the left block units with these
scalars (`cutOddL_edge_eq`), diagonal in the gauge (`gauge_cutOddL_edge`), and the right multiplication on an odd
letter is the sum of the right block units with the scalars at the right label (`cutOddRX_edge_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

namespace TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nD

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
  (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
  (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
  (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
  (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even])
  (u φ : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)

open scoped Notation.μC_ηC

/-- **The half of an edge twist**: `-i` times the twist, an involution when the twist squares to minus the unit. -/
def edgeHalf : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ := fun a => (-Complex.I) • φ a

/-- The generator `φ` is `i` times the edge half. -/
theorem edgeHalf_smul (a : I.J₀) : φ a = Complex.I • edgeHalf I φ a := by
  rw [edgeHalf, smul_smul, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]

/-- The edge half is central. -/
theorem edgeHalf_cen (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
    I.Rg.leftMul μC (φ a) a v = I.Rg.leftMul μC v a (φ a)) (a : I.J₀)
    (v : I.Rg.Idx (.letter (cutL .even)) a a → ℂ) (hv : tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v) :
    I.Rg.leftMul μC (edgeHalf I φ a) a v = I.Rg.leftMul μC v a (edgeHalf I φ a) := by
  rw [edgeHalf, I.Rg.leftMul_smul_left, I.Rg.leftMul_smul_right, hcen a v hv]

/-- The edge half squares to the unit. -/
theorem edgeHalf_sq (hφφ : ∀ a, I.Rg.leftMul μC (φ a) a (φ a) = -I.Rg.unitVec ηC a) (a : I.J₀) :
    I.Rg.leftMul μC (edgeHalf I φ a) a (edgeHalf I φ a) = I.Rg.unitVec ηC a := by
  rw [edgeHalf, I.Rg.leftMul_smul_left, I.Rg.leftMul_smul_right, hφφ, smul_smul, smul_neg,
    show -Complex.I * -Complex.I = -1 by rw [neg_mul_neg, Complex.I_mul_I], neg_one_smul, neg_neg]

/-- The edge half is even. -/
theorem edgeHalf_ev (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ φ a = φ a) (a : I.J₀) :
    gradingOp (I.par _ a a) *ᵥ edgeHalf I φ a = edgeHalf I φ a := by
  rw [edgeHalf, mulVec_smul, hev]

/-- The edge half has grade `1`. -/
theorem edgeHalf_gr (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ φ a = φ a) (a : I.J₀) :
    tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ edgeHalf I φ a = edgeHalf I φ a := by
  rw [edgeHalf, mulVec_smul, hgr]

/-- **The bit of an edge twist at a block is the bit of its half.** -/
theorem edgeBit_eq_blockBit (e : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ) (a : I.J₀) (i : I.Blk) :
    I.edgeBit e φ a i = I.blockBit e (edgeHalf I φ) a i := by
  unfold CutRecordCore.edgeBit CutRecordCore.blockBit
  have hiff : blkUnitL I (cutL .even) i a a *ᵥ φ a = -(Complex.I • (blkUnitL I (cutL .even) i a a *ᵥ e a)) ↔
      blkUnitL I (cutL .even) i a a *ᵥ edgeHalf I φ a = -(blkUnitL I (cutL .even) i a a *ᵥ e a) := by
    rw [edgeHalf, mulVec_smul]
    constructor
    · intro h
      rw [h, smul_neg, smul_smul, show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg],
        one_smul]
    · intro h
      rw [edgeHalf_smul I φ a, edgeHalf, mulVec_smul, mulVec_smul, h, smul_neg]
  simp only [hiff]

/-- The scalar `i(-1)^{u'}` of an edge twist at a block. -/
abbrev edgeScalar (e : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ) (a : I.J₀) (i : I.Blk) : ℂ :=
  Complex.I * (-1 : ℂ) ^ (I.edgeBit e φ a i).val

variable (V : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ)
  (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
  (multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2)
  (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
  (hV : ∀ l m, (V l m)ᴴ * V l m = 1)
  (hdiagA : ∀ g l m, V l m * I.Tf (cutL .even) g l m * (V l m)ᴴ = diagonal fun c => if famA l m c = g then 1 else 0)
  (hinjA : ∀ l m c c', famA l m c = famA l m c' → multA l m c = multA l m c' → rowA l m c = rowA l m c' →
    colA l m c = colA l m c' → c = c')
  (hrowsA : ∀ l m c r, ∃ c', famA l m c' = famA l m c ∧ multA l m c' = multA l m c ∧ rowA l m c' = r ∧
    colA l m c' = colA l m c)
  (hcolsA : ∀ l m c q, ∃ c', famA l m c' = famA l m c ∧ multA l m c' = multA l m c ∧ rowA l m c' = rowA l m c ∧
    colA l m c' = q)
  (hleftA : ∀ i r s l m, V l m * I.mL (cutL .even) i r s l m * (V l m)ᴴ =
    unitL (famA l m) (multA l m) (rowA l m) (colA l m) I.blkOf i r s)
  (hrightA : ∀ i r s l m, V l m * I.mR (cutL .even) i r s l m * (V l m)ᴴ =
    unitR (famA l m) (multA l m) (rowA l m) (colA l m) I.blkOf i r s)
  (hlA : ∀ l m, V l m * cutOddL I R hc hw₁ hw₂ u l m * (V l m)ᴴ =
    bitToggle (famA l m) (multA l m) (rowA l m) (colA l m))
  (hpA : ∀ l m, V l m * gradingOp (I.par (.letter (cutL .even)) l m) * (V l m)ᴴ = bitParity (multA l m))
  (hgrU : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ u a = u a)
  (huu : ∀ a, I.Rg.leftMul μC (u a) a (u a) = I.Rg.unitVec ηC a)
  (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
    I.Rg.leftMul μC (φ a) a v = I.Rg.leftMul μC v a (φ a))
  (hφφ : ∀ a, I.Rg.leftMul μC (φ a) a (φ a) = -I.Rg.unitVec ηC a)
  (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ φ a = φ a)
  (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ φ a = φ a)

section X

variable (o : Bool) (hs : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
  (hs₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
  (hs₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hcen hφφ hev hgr in
/-- **The right multiplication on an odd letter by an edge twist** is the sum of the right units of the blocks with
the scalars `i(-1)^{u'}` of its bits at the right label, the unit acting as the read projection (`hRe`). -/
theorem cutOddRX_edge_eq
    (hRe : ∀ l m, I.Rg.rightMulMat (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (I.Rg.unitVec ηC m) l =
      I.readProjL R (.odd o) l m) (l m : I.J₀) :
    cutOddRX I R φ o hs hs₁ hs₂ l m =
      ∑ i, edgeScalar I φ (fun c => I.Rg.unitVec ηC c) m i • blkUnitR I (cutL (.odd o)) i l m := by
  have h := cutOddRX_central_eq I R hc hr hw₁ hw₂ hv₀ hv₁ u (edgeHalf I φ) V famA multA rowA colA hV hdiagA hinjA
    hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu (edgeHalf_cen I R hc hw₁ hw₂ φ hcen)
    (edgeHalf_sq I R hc hr hw₁ hw₂ hv₀ hv₁ φ hφφ) (edgeHalf_ev I φ hev) (edgeHalf_gr I φ hgr) o hs hs₁ hs₂ hRe l m
  show I.Rg.rightMulMat (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (φ m) l = _
  rw [edgeHalf_smul I φ m, rightMulMat_smul' I.Rg]
  change Complex.I • cutOddRX I R (edgeHalf I φ) o hs hs₁ hs₂ l m = _
  rw [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, edgeScalar, edgeBit_eq_blockBit]

end X

end Ribbon

end TypedRecord

end SymPlGH.Evaluation.Ordinary
