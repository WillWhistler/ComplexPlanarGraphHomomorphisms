module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGaugeA
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQOddGenR
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQActXUnits
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutActXFibre
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQPalette
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutPaletteB
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitTagFacts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeQX

@[expose] public section

attribute [local simp] Function.swap

/-!
# The coherent matrix-unit gauge of type Q at the cut

For type Q the same calculation is first done on the even matrix units: left and right multiplication by the two
odd generators are commuting odd involutions $l,r$, and on each eigenspace an even basis is chosen, with its image
under $l$ as the odd basis; the dual basis can be taken as the basis on a reversed wire, and a pure cup has entry
`[J(a) = rev c]` (Lemma 17.27).

At multiplicity two the inputs at the cut have a coherent matrix-unit gauge of type Q (`exists_cutGaugeQ`): on `A` the
parity projections resolve the multiplicity (`cutMultResolution_parity`), the even cup carries them to their transposes,
the left multiplication by the odd generator becomes the plain toggle and the right one, which it commutes with
(`cutOddL_comm_cutOddR`) and which squares to the identity (`cutOddR_sq`) and exchanges the parities
(`cutOddR_parity_swap`), the toggle with the sign of the sector (`exists_cutGaugeQA`); the grading of `A` is
the difference of the parity projections (`gradingOp_eq_parityProj_sub`). On the typed `X` and its dual the left and
right multiplications by the odd generator commute (the bimodule law), anticommute with the grading, commute with the
units (the right one through the split, the left one through the cup of the dual, `comm_units_of_transport`), and the
cups of the odd letters slide them to the transposed right and left ones (`cut_slideX`, `cut_slideX_mid`), so the
coherent basis of type Q of `exists_cutGaugeQ_of` applies. A self-adjoint map whose square is a projection is the
identity on its range (`mul_proj_of_sq`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix Kronecker ComplexOrder

namespace Ribbon

section Matrices

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **A self-adjoint map whose square is a projection is the identity on the range of the projection.** -/
theorem mul_proj_of_sq (L Pr : Matrix α α ℂ) (hH : Lᴴ = L) (h2 : L * L = Pr) (hP : Pr * Pr = Pr) : L * Pr = L := by
  have hPH : Prᴴ = Pr := by rw [← h2, conjTranspose_mul, hH]
  have e1 : L * (L * Pr) = Pr := by rw [← Matrix.mul_assoc, h2, hP]
  have hE : (L * Pr - L)ᴴ * (L * Pr - L) = 0 := by
    simp only [conjTranspose_sub, conjTranspose_mul, hH, hPH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    simp only [e1, h2, hP, sub_self]
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hE)

/-- The entries of a grading operator are algebraic. -/
theorem gradingOp_mem_algNum (p : α → ZMod 2) (a b : α) : gradingOp p a b ∈ algNum := by
  simp only [gradingOp, diagonal_apply, SymPlGH.Algebra.Super.sgn]
  split_ifs
  · exact one_mem _
  · exact neg_mem (one_mem _)
  · exact zero_mem _

/-- **The grading is the difference of the two parity projections.** -/
theorem gradingOp_eq_parityProj_sub (p : α → ZMod 2) : gradingOp p = parityProj p 0 - parityProj p 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    rcases SymPlGH.Algebra.Super.zmod2_cases (p i) with e | e <;>
      simp [parityProj, gradingOp, e, SymPlGH.Algebra.Super.sgn_zero, SymPlGH.Algebra.Super.sgn_one]
  · simp [parityProj, gradingOp, h]

/-- The transposed grading is the grading. -/
theorem gradingOp_transpose (p : α → ZMod 2) : (gradingOp p)ᵀ = gradingOp p := by
  simp [gradingOp]

/-- **An even map commutes with the gradings.** -/
theorem grading_comm_of_even {β : Type} [Fintype β] [DecidableEq β] (p : α → ZMod 2) (q : β → ZMod 2)
    (C : Matrix α β ℂ) (hC : gradingOp p * C * gradingOp q = C) : gradingOp p * C = C * gradingOp q := by
  calc gradingOp p * C = gradingOp p * C * gradingOp q * gradingOp q := by
        rw [Matrix.mul_assoc _ (gradingOp q), SymPlGH.Algebra.Super.gradingOp_mul_self, Matrix.mul_one]
    _ = C * gradingOp q := by rw [hC]

/-- The difference of the indicators of the two values of a bit is the sign of the bit. -/
theorem diagonal_parity_sub (k : α → Fin 2) :
    ((diagonal fun c => if k c = 0 then (1 : ℂ) else 0) - diagonal fun c => if k c = 1 then 1 else 0) =
      diagonal fun c => (-1 : ℂ) ^ (k c).val := by
  rw [diagonal_sub]
  congr 1
  funext c
  generalize k c = j
  fin_cases j <;> simp

end Matrices

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD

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
  (u : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
  (hs : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
  (hs₁ : ∀ o, cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
  (hs₂ : ∀ o, cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])
  (hcu : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
  (hca : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
  (h₁ : ∀ o, cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
  (h₂ : ∀ o, cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
  (h₃ : ∀ o, cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
  (h₄ : ∀ o, cutSigOut T R (.cap (!o)) = [])

/-- **The left multiplication by the odd generator on an odd letter**, through the generated left action. -/
abbrev cutOddLX (o : Bool) (l m : I.J₀) :
    Matrix (I.Rg.Idx (.letter (cutL (.odd o))) l m) (I.Rg.Idx (.letter (cutL (.odd o))) l m) ℂ :=
  I.Rg.leftMulMat (cutActLXG I.toCutPalData T R o (hcu o) (hca o) (h₁ o) (h₂ o) (h₃ o) (h₄ o)) (u l) m

/-- The cup of `A` on the palette letter of the cut. -/
abbrev cupQA (l m : I.J₀) :
    Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) m l) ℂ :=
  cupKBA (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) l m

/-- The cup of an odd letter on the palette letters of the cut. -/
abbrev cupQX (o : Bool) (l m : I.J₀) :
    Matrix (I.Rg.Idx (.letter (cutL (.odd (!o)))) l m) (I.Rg.Idx (.letter (cutL (.odd o))) m l) ℂ :=
  cupKB (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) (.odd o) l m

/-- The cup of the typed `X` from its dual on the palette letters of the cut. -/
abbrev cupQX0 (l m : I.J₀) :
    Matrix (I.Rg.Idx (.letter (cutL (.odd true))) l m) (I.Rg.Idx (.letter (cutL (.odd false))) m l) ℂ :=
  cupKBX0 (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) l m

/-- **The cup of an odd letter slides the left multiplication by the odd generator on its first letter to the
transposed right multiplication on its last** (Lemma 17.27, the cup central for the strand). -/
theorem cut_slideX (o : Bool) (l m : I.J₀) :
    cutOddLX I R u hcu hca h₁ h₂ h₃ h₄ (!o) l m * cupQX I R o l m =
      cupQX I R o l m * (cutOddRX I R u o (hs o) (hs₁ o) (hs₂ o) m l)ᵀ := by
  have hPL := I.q_cut_palette_laws
  have h := bend_slide_outer T R I.Pp (qActL I.toCutPalData) (qActR I.toCutPalData) u (.odd o)
    (hPL.bendOuter R (.odd o) (Or.inr ⟨o, rfl⟩)) l m
  have h' : I.Rg.leftMulMat (qActL I.toCutPalData (cutL (.odd (!o)))) (u l) m * cupQX I R o l m =
      cupQX I R o l m * (I.Rg.rightMulMat (qActR I.toCutPalData (cutL (.odd o))) (u l) m)ᵀ := h
  rw [qActL_odd, qActR_odd, hPL.actLX_eq R (!o) (hcu (!o)) (hca (!o)) (h₁ (!o)) (h₂ (!o)) (h₃ (!o)) (h₄ (!o)),
    hPL.actRX_eq R o (hs o) (hs₁ o) (hs₂ o)] at h'
  exact h'

/-- **The cup of the typed `X` slides the right multiplication on its dual to the transposed left multiplication on
`X`**: the slide of the cup of the dual, transposed, since the cup of the dual is the transposed cup of `X`. -/
theorem cut_slideX_mid (l m : I.J₀) :
    cutOddRX I R u true (hs true) (hs₁ true) (hs₂ true) l m * cupQX0 I R l m =
      cupQX0 I R l m * (cutOddLX I R u hcu hca h₁ h₂ h₃ h₄ false m l)ᵀ := by
  have h := cut_slideX I R u hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ true m l
  have hX1 : cupQX I R true m l = (cupQX0 I R l m)ᵀ := by
    ext j i'
    exact cupKB_dual_of_cap (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) (.odd false) l m
      (I.hC2 R (.odd false) l m) j i'
  rw [hX1] at h
  have h' := congrArg Matrix.transpose h
  simp only [transpose_mul, transpose_transpose] at h'
  exact h'.symm

include hr hv₀ hv₁ in
/-- **The right multiplication by the odd generator on `A` squares to the identity**, the generator squaring to the
unit. -/
theorem cutOddR_sq
    (huu : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (u a) a (u a) =
      I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a) (l m : I.J₀) :
    cutOddR I R hc hw₁ hw₂ u l m * cutOddR I R hc hw₁ hw₂ u l m = 1 := by
  obtain ⟨hassoc, -, hηR, -⟩ := I.hstrand R hc hr hw₁ hw₂ hv₀ hv₁
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, one_mulVec, I.Rg.rightMulMat_mulVec, I.Rg.rightMulMat_mulVec,
    RegularFibre.rightMul_eq_leftMul, RegularFibre.rightMul_eq_leftMul, ← I.Rg.leftMul_assoc _ hassoc, huu m,
    I.Rg.leftMul_unitVec_right_of _ _ hηR]

include hr hv₀ hv₁ in
/-- **The right multiplication by the odd generator exchanges the parity projections of `A`.** -/
theorem cutOddR_parity_swap (hu : ∀ a, gradingOp (I.par _ a a) *ᵥ u a = -u a)
    (huu : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (u a) a (u a) =
      I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a) (k : Fin 2) (l m : I.J₀) :
    cutOddR I R hc hw₁ hw₂ u l m * parityProj (I.par (.letter (cutL .even)) l m) k =
      parityProj (I.par (.letter (cutL .even)) l m) (k + 1) * cutOddR I R hc hw₁ hw₂ u l m := by
  have h2 := cutOddR_sq I R hc hr hw₁ hw₂ hv₀ hv₁ u huu l m
  have hs := parityProj_swap (I.par (.letter (cutL .even)) l m) (cutOddR I R hc hw₁ hw₂ u l m) h2
    (by rw [I.Rg.rightMulMat_grading_anti I.par I.hparMap I.hparJ _ (u m) (hu m) l, neg_neg]) k
  rw [← hs, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]

include hr hv₀ hv₁ in
/-- **The left and the right multiplications by the odd generator on `A` commute**, the product being associative. -/
theorem cutOddL_comm_cutOddR (l m : I.J₀) :
    cutOddL I R hc hw₁ hw₂ u l m * cutOddR I R hc hw₁ hw₂ u l m =
      cutOddR I R hc hw₁ hw₂ u l m * cutOddL I R hc hw₁ hw₂ u l m :=
  I.Rg.leftMulMat_rightMulMat_comm _ _ (I.hstrand R hc hr hw₁ hw₂ hv₀ hv₁).1 (u l) (u m)

/-- The number of multiplicity numbers of the typed `X` and its dual at the cut. -/
abbrev cutKX : ℕ := I.M (cutL (.odd false)) + I.M (cutL (.odd true)) + 1

include hc hr hw₁ hw₂ hv₀ hv₁ in
/-- **The inputs at the cut have a coherent matrix-unit gauge of type Q** (Lemma 17.27, type Q) at multiplicity two,
for an odd generator `u` central on the neutral fibre, of its own star, of the unit grade, squaring to the unit,
with algebraic multiplications (the conjuncts of `CutRecordCore.hqueer`), whose left multiplication on `A` the cup of
`A` slides to the transposed right one (`hslide`), the right one self-adjoint (`hRAH`): `A` takes the toggle of the bit
by the left multiplication, the toggle with the sign of the sector by the right one, and its parity; the typed `X` the
coherent basis of type Q of the left and right multiplications on it, when these are self-adjoint with square the read
projection and algebraic. -/
theorem exists_cutGaugeQ (hμ : I.μ = 2)
    (hu : ∀ a, gradingOp (I.par _ a a) *ᵥ u a = -u a)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (u a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (u a))
    (huu : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (u a) a (u a) =
      I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
    (hstar : ∀ a, I.Rg.fibreStar (cutMulG I.toCutPalData T R hc hw₁ hw₂) (cutUnitG I.toCutPalData T R hr hv₀ hv₁)
      (u a) = u a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ u a = u a)
    (hslide : ∀ l m, cutOddL I R hc hw₁ hw₂ u l m * cupQA I R l m = cupQA I R l m * (cutOddR I R hc hw₁ hw₂ u m l)ᵀ)
    (hRAH : ∀ l m, (cutOddR I R hc hw₁ hw₂ u l m)ᴴ = cutOddR I R hc hw₁ hw₂ u l m)
    (hAalg : ∀ l m i j, cutOddL I R hc hw₁ hw₂ u l m i j ∈ algNum)
    (hLH : ∀ l m, (cutOddLX I R u hcu hca h₁ h₂ h₃ h₄ false l m)ᴴ = cutOddLX I R u hcu hca h₁ h₂ h₃ h₄ false l m)
    (hRH : ∀ l m, (cutOddRX I R u false (hs false) (hs₁ false) (hs₂ false) l m)ᴴ =
      cutOddRX I R u false (hs false) (hs₁ false) (hs₂ false) l m)
    (hL2 : ∀ l m, cutOddLX I R u hcu hca h₁ h₂ h₃ h₄ false l m * cutOddLX I R u hcu hca h₁ h₂ h₃ h₄ false l m =
      I.readProjL R (.odd false) l m)
    (hR2 : ∀ l m, cutOddRX I R u false (hs false) (hs₁ false) (hs₂ false) l m *
      cutOddRX I R u false (hs false) (hs₁ false) (hs₂ false) l m = I.readProjL R (.odd false) l m)
    (hLalg : ∀ l m i j, cutOddLX I R u hcu hca h₁ h₂ h₃ h₄ false l m i j ∈ algNum)
    (hRalg : ∀ l m i j, cutOddRX I R u false (hs false) (hs₁ false) (hs₂ false) l m i j ∈ algNum)
    (hTalg : ∀ g l m i j, I.Tf (cutL .even) g l m i j ∈ algNum)
    (hmAlg : ∀ x : CompiledLetter Lf.period, ActsOn x → MatrixUnitAlg I.mL I.mR (cutL x))
    (hCalg : ∀ (x : CompiledLetter Lf.period) (l m : I.J₀) i j,
      cupKB (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) x l m i j ∈ algNum) :
    ∃ (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
      (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
      (multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2)
      (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
      (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
      (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
      (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin (2 * (2 * (2 * cutKX I))))
      (liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool)
      (πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l),
      CutGaugeQR (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even)) (I.ιA (cutL .even))
        I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX multX liveX πX
        (cutOddL I R hc hw₁ hw₂ u) (fun l m => gradingOp (I.par (.letter (cutL .even)) l m))
        (fun b l m => cutOddLX I R u hcu hca h₁ h₂ h₃ h₄ b l m)
        (fun b l m => cutOddRX I R u b (hs b) (hs₁ b) (hs₂ b) l m)
        (fun b l m => gradingOp (I.par (.letter (cutL (.odd b))) l m)) (qMultStd (cutKX I))
        (cutOddR I R hc hw₁ hw₂ u) := by
  classical
  obtain ⟨A⟩ := I.hread
  let _ := A.cQ; let _ := A.pQ; let _ := A.lQ; let _ := A.mQ; let _ := A.mpQ; let _ := A.mlQ; let _ := A.fd
  have hσ : Function.Injective (physLetterT T R) := (compiledLetterIdx Lf.period).symm.injective
  have : Nonempty I.Blk := ⟨(I.blkOf (I.tagIx (compiledLetterIdx Lf.period .even) 0)).1⟩
  have hA : MatrixUnitActs I.mL I.mR (cutL .even) := I.hmActA
  have hev : ActsOn (N := Lf.period) .even := Or.inl rfl
  have hodd : ∀ o, ActsOn (N := Lf.period) (.odd o) := fun o => Or.inr ⟨o, rfl⟩
  have hKX : ∀ (b : Bool) (l m : I.J₀), Fintype.card (I.Rg.Idx (.letter (cutL (.odd b))) l m) ≤ cutKX I :=
    fun b l m => by
      have h := I.hM (cutL (.odd b)) (letterX_ne_A (physRoles T R) (physLetterT T R) hσ b) l m
      cases b
      · exact h.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      · exact h.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hLd : ∀ (ℓ : LineLetter Lf.period) (a c : I.J₀),
      Fintype.card (I.Rg.Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) a c) ≤ 1 := fun ℓ a c =>
    (I.hlines ℓ a c).trans_le (by split <;> omega)
  have hC1 := fun (x : CompiledLetter Lf.period) (l m : I.J₀) =>
    cupKB_unitary_of_cupStandard (physRoles T R) I.Pp (cutLB T R) x (I.hcupStd x) l m
  -- the parity resolution of the multiplicity of `A`
  let Pm : Fin 2 → ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m)
      (I.Rg.Idx (.letter (cutL .even)) l m) ℂ := fun k l m => parityProj (I.par (.letter (cutL .even)) l m) k
  have hPm : MultResolution (I.Tf (cutL .even)) (I.mL (cutL .even)) (I.mR (cutL .even)) Pm :=
    cutMultResolution_parity I R hc hr hw₁ hw₂ hv₀ hv₁ u hμ hu hcen huu hgr
  have hPc : ∀ k l m, Pm k l m * cupQA I R l m = cupQA I R l m * (Pm k m l)ᵀ := fun k l m =>
    parityProj_cup _ _ _ (I.hcupPar R .even l m) k
  have hT := exists_cutGaugeMultTags (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR
    (I.Tf (cutL .even)) (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) (K := cutKX I) Pm hσ
    (fun g l m => I.TF.adjoint _ g l m) (fun g l m => I.TF.idem _ g l m)
    (fun g h l m hgh => I.TF.orth _ g h l m hgh) (fun l m => I.TF.sum _ l m) hPm hPc hTalg
    (fun g l m i p q => tagBlk_comm_units I.mL I.mR hA
      (fun g l m => tagGradeSum I.Tf I.grOf (cutL .even) (I.grOf _ g) l m)
      (I.Tf (cutL .even)) I.blkOf I.hTagBlk (fun g i p q l m => I.hGRm (I.grOf _ g) i p q l m) g i p q l m)
    (fun g l m => tagBlk_absorb I.mL I.mR hA
      (fun g l m => tagGradeSum I.Tf I.grOf (cutL .even) (I.grOf _ g) l m)
      (I.Tf (cutL .even)) I.blkOf I.hTagBlk g l m)
    I.hιA I.hιblk hA I.hmActX hmAlg hC1 (I.hC2 R) (I.hC3 R) hCalg (I.hmBend R) hKX hLd
  -- the part of type Q on `A`
  have hLn : ∀ (r : Fin Lf.period) (o : Bool),
      someL (physLetterT T R) ((physRoles T R).letter (.line r o)) ≠ cutL .even := fun r o h => by
    have := (physRoles T R).letter_injective (hσ (Option.some.inj h))
    simp at this
  obtain ⟨V, famA, multA, rowA, colA, blkX, rowX, colX, multX, liveX, πX, hGM, hlA, hrA, hres⟩ :=
    exists_cutGaugeQA (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
      (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) Pm
      (fun l m => parityProj_sum _) (fun l m => I.TF.sum _ l m) hT (cutOddL I R hc hw₁ hw₂ u)
      (fun l m => cutOddL_sq I R hc hr hw₁ hw₂ hv₀ hv₁ u huu l m)
      (fun l m => cutOddL_adj I R hc hr hw₁ hw₂ hv₀ hv₁ u hstar l m)
      (fun g l m => (cutOddL_comm_tag I R hc hr hw₁ hw₂ hv₀ hv₁ u hcen hgr g l m).symm)
      (fun i p q l m => cutOddL_comm_mL I R hc hr hw₁ hw₂ hv₀ hv₁ u hcen i p q l m)
      (fun i p q l m => cutOddL_comm_mR I R hc hw₁ hw₂ u i p q l m)
      (fun k l m => cutOddL_parity_swap I R hc hr hw₁ hw₂ hv₀ hv₁ u hu huu k l m)
      hAalg (cutOddR I R hc hw₁ hw₂ u) (fun l m => cutOddR_sq I R hc hr hw₁ hw₂ hv₀ hv₁ u huu l m) hRAH
      (fun g l m => (cutOddR_comm_tag I R hc hr hw₁ hw₂ hv₀ hv₁ u hcen hgr g l m).symm)
      (fun i p q l m => cutOddR_comm_mL I R hc hw₁ hw₂ u i p q l m)
      (fun i p q l m => cutOddR_comm_mR I R hc hr hw₁ hw₂ hv₀ hv₁ u hcen i p q l m)
      (fun k l m => cutOddR_parity_swap I R hc hr hw₁ hw₂ hv₀ hv₁ u hu huu k l m)
      (fun l m => cutOddL_comm_cutOddR I R hc hr hw₁ hw₂ hv₀ hv₁ u l m) hslide
      I.hιA (letterX_ne_A (physRoles T R) (physLetterT T R) hσ) hLn
  have hGrA : ∀ l m, V (cutL .even) l m * gradingOp (I.par (.letter (cutL .even)) l m) * (V (cutL .even) l m)ᴴ =
      diagonal fun c => (-1 : ℂ) ^ (multA l m c).val := fun l m => by
    have h0 : V (cutL .even) l m * parityProj (I.par (.letter (cutL .even)) l m) 0 * (V (cutL .even) l m)ᴴ =
        diagonal fun c => if multA l m c = 0 then 1 else 0 := hres 0 l m
    have h1 : V (cutL .even) l m * parityProj (I.par (.letter (cutL .even)) l m) 1 * (V (cutL .even) l m)ᴴ =
        diagonal fun c => if multA l m c = 1 then 1 else 0 := hres 1 l m
    rw [gradingOp_eq_parityProj_sub, Matrix.mul_sub, Matrix.sub_mul, h0, h1]
    exact diagonal_parity_sub _
  -- the multiplications on the typed `X`
  have hPXidem : ∀ l m, I.readProjL R (.odd false) l m * I.readProjL R (.odd false) l m =
      I.readProjL R (.odd false) l m := fun l m => I.hRPidem _ l m
  have hcupX0 : ∀ l m, cupKBX0 (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) l m *
      (cupKBX0 (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) l m)ᴴ = 1 := fun l m => (hC1 _ l m).2
  have hC1t : ∀ l m, cupKB (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) (.odd true) l m *
      (cupKB (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) (.odd true) l m)ᴴ = 1 := fun l m =>
    (hC1 _ l m).2
  have hGU : ∀ (o : Bool) i p q l m,
      gradingOp (I.par (.letter (cutL (.odd o))) l m) * I.mL (cutL (.odd o)) i p q l m =
          I.mL (cutL (.odd o)) i p q l m * gradingOp (I.par (.letter (cutL (.odd o))) l m) ∧
        gradingOp (I.par (.letter (cutL (.odd o))) l m) * I.mR (cutL (.odd o)) i p q l m =
          I.mR (cutL (.odd o)) i p q l m * gradingOp (I.par (.letter (cutL (.odd o))) l m) := fun o i p q l m => by
    have e1 := (I.hmPar (.odd o) (hodd o) i p q l m).1
    have e2 := (I.hmPar (.odd o) (hodd o) i p q l m).2
    rw [I.hupar2 hμ i p, I.hupar2 hμ i q] at e1 e2
    exact ⟨(comm_grading_of_even _ _ e1).symm, (comm_grading_of_even _ _ e2).symm⟩
  have htU : ∀ i p q l m,
      cutOddLX I R u hcu hca h₁ h₂ h₃ h₄ false l m * I.mL (cutL (.odd false)) i p q l m =
          I.mL (cutL (.odd false)) i p q l m * cutOddLX I R u hcu hca h₁ h₂ h₃ h₄ false l m ∧
        cutOddLX I R u hcu hca h₁ h₂ h₃ h₄ false l m * I.mR (cutL (.odd false)) i p q l m =
          I.mR (cutL (.odd false)) i p q l m * cutOddLX I R u hcu hca h₁ h₂ h₃ h₄ false l m := fun i p q l m => by
    have h := comm_units_of_transport
      (cupKB (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) (.odd true) l m) (hC1t l m)
      (cutOddLX I R u hcu hca h₁ h₂ h₃ h₄ false l m) (cutOddRX I R u true (hs true) (hs₁ true) (hs₂ true) m l)
      (cut_slideX I R u hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ true l m)
      (fun i p q => I.mL (cutL (.odd false)) i p q l m) (fun i p q => I.mR (cutL (.odd false)) i p q l m)
      (fun i p q => I.mL (cutL (.odd true)) i p q m l) (fun i p q => I.mR (cutL (.odd true)) i p q m l)
      (fun i p q => (I.hmBend R (.odd true) (hodd true) i p q l m).1)
      (fun i p q => (I.hmBend R (.odd true) (hodd true) i p q l m).2)
      (fun i p q => cutOddRX_comm_mL I R u true (hs true) (hs₁ true) (hs₂ true) i p q m l)
      (fun i p q => cutOddRX_comm_mR I R hc hr hw₁ hw₂ hv₀ hv₁ u true (hs true) (hs₁ true) (hs₂ true) hcen i p q m l)
      i p q
    exact ⟨h.1.symm, h.2.symm⟩
  have hcupG : ∀ l m, gradingOp (I.par (.letter (cutL (.odd true))) l m) * cupQX0 I R l m =
      cupQX0 I R l m * (gradingOp (I.par (.letter (cutL (.odd false))) m l))ᵀ := fun l m => by
    rw [gradingOp_transpose]
    exact grading_comm_of_even _ _ _ (I.hcupPar R (.odd false) l m)
  have hQ := exists_cutGaugeQ_of (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
    (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) hσ hGM
    (cutOddL I R hc hw₁ hw₂ u) (fun l m => gradingOp (I.par (.letter (cutL .even)) l m)) hlA hGrA I.hmActX
    (fun b i p q l m a c => (hmAlg (.odd b) (hodd b)).algL l m i p q a c)
    (fun b i p q l m a c => (hmAlg (.odd b) (hodd b)).algR l m i p q a c)
    (fun l m => hC1 (.odd false) l m) (fun l m => I.hC2 R (.odd false) l m)
    (fun l m i j => hCalg (.odd false) l m i j)
    (fun i p q l m => I.hmBend R (.odd false) (hodd false) i p q l m) (fun l m => hKX false l m)
    (fun b l m => cutOddLX I R u hcu hca h₁ h₂ h₃ h₄ b l m)
    (fun b l m => cutOddRX I R u b (hs b) (hs₁ b) (hs₂ b) l m)
    (fun b l m => gradingOp (I.par (.letter (cutL (.odd b))) l m))
    hLH hRH (fun l m => SymPlGH.Algebra.Super.gradingOp_herm) hL2 hR2
    (fun l m => SymPlGH.Algebra.Super.gradingOp_mul_self)
    (fun l m => mul_proj_of_sq _ _ (hLH l m) (hL2 l m) (hPXidem l m))
    (fun l m => mul_proj_of_sq _ _ (hRH l m) (hR2 l m) (hPXidem l m))
    (fun l m => (I.hparMap ⟨I.RP (compiledLetterIdx Lf.period (.odd false)), I.toCutPalData.RP_memB _⟩ l m).symm)
    (fun l m => cut_leftMulMat_rightMulMat_X I.toCutPalData A.R T R I.Rg false (hcu false) (hca false) (h₁ false)
      (h₂ false) (h₃ false) (h₄ false) (hs false) (hs₁ false) (hs₂ false) (u l) (u m))
    (fun l m => I.Rg.leftMulMat_grading_anti' I.par I.hparMap I.hparJ _ (u l) (hu l) m)
    (fun l m => I.Rg.rightMulMat_grading_anti I.par I.hparMap I.hparJ _ (u m) (hu m) l)
    htU
    (fun i p q l m => ⟨(cutOddRX_comm_mL I R u false (hs false) (hs₁ false) (hs₂ false) i p q l m).symm,
      (cutOddRX_comm_mR I R hc hr hw₁ hw₂ hv₀ hv₁ u false (hs false) (hs₁ false) (hs₂ false) hcen i p q
        l m).symm⟩)
    (fun i p q l m => hGU false i p q l m) hLalg hRalg
    (fun l m a b => gradingOp_mem_algNum _ a b)
    (fun l m => cut_slideX I R u hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ false l m)
    (fun l m => cut_slideX_mid I R u hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ l m) hcupG
  obtain ⟨V', blkX', rowX', colX', multX', liveX', πX', hQ', hVA⟩ := hQ
  refine ⟨V', famA, multA, rowA, colA, blkX', rowX', colX', multX', liveX', πX', hQ', fun l m => ?_⟩
  rw [hVA, gaugeSgA_congr (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) famA (fun l m => by rw [hVA])]
  exact hrA l m

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
