module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyProof
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeExists

/-!
# The graded matrix-unit gauge at the cut on balanced blocks of type M

Lemma 17.27 (homogeneous matrix units; matrix summands); Lemma 17.16. On blocks of type M
with multiplicity one on the corners of `A`, the inputs at the cut carry, on a first record field, a coherent
matrix-unit gauge whose unitaries carry the grading of the fibre to a diagonal parity of the coordinates
(`exists_cutGaugeMPar_inputs`): the matrix units are homogeneous (`hmPar`), the read projections of the typed `X` are
even, being fibres of generated maps (`readProjL_even`), and the tags of `A` and the cups are even (`hTf`, `hcup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open SymPlGH.Algebra.Super (gradingOp sgn)
open Matrix
open scoped Matrix Kronecker

namespace Ribbon

section OddGauge

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fJ CutRecordCore.dJ
  CutRecordCore.aG CutRecordCore.nD CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.nB CutRecordCore.fBlk
  CutRecordCore.dBlk

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

/-- **The read projections of the letters are even**: they are the fibres of generated maps. -/
theorem readProjL_even [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (x : CompiledLetter Lf.period) (l m : I.J₀) :
    I.readProjL R x l m * gradingOp (I.par (.letter (someL (physLetterT T R) ((physRoles T R).letter x))) l m) =
      gradingOp (I.par (.letter (someL (physLetterT T R) ((physRoles T R).letter x))) l m) * I.readProjL R x l m :=
  I.hparMap _ l m

/-- **A graded coherent matrix-unit gauge at the cut on a first record field** (Lemma 17.27, matrix summands): on
blocks of type M with multiplicity one on the corners of `A`, when the tags of `A` and the cups are even, a
first record field carries a coherent matrix-unit gauge (`CutGaugeM`) whose unitaries carry the grading of the
fibre to the parities of the indices and of the multiplicities (`CutGaugeMPar`). -/
theorem exists_cutGaugeMPar_inputs [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) (hμ : I.μ = 1) {extra : Finset ℂ} (R₁ : PhysRecordField P (physCover T extra))
    (hσ₁ : Function.Injective (physLetterT T R₁))
    (hTf : ∀ g l m, I.Tf (cutL .even) g l m * gradingOp (I.par (.letter (cutL .even)) l m) =
      gradingOp (I.par (.letter (cutL .even)) l m) * I.Tf (cutL .even) g l m)
    (hcup : ∀ x l m,
      gradingOp (I.par (.letter (someL (physLetterT T R₁) ((physRoles T R₁).letter (CompiledLetter.dualL x)))) l m) *
          cupKB (physRoles T R₁) I.Pp.fibre (physLetterT T R₁) (cutLB T R₁) x l m *
          gradingOp (I.par (.letter (someL (physLetterT T R₁) ((physRoles T R₁).letter x))) m l) =
        cupKB (physRoles T R₁) I.Pp.fibre (physLetterT T R₁) (cutLB T R₁) x l m) :
    ∃ (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
      (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
      (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
      (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
      (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
      (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m →
        Fin (I.M (cutL (.odd false)) + I.M (cutL (.odd true)) + 1))
      (liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool)
      (πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l)
      (τA : I.J₀ → I.J₀ → I.Gy (cutL .even) → ZMod 2)
      (multPar : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin (I.M (cutL (.odd false)) + I.M (cutL (.odd true)) + 1) →
        ZMod 2),
      CutGaugeM (physRoles T R₁) I.Pp (physLetterT T R₁) (cutLB T R₁) I.mL I.mR (I.Tf (cutL .even))
          (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R₁ (.odd b) l m) V famA rowA colA blkX rowX colX
          multX liveX πX ∧
        CutGaugeMPar (physRoles T R₁) (physLetterT T R₁) (I.ιA (cutL .even)) I.blkOf (fun y => I.par (.letter y))
          I.upar V
          famA rowA colA blkX rowX colX multX τA multPar := by
  have hMA : I.M (cutL .even) = I.B * I.B := by rw [I.hMA, hμ, Nat.mul_one]
  have hA : MatrixUnitActs I.mL I.mR (cutL .even) := I.hmActA
  have : Nonempty I.Blk := ⟨(I.blkOf (I.tagIx (compiledLetterIdx Lf.period .even) 0)).1⟩
  have hKX : ∀ (b : Bool) (l m : I.J₀), Fintype.card (I.Rg.Idx (.letter (cutL (.odd b))) l m) ≤
      I.M (cutL (.odd false)) + I.M (cutL (.odd true)) + 1 := fun b l m => by
    have h := I.hM (cutL (.odd b)) (letterX_ne_A (physRoles T R₁) (physLetterT T R₁) hσ₁ b) l m
    cases b
    · exact h.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · exact h.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hLd : ∀ (ℓ : LineLetter Lf.period) (a c : I.J₀),
      Fintype.card (I.Rg.Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) a c) ≤ 1 := fun ℓ a c =>
    (I.hlines ℓ a c).trans_le (by split <;> omega)
  exact exists_cutGaugeMPar (physRoles T R₁) I.Pp (physLetterT T R₁) (cutLB T R₁) I.mL I.mR (I.Tf (cutL .even))
      (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R₁ (.odd b) l m)
      (K := I.M (cutL (.odd false)) + I.M (cutL (.odd true)) + 1) (fun y => I.par (.letter y)) I.upar hσ₁
      (fun g l m => I.TF.adjoint _ g l m) (fun g l m => I.TF.idem _ g l m)
      (fun g h l m hgh => I.TF.orth _ g h l m hgh) (fun l m => I.TF.sum _ l m)
      (fun g l m => (I.TF.rank _ g l m).trans_eq hMA) I.halg
      (fun g l m i p q => tagBlk_comm_units I.mL I.mR hA
        (fun g l m => tagGradeSum I.Tf I.grOf (cutL .even) (I.grOf _ g) l m)
        (I.Tf (cutL .even)) I.blkOf I.hTagBlk (fun g i p q l m => I.hGRm (I.grOf _ g) i p q l m) g i p q l m)
      (fun g l m => tagBlk_absorb I.mL I.mR hA
        (fun g l m => tagGradeSum I.Tf I.grOf (cutL .even) (I.grOf _ g) l m)
        (I.Tf (cutL .even)) I.blkOf I.hTagBlk g l m)
      I.hιA I.hιblk hA I.hmActX I.hmAlg
      (fun x l m => cupKB_unitary_of_cupStandard (physRoles T R₁) I.Pp (cutLB T R₁) x (I.hcupStd x) l m)
      (I.hC2 R₁) (I.hC3 R₁) (I.hCalg R₁) (I.hmBend R₁) hKX hLd hTf I.hmPar
      (fun b l m => readProjL_even I R₁ (.odd b) l m) hcup

end OddGauge

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
