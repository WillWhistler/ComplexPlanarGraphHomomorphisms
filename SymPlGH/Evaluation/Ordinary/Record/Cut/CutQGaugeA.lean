module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQOddGen
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeQExists
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The gauge of type Q on `A` at the cut

See Lemma 17.27.

A coherent matrix-unit gauge of the tags cut by a resolution of the multiplicity of `A` gives, for two commuting
self-adjoint involutions `l`, `r` of `A` commuting with the tags and the units, exchanging the two projections of the
resolution, `l` with algebraic entries, the cup sliding `l` to the transposed `r`, a coherent matrix-unit gauge with
multiplicity in which `l` is the plain toggle of the multiplicity number, `r` the toggle with the sign `(-1)^σ` of the
sector of the tag, the cup the partner matching with the sign `(-1)^(σ c)`, and the resolution the coordinate
projection (`exists_cutGaugeQA`). At the cut the left and the right multiplications by the odd generator are such
involutions for the parity resolution: they are self-adjoint, the generator being its own star (`cutOddL_adj`,
`cutOddR_adj`), square to the identity (`cutOddL_sq`, `cutOddR_sq`), commute (`cutOddL_comm_cutOddR`) and exchange the
parity projections, being odd (`cutOddL_parity_swap`, `cutOddR_parity_swap`).
-/

@[expose] public section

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
open scoped Matrix Kronecker

namespace Ribbon

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Generic

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (σ' : Fin T.letters → ι)
  (LB : LetterBends ρ F σ') {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  {G' : Type} [Fintype G'] [DecidableEq G']
  (TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
  (ιg : G' → G') (blkOf : G' → Blk × Blk) {K : ℕ}
  (PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ)

open scoped Notation.LA_strands

/-- **A coherent matrix-unit gauge of type Q on `A` exists** (Section 17, Clifford summands) from a coherent
matrix-unit gauge of the tags cut by a resolution of the multiplicity, for commuting self-adjoint involutions `U`,
`UR` commuting with the tags and the units and exchanging the projections of the resolution, `U` with algebraic
entries, the cup sliding `U` to the transposed `UR`: `U` is the plain toggle of the multiplicity
number, `UR` the toggle with the sign of the sector of
the tag read from the cup (`gaugeSgA`), and the resolution the coordinate projection. -/
theorem exists_cutGaugeQA
    (Pm : Fin 2 → ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ)
    (hsumP : ∀ l m, ∑ k, Pm k l m = 1) (hsumT : ∀ l m, ∑ g, TA g l m = 1)
    (hT : ∃ (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
      (fam₂ : ∀ l m : J₀, R.Idx (.letter LA) l m → G' × Fin 2)
      (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B)
      (blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk)
      (rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B)
      (multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K)
      (liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool)
      (πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l),
      CutGaugeM ρ P σ' LB ML MR (multTags ρ σ' TA Pm) (fun g => (ιg g.1, g.2)) (fun g => blkOf g.1) PX V fam₂
        rowA colA blkX rowX colX multX liveX πX)
    (U : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ)
    (hU2 : ∀ l m, U l m * U l m = 1) (hUadj : ∀ l m, (U l m)ᴴ = U l m)
    (hUT : ∀ g l m, TA g l m * U l m = U l m * TA g l m)
    (hUL : ∀ i p q l m, ML LA i p q l m * U l m = U l m * ML LA i p q l m)
    (hUR : ∀ i p q l m, MR LA i p q l m * U l m = U l m * MR LA i p q l m)
    (hUP : ∀ k l m, U l m * Pm k l m = Pm (k + 1) l m * U l m)
    (hUalg : ∀ l m i j, U l m i j ∈ algNum)
    (UR : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ)
    (hR2 : ∀ l m, UR l m * UR l m = 1) (hRadj : ∀ l m, (UR l m)ᴴ = UR l m)
    (hRT : ∀ g l m, TA g l m * UR l m = UR l m * TA g l m)
    (hRL : ∀ i p q l m, ML LA i p q l m * UR l m = UR l m * ML LA i p q l m)
    (hRR : ∀ i p q l m, MR LA i p q l m * UR l m = UR l m * MR LA i p q l m)
    (hRP : ∀ k l m, UR l m * Pm k l m = Pm (k + 1) l m * UR l m)
    (hLR : ∀ l m, U l m * UR l m = UR l m * U l m)
    (hslide : ∀ l m, U l m * cupKBA ρ P.fibre σ' LB l m = cupKBA ρ P.fibre σ' LB l m * (UR m l)ᵀ)
    (hι : Function.Involutive ιg) (hX : ∀ b, letterX ρ σ' b ≠ LA)
    (hLn : ∀ (r : Fin N) (o : Bool), someL σ' (ρ.letter (.line r o)) ≠ LA) :
    ∃ (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
      (famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G') (multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2)
      (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B)
      (blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk)
      (rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B)
      (multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K)
      (liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool)
      (πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l),
      CutGaugeMult ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX ∧
      (∀ l m, V LA l m * U l m * (V LA l m)ᴴ = Matrix.of fun c' c => if famA l m c' = famA l m c ∧
        multA l m c' = multA l m c + 1 ∧ rowA l m c' = rowA l m c ∧ colA l m c' = colA l m c then 1 else 0) ∧
      (∀ l m, V LA l m * UR l m * (V LA l m)ᴴ = Matrix.of fun c' c => if famA l m c' = famA l m c ∧
        multA l m c' = multA l m c + 1 ∧ rowA l m c' = rowA l m c ∧ colA l m c' = colA l m c then
          (-1 : ℂ) ^ (gaugeSgA ρ P σ' LB V famA l m (famA l m c)).val else 0) ∧
      ∀ k l m, V LA l m * Pm k l m * (V LA l m)ᴴ = diagonal fun c => if multA l m c = k then 1 else 0 := by
  obtain ⟨V, fam₂, rowA, colA, blkX, rowX, colX, multX, liveX, πX, hG⟩ := hT
  have hGM := cutGaugeMult_of_tags ρ P σ' LB ML MR TA ιg blkOf PX Pm hsumP hG
  have hPd := gauge_res_diag ρ P σ' LB ML MR TA ιg blkOf PX Pm hsumT hG
  have hG0 := cutGaugeMult_of_tags_sgA ρ P σ' LB ML MR TA ιg blkOf PX Pm hG
  exact ⟨gaugeQ ρ σ' (multA := fun l m c => (fam₂ l m c).2) U (V := V), fun l m c => (fam₂ l m c).1,
    fun l m c => (fam₂ l m c).2, rowA, colA, blkX, rowX, colX, multX, liveX, πX,
    cutGaugeMult_gaugeQ ρ P σ' LB ML MR TA ιg blkOf PX hGM Pm hPd U hU2 hUadj hUT hUL hUR hUP UR hR2 hRadj hRT hRL hRR
        hRP hLR hG0 hUalg hslide hι hX hLn,
    gaugeQ_leftQA ρ P σ' LB ML MR TA ιg blkOf PX hGM Pm hPd U hU2 hUadj hUT hUL hUR hUP, gaugeQ_rightQA ρ P σ' LB ML
        MR TA ιg blkOf PX hGM Pm hPd U hU2 hUadj hUT hUL hUR hUP UR hR2 hRadj hRT hRL hRR hRP hLR hG0 hslide hι,
    fun k => gaugeQ_res ρ P σ' LB ML MR TA ιg blkOf PX hGM Pm hPd U hU2 hUadj hUT hUL hUR hUP k⟩

end Generic

section Cut

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk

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

include hr hv₀ hv₁ in
/-- **The left multiplication by the odd generator is self-adjoint**, the generator being its own star. -/
theorem cutOddL_adj
    (hstar : ∀ a, I.Rg.fibreStar (cutMulG I.toCutPalData T R hc hw₁ hw₂) (cutUnitG I.toCutPalData T R hr hv₀ hv₁)
      (u a) = u a) (l m : I.J₀) :
    (cutOddL I R hc hw₁ hw₂ u l m)ᴴ = cutOddL I R hc hw₁ hw₂ u l m := by
  rw [cutOddL, I.Rg.leftMulMat_conjTranspose_star _ _ _ (I.hstrand R hc hr hw₁ hw₂ hv₀ hv₁).2.1
    (I.hstrand R hc hr hw₁ hw₂ hv₀ hv₁).2.2.2, hstar]

include hr hv₀ hv₁ in
/-- **The left multiplication by the odd generator exchanges the parity projections of `A`.** -/
theorem cutOddL_parity_swap (hu : ∀ a, gradingOp (I.par _ a a) *ᵥ u a = -u a)
    (huu : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (u a) a (u a) =
      I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a) (k : Fin 2) (l m : I.J₀) :
    cutOddL I R hc hw₁ hw₂ u l m * parityProj (I.par (.letter (cutL .even)) l m) k =
      parityProj (I.par (.letter (cutL .even)) l m) (k + 1) * cutOddL I R hc hw₁ hw₂ u l m := by
  have h2 := cutOddL_sq I R hc hr hw₁ hw₂ hv₀ hv₁ u huu l m
  have hs := parityProj_swap (I.par (.letter (cutL .even)) l m) (cutOddL I R hc hw₁ hw₂ u l m) h2
    (by rw [cutOddL_grading I R hc hw₁ hw₂ u hu l m, neg_neg]) k
  rw [← hs, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]

end Cut

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
