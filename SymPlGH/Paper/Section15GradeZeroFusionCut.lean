module

public import SymPlGH.Evaluation.Odd.Record.FineCutCarriers
public import SymPlGH.Paper.ComponentGrades.Strand

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.29 (Step 4) read in the coordinates of a component: the fusion rule for the numbered parts

At a component `c` of the fine opening (`FineCut`) the opened fine strand of each side is a strand component
(`FineCut.strands`), whose numbers form the group of the grades with the fusion rule
`μ (Π_γ ⊗ Π_γ') μ^* = s⁻¹ Π_(γ+γ')` (`ComponentGrades.StrandComponent.fusion_gram`). Here the rule is read in
the flat coordinates `Fin r × D` of the opened strand: the numbered part `Π_γ` is `Wᴴ Θ_γ W`, `Θ_γ` the opened
reader at the slot `γ` and `W = V ⊗ 1` the coordinates of the component, and the product is the corner product
`m_F` of the opened strand.

* `fineCut_fusion_flat`: **the fusion rule in the flat coordinates of the component**,
  `m_F (Π_γ ⊗ Π_γ') m_F^* = s⁻¹ Π_(γ+γ')`, for each side.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair
  SymPlGH.Decision.Spaces.Pair.BalObj SymPlGH.Even.Record
open scoped Kronecker

attribute [local instance] SymPlGH.Evaluation.Odd.Fine.StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

/-- The opened fine strand of the side `p` at the component: the strand component of the side. -/
def cutStrand : (p : Bool) → SymPlGH.Evaluation.Odd.Fine.StrandComponent (d.fineRead c.R c.hV c.hp c.pass c.hk)
  | true => c.strands.KR
  | false => c.strands.KL

/-- The numbers of the side `p` at the component are the slots of its code. -/
theorem cutStrand_ι (p : Bool) : (cutStrand c p).ι = Fin (d.codeFamily.slotCount c.sort p) := by
  cases p <;> rfl

/-- The numbered part `Θ_γ` of the side `p` at the slot `γ`, on `Fin k × D`: the opened reader at the slot. -/
abbrev cutTheta (p : Bool) (γ : Fin (d.codeFamily.slotCount c.sort p)) :
    Matrix (Fin c.k × FineProbeLabel S T p) (Fin c.k × FineProbeLabel S T p) ℂ :=
  carrierSlotReader c.R (d.strandCarrier p) (d.strandReader p) γ

/-- The coordinates `W = V ⊗ 1` of the component on the strand of the side `p`. -/
abbrev cutW (p : Bool) : Matrix (Fin c.k × FineProbeLabel S T p) (Fin c.r × FineProbeLabel S T p) ℂ :=
  c.V ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)

theorem cutStrand_A (p : Bool) :
    (cutStrand c p).A = d.fineAlgebra c.R c.hV c.hp c.pass p := by
  cases p <;> rfl

theorem bflat_cutMul (p : Bool) :
    bflat (d.fineAlgebra c.R c.hV c.hp c.pass p).mul = (d.strandLetters c.R c.hV c.hp c.pass p).mF :=
  bflat_openedFrobeniusAlgebra_mul _ p

theorem bflat_cutProj (p : Bool) (γ : Fin (d.codeFamily.slotCount c.sort p)) :
    bflat (d.fineProj c.R c.hV c.hp c.pass p γ) = (cutW c p)ᴴ * cutTheta c p γ * cutW c p :=
  OpenedLetterData.bflat_compressEnd (carrierSlotReader_commutes c.R d.strandCarrier c.hV c.hp
    d.strandCarrier_magic d.strandCarrier_rowUnit c.pass p (d.strandReader p) γ)

/-- A map read flat is balanced on its source. -/
theorem bflat_mul_bP {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} {L : Type}
    {A : L → BimCat Fr} {X Y : BalObj A} (f : X ⟶ Y) :
    bflat f * bP A X.word = bflat f := by
  unfold bflat
  rw [← bQ_range]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (bQ X)ᴴ (bQ X), bQ_iso, Matrix.one_mul]

theorem bflat_tensor_mul_bP {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} {L : Type}
    {A : L → BimCat Fr} {X X' Y : BalObj A} (f : X ⊗ X' ⟶ Y) :
    bflat f * bP A (X.word.tensor X'.word) = bflat f :=
  bflat_mul_bP f

/-- **The fusion rule in the flat coordinates of the component**: for each side,
`m_F (Π_γ ⊗ Π_γ') m_F^* = s⁻¹ Π_(γ+γ')`, the flat readings of the corner product and of the numbered parts. -/
theorem fineCut_fusion_flat (p : Bool) (a b : (cutStrand c p).ι) :
    bflat (cutStrand c p).A.mul * (bflat ((cutStrand c p).proj a) ⊗ₖ bflat ((cutStrand c p).proj b)) *
        (bflat (cutStrand c p).A.mul)ᴴ =
      ((cutStrand c p).s : ℂ)⁻¹ • bflat ((cutStrand c p).proj (a + b)) := by
  have h := congrArg bflat (SymPlGH.Paper.ComponentGrades.StrandComponent.fusion_gram (cutStrand c p) a b)
  rw [bflat_comp, bflat_comp, bflat_adjoint, bflat_tensor, bflat_smul, ← Matrix.mul_assoc,
    bflat_tensor_mul_bP] at h
  exact h

end SymPlGH.Paper.Section15Steps
