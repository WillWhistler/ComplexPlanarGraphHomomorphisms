module

public import SymPlGH.Evaluation.Odd.Fine.LabelOpening
public import SymPlGH.Evaluation.Odd.Fine.HostOpening
public import SymPlGH.Evaluation.Odd.Fine.ComponentFusion
public import SymPlGH.Evaluation.Odd.Fine.HostChartFlat

/-!
# The opening of the labels of the fine host (Lemma 15.16)

Lemma 15.16 (the fine host `C := D_R ⊗ D_L` and its chart, with its product).

At the fine data the two carriers are the strands `D_R`, `D_L`, the natural product is the product
`(μ_R ⊗ μ_L)(1 ⊗ τ ⊗ 1)` of the fine host (`FineCodeData.hostProductMat`) and the natural unit is the column of
ones of the two strands (`FineCodeData.hostUnitMat`). The opening `L` of the labels
(`FineCodeData.fineLabelOpening`) carries them to the product and the unit of the host of the two opened
strands:

* `fineLabelOpening_mul`: `L μ₀ = hostFlatMul (L ⊗ L)` (by `cutStrands_hostMul`);
* `fineLabelOpening_unit`: `L u₀ = hostFlatUnit` (by `codeUnit_eq` on both strands);
* `fineLabelOpening_iso`: `Lᴴ L = |Vᴴ η|² · 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open SymPlGH.Even.Record SymPlGH.Evaluation.Symmetric
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

variable (S T) in
/-- **The unit of the fine host**: the column of ones of the two strands, `(1 ⊗ 1_L) ρᴴ 1_R`. -/
def hostUnitMat : Matrix (FineProbeLabel S T true × FineProbeLabel S T false) Unit ℂ :=
  ((1 : Matrix (FineProbeLabel S T true) (FineProbeLabel S T true) ℂ) ⊗ₖ onesCol (FineProbeLabel S T false)) *
    (CodeFamily.Carrier.rightUnitorMat (FineProbeLabel S T true))ᴴ * onesCol (FineProbeLabel S T true)

/-- **The unit of the fine host is natural for the codes.** -/
theorem hostUnitMat_hom :
    CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC d.codeFamily)
      ((d.strandCarrier true).tensor (d.strandCarrier false)) (hostUnitMat S T) := by
  have h := ((d.strand_hom_unit true).comp (CodeFamily.Carrier.hom_rightUnitor (d.strandCarrier true)).adjoint).comp
    ((CodeFamily.Carrier.Hom.id (d.strandCarrier true)).kron (d.strand_hom_unit false))
  rw [← Matrix.mul_assoc] at h
  exact h

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- **The opening of the labels of the fine host** `y ↦ Φ⁻¹ ((Vᴴ η) ⊗ y)`. -/
abbrev fineLabelOpening :
    Matrix (labelHost R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)).bim.ι
      (FineProbeLabel S T true × FineProbeLabel S T false) ℂ :=
  labelOpening R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)
    (d.pass_strands R hV hp pass true false)

/-- **The opening of the labels of the fine host is a scaled isometry.** -/
theorem fineLabelOpening_iso :
    ((d.fineLabelOpening R hV hp pass)ᴴ * d.fineLabelOpening R hV hp pass :
      Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
        (FineProbeLabel S T true × FineProbeLabel S T false) ℂ) =
      (((Vᴴ * R.unitCol : Matrix (Fin r) Unit ℂ)ᴴ * (Vᴴ * R.unitCol : Matrix (Fin r) Unit ℂ) :
        Matrix Unit Unit ℂ) () ()) •
        (1 : Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
          (FineProbeLabel S T true × FineProbeLabel S T false) ℂ) :=
  labelOpening_iso R _ _ hV hp _ _ _

variable (hk : 0 < (cornerRefFrobenius hV).k)
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
  (vacR : Fin (d.codeFamily.slotCount sort true)) (vacL : Fin (d.codeFamily.slotCount sort false))
  (hzR : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R true vacR (d.root true)) = Vᴴ)
  (hzL : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R false vacL (d.root false)) = Vᴴ)
  (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)
/-- **The opening of the labels carries the product of the fine host to the flat host product.** -/
theorem fineLabelOpening_mul :
    (d.fineLabelOpening R hV hp pass * d.hostProductMat :
      Matrix (labelHost R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)).bim.ι
        ((FineProbeLabel S T true × FineProbeLabel S T false) ×
          (FineProbeLabel S T true × FineProbeLabel S T false)) ℂ) =
      (show Matrix (labelHost R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)).bim.ι
          ((labelHost R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)).bim.ι ×
            (labelHost R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)).bim.ι) ℂ
        from hostFlatMul (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).host) *
        (d.fineLabelOpening R hV hp pass ⊗ₖ d.fineLabelOpening R hV hp pass) := by
  have e : (show Matrix (labelHost R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true)
        (pass false)).bim.ι ((labelHost R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true)
          (pass false)).bim.ι × (labelHost R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true)
            (pass false)).bim.ι) ℂ
        from hostFlatMul (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).host) =
      flatMul (hostMulOf R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)
        (d.pass_strands R hV hp pass true false) d.hostProduct_hom
        (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass true false)
          (d.pass_strands R hV hp pass true false))) := by
    have hm : BimCat.mat (BalObj.hom (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).host.mul) =
        BimCat.mat (hostMulOf R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)
          (d.pass_strands R hV hp pass true false) d.hostProduct_hom
          (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass true false)
            (d.pass_strands R hV hp pass true false))) := by
      change BimCat.mat (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).hostMul = _
      rw [cutStrands_hostMul]
      rfl
    dsimp only
    unfold hostFlatMul flatMul
    rw [hm]
    rfl
  rw [e]
  exact labelOpening_mul R _ _ hV hp _ _ _ d.hostProduct_hom _


/-- **The opening of the labels carries the unit of the fine host to the flat host unit.** -/
theorem fineLabelOpening_unit :
    (d.fineLabelOpening R hV hp pass * hostUnitMat S T :
      Matrix (labelHost R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)).bim.ι
        Unit ℂ) =
      (show Matrix (labelHost R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)).bim.ι
          Unit ℂ from hostFlatUnit (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).host) := by
  have h2 : hostUnitOf R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)
      (d.pass_strands R hV hp pass true false) d.hostUnitMat_hom (d.passes_unitC R hV) =
      (λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫
        (openedUnitOf (hp := hp) (d.passes_unitC R hV) (d.strandCarrier true) (d.strand_hom_unit true) (pass true) ⊗ₘ
          openedUnitOf (hp := hp) (d.passes_unitC R hV) (d.strandCarrier false) (d.strand_hom_unit false)
            (pass false)) := by
    refine (hostUnitOf_eq_hostUnit R hV hp (d.strand_hom_unit true) (d.strand_hom_unit false)
      d.hostUnitMat_hom (d.hostPasses R hV hp pass) rfl).trans ?_
    rw [hostUnit, MonoidalCategory.tensorHom_def]
  have hR := congrArg (fun u => BimCat.mat (BalObj.hom u)) (d.codeUnit_eq R hV hp pass true)
  have hL := congrArg (fun u => BimCat.mat (BalObj.hom u)) (d.codeUnit_eq R hV hp pass false)
  beta_reduce at hR hL
  rw [labelOpening_unit R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)
    (d.pass_strands R hV hp pass true false) d.hostUnitMat_hom (d.passes_unitC R hV), h2]
  dsimp only
  unfold hostFlatUnit
  change _ = BimCat.mat ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫
    (BalObj.hom (d.codeAlgebra R hV hp pass true).unit ⊗ₘ BalObj.hom (d.codeAlgebra R hV hp pass false).unit)) *
      refCol (cornerRefFrobenius hV)
  rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_tensorHom', BimCat.mat_tensorHom', hR, hL]
  rfl

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
