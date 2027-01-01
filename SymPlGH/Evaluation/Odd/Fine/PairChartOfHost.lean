module

public import SymPlGH.Evaluation.Odd.Fine.WireEndAction

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pair chart of a label algebra through a chart of a host onto the double cut of a wire (Lemma 15.16)

Lemma 15.16 (with the product `X ∘ Y := m^(-1/2) X Y` and the unit `m^(1/2) I_V`, `G` is an
algebra isomorphism from the fine host `C := D_R ⊗ D_L` onto `Z`; `C := S Sᵛ = e F_A(V) F_A(V)ᵛ e`, with the
product contracting the adjacent `Sᵛ S` by `m^(-1/2) ev`, is the fine host with its product).

Let `ι : H → M Mᵛ` be a chart of a host `(H, μ, u)` into the endomorphism algebra `M.dualEnd c` of a wire `M`,
carrying the product and the unit of `H` to those of `M Mᵛ`. The action `x ↦ c⁻¹ (ι x)_(s t)` of the host on the wire
(`hostWireAct`) is multiplicative for the flat product of `H` and unital (`hostWireAct_mul`,
`hostWireAct_unit`).

For a label algebra `(m, η)` on a type `Lab` and a map `B` of its labels into the coordinates of `H`, carrying `m` to
the flat product of `H` and `η` to the flat unit, the pair chart `L := E (ι B)` in the Kronecker coordinates of `M ⊗ M`
(`pairChartOfHost`) carries the product of the label algebra to `c⁻¹` times the composition of operators of the wire
(`pairChartOfHost_mul`) and its unit to `c` times the identity (`pairChartOfHost_unit`), and it is isometric up to the
scalar of `ι B` (`pairChartOfHost_iso`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Pair.BalObj
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

variable (M : BimCat F) {H : BimCat F}

/-- **The action of the host on the wire through a chart**: `x ↦ c⁻¹ (ι x)_(s t)`. -/
def hostWireAct (c : ℂ) (ι : H ⟶ M ⊗ dualObj M) (x : Matrix H.bim.ι Unit ℂ) : Matrix M.bim.ι M.bim.ι ℂ :=
  c⁻¹ • vecOp (BimCat.pairE M * (mat ι * x))

/-- **The action of the host on the wire through a multiplicative chart is multiplicative** for the flat product. -/
theorem hostWireAct_mul (c : ℂ) (μ : H ⊗ H ⟶ H) (ι : H ⟶ M ⊗ dualObj M)
    (hmul : (ι ⊗ₘ ι) ≫ (M.dualEnd c).mul = μ ≫ ι) (a b : Matrix H.bim.ι Unit ℂ) :
    hostWireAct M c ι (frobeniusLeftAction (flatMul μ) a * b) = hostWireAct M c ι a * hostWireAct M c ι b := by
  have hm := flatMul_chart ι μ (M.dualEnd c).mul hmul
  have hact : actVec (A := M ⊗ dualObj M) (S := M) (M.dualEnd c).wireAct
      (frobeniusLeftAction (flatMul (A := M ⊗ dualObj M) (M.dualEnd c).mul) (mat ι * a) * (mat ι * b)) =
      actVec (A := M ⊗ dualObj M) (S := M) (M.dualEnd c).wireAct (mat ι * a) *
        actVec (A := M ⊗ dualObj M) (S := M) (M.dualEnd c).wireAct (mat ι * b) :=
    actVec_mul _ _ (M.dualEnd c).wireAct_assoc _ _
  have key := (BimCat.actVec_wireAct_dualEnd M c _).symm.trans (hact.trans
    (congrArg₂ (· * ·) (BimCat.actVec_wireAct_dualEnd M c (mat ι * a))
      (BimCat.actVec_wireAct_dualEnd M c (mat ι * b))))
  unfold hostWireAct
  rw [← key]
  congr 3
  rw [frobeniusLeftAction, frobeniusLeftAction, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (flatMul μ),
    hm, Matrix.mul_assoc, kron_mul_insertLeftUnit]

/-- **The action of the host on the wire through a unital chart is unital.** -/
theorem hostWireAct_unit {c : ℂ} (hc : c ≠ 0) (u : 𝟙_ (BimCat F) ⟶ H) (ι : H ⟶ M ⊗ dualObj M)
    (hunit : u ≫ ι = (M.dualEnd c).unit) : hostWireAct M c ι (mat u * refCol F) = 1 := by
  have hu : (λ_ M).hom = ((M.dualEnd c).unit ▷ M) ≫ (M.dualEnd c).wireAct := by
    have h := (M.dualEnd c).wireAct_unit (dualEnd_snake hc)
    rw [Iso.inv_comp_eq, Category.comp_id] at h
    exact h.symm
  have h1 : actVec (A := M ⊗ dualObj M) (S := M) (M.dualEnd c).wireAct (mat (M.dualEnd c).unit * refCol F) = 1 :=
    actVec_unit _ _ hu
  have h2 := (BimCat.actVec_wireAct_dualEnd M c (mat (M.dualEnd c).unit * refCol F)).symm.trans h1
  unfold hostWireAct
  rw [← Matrix.mul_assoc (mat ι)]
  rw [show mat ι * mat u = mat (M.dualEnd c).unit by rw [← hunit]; rfl]
  exact h2

section PairChart

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab]
/-- **The pair chart of a label algebra through a chart of a host**: `L := E (ι B)`, the labels read into the host by
`B`, carried to `M ⊗ Mᵛ` by `ι` and read in the Kronecker coordinates of `M ⊗ M`. -/
def pairChartOfHost (ι : H ⟶ M ⊗ dualObj M) (B : Matrix H.bim.ι Lab ℂ) : Matrix (M.bim.ι × M.bim.ι) Lab ℂ :=
  BimCat.pairE M * (mat ι * B)

/-- The operator of the pair chart at a label vector is `c` times the action of its image in the host. -/
theorem vecOp_pairChartOfHost {c : ℂ} (hc : c ≠ 0) (ι : H ⟶ M ⊗ dualObj M) (B : Matrix H.bim.ι Lab ℂ)
    (a : Matrix Lab Unit ℂ) :
    vecOp (pairChartOfHost M ι B * a) = c • hostWireAct M c ι (B * a) := by
  rw [hostWireAct, smul_smul, mul_inv_cancel₀ hc, one_smul, pairChartOfHost]
  simp only [Matrix.mul_assoc]

/-- **The pair chart carries the product of the label algebra to `c⁻¹` times the composition** (Lemma 15.16: the
product `X ∘ Y = m^(-1/2) X Y`). -/
theorem pairChartOfHost_mul {c : ℂ} (hc : c ≠ 0) (μ : H ⊗ H ⟶ H) (ι : H ⟶ M ⊗ dualObj M)
    (hmul : (ι ⊗ₘ ι) ≫ (M.dualEnd c).mul = μ ≫ ι) {m : Matrix Lab (Lab × Lab) ℂ} (B : Matrix H.bim.ι Lab ℂ)
    (hB : B * m = flatMul μ * (B ⊗ₖ B)) (a b : Matrix Lab Unit ℂ) :
    vecOp (pairChartOfHost M ι B * (frobeniusLeftAction m a * b)) =
      c⁻¹ • (vecOp (pairChartOfHost M ι B * a) * vecOp (pairChartOfHost M ι B * b)) := by
  have e : B * (frobeniusLeftAction m a * b) = frobeniusLeftAction (flatMul μ) (B * a) * (B * b) := by
    rw [frobeniusLeftAction, frobeniusLeftAction, Matrix.mul_assoc (flatMul μ), ← kron_mul_insertLeftUnit,
      ← Matrix.mul_assoc (flatMul μ), ← hB]
    simp only [Matrix.mul_assoc]
  rw [vecOp_pairChartOfHost M hc, vecOp_pairChartOfHost M hc, vecOp_pairChartOfHost M hc, e,
    hostWireAct_mul M c μ ι hmul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  field_simp

/-- **The pair chart carries the unit of the label algebra to `c` times the identity** (Lemma 15.16: the unit
`m^(1/2) I_V`). -/
theorem pairChartOfHost_unit {c : ℂ} (hc : c ≠ 0) (u : 𝟙_ (BimCat F) ⟶ H) (ι : H ⟶ M ⊗ dualObj M)
    (hunit : u ≫ ι = (M.dualEnd c).unit) {η : Matrix Lab Unit ℂ} (B : Matrix H.bim.ι Lab ℂ)
    (hB : B * η = mat u * refCol F) : vecOp (pairChartOfHost M ι B * η) = c • 1 := by
  rw [vecOp_pairChartOfHost M hc, hB, hostWireAct_unit M hc u ι hunit]

/-- **The pair chart is isometric up to the scalar of the composite `ι B`.** -/
theorem pairChartOfHost_iso (ι : H ⟶ M ⊗ dualObj M) (B : Matrix H.bim.ι Lab ℂ) {c' : ℂ}
    (hiso : (mat ι * B)ᴴ * (mat ι * B) = c' • 1) :
    (pairChartOfHost M ι B)ᴴ * pairChartOfHost M ι B = c' • 1 := by
  rw [pairChartOfHost, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (BimCat.pairE M)ᴴ,
    BimCat.pairE_iso, Matrix.one_mul, hiso]


end PairChart

end SymPlGH.Evaluation.Odd.Fine
