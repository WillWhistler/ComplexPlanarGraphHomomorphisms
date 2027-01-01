module

public import SymPlGH.Paper.Section15PiecesChartSignedFibreSepCore
public import SymPlGH.Paper.Section15PiecesChartSignedFibreAlgGeneric

/-!
# The reading of the separability diagram is the separability operator of the fibre algebra (Lemma 15.72, Step 8)

For a special dagger Frobenius algebra `(μ, η)` of a calculus at a cut, with its associator `α` and left unitor `lu`
(`SignedFrobData`), the separability diagram

`D = μ (1 ⊗ μ c) α (μ^* η ⊗ 1) lu`

(`SignedFrobData.sepDiagram`; the paper's `Z = |G| m (m ⊗ 1)(1 ⊗ c)(𝔴 ⊗ 1)`, the cup `𝔴 = μ^* η`), with `c` the
crossing of `X` with itself, is read in the signed coordinates `ω` as the separability operator of the fibre algebra
`D.fibreAlgebra`: `sep = c² c̄ c⁻¹ ω(D)` in the numbering of the fibre algebra (`SignedFrobData.sep_eq_sepDiagram`). The
splittings are coherent (`SplitCoherent`), so the associator and the unitor are read as the identifications of the
splittings.

* `SignedFrobData.omega_sepDiagram`: the reading of `D` through the splittings;
* `SignedFrobData.sep_eq_sepDiagram`: **the separability operator of the fibre algebra is the reading of `D`**.

Paper: Lemma 15.72 (Step 8, the calculus of the lifts: the bundle of `Z` is read as the projection onto the span of the
units of the summands); Lemma 15.63 (Step 3, the centre); Theorem 13.32.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

universe u

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped Kronecker BigOperators

variable {Fr : MatFrame.{u}} {K : CutCalc Fr} {ω : CutSignedCoords K}

namespace SignedFrobData

variable {X I : Fr.Obj} (D : SignedFrobData ω X I)

/-- The middle strand of the separability diagram, `1 ⊗ μ c`. -/
def sepMid : Matrix (Fr.L (Fr.prod X X)) (Fr.L (Fr.prod X (Fr.prod X X))) ℂ :=
  Fr.prodMap (K.idm X) (D.μ * K.cross X X)

/-- The cup strand of the separability diagram, `μ^* η ⊗ 1`. -/
def sepCup : Matrix (Fr.L (Fr.prod (Fr.prod X X) X)) (Fr.L (Fr.prod I X)) ℂ :=
  Fr.prodMap (D.μᴴ * D.η) (K.idm X)

/-- **The separability diagram** `μ (1 ⊗ μ c) α (μ^* η ⊗ 1) lu` of the algebra. -/
def sepDiagram : Matrix (Fr.L X) (Fr.L X) ℂ :=
  D.μ * D.sepMid * D.α * D.sepCup * D.lu

/-- **The memberships of the pieces of the separability diagram** in the calculus. -/
structure SepMems : Prop where
  cross : K.cross X X ∈ K.maps (Fr.prod X X) (Fr.prod X X)
  μc : D.μ * K.cross X X ∈ K.maps (Fr.prod X X) X
  cup : D.μᴴ * D.η ∈ K.maps I (Fr.prod X X)
  mid : D.sepMid ∈ K.maps (Fr.prod X (Fr.prod X X)) (Fr.prod X X)
  cupI : D.sepCup ∈ K.maps (Fr.prod I X) (Fr.prod (Fr.prod X X) X)
  c1 : D.μ * D.sepMid ∈ K.maps (Fr.prod X (Fr.prod X X)) X
  c2 : D.μ * D.sepMid * D.α ∈ K.maps (Fr.prod (Fr.prod X X) X) X
  c3 : D.μ * D.sepMid * D.α * D.sepCup ∈ K.maps (Fr.prod I X) X

/-- The splitting of `I ⊗ X` through the left unitor: every coordinate beside the point of `I`. -/
abbrev unitSplit : ω.S X ≃ ω.S I × ω.S X := D.eL.symm.trans (ω.split I X)

/-- The splitting of `(X ⊗ X) ⊗ X` read through the associator as one of `X ⊗ (X ⊗ X)`. -/
abbrev tripleSplit : ω.S (Fr.prod (Fr.prod X X) X) ≃ ω.S X × ω.S (Fr.prod X X) :=
  D.eT.trans (ω.split X (Fr.prod X X))

theorem unitSplit_apply (x : ω.S X) : D.unitSplit x = (D.i0, x) := by
  change ω.split I X (D.eL.symm x) = _
  refine Prod.ext (D.one_I _) ?_
  rw [D.coh.left, Equiv.apply_symm_apply]

theorem tripleSplit_assoc (t : ω.S (Fr.prod (Fr.prod X X) X)) :
    ((ω.split X X (ω.split (Fr.prod X X) X t).1).1,
        ((ω.split X X (ω.split (Fr.prod X X) X t).1).2, (ω.split (Fr.prod X X) X t).2)) =
      ((D.tripleSplit t).1, ω.split X X (D.tripleSplit t).2) :=
  (D.coh.assoc t).symm

/-- **The reading of the separability diagram** through the splittings. -/
theorem omega_sepDiagram (hS : D.SepMems) :
    ω.ω X X D.sepDiagram =
      sepDiagramCore (ω.par X) (ω.split X X) D.tripleSplit (ω.split (Fr.prod X X) X) D.unitSplit
        (ω.ω _ _ D.μ) (ω.ω I X D.η) := by
  unfold sepDiagram sepDiagramCore
  rw [ω.comp _ _ D.mlu hS.c3, ω.comp _ _ hS.cupI hS.c2, ω.comp _ _ D.mα hS.c1, ω.comp _ _ hS.mid D.mμ, sepMid,
    ω.prod _ _ D.mI hS.μc, sepCup, ω.prod _ _ hS.cup D.mI, ω.comp _ _ hS.cross D.mμ, ω.comp _ _ D.mη D.mμH,
    ω.id, ω.cross, ω.adj _ D.mμ, D.hα, D.hlu]
  simp only [Matrix.mul_assoc]
  congr 1
  ext a t
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id, Equiv.trans_apply,
    mul_ite, _root_.mul_one, MulZeroClass.mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Equiv.sum_comp D.eT]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Finset.sum_eq_single j (fun b _ hb => by
      rw [if_neg (fun h => hb (D.eT.injective h).symm), MulZeroClass.zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, _root_.one_mul]

/-- **The separability operator of the fibre algebra is the reading of the separability diagram** (Lemma 15.72,
Step 8; `hsep`): `sep = c² c̄ c⁻¹ ω(D)` in the numbering of the fibre algebra. -/
theorem sep_eq_sepDiagram (hS : D.SepMems) :
    D.fibreAlgebra.sep = (D.c * D.c * star D.c * D.c⁻¹) • (ω.ω X X D.sepDiagram).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm := by
  refine FinSuperStarAlgebra.mat_ext_mulVec fun z => ?_
  rw [sep_mulVec_eq, D.omega_sepDiagram hS, smul_mulVec,
    sepDiagramCore_mulVec (ω.par X) (ω.split X X) D.tripleSplit (ω.split (Fr.prod X X) X) D.unitSplit D.i0 _ _
      D.fibreAlgebraE D.one_I D.unitSplit_apply D.tripleSplit_assoc z]
  rw [D.fibreAlgebra_m, D.fibreAlgebra_u, D.fibreAlgebra_γ]
  simp only [Matrix.smul_mul, Matrix.kronecker_smul, Matrix.conjTranspose_smul, smul_mulVec, mulVec_smul,
    vecTensor_smul_left, smul_smul]
  rw [show (D.c⁻¹ * star D.c * D.c * D.c) = (D.c * D.c * star D.c * D.c⁻¹) by ring]
  rfl

/-- **A multiplication fixed by the separability diagram is by an even central element** (Lemma 15.72, Step 8: the
decomposition by the centre at the wire numbered `i` is the multiplication by a central even idempotent): for a map
`P` of the calculus read as the left multiplication by `p` in the fibre algebra, if the separability diagram fixes
`P η`, then `p` is even and central, when `s = 1`. -/
theorem evenCentral_of_sepDiagram_fix (hS : D.SepMems) (hs1 : D.s = 1) {P : Matrix (Fr.L X) (Fr.L X) ℂ}
    {p : Fin D.fibreAlgebra.N → ℂ}
    (hP : (ω.ω X X P).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm = D.fibreAlgebra.leftMat p)
    (hfix : ω.ω X X D.sepDiagram * ω.ω X X P * ω.ω I X D.η = ω.ω X X P * ω.ω I X D.η) :
    D.fibreAlgebra.EvenCentral p := by
  have hκ : D.c * D.c * star D.c * D.c⁻¹ = 1 := by
    have h := D.fibreAlgebra_c
    rw [hs1, _root_.mul_one] at h
    have hc0 := D.c_ne
    rw [show D.c * D.c * star D.c * D.c⁻¹ = D.c * star D.c * (D.c * D.c⁻¹) by ring, mul_inv_cancel₀ hc0,
      _root_.mul_one, h]
  have hpu : p = D.fibreAlgebra.leftMat p *ᵥ D.fibreAlgebra.u := by
    rw [leftMat_mulVec, mul_one']
  have hsep : D.fibreAlgebra.sep *ᵥ p = p := by
    rw [D.sep_eq_sepDiagram hS, hκ, one_smul]
    conv_lhs => rw [hpu, ← hP, D.fibreAlgebra_u]
    conv_rhs => rw [hpu, ← hP, D.fibreAlgebra_u]
    simp only [mulVec_smul]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.submatrix_mul_equiv]
    funext n
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have h := congrFun (congrFun hfix (D.fibreAlgebraE.symm n)) D.i0
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    rw [Equiv.sum_comp D.fibreAlgebraE.symm (fun j => (ω.ω X X D.sepDiagram * ω.ω X X P) (D.fibreAlgebraE.symm n) j *
        ω.ω I X D.η j D.i0),
      Equiv.sum_comp D.fibreAlgebraE.symm (fun j => ω.ω X X P (D.fibreAlgebraE.symm n) j * ω.ω I X D.η j D.i0)]
    exact h
  rw [← hsep]
  exact sep_evenCentral p

end SignedFrobData

end SymPlGH.Paper.Section15Steps
