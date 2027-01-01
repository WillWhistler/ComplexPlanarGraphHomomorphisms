module

public import SymPlGH.Evaluation.Odd.Fine.CodeDiagonal
public import SymPlGH.Evaluation.Odd.Fine.PairedCrossing
public import SymPlGH.Evaluation.Odd.Fine.PairCableProjection
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeLe
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJFine
public import SymPlGH.Evaluation.Odd.Structure.ShorePairMirror
public import SymPlGH.Evaluation.Odd.Fine.CodeDataAtoms
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMembers
public import SymPlGH.Evaluation.Odd.Detectors.PassCableConj

@[expose] public section

attribute [local simp] Function.swap

/-!
# The product of a fine code after its self-crossing is its product (Section 15)

Lemma 15.16 (the code self-passage `σ`, the restriction of the cable to `K ⊗ K`, fixes the coproduct of `K`),
Lemma 15.17 (the cable restricts to the code symmetry, for which the product after the crossing is the product).

* `FineCodeData.copy_cross`, `copy_cross_star`: **the COPY product after the self-crossing of a fine code is the COPY
  product**, `Δ^* σ = Δ^*` (`cross_self`, `cross_fixesCopy`), also for the conjugated crossing;
* `FineCodeData.cross_map_star_eq_compress`: the conjugated self-crossing is the compression of the conjugated paired
  cable by the conjugated atom chart; `totalZeroPair_mul_B` and its variants: `P_DD` fixes the atom chart;
* `FineCodeData.mat_uniformAtoms_iso`, `mat_starUniformAtoms_iso`: the atom isometries are the atom charts;
* `coord_cable_copy'`: the coordinate form of the absorption along an isometry; `ofMat_unitorConj₂`,
  `adjoint_comp_unitor`, `unitorConj_range`: coordinate changes between the square and the chain word `X ⊗ (X ⊗ 𝟙)`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker
open CategoryTheory MonoidalCategory


variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- The total-zero pair fixes the atom chart of the code. -/
theorem totalZeroPair_mul_B (s : Bool) : d.totalZeroPair s * d.B s = d.B s := by
  have hQB : (d.D s).commutantChannel * d.B s = d.B s := by
    rw [← d.B_projection s, Matrix.mul_assoc, d.B_isometry s, Matrix.mul_one]
  rw [← hQB, ← Matrix.mul_assoc, d.totalZeroPair_mul_codeProj s]

/-- The adjoint of the atom chart is fixed by the total-zero pair. -/
theorem B_adjoint_mul_totalZeroPair (s : Bool) : (d.B s)ᴴ * d.totalZeroPair s = (d.B s)ᴴ := by
  have h := congrArg Matrix.conjTranspose (d.totalZeroPair_mul_B s)
  rwa [Matrix.conjTranspose_mul, (d.totalZeroPair_hermitian s).eq] at h

/-- The conjugated total-zero pair fixes the conjugated atom chart. -/
theorem totalZeroPair_map_star_mul_B (s : Bool) :
    (d.totalZeroPair s).map star * (d.B s).map star = (d.B s).map star := by
  rw [← starMap_mul, d.totalZeroPair_mul_B s]

/-- The adjoint of the conjugated atom chart is fixed by the conjugated total-zero pair. -/
theorem B_map_star_adjoint_mul_totalZeroPair (s : Bool) :
    ((d.B s).map star)ᴴ * (d.totalZeroPair s).map star = ((d.B s).map star)ᴴ := by
  rw [← starMap_conjTranspose, ← starMap_mul, d.B_adjoint_mul_totalZeroPair s]

/-- The paired cable of the conjugate is the conjugate of the paired cable. -/
theorem pairedCable_map_star {I : Type} [Fintype I] [DecidableEq I] (g : Matrix (I × I) (I × I) ℂ) :
    (pairedCable g).map star = pairedCable (g.map star) := by
  ext ⟨⟨x₁, y₁⟩, ⟨u₁, v₁⟩⟩ ⟨⟨u₀, v₀⟩, ⟨x₀, y₀⟩⟩
  simp only [pairedCable, Matrix.map_apply, successiveCarrierPassage_apply, successiveCablePassage,
    passageBlock, Matrix.mul_apply, star_sum, star_mul']

/-- **The conjugated self-crossing of a fine code is the compression of the conjugated paired cable** by the
conjugated atom chart. -/
theorem cross_map_star_eq_compress (s : Bool) :
    (d.cross s s).map star = ((d.B s).map star ⊗ₖ (d.B s).map star)ᴴ * pairedCable ((d.exch s s).map star) *
      ((d.B s).map star ⊗ₖ (d.B s).map star) := by
  rw [d.cross_eq_compress s s, starMap_mul, starMap_mul, starMap_conjTranspose, kron_map_star, pairedCable_map_star]

/-- **The COPY product after the self-crossing of a fine code is the COPY product** (Lemma 15.16): `Δ^* σ = Δ^*`. -/
theorem copy_cross (s : Bool) :
    (copyMatrix (Fin (d.s s)))ᴴ * d.cross s s = (copyMatrix (Fin (d.s s)))ᴴ := by
  have h := congrArg Matrix.conjTranspose (d.cross_fixesCopy s)
  rw [Matrix.conjTranspose_mul, (d.cross_self s).1] at h
  exact h

/-- **The COPY product after the conjugated self-crossing of a fine code is the COPY product.** -/
theorem copy_cross_star (s : Bool) :
    (copyMatrix (Fin (d.s s)))ᴴ * (d.cross s s).map star = (copyMatrix (Fin (d.s s)))ᴴ := by
  have e : ((copyMatrix (Fin (d.s s)))ᴴ).map star = (copyMatrix (Fin (d.s s)))ᴴ := by
    ext i kl
    simp only [Matrix.map_apply, Matrix.conjTranspose_apply, copyMatrix]
    split_ifs <;> simp
  rw [← e, ← starMap_mul, d.copy_cross s]

end FineCodeData

/-! ### The coordinate forms -/

section CoordForms

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

/-- **A matrix on the square reindexed to the chain word `X ⊗ (X ⊗ 𝟙)`** is the map conjugated by the right unitor. -/
theorem ofMat_unitorConj' (Xo Yo : Coord) (A : Matrix (Yo.ι × (Xo.ι × Xo.ι)) ((Xo.ι × Xo.ι) × Yo.ι) ℂ) :
    Coord.ofMat (X := (Xo ⊗ (Xo ⊗ 𝟙_ Coord)) ⊗ Yo) (Y := Yo ⊗ (Xo ⊗ (Xo ⊗ 𝟙_ Coord)))
        (Coord.permMatrix (Equiv.prodCongr (Equiv.refl Yo.ι)
            (Equiv.prodCongr (Equiv.refl Xo.ι) (Equiv.prodPUnit Xo.ι).symm)) * A *
          Coord.permMatrix (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl Xo.ι) (Equiv.prodPUnit Xo.ι).symm)
            (Equiv.refl Yo.ι)).symm) =
      ((Xo ◁ (ρ_ Xo).hom) ▷ Yo) ≫ Coord.ofMat (X := (Xo ⊗ Xo) ⊗ Yo) (Y := Yo ⊗ (Xo ⊗ Xo)) A ≫
        (Yo ◁ (Xo ◁ (ρ_ Xo).inv)) := by
  ext1
  simp only [Coord.mat_comp, Coord.mat_ofMat, Coord.mat_whiskerRight, Coord.mat_whiskerLeft,
    Coord.mat_rightUnitor_hom, Coord.mat_rightUnitor_inv, Coord.one_kronecker_permMatrix,
    Coord.permMatrix_kronecker_one, Matrix.mul_assoc, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.symm_symm]

/-- `ofMat_unitorConj` with the passive letter given by its index type. -/
theorem ofMat_unitorConj₂ (Xo : Coord) (Y : Type) [Fintype Y] [DecidableEq Y]
    (A : Matrix (Y × (Xo.ι × Xo.ι)) ((Xo.ι × Xo.ι) × Y) ℂ) :
    Coord.ofMat (X := (Xo ⊗ (Xo ⊗ 𝟙_ Coord)) ⊗ Coord.of Y) (Y := Coord.of Y ⊗ (Xo ⊗ (Xo ⊗ 𝟙_ Coord)))
        (Coord.permMatrix (Equiv.prodCongr (Equiv.refl Y)
            (Equiv.prodCongr (Equiv.refl Xo.ι) (Equiv.prodPUnit Xo.ι).symm)) * A *
          Coord.permMatrix (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl Xo.ι) (Equiv.prodPUnit Xo.ι).symm)
            (Equiv.refl Y)).symm) =
      ((Xo ◁ (ρ_ Xo).hom) ▷ Coord.of Y) ≫
        Coord.ofMat (X := (Xo ⊗ Xo) ⊗ Coord.of Y) (Y := Coord.of Y ⊗ (Xo ⊗ Xo)) A ≫
        (Coord.of Y ◁ (Xo ◁ (ρ_ Xo).inv)) :=
  ofMat_unitorConj' Xo (Coord.of Y) A

/-- The adjoint of an isometry into a chain word followed by the right unitor. -/
theorem adjoint_comp_unitor {R X : Coord} (U : R ⟶ X ⊗ (X ⊗ 𝟙_ Coord)) :
    Coord.dagger.adjoint (U ≫ (X ◁ (ρ_ X).hom)) = (X ◁ (ρ_ X).inv) ≫ Coord.dagger.adjoint U := by
  ext1
  change (Coord.mat (U ≫ (X ◁ (ρ_ X).hom)))ᴴ = (Coord.mat U)ᴴ * Coord.mat (X ◁ (ρ_ X).inv)
  simp only [Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_rightUnitor_hom, Coord.mat_rightUnitor_inv,
    Matrix.conjTranspose_mul]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Coord.permMatrix_conjTranspose]

/-- **The range projection of an isometry into a chain word, carried to the square**: if `U^* U` is `Π` conjugated by
the right unitor, then `(1 ⊗ ρ⁻¹) U^*` followed by `U (1 ⊗ ρ)` is `Π`. -/
theorem unitorConj_range {R X : Coord} (U : R ⟶ X ⊗ (X ⊗ 𝟙_ Coord)) (Pi : X ⊗ X ⟶ X ⊗ X)
    (h : Coord.dagger.adjoint U ≫ U = (X ◁ (ρ_ X).hom) ≫ Pi ≫ (X ◁ (ρ_ X).inv)) :
    ((X ◁ (ρ_ X).inv) ≫ Coord.dagger.adjoint U) ≫ U ≫ (X ◁ (ρ_ X).hom) = Pi := by
  calc ((X ◁ (ρ_ X).inv) ≫ Coord.dagger.adjoint U) ≫ U ≫ (X ◁ (ρ_ X).hom) =
      (X ◁ (ρ_ X).inv) ≫ (Coord.dagger.adjoint U ≫ U) ≫ (X ◁ (ρ_ X).hom) := by simp only [Category.assoc]
    _ = Pi := by
      rw [h]
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, Category.comp_id]

/-- **The compressed cable of a passage over the pairs is absorbed by the COPY product**, along any isometry `ι`
whose matrix carries the absorption. -/
theorem coord_cable_copy' (P : Coord) (G : Type) [Fintype G] [DecidableEq G] (g : Matrix (P.ι × P.ι) (P.ι × P.ι) ℂ)
    (ι : Coord.of G ⟶ P ⊗ P)
    (h : (copyMatrix G)ᴴ * ((Coord.mat ι ⊗ₖ Coord.mat ι)ᴴ * pairedCable g * (Coord.mat ι ⊗ₖ Coord.mat ι)) =
      (copyMatrix G)ᴴ) :
    (ι ⊗ₘ ι) ≫ Detectors.passCableMap (Coord.ofMat (X := (P ⊗ P) ⊗ P) (Y := P ⊗ (P ⊗ P)) (pairCableMat g))
        (Coord.ofMat (X := (P ⊗ P) ⊗ P) (Y := P ⊗ (P ⊗ P)) (pairCableMat g)) ≫
      (Coord.dagger.adjoint ι ⊗ₘ Coord.dagger.adjoint ι) ≫ Coord.copyMul G ≫ ι = Coord.copyMul G ≫ ι := by
  ext1
  simp only [Coord.mat_comp, Coord.mat_tensorHom, Coord.mat_ofMat, Detectors.mat_passCableMap, Coord.copyMul,
    Detectors.mat_dagger_adjoint]
  rw [← Matrix.conjTranspose_kronecker, pairCableMat_eq,
    show successiveCarrierPassage (successiveCablePassage g g) (successiveCablePassage g g) = pairedCable g from rfl]
  simp only [← Matrix.mul_assoc] at h ⊢
  rw [Matrix.mul_assoc (Coord.mat ι), Matrix.mul_assoc (Coord.mat ι), Matrix.mul_assoc (Coord.mat ι)]
  rw [h]

end CoordForms

/-- **The atom isometry of the uniform atoms of a fine code is its atom chart.** -/
theorem FineCodeData.mat_uniformAtoms_iso (d : FineCodeData X CR CL) (s : Bool) :
    Coord.mat (d.uniformAtoms s).iso = d.B s := by
  ext p g
  simp only [UniformAtoms.iso, atomIso, Coord.mat_ofMat, atomColMat, FineCodeData.B,
    SplitExpectationModel.uniformAtomChart, SplitExpectationModel.atomColumnMatrix,
    SplitExpectationModel.atomColumnLength, FineCodeData.uniformAtoms]
  rfl

/-- **The atom isometry of the conjugated uniform atoms is the conjugated atom chart.** -/
theorem FineCodeData.mat_starUniformAtoms_iso (d : FineCodeData X CR CL) (s : Bool) :
    Coord.mat (d.starUniformAtoms s).iso = (d.B s).map star := by
  ext p g
  simp only [UniformAtoms.iso, atomIso, Coord.mat_ofMat, atomColMat, FineCodeData.B,
    SplitExpectationModel.uniformAtomChart, SplitExpectationModel.atomColumnMatrix,
    SplitExpectationModel.atomColumnLength, FineCodeData.starUniformAtoms]
  change ((Real.sqrt ((d.D s).size (d.root s) : ℝ) : ℝ) : ℂ)⁻¹ * star ((d.D s).codeAtom g p.1 p.2) =
    star (((Real.sqrt ((d.D s).size (d.root s) : ℝ) : ℝ) : ℂ)⁻¹ * (d.D s).codeAtom g p.1 p.2)
  rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, mul_comm]

end SymPlGH.Evaluation.Odd.Fine
