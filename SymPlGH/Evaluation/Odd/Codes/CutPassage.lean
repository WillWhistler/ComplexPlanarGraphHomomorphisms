module

public import SymPlGH.Evaluation.Odd.Codes.CutCoords
public import SymPlGH.Evaluation.Odd.Codes.MatrixCodeLiteral
public import SymPlGH.Evaluation.Odd.Structure.LiteralBraids
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# The passage of the matching cut through a letter, and the passage of `Z` (Section 15 and Lemma 15.17)

Section 15 (the passage of `C` is the cable of the fine passages, and `C` is the fine host `C_0`
at every double cut; the product, the unit, the grades and the super
flip of `C`, lifted naturally for the passages through the letters), Lemma 15.17 (`Z` is the range of the
twist-corrected centre projection of `B`; `J` is cut out of `C ⊗ C` by structural
projections kept by the crossings).

A `CutPassage A W` is a unitary passage `ρ` of `C = Matrix ι ι`, in the coordinates `ι × ι`, through a block `W`
of a letter, natural for the product, the unit, the grade projections and the super flip of `C`. Then:

* the product of `C` on the blocks (`mul_block`): `Σ_j ρ_((i,j) s) ρ_((j,k) t) = [s₂ = t₁] ρ_((i,k)(s₁,t₂))`;
* the blocks supercommute (`block_supercomm`): `ρ_(ab) ρ_(cd) = (-1)^(|a||c| + |b||d|) ρ_(cd) ρ_(ab)`, from the
  naturality of the super flip; so a block between even coordinates, and a product of two blocks whose output and
  input coordinates have even total parity, commute with every block (`central_block`, `central_pair`);
* the components of the image of an element of `C_g` lie in `C_g` (`comp_grade`), and the annihilation by a
  natural bilinear map against the range of a natural map is kept (`annBy_comp`, from `ann_invariant`);
* `Z` is kept (`zInvariant`): the components of the image of a block unit lie in the vacuum and supercommute with
  it, so they are supercentral, in the span of the block units. Hence the passage of `Z` is the restriction of `ρ`
  (`zPass`), natural for the inclusion of `Z` in `C` (`zPass_incl`), unitary, natural for the COPY product of `Z`
  (from the product of `C`, `mulC_blockUnitCols`) and for its unit (from the unit of `C`, `unitC_eq_blockUnitCols`):
  a magic array of projections (`zPass_magic`) whose blocks commute with every block of `ρ` (`zPass_central`).

`CutPassage.literal` is the literal passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Algebra.Super SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

section Generic

variable {H : Type} [Fintype H] [DecidableEq H]

/-- The tensor product of two vectors. -/
def vprod (u v : H → ℂ) : H × H → ℂ := fun q => u q.1 * v q.2

/-- `x` is annihilated by the bilinear map `D` against the columns of `Π`. -/
def AnnBy (D : Matrix H (H × H) ℂ) (Pi : Matrix H H ℂ) (x : H → ℂ) : Prop :=
  ∀ h z, ∑ x1, ∑ x2, D h (x1, x2) * x x1 * Pi x2 z = 0

/-- A double sum against `D` as `D` applied to a product vector. -/
theorem annBy_sum (D : Matrix H (H × H) ℂ) (Pi : Matrix H H ℂ) (x : H → ℂ) (h z : H) :
    ∑ x1, ∑ x2, D h (x1, x2) * x x1 * Pi x2 z = (D *ᵥ vprod x (fun q => Pi q z)) h := by
  simp only [mulVec, dotProduct, vprod, Fintype.sum_prod_type, mul_assoc]

/-- **The annihilation extends to the range of `Π`.** -/
theorem mulVec_vprod_eq_zero {D : Matrix H (H × H) ℂ} {Pi : Matrix H H ℂ} {x : H → ℂ} (hx : AnnBy D Pi x)
    {v : H → ℂ} (hv : Pi *ᵥ v = v) : D *ᵥ vprod x v = 0 := by
  funext k
  have hv' : ∀ u, v u = ∑ z, Pi u z * v z := fun u => (congrFun hv u).symm
  calc (D *ᵥ vprod x v) k = ∑ x1, ∑ x2, D k (x1, x2) * x x1 * v x2 := by
        simp only [mulVec, dotProduct, vprod, Fintype.sum_prod_type, mul_assoc]
    _ = ∑ z, v z * ∑ x1, ∑ x2, D k (x1, x2) * x x1 * Pi x2 z := by
        symm
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x2 _ => ?_
        rw [hv' x2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ = 0 := by simp [hx k]

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **The blocks of a compressed passage.** -/
theorem compress_block {U : Type} [Fintype U] [DecidableEq U]
    (P : Matrix (W × H) (H × W) ℂ) (K : Matrix H U ℂ) (b a : U) :
    passageBlock (((1 : Matrix W W ℂ) ⊗ₖ Kᴴ) * P * (K ⊗ₖ (1 : Matrix W W ℂ))) b a =
      ∑ v, ∑ u, (star (K v b) * K u a) • passageBlock P v u := by
  ext w w'
  change (((1 : Matrix W W ℂ) ⊗ₖ Kᴴ) * P * (K ⊗ₖ (1 : Matrix W W ℂ))) (w, b) (a, w') = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, one_kron_mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, passageBlock, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring

/-- A magic array of projections in the convention of passages is one between fibres. -/
theorem fibreMagic_of_checker {U : Type} [Fintype U] [DecidableEq U] {P : Matrix (W × U) (U × W) ℂ}
    (h : CheckerboardBlockProjections P) : FibreMagic (fibBlock P) :=
  ⟨fun y x => h.hermitian y x, fun y x x' => h.rowProduct y x x', fun x y y' => h.columnProduct x y y',
    fun y => h.rowSum y, fun x => h.columnSum x⟩

end Generic

section BlockUnits

variable (A : SuperCutAlgebra)

/-- The normalisation `ρ^{-1/2}` of the block units of `Z` (Lemma 15.17). -/
def blockUnitScale : ℂ := Classical.choose (Classical.choose_spec A.superBlockCode)

/-- The coordinates in `C` of the normalised block units `c z_a`. -/
def blockUnitCols : Matrix (A.ι × A.ι) (Fin A.superBlocks.r) ℂ :=
  Matrix.of fun p a => flatVec A (blockUnitScale A • A.superBlocks.p a) p

variable {A}

/-- The scaled block projections are orthonormal and close under the scaled product. -/
theorem blockUnitScale_props :
    (∀ a b, ((blockUnitScale A • A.superBlocks.p a)ᴴ * (blockUnitScale A • A.superBlocks.p b)).trace =
      if a = b then 1 else 0) ∧
    (∀ a b, (blockUnitScale A)⁻¹ • ((blockUnitScale A • A.superBlocks.p a) * (blockUnitScale A • A.superBlocks.p b)) =
      if a = b then blockUnitScale A • A.superBlocks.p a else 0) ∧
    (∑ a, blockUnitScale A • A.superBlocks.p a = blockUnitScale A • (1 : Matrix A.ι A.ι ℂ)) ∧
    (∀ x, A.SuperCentral x ↔ x ∈ Submodule.span ℂ (Set.range fun a => blockUnitScale A • A.superBlocks.p a)) := by
  obtain ⟨_, _, _, h1, h2, h3, _, h4⟩ := Classical.choose_spec (Classical.choose_spec A.superBlockCode)
  exact ⟨h1, h2, h3, h4⟩

/-- The block unit scale is nonzero. -/
theorem blockUnitScale_ne_zero : blockUnitScale A ≠ 0 := by
  obtain ⟨hρ, hc, _⟩ := Classical.choose_spec (Classical.choose_spec A.superBlockCode)
  change Classical.choose (Classical.choose_spec A.superBlockCode) ≠ 0
  rw [hc]
  exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr hρ).ne'

/-- The block unit columns are the flattened scaled block projections. -/
theorem blockUnitCols_apply (p : A.ι × A.ι) (a : Fin A.superBlocks.r) :
    blockUnitCols A p a = flatVec A (blockUnitScale A • A.superBlocks.p a) p := rfl

/-- The normalised block units are orthonormal. -/
theorem blockUnitCols_iso : (blockUnitCols A)ᴴ * blockUnitCols A = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, blockUnitCols_apply]
  rw [flatVec_inner, blockUnitScale_props.1 a b]

/-- The block units are even. -/
theorem blockUnitCols_even {p : A.ι × A.ι} {a : Fin A.superBlocks.r} (h : blockUnitCols A p a ≠ 0) :
    parC A p = 0 := by
  have hp : IsHom A.par 0 (A.superBlocks.p a) := isHom_zero_of_conj (A.superBlocks_even a)
  rw [blockUnitCols_apply, flatVec, Matrix.smul_apply, smul_eq_mul] at h
  exact hp p.1 p.2 (right_ne_zero_of_mul h)

/-- **The product of `C` on the block units** is the COPY product of `Z`, scaled. -/
theorem mulC_blockUnitCols : mulC A * (blockUnitCols A ⊗ₖ blockUnitCols A) =
    blockUnitScale A • (blockUnitCols A * (coordinateCopy (C := Fin A.superBlocks.r))ᴴ) := by
  ext p ⟨a, b⟩
  have hm : (blockUnitScale A • A.superBlocks.p a) * (blockUnitScale A • A.superBlocks.p b) =
      blockUnitScale A • (if a = b then blockUnitScale A • A.superBlocks.p a else 0) := by
    rw [← blockUnitScale_props.2.1 a b, smul_smul, mul_inv_cancel₀ blockUnitScale_ne_zero, one_smul]
  have e := congrFun (mulC_vec2 (A := A) (blockUnitScale A • A.superBlocks.p a) (blockUnitScale A • A.superBlocks.p b)) p
  rw [hm] at e
  have lhs : (mulC A * (blockUnitCols A ⊗ₖ blockUnitCols A)) p (a, b) =
      (mulC A *ᵥ vec2 A (blockUnitScale A • A.superBlocks.p a) (blockUnitScale A • A.superBlocks.p b)) p := by
    rw [Matrix.mul_apply]; rfl
  have rhs : (blockUnitScale A • (blockUnitCols A * (coordinateCopy (C := Fin A.superBlocks.r))ᴴ)) p (a, b) =
      blockUnitScale A * (if a = b then blockUnitCols A p a else 0) := by
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    congr 1
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp [coordinateCopy, Matrix.conjTranspose_apply]
      · simp [coordinateCopy, Matrix.conjTranspose_apply, hab, Ne.symm hab]
    · intro e _ hea
      simp [coordinateCopy, Matrix.conjTranspose_apply, Ne.symm hea]
    · simp
  rw [lhs, e, rhs]
  by_cases hab : a = b
  · simp [flatVec, blockUnitCols, hab]
  · simp [flatVec, hab]

/-- **The unit of `C`** is the sum of the block units. -/
theorem unitC_eq_blockUnitCols :
    unitC A = (blockUnitScale A)⁻¹ • (blockUnitCols A * onesVec (Fin A.superBlocks.r)) := by
  ext p u
  have hs := (blockUnitScale_props (A := A)).2.2.1
  have e : (blockUnitCols A * onesVec (Fin A.superBlocks.r)) p u = blockUnitScale A * (1 : Matrix A.ι A.ι ℂ) p.1 p.2 := by
    have := congrFun (congrFun hs p.1) p.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply]
    simp only [onesVec, Matrix.of_apply, mul_one, blockUnitCols, flatVec, Matrix.smul_apply, smul_eq_mul]
    exact this
  rw [Matrix.smul_apply, e, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ blockUnitScale_ne_zero, one_mul]
  simp [unitC, Matrix.one_apply]

/-- **The span of the block units is fixed by the projection onto it.** -/
theorem blockUnitCols_fix {m : Matrix A.ι A.ι ℂ}
    (hm : m ∈ Submodule.span ℂ (Set.range fun a => blockUnitScale A • A.superBlocks.p a)) :
    (blockUnitCols A * (blockUnitCols A)ᴴ) *ᵥ flatVec A m = flatVec A m := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  have e : flatVec A (∑ a, t a • (blockUnitScale A • A.superBlocks.p a)) = blockUnitCols A *ᵥ t := by
    funext p
    simp only [flatVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct, blockUnitCols,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e, Matrix.mulVec_mulVec, Matrix.mul_assoc, blockUnitCols_iso, Matrix.mul_one]

end BlockUnits

variable (A : SuperCutAlgebra) (W : Type) [Fintype W] [DecidableEq W]

/-- **The passage of the matching cut through a block of a letter** (Section 15): a unitary
passage of `C = Matrix ι ι`, in the coordinates `ι × ι`, through `W`, natural for the product, the unit, the grade
projections and the super flip of `C`. -/
structure CutPassage where
  ρ : Matrix (W × (A.ι × A.ι)) ((A.ι × A.ι) × W) ℂ
  iso : ρᴴ * ρ = 1
  coiso : ρ * ρᴴ = 1
  mul : MatrixPassNatural (successiveCablePassage ρ ρ) ρ (mulC A)
  unit : MatrixPassNatural (unitSwap W) ρ (unitC A)
  grade : ∀ g, MatrixPassNatural ρ ρ (flatMat A (A.gradeProj g))
  symm : MatrixPassNatural (successiveCablePassage ρ ρ) (successiveCablePassage ρ ρ) (flipC A)

namespace CutPassage

variable {A W} (X : CutPassage A W)

/-- **The blocks supercommute** (Section 15: the super flip of `C` is natural for its passages). -/
theorem block_supercomm (a b c d : A.ι × A.ι) :
    passageBlock X.ρ a b * passageBlock X.ρ c d =
      sgn (parC A a * parC A c + parC A b * parC A d) • (passageBlock X.ρ c d * passageBlock X.ρ a b) := by
  have h := (matrixPassNatural_iff_block _ _ _).mp X.symm (a, c) (d, b)
  rw [Finset.sum_eq_single (b, d), Finset.sum_eq_single (c, a)] at h
  · simp only [flipC, Matrix.of_apply, and_self, ite_true, passageBlock_successiveCablePassage] at h
    have h2 := congrArg (fun M => sgn (parC A d * parC A b) • M) h
    simp only [smul_smul, sgn_mul_self, one_smul] at h2
    rw [h2, ← sgn_add]
    congr 2
    ring
  · intro w _ hw
    have : ¬ (a = w.2 ∧ c = w.1) := fun hc => hw (Prod.ext hc.2.symm hc.1.symm)
    simp [flipC, this]
  · simp
  · intro w _ hw
    have : ¬ (w.1 = b ∧ w.2 = d) := fun hc => hw (Prod.ext hc.1 hc.2)
    simp [flipC, this]
  · simp

/-- An operator commuting with every block of the passage of `C`. -/
def Central (T : Matrix W W ℂ) : Prop := ∀ c d, T * passageBlock X.ρ c d = passageBlock X.ρ c d * T

/-- Zero is central. -/
theorem central_zero : X.Central 0 := fun c d => by simp

/-- Central matrices are closed under addition. -/
theorem Central.add {S T : Matrix W W ℂ} (hS : X.Central S) (hT : X.Central T) : X.Central (S + T) :=
  fun c d => by rw [Matrix.add_mul, Matrix.mul_add, hS, hT]

/-- Central matrices are closed under scalar multiplication. -/
theorem Central.smul {T : Matrix W W ℂ} (hT : X.Central T) (z : ℂ) : X.Central (z • T) :=
  fun c d => by rw [Matrix.smul_mul, Matrix.mul_smul, hT]

/-- Central matrices are closed under finite sums. -/
theorem central_sum {κ : Type} (s : Finset κ) (f : κ → Matrix W W ℂ) (h : ∀ k, X.Central (f k)) :
    X.Central (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using X.central_zero
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact (h k).add X ih

/-- **A block between even coordinates commutes with every block.** -/
theorem central_block {v u : A.ι × A.ι} (hv : parC A v = 0) (hu : parC A u = 0) :
    X.Central (passageBlock X.ρ v u) := fun c d => by
  rw [X.block_supercomm, hv, hu, zero_mul, zero_mul, add_zero, sgn_zero, one_smul]

/-- **A product of two blocks of even total parity commutes with every block.** -/
theorem central_pair {v₁ u₁ v₂ u₂ : A.ι × A.ι} (hv : parC A v₁ + parC A v₂ = 0)
    (hu : parC A u₁ + parC A u₂ = 0) :
    X.Central (passageBlock X.ρ v₁ u₁ * passageBlock X.ρ v₂ u₂) := fun c d => by
  rw [Matrix.mul_assoc, X.block_supercomm v₂ u₂ c d, Matrix.mul_smul, ← Matrix.mul_assoc,
    X.block_supercomm v₁ u₁ c d, Matrix.smul_mul, smul_smul, ← sgn_add, Matrix.mul_assoc]
  have : parC A v₂ * parC A c + parC A u₂ * parC A d + (parC A v₁ * parC A c + parC A u₁ * parC A d) = 0 := by
    linear_combination (parC A c) * hv + (parC A d) * hu
  rw [this, sgn_zero, one_smul]

/-- An operator commuting with every block commutes with every combination of blocks. -/
theorem Central.comm_lin {T : Matrix W W ℂ} (hT : X.Central T) (f : A.ι × A.ι → A.ι × A.ι → ℂ) :
    T * (∑ v, ∑ u, f v u • passageBlock X.ρ v u) = (∑ v, ∑ u, f v u • passageBlock X.ρ v u) * T := by
  have hT' : ∀ c d, T * passageBlock X.ρ c d = passageBlock X.ρ c d * T := hT
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hT']

/-- The super commutator of `C` is natural for its passages. -/
theorem scom_natural : MatrixPassNatural (successiveCablePassage X.ρ X.ρ) X.ρ (scomC A) := by
  have h := X.mul.add ((X.mul.mul X.symm).smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at h

/-- **The component at `(w, w')` of the image of a vector of `C`**, as an element of `C`. -/
def comp (x : A.ι × A.ι → ℂ) (w w' : W) : Matrix A.ι A.ι ℂ := Matrix.of fun i j => vecPass X.ρ x (i, j) w w'

/-- Flattening the composite with `x` is the vector passage of `x`. -/
theorem flatVec_comp (x : A.ι × A.ι → ℂ) (w w' : W) :
    flatVec A (X.comp x w w') = fun y => vecPass X.ρ x y w w' := rfl

/-- **The grades are kept**: the components of the image of an element of `C_g` lie in `C_g`. -/
theorem comp_grade {g : A.G} {t : Matrix A.ι A.ι ℂ} (ht : t ∈ A.part g) (w w' : W) :
    X.comp (flatVec A t) w w' ∈ A.part g := by
  have hfix : flatMat A (A.gradeProj g) *ᵥ flatVec A t = flatVec A t := by
    rw [flatMat_mulVec, A.gradeProj_of_mem ht]
  have himg := imageIn_of_natural X.ρ _ (X.grade g) (flatVec A t) hfix
  have key : flatVec A (X.comp (flatVec A t) w w') =
      flatMat A (A.gradeProj g) *ᵥ flatVec A (X.comp (flatVec A t) w w') := by
    funext y
    have := congrFun (congrFun (himg y) w) w'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [flatVec_comp]
    simp only [mulVec, dotProduct]
    exact this
  rw [flatMat_mulVec] at key
  rw [flatVec_injective key]
  exact A.gradeProj_mem g _

/-- **The annihilation by a natural bilinear map against the range of a natural map is kept**
(`ann_invariant`). -/
theorem annBy_comp {D : Matrix (A.ι × A.ι) ((A.ι × A.ι) × (A.ι × A.ι)) ℂ}
    (hD : MatrixPassNatural (successiveCablePassage X.ρ X.ρ) X.ρ D) {Pi : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ}
    (hPi : MatrixPassNatural X.ρ X.ρ Pi) {x : A.ι × A.ι → ℂ} (hx : AnnBy D Pi x) (w w' : W) :
    AnnBy D Pi (flatVec A (X.comp x w w')) := by
  intro h z
  have := congrFun (congrFun (ann_invariant X.ρ X.coiso D hD Pi hPi x hx h z) w) w'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
  refine Eq.trans ?_ this
  refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
  rw [flatVec_comp]
  ring

/-- `x ↦ π_0 x`: the vacuum part, natural for the passage. -/
theorem annBy_vacuum_scom {m : Matrix A.ι A.ι ℂ}
    (hm : AnnBy (scomC A) (flatMat A (A.gradeProj 0)) (flatVec A m)) {b : Matrix A.ι A.ι ℂ} (hb : b ∈ A.part 0) :
    scomC A *ᵥ vec2 A m b = 0 := by
  have hv : flatMat A (A.gradeProj 0) *ᵥ flatVec A b = flatVec A b := by
    rw [flatMat_mulVec, A.gradeProj_of_mem hb]
  have e : vec2 A m b = vprod (flatVec A m) (flatVec A b) := funext fun _ => rfl
  rw [e]
  exact mulVec_vprod_eq_zero hm hv

/-- **The components of the image of a block unit are supercentral** (Lemma 15.17): they lie in the vacuum and
supercommute with it. -/
theorem comp_blockUnit_superCentral (a : Fin A.superBlocks.r) (w w' : W) :
    A.SuperCentral (X.comp (fun p => blockUnitCols A p a) w w') := by
  have hx : (fun p => blockUnitCols A p a) = flatVec A (blockUnitScale A • A.superBlocks.p a) := rfl
  have hp := A.superBlocks.p_mem a
  have ht0 : blockUnitScale A • A.superBlocks.p a ∈ A.part 0 :=
    (A.part 0).smul_mem _ (A.superBlocks.central a).1
  have htc : A.EvenCentral (blockUnitScale A • A.superBlocks.p a) := by
    refine ⟨⟨ht0, fun c hc => ?_⟩, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, (A.superBlocks.central a).2 c hc]
    · rw [Matrix.mul_smul, Matrix.smul_mul, hp.2]
  rw [hx]
  have hann : AnnBy (scomC A) (flatMat A (A.gradeProj 0)) (flatVec A (blockUnitScale A • A.superBlocks.p a)) := by
    intro h z
    rw [annBy_sum]
    have e : vprod (flatVec A (blockUnitScale A • A.superBlocks.p a)) (fun q => flatMat A (A.gradeProj 0) q z) =
        vec2 A (blockUnitScale A • A.superBlocks.p a) (A.gradeProj 0 (single z.1 z.2 1)) := rfl
    rw [e, scom_of_evenCentral htc (A.gradeProj_mem 0 _)]
    rfl
  have hann' := X.annBy_comp X.scom_natural (X.grade 0) hann w w'
  exact superCentral_of_scom (X.comp_grade ht0 w w') fun b hb => annBy_vacuum_scom hann' hb

/-- **`Z` is kept** (Lemma 15.17): the image of `Z` under the passage of `C` has its components in `Z`. -/
theorem zInvariant :
    ((1 : Matrix W W ℂ) ⊗ₖ (blockUnitCols A * (blockUnitCols A)ᴴ)) * (X.ρ * (blockUnitCols A ⊗ₖ (1 : Matrix W W ℂ))) =
      X.ρ * (blockUnitCols A ⊗ₖ (1 : Matrix W W ℂ)) := by
  ext ⟨w, y⟩ ⟨a, w'⟩
  have hent : ∀ y', (X.ρ * (blockUnitCols A ⊗ₖ (1 : Matrix W W ℂ))) (w, y') (a, w') =
      flatVec A (X.comp (fun p => blockUnitCols A p a) w w') y' := by
    intro y'
    rw [flatVec_comp]
    show _ = vecPass X.ρ (fun p => blockUnitCols A p a) y' w w'
    rw [vecPass_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single w']
    · simp [kroneckerMap_apply, mul_comm]
    · intro w₁ _ hw
      rw [kroneckerMap_apply, Matrix.one_apply_ne hw, mul_zero, mul_zero]
    · simp
  rw [one_kron_mul_apply]
  simp only [hent]
  have hfix := blockUnitCols_fix ((blockUnitScale_props.2.2.2 _).mp (X.comp_blockUnit_superCentral a w w'))
  exact congrFun hfix y

/-- **The passage of `Z`** (Section 15 and Lemma 15.17): the passage of `C` restricted to `Z`. -/
def zPass : Matrix (W × Fin A.superBlocks.r) (Fin A.superBlocks.r × W) ℂ :=
  ((1 : Matrix W W ℂ) ⊗ₖ (blockUnitCols A)ᴴ) * X.ρ * (blockUnitCols A ⊗ₖ (1 : Matrix W W ℂ))

/-- **The inclusion of `Z` in `C` is natural for the passages** (Section 15). -/
theorem zPass_incl : MatrixPassNatural X.zPass X.ρ (blockUnitCols A) := by
  unfold MatrixPassNatural zPass
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc,
    X.zInvariant]

/-- The passage of `Z` is an isometry. -/
theorem zPass_iso : X.zPassᴴ * X.zPass = 1 := by
  have h := X.zPass_incl
  unfold MatrixPassNatural at h
  have e1 : ((1 : Matrix W W ℂ) ⊗ₖ blockUnitCols A)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ blockUnitCols A) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      blockUnitCols_iso, Matrix.one_kronecker_one]
  have e2 : (blockUnitCols A ⊗ₖ (1 : Matrix W W ℂ))ᴴ * (blockUnitCols A ⊗ₖ (1 : Matrix W W ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      blockUnitCols_iso, Matrix.one_kronecker_one]
  calc X.zPassᴴ * X.zPass
      = (((1 : Matrix W W ℂ) ⊗ₖ blockUnitCols A) * X.zPass)ᴴ * (((1 : Matrix W W ℂ) ⊗ₖ blockUnitCols A) * X.zPass) := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ X.zPass, e1, Matrix.one_mul]
    _ = (X.ρ * (blockUnitCols A ⊗ₖ (1 : Matrix W W ℂ)))ᴴ * (X.ρ * (blockUnitCols A ⊗ₖ (1 : Matrix W W ℂ))) := by
        rw [← h]
    _ = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X.ρᴴ, X.iso, Matrix.one_mul, e2]

/-- The passage of `Z` is a coisometry. -/
theorem zPass_coiso : X.zPass * X.zPassᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).mp X.zPass_iso

/-- **The passage of `Z` is natural for its COPY product** (from the product of `C`). -/
theorem zPass_copy :
    MatrixPassNatural (successiveCablePassage X.zPass X.zPass) X.zPass (coordinateCopy (C := Fin A.superBlocks.r))ᴴ := by
  have h1 := X.mul.mul (X.zPass_incl.kronecker X.zPass_incl)
  rw [mulC_blockUnitCols] at h1
  have h2 := h1.smul (blockUnitScale A)⁻¹
  rw [smul_smul, inv_mul_cancel₀ blockUnitScale_ne_zero, one_smul] at h2
  exact Frames.matrixPassNatural_cancel blockUnitCols_iso X.zPass_incl h2

/-- **The passage of `Z` is natural for its unit** (from the unit of `C`). -/
theorem zPass_unit : MatrixPassNatural (unitSwap W) X.zPass (onesVec (Fin A.superBlocks.r)) := by
  have h := X.unit
  rw [unitC_eq_blockUnitCols, ← Matrix.mul_smul] at h
  have h2 := Frames.matrixPassNatural_cancel blockUnitCols_iso X.zPass_incl h
  have h3 := h2.smul (blockUnitScale A)
  rwa [smul_smul, mul_inv_cancel₀ blockUnitScale_ne_zero, one_smul] at h3

/-- The blocks of the passage of `Z` in each row sum to one. -/
theorem zPass_rowSum (a : Fin A.superBlocks.r) : ∑ x, passageBlock X.zPass a x = 1 :=
  Frames.passageBlock_rowSum_of_unitNatural X.zPass X.zPass_unit a

/-- The passage of `Z` has checkerboard block projections. -/
theorem zPass_checker : CheckerboardBlockProjections X.zPass :=
  checkerboardBlockProjections_of_copyNatural X.zPass X.zPass_iso X.zPass_coiso X.zPass_copy X.zPass_rowSum

/-- The blocks of the passage of `Z` expanded in the blocks of the host passage. -/
theorem zPass_block (b a : Fin A.superBlocks.r) :
    passageBlock X.zPass b a =
      ∑ v, ∑ u, (star (blockUnitCols A v b) * blockUnitCols A u a) • passageBlock X.ρ v u :=
  compress_block X.ρ (blockUnitCols A) b a

/-- **The blocks of the passage of `Z` commute with every block of the passage of `C`.** -/
theorem zPass_central (b a : Fin A.superBlocks.r) : X.Central (passageBlock X.zPass b a) := by
  rw [X.zPass_block]
  refine X.central_sum _ _ fun v => X.central_sum _ _ fun u => ?_
  by_cases hv : blockUnitCols A v b = 0
  · rw [hv, star_zero, zero_mul, zero_smul]; exact X.central_zero
  by_cases hu : blockUnitCols A u a = 0
  · rw [hu, mul_zero, zero_smul]; exact X.central_zero
  exact (X.central_block (blockUnitCols_even hv) (blockUnitCols_even hu)).smul X _

/-- **The blocks of the passage of `Z` commute** (Lemma 15.17: `Z` crosses itself literally). -/
theorem zPass_comm (y x y' x' : Fin A.superBlocks.r) :
    passageBlock X.zPass y x * passageBlock X.zPass y' x' = passageBlock X.zPass y' x' * passageBlock X.zPass y x := by
  rw [X.zPass_block y' x']
  exact (X.zPass_central y x).comm_lin X _

variable (A W) in
/-- **The literal passage of `C`** through a block. -/
def literal : CutPassage A W where
  ρ := coordinateCodeExchange (D := A.ι × A.ι) (X := W)
  iso := literal_unitary.1
  coiso := literal_unitary.2
  mul := by rw [successive_literal]; exact literal_passNatural _
  unit := by
    show MatrixPassNatural (unitCarrierPassage (H := W)) (coordinateCodeExchange (D := A.ι × A.ι) (X := W)) (unitC A)
    rw [unitCarrier_literal]
    exact literal_passNatural _
  grade _ := literal_passNatural _
  symm := by rw [successive_literal]; exact literal_passNatural _

end CutPassage

end SymPlGH.Evaluation.Odd.Codes
