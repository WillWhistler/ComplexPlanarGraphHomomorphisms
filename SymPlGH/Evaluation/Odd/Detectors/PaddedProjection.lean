module

public import SymPlGH.Evaluation.Odd.Detectors.PaddingData
public import SymPlGH.Evaluation.Odd.Chains.ChainData
public import SymPlGH.Core.Finite.FiniteAnchoredRangeTransport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The projection rule of the full probe through the ordinary passage (Lemma 15.16)

Lemma 15.16 and its proof (for the full `P`, (a) holds for every actual projection `J` that fixes a nonzero
transparent state whose padding is nonzero), Section 13 (actual projections fixing the unit pass every passage).

For padding data of a probe `X` (`PaddingData`), a passage `r` of `X` through a carrier `A` is read as the ordinary
unitary on the padded coordinates (`PaddingData.ordinaryPassage`), and a self-adjoint idempotent `J` of `A` as the
orthogonal projection `J⁺ = 1_M J 1_H`. If the ordinary passage flips a nonzero vector of the padded carrier fixed by
`J⁺` and a nonzero vector of the probe, and the positive powers of the normalized partial trace over the probe of the
transported projection lie on finitely many rays, then `J⁺` passes the ordinary passage (Lemma 13.3 in coordinates,
`anchoredProjection_commute_of_two_units`), and the reading of squares being injective (Lemma 15.16), `J` passes `r`
(`projectionRule_padded`).

The finiteness comes from whole finite type (Section 44): the padded reading of a multiple of an actual endomorphism has
finitely many rays among its positive powers (`finite_rays_padMap_pow`), the powers being actual.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure LiftDagger
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace PaddingData

variable {X : C} (Pd : PaddingData d X)

/-- The padding of a self-adjoint idempotent is an orthogonal projection. -/
theorem padMap_isHermitian {A : C} {J : A ⟶ A} (adj : d.adjoint J = J) :
    (Coord.mat (Pd.padMap J)).IsHermitian := by
  have h := Pd.padMap_adjoint J
  rw [adj] at h
  change Coord.mat (Pd.padMap J) = (Coord.mat (Pd.padMap J))ᴴ at h
  exact h.symm

/-- The padded map of an idempotent is idempotent. -/
theorem padMap_idem {A : C} {J : A ⟶ A} (idem : J ≫ J = J) :
    IsIdempotentElem (Coord.mat (Pd.padMap J)) := by
  have h := Pd.padMap_comp J J
  rw [idem] at h
  change Coord.mat (Pd.padMap J) * Coord.mat (Pd.padMap J) = Coord.mat (Pd.padMap J)
  rw [← Coord.mat_comp, ← h]

/-- **(Lemma 15.16) through the ordinary passage** (Lemma 13.3 at the padded ordinary passage): a self-adjoint
idempotent `J` of the carrier passes
the passage `r` of the probe when the ordinary passage flips a nonzero vector `η` of the padded carrier fixed by the
padded projection and a nonzero vector `ε` of the probe, and the transported projection has finitely many rays among
the powers of its normalized partial trace over the probe. -/
theorem projectionRule_padded {A : C} (r : Passage d X A) {J : A ⟶ A} (idem : J ≫ J = J)
    (adj : d.adjoint J = J) (η : (Pd.padObj A).ι → ℂ) (ε : Pd.Xo.ι → ℂ) (hη : η ≠ 0) (hε : ε ≠ 0)
    (anchor : Coord.mat (Pd.padMap J) *ᵥ η = η)
    (hostFlip : ∀ x : Pd.Xo.ι → ℂ,
      Coord.mat (Pd.ordinaryPassage r).map *ᵥ (fun p => x p.1 * η p.2) = fun p => η p.1 * x p.2)
    (carrierFlip : ∀ a : (Pd.padObj A).ι → ℂ,
      Coord.mat (Pd.ordinaryPassage r).map *ᵥ (fun p => ε p.1 * a p.2) = fun p => a p.1 * ε p.2)
    (finite : (Set.range fun n : ℕ => projectiveRay ℂ ((anchoredProjectionMarginal
      (Coord.mat (Pd.ordinaryPassage r).map) (Coord.mat (Pd.padMap J))) ^ (n + 1))).Finite) :
    (X ◁ J) ≫ r.map = r.map ≫ (J ▷ X) := by
  have hne : Nonempty Pd.Xo.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hε (funext fun i => (IsEmpty.false i).elim)
  have hiso : (Coord.mat (Pd.ordinaryPassage r).map)ᴴ * Coord.mat (Pd.ordinaryPassage r).map = 1 := by
    have h' := congrArg Coord.mat (Pd.ordinaryPassage r).unitary_left
    rw [Coord.mat_comp, Coord.mat_id] at h'
    exact h'
  have key := anchoredProjection_commute_of_two_units (Coord.mat (Pd.ordinaryPassage r).map)
    (Coord.mat (Pd.padMap J)) hiso (Pd.padMap_isHermitian adj) (Pd.padMap_idem idem) η ε hη hε anchor hostFlip
    carrierFlip finite
  refine (Pd.toPaddedReading (fun _ : Unit => A) (fun _ => r)).natural_of_padded (i := ()) (j := ()) J ?_
  ext1
  change Coord.mat (Pd.ordinaryPassage r).map * ((1 : Matrix Pd.Xo.ι Pd.Xo.ι ℂ) ⊗ₖ Coord.mat (Pd.padMap J)) =
    (Coord.mat (Pd.padMap J) ⊗ₖ (1 : Matrix Pd.Xo.ι Pd.Xo.ι ℂ)) * Coord.mat (Pd.ordinaryPassage r).map
  exact key

/-- The iterated composite of an endomorphism. -/
def compPow {A : C} (G : A ⟶ A) : ℕ → (A ⟶ A)
  | 0 => 𝟙 A
  | n + 1 => compPow G n ≫ G

/-- Composite powers of an actual map are actual. -/
theorem compPow_actual {act : SymPlGH.Evaluation.Odd.Structure.ActualClass d} {A : C} {G : A ⟶ A}
    (hG : G ∈ act.actual) : ∀ n, compPow G n ∈ act.actual
  | 0 => act.id_mem A
  | n + 1 => act.comp_mem (compPow_actual hG n) hG

/-- The padded map of a composite power is the power. -/
theorem mat_padMap_compPow {A : C} (G : A ⟶ A) :
    ∀ n, Coord.mat (Pd.padMap (compPow G n)) = Coord.mat (Pd.padMap G) ^ n
  | 0 => by rw [pow_zero, compPow, Pd.padMap_id]; rfl
  | n + 1 => by
    rw [compPow, Pd.padMap_comp, Coord.mat_comp, mat_padMap_compPow G n, pow_succ']

/-- **The padded powers of an actual endomorphism lie on finitely many rays** (whole finite type, Lemma 15.16): for a
multiple of the padded reading of an actual endomorphism, the positive powers lie on finitely many rays. -/
theorem finite_rays_padMap_pow {act : SymPlGH.Evaluation.Odd.Structure.ActualClass d}
    (hfin : SymPlGH.Evaluation.Odd.Chains.ActualFiniteRays act) {A : C} {G : A ⟶ A} (hG : G ∈ act.actual) (c : ℂ) :
    (Set.range fun n : ℕ => projectiveRay ℂ ((c • Coord.mat (Pd.padMap G)) ^ (n + 1))).Finite := by
  let Ψ : (A ⟶ A) →ₗ[ℂ] Matrix (Pd.padObj A).ι (Pd.padObj A).ι ℂ :=
    { toFun := fun f => Coord.mat (Pd.padMap f)
      map_add' := fun f g => by rw [map_add]; rfl
      map_smul' := fun a f => by rw [map_smul]; rfl }
  refine (((hfin A A).image fun L => L.map Ψ).insert ⊥).subset ?_
  rintro _ ⟨n, rfl⟩
  simp only
  rw [smul_pow, ← mat_padMap_compPow]
  by_cases hc : c = 0
  · left
    rw [hc, zero_pow (Nat.succ_ne_zero n), zero_smul, projectiveRay_zero]
  by_cases h0 : compPow G (n + 1) = 0
  · left
    rw [h0, map_zero, Coord.mat_zero, smul_zero, projectiveRay_zero]
  right
  refine ⟨ℂ ∙ compPow G (n + 1), ⟨_, compPow_actual hG _, h0, rfl⟩, ?_⟩
  rw [projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ hc), projectiveRay]
  show Submodule.map Ψ (ℂ ∙ compPow G (n + 1)) = _
  rw [Submodule.map_span, Set.image_singleton]
  rfl

/-! ### The flips of the ordinary passage -/

/-- The column `a ↦ ε ⊗ a` of a vector of the probe. -/
def leftCol {Z : Coord} (ε : Pd.Xo.ι → ℂ) : Matrix (Pd.Xo ⊗ Z).ι Z.ι ℂ :=
  fun p z => ε p.1 * if p.2 = z then 1 else 0

/-- The column `a ↦ a ⊗ ε` of a vector of the probe. -/
def rightCol {Z : Coord} (ε : Pd.Xo.ι → ℂ) : Matrix (Z ⊗ Pd.Xo).ι Z.ι ℂ :=
  fun p z => (if p.1 = z then 1 else 0) * ε p.2

/-- The left column applied to `a` is the tensor `ε ⊗ a`. -/
theorem leftCol_mulVec {Z : Coord} (ε : Pd.Xo.ι → ℂ) (a : Z.ι → ℂ) :
    Pd.leftCol ε *ᵥ a = fun p => ε p.1 * a p.2 := by
  funext p
  simp [leftCol, Matrix.mulVec, dotProduct]

/-- The right column applied to `a` is the tensor `a ⊗ ε`. -/
theorem rightCol_mulVec {Z : Coord} (ε : Pd.Xo.ι → ℂ) (a : Z.ι → ℂ) :
    Pd.rightCol ε *ᵥ a = fun p => a p.1 * ε p.2 := by
  funext p
  simp [rightCol, Matrix.mulVec, dotProduct, mul_comm]

/-- **The carrier flip of the ordinary passage** (the unit flip of the probe, read through the presentations): if the
presentations read the unit `η` of the probe as the vector `ε` on both sides, the ordinary passage of a passage
flipping `η` sends `ε ⊗ a` to `a ⊗ ε`. -/
theorem carrierFlip_of_unitReading {A : C} (r : Passage d X A) (η : 𝟙_ C ⟶ X) (ε : Pd.Xo.ι → ℂ)
    (flip : (λ_ A).inv ≫ (η ▷ A) ≫ r.map = (ρ_ A).inv ≫ (A ◁ η))
    (UL : Coord.mat (Pd.padMap ((λ_ A).inv ≫ (η ▷ A)) ≫ (Pd.presL A).hom) = Pd.leftCol ε)
    (UR : Coord.mat (Pd.padMap ((ρ_ A).inv ≫ (A ◁ η)) ≫ (Pd.presR A).hom) = Pd.rightCol ε) (a : (Pd.padObj A).ι → ℂ) :
    Coord.mat (Pd.ordinaryPassage r).map *ᵥ (fun p => ε p.1 * a p.2) = fun p => a p.1 * ε p.2 := by
  have e : Pd.padMap ((λ_ A).inv ≫ (η ▷ A)) ≫ (Pd.presL A).hom ≫ (Pd.ordinaryPassage r).map =
      Pd.padMap ((ρ_ A).inv ≫ (A ◁ η)) ≫ (Pd.presR A).hom := by
    change Pd.padMap ((λ_ A).inv ≫ (η ▷ A)) ≫ (Pd.presL A).hom ≫ (Pd.presL A).inv ≫ Pd.padMap r.map ≫
      (Pd.presR A).hom = _
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← Pd.padMap_comp, Category.assoc, flip]
  rw [← Pd.leftCol_mulVec, Matrix.mulVec_mulVec, ← UL, ← Coord.mat_comp, Category.assoc, e, UR,
    Pd.rightCol_mulVec]

/-- `1 ⊗ₖ M` acts on a product vector by `M` on the second factor. -/
theorem one_kron_mulVec_tvec {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] (M : Matrix K J ℂ)
    (x : I → ℂ) (u : J → ℂ) :
    ((1 : Matrix I I ℂ) ⊗ₖ M) *ᵥ (fun p : I × J => x p.1 * u p.2) = fun p : I × K => x p.1 * (M *ᵥ u) p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single p.1]
  · simp only [ite_true, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `M ⊗ₖ 1` acts on a product vector by `M` on the first factor. -/
theorem kron_one_mulVec_tvec {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] (M : Matrix K J ℂ)
    (u : J → ℂ) (x : I → ℂ) :
    (M ⊗ₖ (1 : Matrix I I ℂ)) *ᵥ (fun p : J × I => u p.1 * x p.2) = fun p : K × I => (M *ᵥ u) p.1 * x p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single p.2]
  · simp only [ite_true, mul_one]
    ring
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The host flip of the ordinary passage** (a transparent state, read through the presentations): if the ordinary
passage through the unit passes a vector `u₀` of the padded unit, the ordinary passage of a passage passing a state `y`
literally passes the padded vector `y⁺ u₀`. -/
theorem hostFlip_of_transparent {A : C} (r : Passage d X A) (y : 𝟙_ C ⟶ A) (u₀ : (Pd.padObj (𝟙_ C)).ι → ℂ)
    (transparent : r.Transparent y)
    (flip₀ : ∀ x : Pd.Xo.ι → ℂ, Coord.mat (Pd.ordinaryPassage (Passage.throughUnit X)).map *ᵥ
      (fun p => x p.1 * u₀ p.2) = fun p => u₀ p.1 * x p.2) (x : Pd.Xo.ι → ℂ) :
    Coord.mat (Pd.ordinaryPassage r).map *ᵥ (fun p => x p.1 * (Coord.mat (Pd.padMap y) *ᵥ u₀) p.2) =
      fun p => (Coord.mat (Pd.padMap y) *ᵥ u₀) p.1 * x p.2 := by
  have tr : (X ◁ y) ≫ r.map = (Passage.throughUnit (d := d) X).map ≫ (y ▷ X) := by
    have h := congrArg (fun k => (ρ_ X).hom ≫ k) transparent
    simp only [Iso.hom_inv_id_assoc] at h
    rw [h]
    simp [Passage.throughUnit]
  have hl : Pd.readSq ((X ◁ y) ≫ r.map) = (Pd.Xo ◁ Pd.padMap y) ≫ (Pd.ordinaryPassage r).map := by
    change (Pd.presL _).inv ≫ Pd.padMap ((X ◁ y) ≫ r.map) ≫ (Pd.presR _).hom = _
    rw [Pd.padMap_comp, Pd.presL_natural]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  have hr : Pd.readSq ((Passage.throughUnit (d := d) X).map ≫ (y ▷ X)) =
      (Pd.ordinaryPassage (Passage.throughUnit (d := d) X)).map ≫ (Pd.padMap y ▷ Pd.Xo) := by
    change (Pd.presL _).inv ≫ Pd.padMap ((Passage.throughUnit (d := d) X).map ≫ (y ▷ X)) ≫ (Pd.presR _).hom = _
    rw [Pd.padMap_comp, Pd.presR_natural]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ordinaryPassage, readSq]
  have e := congrArg Coord.mat (hl.symm.trans ((congrArg Pd.readSq tr).trans hr))
  simp only [Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_whiskerRight] at e
  calc Coord.mat (Pd.ordinaryPassage r).map *ᵥ (fun p => x p.1 * (Coord.mat (Pd.padMap y) *ᵥ u₀) p.2)
      = (Coord.mat (Pd.ordinaryPassage r).map * ((1 : Matrix Pd.Xo.ι Pd.Xo.ι ℂ) ⊗ₖ Coord.mat (Pd.padMap y))) *ᵥ
          (fun p => x p.1 * u₀ p.2) := by
        rw [← Matrix.mulVec_mulVec]
        congr 1
        exact (one_kron_mulVec_tvec (Coord.mat (Pd.padMap y)) x u₀).symm
    _ = ((Coord.mat (Pd.padMap y) ⊗ₖ (1 : Matrix Pd.Xo.ι Pd.Xo.ι ℂ)) *
          Coord.mat (Pd.ordinaryPassage (Passage.throughUnit (d := d) X)).map) *ᵥ (fun p => x p.1 * u₀ p.2) := by
        rw [e]
        rfl
    _ = (Coord.mat (Pd.padMap y) ⊗ₖ (1 : Matrix Pd.Xo.ι Pd.Xo.ι ℂ)) *ᵥ (fun p => u₀ p.1 * x p.2) := by
        rw [← Matrix.mulVec_mulVec]
        congr 1
        exact flip₀ x
    _ = fun p => (Coord.mat (Pd.padMap y) *ᵥ u₀) p.1 * x p.2 := kron_one_mulVec_tvec _ u₀ x

/-! ### The marginal of the transported projection -/

/-- The column `a ↦ a ⊗ ∑_{y y'} W_{y y'} e_y ⊗ e_{y'}` of a state of two copies of `Y` with matrix `W`. -/
def cupMat {Z Y : Type} [DecidableEq Z] (W : Matrix Y Y ℂ) : Matrix ((Z × Y) × Y) Z ℂ :=
  Matrix.of fun p z => if p.1.1 = z then W p.1.2 p.2 else 0

/-- **Closing by a cup is the partial trace**: `V^* (Q ⊗ 1) V = s Tr₂ Q` for `V` a cup beside the first factor whose
matrix `W` has orthogonal rows of squared norm `s` (`W W^* = s`); the coordinate cup `W = 1` and the cup of a
commutative special dagger Frobenius algebra in an orthonormal basis are such. -/
theorem cupMat_sandwich {Z Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y] (W : Matrix Y Y ℂ)
    {s : ℂ} (hW : W * Wᴴ = s • 1) (Q : Matrix (Z × Y) (Z × Y) ℂ) (V : Matrix ((Z × Y) × Y) Z ℂ)
    (hV : V = cupMat W) : Vᴴ * (Q ⊗ₖ (1 : Matrix Y Y ℂ)) * V = s • traceSecondFactor Q := by
  have hW' : ∀ u y : Y, ∑ y', W u y' * star (W y y') = if u = y then s else 0 := by
    intro u y
    have h := congrFun (congrFun hW u) y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero] at h
    exact h
  have hVe : ∀ (p : (Z × Y) × Y) (z : Z), V p z = if p.1.1 = z then W p.1.2 p.2 else 0 := by
    intro p z
    rw [hV]
    rfl
  have h1 : ∀ (p : (Z × Y) × Y) (z' : Z), ((Q ⊗ₖ (1 : Matrix Y Y ℂ)) * V) p z' =
      ∑ u, Q p.1 (z', u) * W u p.2 := by
    intro p z'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, hVe]
    rw [Finset.sum_eq_single z' (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ _) h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single p.2 (fun x _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  refine Matrix.ext fun z z' => ?_
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [h1, Matrix.conjTranspose_apply, hVe, Matrix.smul_apply, smul_eq_mul, traceSecondFactor,
    Matrix.of_apply]
  rw [Finset.sum_eq_single z (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true]
  calc ∑ y, ∑ y', star (W y y') * ∑ u, Q (z, y) (z', u) * W u y'
      = ∑ y, ∑ u, Q (z, y) (z', u) * ∑ y', W u y' * star (W y y') := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y' _ => by ring
    _ = s * ∑ y, Q (z, y) (z', y) := by
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [hW', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring

/-- A cup of the probe with matrix `W`, beside a coordinate space. -/
abbrev cupCol {Z : Coord} (W : Matrix Pd.Xo.ι Pd.Xo.ι ℂ) : Matrix ((Z ⊗ Pd.Xo) ⊗ Pd.Xo).ι Z.ι ℂ :=
  cupMat (Z := Z.ι) (Y := Pd.Xo.ι) W

/-- The opening `ρ⁻¹ (1 ⊗ coev) α⁻¹ : A → (A ⊗ X) ⊗ X` of the probe strand by a state of `X ⊗ X`. -/
def openBy {A : C} (coev : 𝟙_ C ⟶ X ⊗ X) : A ⟶ (A ⊗ X) ⊗ X := (ρ_ A).inv ≫ (A ◁ coev) ≫ (α_ A X X).inv

/-- The closure of an endomorphism of `A ⊗ X` by a state `coev` of `X ⊗ X` and its adjoint. -/
def closeBy {A : C} (coev : 𝟙_ C ⟶ X ⊗ X) (G : A ⊗ X ⟶ A ⊗ X) : A ⟶ A :=
  openBy coev ≫ (G ▷ X) ≫ d.adjoint (openBy coev)

/-- **The marginal of the transported projection is a padded closure** (Lemma 13.3 at the padded ordinary passage, the
closing of the probe strand
in coordinates): if the presentations read a state `coev` of `X ⊗ X` as a cup with matrix `W`, `W W^* = s`, the
partial trace over the probe of the transported projection `ro (1 ⊗ J⁺) ro^*` is `s⁻¹` times the padded closure of
`r^* (1 ⊗ J) r` by `coev`. -/
theorem traceSecondFactor_eq_closeBy {A : C} (r : Passage d X A) (J : A ⟶ A) (coev : 𝟙_ C ⟶ X ⊗ X)
    (W : Matrix Pd.Xo.ι Pd.Xo.ι ℂ) {s : ℂ} (hW : W * Wᴴ = s • 1)
    (cup : Coord.mat (Pd.padMap (openBy (A := A) coev) ≫ (Pd.presR (A ⊗ X)).hom ≫
      ((Pd.presR A).hom ▷ Pd.Xo)) = Pd.cupCol W) :
    s • traceSecondFactor (Coord.mat (Pd.ordinaryPassage r).map *
        ((1 : Matrix Pd.Xo.ι Pd.Xo.ι ℂ) ⊗ₖ Coord.mat (Pd.padMap J)) * (Coord.mat (Pd.ordinaryPassage r).map)ᴴ) =
      Coord.mat (Pd.padMap (closeBy (d := d) coev (d.adjoint r.map ≫ (X ◁ J) ≫ r.map))) := by
  set G := d.adjoint r.map ≫ (X ◁ J) ≫ r.map
  set Q := (Pd.presR A).inv ≫ Pd.padMap G ≫ (Pd.presR A).hom
  set Lc := Pd.padMap (openBy (A := A) coev) ≫ (Pd.presR (A ⊗ X)).hom ≫ ((Pd.presR A).hom ▷ Pd.Xo)
  -- the transported projection read through the right presentation
  have hT : Coord.mat (Pd.ordinaryPassage r).map * ((1 : Matrix Pd.Xo.ι Pd.Xo.ι ℂ) ⊗ₖ Coord.mat (Pd.padMap J)) *
      (Coord.mat (Pd.ordinaryPassage r).map)ᴴ = Coord.mat Q := by
    have hadj : Coord.dagger.adjoint (Pd.ordinaryPassage r).map =
        (Pd.presR A).inv ≫ Pd.padMap (d.adjoint r.map) ≫ (Pd.presL A).hom := by
      change Coord.dagger.adjoint ((Pd.presL A).inv ≫ Pd.padMap r.map ≫ (Pd.presR A).hom) = _
      rw [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_comp, Pd.presR_unitary, ← Pd.padMap_adjoint,
        ← Pd.presL_unitary, Coord.dagger.adjoint_adjoint, Category.assoc]
    have hJ : Pd.Xo ◁ Pd.padMap J = (Pd.presL A).inv ≫ Pd.padMap (X ◁ J) ≫ (Pd.presL A).hom := by
      rw [Pd.presL_natural]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    have e : Coord.dagger.adjoint (Pd.ordinaryPassage r).map ≫ (Pd.Xo ◁ Pd.padMap J) ≫ (Pd.ordinaryPassage r).map =
        Q := by
      rw [hadj, hJ]
      change _ ≫ _ ≫ (Pd.presL A).inv ≫ Pd.padMap r.map ≫ (Pd.presR A).hom = _
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc (Pd.padMap (X ◁ J)), ← Pd.padMap_comp, ← Category.assoc (Pd.padMap (d.adjoint r.map)),
        ← Pd.padMap_comp]
    rw [← e]
    simp only [Coord.mat_comp, Coord.mat_whiskerLeft, Matrix.mul_assoc]
    rfl
  -- the closure read through the cup
  have hC : Pd.padMap (closeBy (d := d) coev G) = Lc ≫ (Q ▷ Pd.Xo) ≫ Coord.dagger.adjoint Lc := by
    have hG : Pd.padMap (G ▷ X) = (Pd.presR (A ⊗ X)).hom ≫ (Pd.padMap G ▷ Pd.Xo) ≫ (Pd.presR (A ⊗ X)).inv :=
      Pd.presR_natural G
    have hQ : Pd.padMap G ▷ Pd.Xo = ((Pd.presR A).hom ▷ Pd.Xo) ≫ (Q ▷ Pd.Xo) ≫ ((Pd.presR A).inv ▷ Pd.Xo) := by
      simp only [Q, ← comp_whiskerRight, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
    have hadjL : Coord.dagger.adjoint Lc = ((Pd.presR A).inv ▷ Pd.Xo) ≫ (Pd.presR (A ⊗ X)).inv ≫
        Pd.padMap (d.adjoint (openBy (A := A) coev)) := by
      simp only [Lc, Coord.dagger.adjoint_comp, Coord.dagger.adjoint_whiskerRight, Pd.presR_unitary,
        Pd.padMap_adjoint, Category.assoc]
    rw [closeBy, Pd.padMap_comp, Pd.padMap_comp, hG, hQ, hadjL]
    simp only [Lc, Category.assoc]
  rw [hT, ← cupMat_sandwich W hW (Coord.mat Q) (Coord.mat Lc) cup]
  change _ = Coord.mat (Pd.padMap (closeBy (d := d) coev G))
  rw [hC]
  simp only [Coord.mat_comp, Coord.mat_whiskerRight, Matrix.mul_assoc]
  rfl

/-- The marginal of the transported projection (`anchoredProjectionMarginal`, normalized by the dimension of the
probe) is a multiple of the padded closure, for a state read as a cup with matrix `W`, `W W^* = s ≠ 0`. -/
theorem anchoredProjectionMarginal_eq_closeBy {A : C} (r : Passage d X A) (J : A ⟶ A) (coev : 𝟙_ C ⟶ X ⊗ X)
    (W : Matrix Pd.Xo.ι Pd.Xo.ι ℂ) {s : ℂ} (hW : W * Wᴴ = s • 1) (hs : s ≠ 0)
    (cup : Coord.mat (Pd.padMap (openBy (A := A) coev) ≫ (Pd.presR (A ⊗ X)).hom ≫
      ((Pd.presR A).hom ▷ Pd.Xo)) = Pd.cupCol W) :
    anchoredProjectionMarginal (Coord.mat (Pd.ordinaryPassage r).map) (Coord.mat (Pd.padMap J)) =
      ((Fintype.card Pd.Xo.ι : ℂ)⁻¹ * s⁻¹) •
        Coord.mat (Pd.padMap (closeBy (d := d) coev (d.adjoint r.map ≫ (X ◁ J) ≫ r.map))) := by
  rw [anchoredProjectionMarginal, ← Pd.traceSecondFactor_eq_closeBy r J coev W hW cup, smul_smul, mul_assoc,
    inv_mul_cancel₀ hs, mul_one]

/-- The opening of the probe strand by an actual state is actual. -/
theorem openBy_actual {act : SymPlGH.Evaluation.Odd.Structure.ActualClass d} {A : C} {coev : 𝟙_ C ⟶ X ⊗ X}
    (hcoev : coev ∈ act.actual) : openBy (A := A) coev ∈ act.actual := by
  have hρ : (ρ_ A).inv ∈ act.actual := by
    rw [← d.adjoint_rightUnitor]
    exact act.adjoint_mem (act.rightUnitor_mem A)
  have hα : (α_ A X X).inv ∈ act.actual := by
    rw [← d.adjoint_associator]
    exact act.adjoint_mem (act.associator_mem A X X)
  exact act.comp_mem hρ (act.comp_mem (act.whiskerLeft_mem A hcoev) hα)

/-- The closure of an actual endomorphism by an actual state is actual. -/
theorem closeBy_actual {act : SymPlGH.Evaluation.Odd.Structure.ActualClass d} {A : C} {coev : 𝟙_ C ⟶ X ⊗ X}
    {G : A ⊗ X ⟶ A ⊗ X} (hcoev : coev ∈ act.actual) (hG : G ∈ act.actual) :
    closeBy (d := d) coev G ∈ act.actual :=
  act.comp_mem (openBy_actual hcoev)
    (act.comp_mem (act.whiskerRight_mem X hG) (act.adjoint_mem (openBy_actual hcoev)))

/-- **(Lemma 15.16) for the full probe through the ordinary passage** (Lemma 13.3 at the padded ordinary passage): an
actual self-adjoint idempotent `J` of the carrier passes an actual passage `r` of the probe when `J` fixes a
transparent state `y` whose padding `y⁺ u₀` is nonzero, given three readings of structure maps through the
presentations: the ordinary passage through the unit flips the vector `u₀` of the padded unit; the presentations read
a unit `η` of the probe flipped by `r` as a nonzero vector `ε` on both sides; and they read an actual state `coev` of
`X ⊗ X` as a cup with a matrix `W` of orthogonal rows of one nonzero squared norm (`W W^* = s ≠ 0`, the coordinate cup
among them). The finiteness of
Lemma 13.3 is whole finite type of the actual class (Lemma 15.16). -/
theorem projectionRule_of_readings {act : SymPlGH.Evaluation.Odd.Structure.ActualClass d}
    (hfin : SymPlGH.Evaluation.Odd.Chains.ActualFiniteRays act) {A : C} (r : Passage d X A)
    (hr : r.map ∈ act.actual) {J : A ⟶ A} (hJ : J ∈ act.actual) (idem : J ≫ J = J) (adj : d.adjoint J = J)
    (y : 𝟙_ C ⟶ A) (transparent : r.Transparent y) (fix : y ≫ J = y) (u₀ : (Pd.padObj (𝟙_ C)).ι → ℂ)
    (faithful : Coord.mat (Pd.padMap y) *ᵥ u₀ ≠ 0)
    (flip₀ : ∀ x : Pd.Xo.ι → ℂ, Coord.mat (Pd.ordinaryPassage (Passage.throughUnit X)).map *ᵥ
      (fun p => x p.1 * u₀ p.2) = fun p => u₀ p.1 * x p.2)
    (η : 𝟙_ C ⟶ X) (unitFlip : (λ_ A).inv ≫ (η ▷ A) ≫ r.map = (ρ_ A).inv ≫ (A ◁ η)) (ε : Pd.Xo.ι → ℂ)
    (hε : ε ≠ 0)
    (UL : Coord.mat (Pd.padMap ((λ_ A).inv ≫ (η ▷ A)) ≫ (Pd.presL A).hom) = Pd.leftCol ε)
    (UR : Coord.mat (Pd.padMap ((ρ_ A).inv ≫ (A ◁ η)) ≫ (Pd.presR A).hom) = Pd.rightCol ε)
    (coev : 𝟙_ C ⟶ X ⊗ X) (hcoev : coev ∈ act.actual) (W : Matrix Pd.Xo.ι Pd.Xo.ι ℂ) {s : ℂ}
    (hW : W * Wᴴ = s • 1) (hs : s ≠ 0)
    (cup : Coord.mat (Pd.padMap (openBy (A := A) coev) ≫ (Pd.presR (A ⊗ X)).hom ≫
      ((Pd.presR A).hom ▷ Pd.Xo)) = Pd.cupCol W) :
    (X ◁ J) ≫ r.map = r.map ≫ (J ▷ X) := by
  refine Pd.projectionRule_padded r idem adj (Coord.mat (Pd.padMap y) *ᵥ u₀) ε faithful hε ?_
    (Pd.hostFlip_of_transparent r y u₀ transparent flip₀) (Pd.carrierFlip_of_unitReading r η ε unitFlip UL UR) ?_
  · rw [Matrix.mulVec_mulVec, ← Coord.mat_comp, ← Pd.padMap_comp, fix]
  · rw [Pd.anchoredProjectionMarginal_eq_closeBy r J coev W hW hs cup]
    exact Pd.finite_rays_padMap_pow hfin (closeBy_actual hcoev (act.comp_mem (act.adjoint_mem hr)
      (act.comp_mem (act.whiskerLeft_mem X hJ) hr))) _

end PaddingData

end SymPlGH.Evaluation.Odd.Detectors
