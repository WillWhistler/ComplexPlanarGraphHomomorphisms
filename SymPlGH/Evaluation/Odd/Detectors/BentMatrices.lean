module

public import SymPlGH.Evaluation.Odd.Detectors.PaddedHost
public import SymPlGH.Evaluation.Odd.Detectors.DensityReaders
public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# The bent padded ordinary passages as matrices (Lemma 15.16)

The proof of Lemma 15.16: with `C := Y ⊗ Yᵛ = End(Y)` and `R : D ⊗ C → C ⊗ D`
the cable of `c` and of its genuine mate, for `d` in the vacuum range `P_0 D` one has
`R(d ⊗ p_t) = p_t ⊗ d`; the padding uses the ordinary passages.

The vacuum reads of the bent densities (`PaddingPresentations.VacuumReads`) are statements about the cable `R` of
the genuine mate of the ordinary passage through `Zᵢ` and of the ordinary passage through `Zⱼ` (and the same in
the exchanged order): the carrier `(Zᵢ ⊗ Zⱼ) ⊗ (Zⱼ ⊗ Zᵢ)` is `C = Y ⊗ Yᵛ` for `Y = Zᵢᵛ ⊗ Zⱼ`, the coordinate space
of the bent maps `Zᵢ → Zⱼ`. Read in the coordinates `End(Y) = (Zᵢ × Zⱼ) × (Zᵢ × Zⱼ)` (the second factor exchanged),
`R` is a matrix on `C × Xo` of the form of the density matrices of Steps 1–2 (`Density.densityPlus`,
`FineCodeData.vacuum_passes`):

* `vtens`, `stateCol`, `readsOn_iff_mulVec`: a literal reading `ReadsOn m Q y w` of coordinate spaces is the matrix
  identity `m (Q x ⊗ y) = w ⊗ Q x` for every vector `x`;
* `reindexCarrier`, `reindexCarrier_reads_iff`, `reindexCarrier_unitary`, `reindexCarrier_counitary`: reindexing the
  carrier of a passage matrix along an equivalence keeps the readings and the unitarity;
* `bentCarrierEquiv`, `stateCol_nestCup`, `stateCol_bentDensity`: in the coordinates of `End(Y)` the nested standard cup
  is the identity vector `idVec` and the density `t ⊗ t̄` of a bent state `t` is the vector of `t t^*`;
* `paddedBent_adjoint`: the bent state of the adjoint map is the conjugate state with exchanged legs;
* `PaddingPresentations.bentMap`, `bentMat`, `bentMat_unitary`, `bentMat_counitary`, `bentMat_cup`: the bent
  passage as a matrix, unitary when the genuine mates are, with the cup naturality `R(d ⊗ I_Y) = I_Y ⊗ d`;
* `PaddingPresentations.vacuumReads_of_mulVec`: for a class of maps closed under the adjoint, the vacuum reads hold
  as soon as every bent passage `R` passes the density of the bent state on the range of `V` as matrices,
  `R(V x ⊗ vec(t t^*)) = vec(t t^*) ⊗ V x`;
* `rankOne`, `rankOne_isOrthProjection`, `rankOne_trace`, `vecMulVec_eq_smul_rankOne`, `mulVec_tens_smul`: the
  normalized density `t t^* / |t|²` of a nonzero vector is an orthogonal projection of trace one, and the matrix
  identity scales with the density.

For the square `P²` of a probe (the total-zero pairs, Lemma 15.16, Step 3):

* `mat_tensorLeftMap`, `reindexCarrier_successive`: the matrix of a cabled passage is the successive passage of the
  matrices of its two factors (`successiveCablePassage`), also in the coordinates of `End(Y)`;
* `tensorLeftMap_unitors`, `PaddingPresentations.bentMap_tensor`, `PaddingPresentations.bentMap_unit`: the bent
  passage of a host is the cabled bent passage of its strands, that of the unit is the unitor passage, so the bent
  passage of `P²` is the cabled bent passage of `P` with itself conjugated by the right unitor;
* `PaddingPresentations.vacuumReads_power_two_of_mulVec`: for commuting presentations of the probe and a class of maps
  closed under the adjoint, the vacuum reads of `P²` hold on `V` as soon as the successive passage of every bent
  passage of the probe with itself passes the density of the bent state on the range of `V` as matrices (the form of
  `FineCodeData.pair_passes_of_plus_bank` on the range of the total-zero pair).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains LiftDagger
open SymPlGH.Evaluation.Odd.Detectors.Density (tens tens' idVec vecOf)
open scoped ComplexOrder

/-! ### Coordinate vectors and readings -/

/-- The tensor of two coordinate vectors. -/
def vtens {α β : Type} (a : α → ℂ) (b : β → ℂ) : α × β → ℂ := fun q => a q.1 * b q.2

/-- The column of a state of a coordinate space. -/
def stateCol {Z : Coord} (y : 𝟙_ Coord ⟶ Z) : Z.ι → ℂ := fun z => Coord.mat y z PUnit.unit

/-- A sum over a tensor product of coordinate spaces is a double sum. -/
theorem coord_sum_tensor {X Y : Coord} (f : (X ⊗ Y).ι → ℂ) : ∑ q, f q = ∑ x : X.ι, ∑ y : Y.ι, f (x, y) :=
  Fintype.sum_prod_type f

/-- A sum over the unit coordinate space is the value at its point. -/
theorem coord_sum_unit (f : (𝟙_ Coord).ι → ℂ) : ∑ q, f q = f PUnit.unit :=
  Fintype.sum_unique (ι := PUnit) f

/-- A permutation matrix acts on vectors by reindexing. -/
theorem permMatrix_mulVec {α β : Type} [Fintype α] [DecidableEq β] (e : α ≃ β) (v : α → ℂ) :
    Coord.permMatrix e *ᵥ v = v ∘ e.symm := by
  funext b
  simp only [Matrix.mulVec, dotProduct, Coord.permMatrix, ite_mul, one_mul, zero_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ ha
    rw [ite_eq_right_iff]
    intro h
    exact absurd (by rw [h, Equiv.symm_apply_apply]) ha
  · simp

/-- The column of a composite is the matrix applied to the column. -/
theorem stateCol_comp {Z Z' : Coord} (y : 𝟙_ Coord ⟶ Z) (g : Z ⟶ Z') :
    stateCol (y ≫ g) = Coord.mat g *ᵥ stateCol y := by
  funext z
  simp only [stateCol, Coord.mat_comp, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- The matrix of `X ◁ f` acts on vectors through the matrix of `f` in the second coordinate. -/
theorem mulVec_mat_whiskerLeft (X : Coord) {Y Z : Coord} (f : Y ⟶ Z) (v : (X ⊗ Y).ι → ℂ) :
    Coord.mat (X ◁ f) *ᵥ v = fun q : (X ⊗ Z).ι => (Coord.mat f *ᵥ fun w => v (q.1, w)) q.2 := by
  funext ⟨x, z⟩
  simp only [Coord.mat_whiskerLeft, Matrix.mulVec, dotProduct, coord_sum_tensor, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The matrix of `f ▷ Z` acts on vectors through the matrix of `f` in the first coordinate. -/
theorem mulVec_mat_whiskerRight {X Y : Coord} (f : X ⟶ Y) (Z : Coord) (v : (X ⊗ Z).ι → ℂ) :
    Coord.mat (f ▷ Z) *ᵥ v = fun q : (Y ⊗ Z).ι => (Coord.mat f *ᵥ fun w => v (w, q.2)) q.1 := by
  funext ⟨y, z⟩
  simp only [Coord.mat_whiskerRight, Matrix.mulVec, dotProduct, coord_sum_tensor, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Whiskering a state on the right of `B` sends `v` to the tensor of `v` with the state column. -/
theorem mulVec_whiskerLeft_state {B Z : Coord} (y : 𝟙_ Coord ⟶ Z) (v : B.ι → ℂ) :
    Coord.mat (B ◁ y) *ᵥ (Coord.mat (ρ_ B).inv *ᵥ v) = vtens v (stateCol y) := by
  rw [mulVec_mat_whiskerLeft, Coord.mat_rightUnitor_inv, permMatrix_mulVec]
  funext ⟨b, z⟩
  simp only [Matrix.mulVec, dotProduct, coord_sum_unit, Function.comp_apply, Equiv.symm_symm, vtens, stateCol]
  rw [mul_comm]
  rfl

/-- Whiskering a state on the left of `B` sends `v` to the tensor of the state column with `v`. -/
theorem mulVec_whiskerRight_state {B Z : Coord} (y : 𝟙_ Coord ⟶ Z) (v : B.ι → ℂ) :
    Coord.mat (y ▷ B) *ᵥ (Coord.mat (λ_ B).inv *ᵥ v) = vtens (stateCol y) v := by
  rw [mulVec_mat_whiskerRight, Coord.mat_leftUnitor_inv, permMatrix_mulVec]
  funext ⟨z, b⟩
  simp only [Matrix.mulVec, dotProduct, coord_sum_unit, Function.comp_apply, Equiv.symm_symm, vtens, stateCol]
  rfl

/-- **A literal reading of coordinate spaces as matrices**: `ReadsOn m Q y w` is `m (Q x ⊗ y) = w ⊗ Q x` for every
vector `x`. -/
theorem readsOn_iff_mulVec {B Z : Coord} (m : B ⊗ Z ⟶ Z ⊗ B) (Q : B ⟶ B) (y w : 𝟙_ Coord ⟶ Z) :
    ReadsOn m Q y w ↔ ∀ x : B.ι → ℂ,
      Coord.mat m *ᵥ vtens (Coord.mat Q *ᵥ x) (stateCol y) = vtens (stateCol w) (Coord.mat Q *ᵥ x) := by
  have hL : ∀ x, Coord.mat (Q ≫ (ρ_ B).inv ≫ B ◁ y ≫ m) *ᵥ x =
      Coord.mat m *ᵥ vtens (Coord.mat Q *ᵥ x) (stateCol y) := by
    intro x
    simp only [Coord.mat_comp, ← Matrix.mulVec_mulVec]
    rw [mulVec_whiskerLeft_state]
  have hR : ∀ x, Coord.mat (Q ≫ (λ_ B).inv ≫ w ▷ B) *ᵥ x = vtens (stateCol w) (Coord.mat Q *ᵥ x) := by
    intro x
    simp only [Coord.mat_comp, ← Matrix.mulVec_mulVec]
    rw [mulVec_whiskerRight_state]
  unfold ReadsOn
  constructor
  · intro h x
    rw [← hL, ← hR, h]
  · intro h
    apply Coord.hom_ext
    rw [Matrix.ext_iff_mulVec]
    intro x
    rw [hL, hR, h]

/-! ### Reindexing the carrier -/

/-- A passage matrix with its carrier reindexed along `e`. -/
def reindexCarrier {β ζ γ : Type} (e : ζ ≃ γ) (m : Matrix (ζ × β) (β × ζ) ℂ) : Matrix (γ × β) (β × γ) ℂ :=
  m.submatrix (Equiv.prodCongr e (Equiv.refl β)).symm (Equiv.prodCongr (Equiv.refl β) e).symm

/-- A reindexed carrier matrix acts on reindexed tensors as the original. -/
theorem reindexCarrier_mulVec_vtens {β ζ γ : Type} [Fintype β] [Fintype ζ] [Fintype γ] (e : ζ ≃ γ)
    (m : Matrix (ζ × β) (β × ζ) ℂ) (x : β → ℂ) (y : ζ → ℂ) :
    reindexCarrier e m *ᵥ vtens x (y ∘ e.symm) = (m *ᵥ vtens x y) ∘ (Equiv.prodCongr e (Equiv.refl β)).symm := by
  rw [reindexCarrier, Matrix.submatrix_mulVec_equiv]
  congr 2
  funext ⟨b, z⟩
  simp [vtens]

/-- Reindexing the first factor of a vector tensor by `e` reindexes the tensor by `e × id`. -/
theorem vtens_comp_prodCongr {β ζ γ : Type} (e : ζ ≃ γ) (y : ζ → ℂ) (x : β → ℂ) :
    vtens (y ∘ e.symm) x = vtens y x ∘ (Equiv.prodCongr e (Equiv.refl β)).symm := by
  funext ⟨g, b⟩
  simp [vtens]

/-- **Reindexing the carrier keeps the readings.** -/
theorem reindexCarrier_reads_iff {β ζ γ : Type} [Fintype β] [Fintype ζ] [Fintype γ] (e : ζ ≃ γ)
    (m : Matrix (ζ × β) (β × ζ) ℂ) (x : β → ℂ) (y : ζ → ℂ) :
    reindexCarrier e m *ᵥ vtens x (y ∘ e.symm) = vtens (y ∘ e.symm) x ↔ m *ᵥ vtens x y = vtens y x := by
  rw [reindexCarrier_mulVec_vtens, vtens_comp_prodCongr]
  exact (Equiv.prodCongr e (Equiv.refl β)).symm.surjective.injective_comp_right.eq_iff

/-- Reindexing the carrier of an isometric passage matrix gives an isometry. -/
theorem reindexCarrier_unitary {β ζ γ : Type} [Fintype β] [DecidableEq β] [Fintype ζ] [DecidableEq ζ]
    [Fintype γ] [DecidableEq γ] (e : ζ ≃ γ) {m : Matrix (ζ × β) (β × ζ) ℂ} (h : mᴴ * m = 1) :
    (reindexCarrier e m)ᴴ * reindexCarrier e m = 1 := by
  rw [reindexCarrier, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

/-- Reindexing the carrier of a coisometric passage matrix gives a coisometry. -/
theorem reindexCarrier_counitary {β ζ γ : Type} [Fintype β] [DecidableEq β] [Fintype ζ] [DecidableEq ζ]
    [Fintype γ] [DecidableEq γ] (e : ζ ≃ γ) {m : Matrix (ζ × β) (β × ζ) ℂ} (h : m * mᴴ = 1) :
    reindexCarrier e m * (reindexCarrier e m)ᴴ = 1 := by
  rw [reindexCarrier, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

/-! ### The bent carrier -/

/-- **The bent carrier `(A ⊗ B) ⊗ (B ⊗ A)` in the coordinates of `End(A ⊗ B)`**, the second factor exchanged. -/
def bentCarrierEquiv (A B : Coord) : ((A ⊗ B) ⊗ (B ⊗ A)).ι ≃ (A.ι × B.ι) × (A.ι × B.ι) where
  toFun q := (q.1, (q.2.2, q.2.1))
  invFun q := (q.1, (q.2.2, q.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The inverse bent carrier equivalence sends `((a, b), (a', b'))` to `((a, b), (b', a'))`. -/
theorem bentCarrierEquiv_symm_apply (A B : Coord) (a a' : A.ι) (b b' : B.ι) :
    (bentCarrierEquiv A B).symm ((a, b), (a', b')) = ((a, b), (b', a')) := rfl

/-- The state column of the coordinate cup is the diagonal indicator. -/
theorem stateCol_coordCup (Z : Coord) :
    stateCol (coordCup Z) = fun p : (Z ⊗ Z).ι => if p.1 = p.2 then 1 else 0 := rfl

/-- States with the same column are equal. -/
theorem state_ext {Z : Coord} {y y' : 𝟙_ Coord ⟶ Z} (h : stateCol y = stateCol y') : y = y' := by
  apply Coord.hom_ext
  funext z u
  exact congrFun h z

/-- The matrix of the adjoint in coordinates is the conjugate transpose. -/
theorem mat_dagger_adjoint {X Y : Coord} (g : X ⟶ Y) : Coord.mat (Coord.dagger.adjoint g) = (Coord.mat g)ᴴ := rfl

/-- **The nested standard cup is the identity vector of `End(A ⊗ B)`.** -/
theorem stateCol_nestCup (A B : Coord) :
    stateCol (nestCup (coordCup A) (coordCup B)) ∘ (bentCarrierEquiv A B).symm = idVec := by
  have e : stateCol (nestCup (coordCup A) (coordCup B)) = fun q : ((A ⊗ B) ⊗ (B ⊗ A)).ι =>
      if q.1.1 = q.2.2 then (if q.1.2 = q.2.1 then 1 else 0) else 0 := by
    unfold nestCup
    simp only [← Category.assoc, stateCol_comp, Coord.mat_comp, ← Matrix.mulVec_mulVec, Coord.mat_associator_inv,
      Coord.mat_associator_hom, permMatrix_mulVec, mulVec_mat_whiskerLeft, mulVec_whiskerRight_state,
      stateCol_coordCup]
    funext ⟨⟨a, b⟩, ⟨b', a'⟩⟩
    simp only [Function.comp_apply, Equiv.symm_symm, Equiv.prodAssoc, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, vtens]
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
  funext ⟨⟨a, b⟩, ⟨a', b'⟩⟩
  rw [Function.comp_apply, bentCarrierEquiv_symm_apply, e]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [idVec, ha, hb]

/-- The column of a tensor product of two states. -/
theorem stateCol_tensor_unit {A B : Coord} (t : 𝟙_ Coord ⟶ A) (s : 𝟙_ Coord ⟶ B) :
    stateCol ((λ_ _).inv ≫ (t ⊗ₘ s)) = vtens (stateCol t) (stateCol s) := by
  rw [MonoidalCategory.tensorHom_def, unitors_inv_equal, ← rightUnitor_inv_naturality_assoc, stateCol_comp,
    Coord.mat_comp, ← Matrix.mulVec_mulVec, mulVec_whiskerLeft_state]

/-- **The density of a bent state is the vector of `t t^*`** in the coordinates of `End(A ⊗ B)`. -/
theorem stateCol_bentDensity {A B : Coord} (t : 𝟙_ Coord ⟶ A ⊗ B) :
    stateCol ((λ_ _).inv ≫ (t ⊗ₘ coordConjSwap t)) ∘ (bentCarrierEquiv A B).symm =
      vecOf (Matrix.vecMulVec (stateCol t) (star (stateCol t))) := by
  funext ⟨⟨a, b⟩, ⟨a', b'⟩⟩
  rw [Function.comp_apply, bentCarrierEquiv_symm_apply, stateCol_tensor_unit]
  rfl

/-- The conjugate state with exchanged legs, twice, is the state. -/
theorem coordConjSwap_coordConjSwap {A B : Coord} (t : 𝟙_ Coord ⟶ A ⊗ B) : coordConjSwap (coordConjSwap t) = t := by
  apply state_ext
  funext ⟨a, b⟩
  simp [stateCol, coordConjSwap]

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The column of the bent state of a padded map: `t(a, b) = (padMap f)(b, a)`. -/
theorem stateCol_paddedBent {X : C} (Pd : PaddingData d X) {A B : C} (f : A ⟶ B) :
    stateCol (paddedBent Pd f) = fun q : (Pd.padObj A ⊗ Pd.padObj B).ι => Coord.mat (Pd.padMap f) q.2 q.1 := by
  rw [paddedBent, stateCol_comp, stateCol_coordCup, mulVec_mat_whiskerLeft]
  funext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The bent state of the adjoint is the conjugate state with exchanged legs.** -/
theorem paddedBent_adjoint {X : C} (Pd : PaddingData d X) {A B : C} (f : A ⟶ B) :
    paddedBent Pd (d.adjoint f) = coordConjSwap (paddedBent Pd f) := by
  apply state_ext
  funext ⟨b, a⟩
  have h1 : stateCol (coordConjSwap (paddedBent Pd f)) (b, a) = star (stateCol (paddedBent Pd f) (a, b)) := rfl
  rw [h1, stateCol_paddedBent, stateCol_paddedBent, Pd.padMap_adjoint, mat_dagger_adjoint]
  rfl

/-! ### The bent passage as a matrix -/

namespace PaddingPresentations

variable {κ : PadCoordReading d} {M H : C} {Y : C} (P' : PaddingPresentations κ M H Y) {ι : Type} {obj : ι → C}
  (c : ∀ i, Passage d Y (obj i))

/-- **The bent passage** at `(i, j)`: the cable of the genuine mate of the ordinary passage through `obj i` and
of the ordinary passage through `obj j`, then of the same in the exchanged order. -/
abbrev bentMap (i j : ι) :=
  passCableMap
    (passCableMap (mateMap (coordCup _) (coordCap _) (P'.toPaddingData.ordinaryPassage (c i)))
      (P'.toPaddingData.ordinaryPassage (c j)).map)
    (passCableMap (mateMap (coordCup _) (coordCap _) (P'.toPaddingData.ordinaryPassage (c j)))
      (P'.toPaddingData.ordinaryPassage (c i)).map)

/-- **The bent passage as a matrix** on `End(Zᵢ ⊗ Zⱼ) × Xo`, the carrier read in the coordinates of `End(Zᵢ ⊗ Zⱼ)`. -/
def bentMat (i j : ι) :=
  reindexCarrier (bentCarrierEquiv (P'.toPaddingData.padObj (obj i)) (P'.toPaddingData.padObj (obj j)))
    (Coord.mat (bentMap P' c i j))

variable (mate_left : ∀ i, mateMap (coordCup _) (coordCap _) (P'.toPaddingData.ordinaryPassage (c i)) ≫
    Coord.dagger.adjoint (mateMap (coordCup _) (coordCap _) (P'.toPaddingData.ordinaryPassage (c i))) = 𝟙 _)
  (mate_right : ∀ i, Coord.dagger.adjoint (mateMap (coordCup _) (coordCap _) (P'.toPaddingData.ordinaryPassage (c i))) ≫
    mateMap (coordCup _) (coordCap _) (P'.toPaddingData.ordinaryPassage (c i)) = 𝟙 _)

/-- **The vacuum reads of the bent densities from matrix identities** (Lemma 15.16 at the padded ordinary passages):
for a class of maps closed under the adjoint, if every bent passage `R` passes the density `vec(t t^*)` of the bent
state `t` of every map of the class on the range of `V`, `R(V x ⊗ vec(t t^*)) = vec(t t^*) ⊗ V x`, the vacuum reads
hold. -/
theorem vacuumReads_of_mulVec {V : P'.Xo ⟶ P'.Xo} {S : ∀ {i j : ι}, (obj i ⟶ obj j) → Prop}
    (hS : ∀ {i j : ι} (f : obj i ⟶ obj j), S f → S (d.adjoint f))
    (h : ∀ (i j : ι) (f : obj i ⟶ obj j), S f → ∀ x : P'.Xo.ι → ℂ,
      bentMat P' c i j *ᵥ tens (Coord.mat V *ᵥ x)
          (vecOf (Matrix.vecMulVec (stateCol (paddedBent P'.toPaddingData f))
            (star (stateCol (paddedBent P'.toPaddingData f))))) =
        tens' (vecOf (Matrix.vecMulVec (stateCol (paddedBent P'.toPaddingData f))
            (star (stateCol (paddedBent P'.toPaddingData f))))) (Coord.mat V *ᵥ x)) :
    VacuumReads P' c V S := by
  have one : ∀ (i j : ι) (f : obj i ⟶ obj j), S f →
      ReadsOn (bentMap P' c i j) V
        ((λ_ _).inv ≫ (paddedBent P'.toPaddingData f ⊗ₘ coordConjSwap (paddedBent P'.toPaddingData f)))
        ((λ_ _).inv ≫ (paddedBent P'.toPaddingData f ⊗ₘ coordConjSwap (paddedBent P'.toPaddingData f))) := by
    intro i j f hf
    refine (readsOn_iff_mulVec _ _ _ _).mpr fun x => ?_
    have hx := h i j f hf x
    have e := stateCol_bentDensity (paddedBent P'.toPaddingData f)
    refine (reindexCarrier_reads_iff
      (bentCarrierEquiv (P'.toPaddingData.padObj (obj i)) (P'.toPaddingData.padObj (obj j)))
      (Coord.mat (bentMap P' c i j)) (Coord.mat V *ᵥ x) _).mp ?_
    rw [e]
    exact hx
  intro i j f hf
  refine ⟨one i j f hf, ?_⟩
  have h2 := one j i (d.adjoint f) (hS f hf)
  rwa [paddedBent_adjoint, coordConjSwap_coordConjSwap] at h2

end PaddingPresentations

/-! ### The normalized density -/

/-- **The normalized density** `t t^* / |t|²` of a vector. -/
def rankOne {n : Type} [Fintype n] (t : n → ℂ) : Matrix n n ℂ := (star t ⬝ᵥ t)⁻¹ • Matrix.vecMulVec t (star t)

/-- The squared norm of a vector is real. -/
theorem star_dotProduct_self_star {n : Type} [Fintype n] (t : n → ℂ) : star (star t ⬝ᵥ t) = star t ⬝ᵥ t := by
  simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The rank-one projection onto a nonzero vector is an orthogonal projection. -/
theorem rankOne_isOrthProjection {n : Type} [Fintype n] [DecidableEq n] {t : n → ℂ} (ht : t ≠ 0) :
    IsOrthProjection (rankOne t) := by
  have hs : star t ⬝ᵥ t ≠ 0 := fun h0 => ht (dotProduct_star_self_eq_zero.mp h0)
  refine ⟨?_, ?_⟩
  · rw [rankOne, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, smul_smul,
      Matrix.vecMulVec_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hs, mul_one]
  · rw [rankOne, Matrix.conjTranspose_smul, Matrix.conjTranspose_vecMulVec, star_star, star_inv₀,
      star_dotProduct_self_star]

/-- The rank-one projection onto a nonzero vector has trace one. -/
theorem rankOne_trace {n : Type} [Fintype n] {t : n → ℂ} (ht : t ≠ 0) : trace (rankOne t) = 1 := by
  have hs : star t ⬝ᵥ t ≠ 0 := fun h0 => ht (dotProduct_star_self_eq_zero.mp h0)
  rw [rankOne, Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm t (star t), smul_eq_mul,
    inv_mul_cancel₀ hs]

/-- The outer product `t t*` is `|t|²` times the rank-one projection onto `t`. -/
theorem vecMulVec_eq_smul_rankOne {n : Type} [Fintype n] {t : n → ℂ} (ht : t ≠ 0) :
    Matrix.vecMulVec t (star t) = (star t ⬝ᵥ t) • rankOne t := by
  have hs : star t ⬝ᵥ t ≠ 0 := fun h0 => ht (dotProduct_star_self_eq_zero.mp h0)
  rw [rankOne, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- **The matrix reading scales with the density.** -/
theorem mulVec_tens_smul {δ υ : Type} [Fintype δ] [Fintype υ] {R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ}
    {x : δ → ℂ} {p : Matrix υ υ ℂ} (h : R *ᵥ tens x (vecOf p) = tens' (vecOf p) x) (a : ℂ) :
    R *ᵥ tens x (vecOf (a • p)) = tens' (vecOf (a • p)) x := by
  have e1 : tens x (vecOf (a • p)) = a • tens x (vecOf p) := by
    funext q
    simp only [tens, vecOf, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply]
    ring
  have e2 : tens' (vecOf (a • p)) x = a • tens' (vecOf p) x := by
    funext q
    simp only [tens', vecOf, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply]
    ring
  rw [e1, e2, Matrix.mulVec_smul, h]

/-! ### The passage of the square of a probe -/

section Square

open SymPlGH.CopyPartition (successiveCablePassage passageBlock)

/-- **The matrix of a cabled passage** is the successive passage of the matrices of the two factors. -/
theorem mat_tensorLeftMap {A B Z : Coord} (m₁ : A ⊗ Z ⟶ Z ⊗ A) (m₂ : B ⊗ Z ⟶ Z ⊗ B) :
    Coord.mat (tensorLeftMap m₁ m₂) = successiveCablePassage (Coord.mat m₁) (Coord.mat m₂) := by
  unfold tensorLeftMap
  rw [Coord.mat_comp, Coord.mat_comp, Coord.mat_comp, Coord.mat_comp, Coord.mat_associator_hom,
    Coord.mat_associator_inv, Coord.mat_associator_hom, Coord.mat_whiskerLeft, Coord.mat_whiskerRight,
    Coord.permMatrix_mul, Coord.mul_permMatrix, Coord.mul_permMatrix]
  ext i j
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Equiv.prodAssoc,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, id_eq, successiveCablePassage, passageBlock, Matrix.mul_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul]
  rw [Finset.sum_eq_single (M := ℂ) j.1.1]
  · simp
  · intro x _ hx
    simp [hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Reindexing the carrier commutes with the successive passage. -/
theorem reindexCarrier_successive {U S ζ γ : Type} [Fintype ζ] [DecidableEq ζ] [Fintype γ] [DecidableEq γ]
    (e : ζ ≃ γ) (m₁ : Matrix (ζ × U) (U × ζ) ℂ) (m₂ : Matrix (ζ × S) (S × ζ) ℂ) :
    reindexCarrier e (successiveCablePassage m₁ m₂) =
      successiveCablePassage (reindexCarrier e m₁) (reindexCarrier e m₂) := by
  ext ⟨g, u, s⟩ ⟨⟨u', s'⟩, g'⟩
  simp only [reindexCarrier, successiveCablePassage, passageBlock, Matrix.submatrix_apply, Matrix.mul_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply, id_eq]
  exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- A cabled passage ending with the unit passage is the cabled passage of the first two factors, conjugated by
the right unitor. -/
theorem tensorLeftMap_unitors {X Z : C} (m₁ m₂ : X ⊗ Z ⟶ Z ⊗ X) :
    tensorLeftMap m₁ (tensorLeftMap m₂ ((λ_ Z).hom ≫ (ρ_ Z).inv)) =
      ((X ◁ (ρ_ X).hom) ▷ Z) ≫ tensorLeftMap m₁ m₂ ≫ (Z ◁ (X ◁ (ρ_ X).inv)) := by
  unfold tensorLeftMap
  monoidal

namespace PaddingPresentations

variable {κ : PadCoordReading d} {M H : C}

/-- **The bent passage of a host is the cabled bent passage of its two strands**, when their presentations
commute. -/
theorem bentMap_tensor {X₁ X₂ : C} (P₁ : PaddingPresentations κ M H X₁) (P₂ : PaddingPresentations κ M H X₂)
    (hc : PresCommute P₁ P₂) {ι : Type} {obj : ι → C} (c₁ : ∀ i, Passage d X₁ (obj i))
    (c₂ : ∀ i, Passage d X₂ (obj i)) (c : ∀ i, Passage d (X₁ ⊗ X₂) (obj i))
    (hcab : ∀ i, (c i).map = tensorLeftMap (c₁ i).map (c₂ i).map) (i j : ι) :
    bentMap (tensor P₁ P₂) c i j = tensorLeftMap (bentMap P₁ c₁ i j) (bentMap P₂ c₂ i j) := by
  have hro : ∀ i, ((tensor P₁ P₂).toPaddingData.ordinaryPassage (c i)).map =
      tensorLeftMap (P₁.toPaddingData.ordinaryPassage (c₁ i)).map (P₂.toPaddingData.ordinaryPassage (c₂ i)).map :=
    fun i => (congrArg (tensor P₁ P₂).toPaddingData.readSq (hcab i)).trans (tensor_readSq P₁ P₂ hc _ _)
  have hmate : ∀ i, mateMap (coordCup _) (coordCap _) ((tensor P₁ P₂).toPaddingData.ordinaryPassage (c i)) =
      tensorLeftMap (mateMap (coordCup _) (coordCap _) (P₁.toPaddingData.ordinaryPassage (c₁ i)))
        (mateMap (coordCup _) (coordCap _) (P₂.toPaddingData.ordinaryPassage (c₂ i))) :=
    fun i => mateMap_tensorLeft (coordCup _) (coordCap _) (coord_zig _) _ _ _ (hro i)
  exact (congrArg₂ passCableMap (congrArg₂ passCableMap (hmate i) (hro j))
      (congrArg₂ passCableMap (hmate j) (hro i))).trans
    ((congrArg₂ passCableMap (tensorLeftMap_passCableMap _ _ _ _).symm
      (tensorLeftMap_passCableMap _ _ _ _).symm).trans (tensorLeftMap_passCableMap _ _ _ _).symm)

/-- **The bent passage of the unit is the unitor passage.** -/
theorem bentMap_unit (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) {ι : Type} (obj : ι → C) (i j : ι) :
    bentMap (unit (κ := κ) lc rc) (fun i => Passage.ofUnit (obj i)) i j = (λ_ _).hom ≫ (ρ_ _).inv := by
  have hmate : ∀ Z, mateMap (coordCup _) (coordCap _)
      ((unit (κ := κ) lc rc).toPaddingData.ordinaryPassage (Passage.ofUnit Z)) =
      (λ_ (κ.obj ((M ⊗ Z) ⊗ H))).hom ≫ (ρ_ (κ.obj ((M ⊗ Z) ⊗ H))).inv := by
    intro Z
    rw [mateMap_eq_mateBend, unit_ordinaryPassage_map]
    change mateBend (coordCup (κ.obj ((M ⊗ Z) ⊗ H))) (coordCap _)
      (Coord.dagger.adjoint ((λ_ (κ.obj ((M ⊗ Z) ⊗ H))).hom ≫ (ρ_ (κ.obj ((M ⊗ Z) ⊗ H))).inv)) = _
    simp only [adjoint_comp', adjoint_leftUnitor_hom, adjoint_rightUnitor_inv]
    exact mateBend_unitors _ _ (coord_zag _)
  exact (congrArg₂ passCableMap
    ((congrArg₂ passCableMap (hmate (obj i)) (unit_ordinaryPassage_map lc rc (obj j))).trans
      (passCableMap_unitors _ _))
    ((congrArg₂ passCableMap (hmate (obj j)) (unit_ordinaryPassage_map lc rc (obj i))).trans
      (passCableMap_unitors _ _))).trans (passCableMap_unitors _ _)

/-- **The vacuum reads of the square of a probe from matrix identities** (Lemma 15.16 at the padded ordinary passages,
for the total-zero pairs): when the presentations of the probe commute with themselves and the class of maps is closed
under the adjoint, if the successive passage of every bent passage of the probe with itself passes the density of the
bent state on the range of `V`, the vacuum reads of the square hold on `V`, carried by the right unitor of the second
factor. -/
theorem vacuumReads_power_two_of_mulVec {act : ActualClass d} {D : ChainData d act} (s : D.ProbeSide)
    (Pr : PaddingPresentations κ M H s.probe.obj) (hPP : PresCommute Pr Pr) {ι : Type} {obj : ι → C}
    (c : ∀ i, Passage d s.probe.obj (obj i)) {V : Pr.toPaddingData.Xo ⊗ Pr.toPaddingData.Xo ⟶
      Pr.toPaddingData.Xo ⊗ Pr.toPaddingData.Xo} {S : ∀ {i j : ι}, (obj i ⟶ obj j) → Prop}
    (hS : ∀ {i j : ι} (f : obj i ⟶ obj j), S f → S (d.adjoint f))
    (h : ∀ (i j : ι) (f : obj i ⟶ obj j), S f →
      ∀ x : (Pr.toPaddingData.Xo ⊗ Pr.toPaddingData.Xo).ι → ℂ,
        successiveCablePassage (bentMat Pr c i j) (bentMat Pr c i j) *ᵥ vtens (Coord.mat V *ᵥ x)
            (vecOf (Matrix.vecMulVec (stateCol (paddedBent Pr.toPaddingData f))
              (star (stateCol (paddedBent Pr.toPaddingData f))))) =
          vtens (vecOf (Matrix.vecMulVec (stateCol (paddedBent Pr.toPaddingData f))
              (star (stateCol (paddedBent Pr.toPaddingData f))))) (Coord.mat V *ᵥ x)) :
    VacuumReads (power s Pr 2) (fun i => s.powerThrough (c i) 2)
      ((Pr.toPaddingData.Xo ◁ (ρ_ Pr.toPaddingData.Xo).hom) ≫ V ≫
        (Pr.toPaddingData.Xo ◁ (ρ_ Pr.toPaddingData.Xo).inv)) S := by
  have hbent : ∀ i j, bentMap (power s Pr 2) (fun i => s.powerThrough (c i) 2) i j =
      ((Pr.toPaddingData.Xo ◁ (ρ_ Pr.toPaddingData.Xo).hom) ▷ _) ≫
        tensorLeftMap (bentMap Pr c i j) (bentMap Pr c i j) ≫
        (_ ◁ (Pr.toPaddingData.Xo ◁ (ρ_ Pr.toPaddingData.Xo).inv)) := by
    intro i j
    have h1 := bentMap_tensor Pr (power s Pr 1) (presCommute_power s Pr hPP 1) c
      (fun i => s.powerThrough (c i) 1) (fun i => s.powerThrough (c i) 2) (fun _ => rfl) i j
    have h2 := bentMap_tensor Pr (power s Pr 0) (presCommute_power s Pr hPP 0) c
      (fun i => s.powerThrough (c i) 0) (fun i => s.powerThrough (c i) 1) (fun _ => rfl) i j
    have h3 := bentMap_unit (κ := κ) Pr.left_cancel Pr.right_cancel obj i j
    exact h1.trans ((congrArg (tensorLeftMap (bentMap Pr c i j)) (h2.trans
      (congrArg (tensorLeftMap (bentMap Pr c i j)) h3))).trans (tensorLeftMap_unitors _ _))
  have hw : (Pr.toPaddingData.Xo ◁ (ρ_ Pr.toPaddingData.Xo).inv) ≫ (Pr.toPaddingData.Xo ◁ (ρ_ Pr.toPaddingData.Xo).hom) =
      𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  have one : ∀ (i j : ι) (f : obj i ⟶ obj j), S f →
      ReadsOn (bentMap (power s Pr 2) (fun i => s.powerThrough (c i) 2) i j)
        ((Pr.toPaddingData.Xo ◁ (ρ_ Pr.toPaddingData.Xo).hom) ≫ V ≫
          (Pr.toPaddingData.Xo ◁ (ρ_ Pr.toPaddingData.Xo).inv))
        ((λ_ _).inv ≫ (paddedBent (power s Pr 2).toPaddingData f ⊗ₘ
          coordConjSwap (paddedBent (power s Pr 2).toPaddingData f)))
        ((λ_ _).inv ≫ (paddedBent (power s Pr 2).toPaddingData f ⊗ₘ
          coordConjSwap (paddedBent (power s Pr 2).toPaddingData f))) := by
    intro i j f hf
    refine readsOn_of_conj _ _ hw (hbent i j) ?_
    change ReadsOn (tensorLeftMap (bentMap Pr c i j) (bentMap Pr c i j)) V
      ((λ_ _).inv ≫ (paddedBent Pr.toPaddingData f ⊗ₘ coordConjSwap (paddedBent Pr.toPaddingData f)))
      ((λ_ _).inv ≫ (paddedBent Pr.toPaddingData f ⊗ₘ coordConjSwap (paddedBent Pr.toPaddingData f)))
    refine (readsOn_iff_mulVec _ _ _ _).mpr fun x => ?_
    rw [mat_tensorLeftMap]
    refine (reindexCarrier_reads_iff
      (bentCarrierEquiv (Pr.toPaddingData.padObj (obj i)) (Pr.toPaddingData.padObj (obj j)))
      (successiveCablePassage (Coord.mat (bentMap Pr c i j)) (Coord.mat (bentMap Pr c i j)))
      (Coord.mat V *ᵥ x) _).mp ?_
    rw [reindexCarrier_successive, stateCol_bentDensity]
    exact h i j f hf x
  intro i j f hf
  refine ⟨one i j f hf, ?_⟩
  have h2 := one j i (d.adjoint f) (hS f hf)
  rwa [paddedBent_adjoint, coordConjSwap_coordConjSwap] at h2

end PaddingPresentations

end Square

end SymPlGH.Evaluation.Odd.Detectors
