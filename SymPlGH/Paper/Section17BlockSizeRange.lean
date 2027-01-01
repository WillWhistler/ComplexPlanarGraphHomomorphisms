module

public import SymPlGH.Paper.Section17BlockSizeProjectionCalculus

/-!
# Lemma 17.19, the projection `Π` as a map of the scalar calculus, on the range of a projection

The last sentence of Lemma 17.19 (`blockSize_projection_calculus`) for points `U`, `V` that resolve a projection
`Pr` of the wire `N` whose coordinates at a face label are a projection onto the span of the components of the
coordinate vectors, not the whole fibre: the coordinate space of `𝒜₀` at a face label is the range of the
coordinates of `Pr`. This is the form read at the fermionic cut, where `N` is the strand and `Pr` its vacuum.

* `cupKappa_mulVec_range`, `projHat_superComp_range`, `prodHat_superComp_range`: the coordinates of `κ`, `Π̂` and
  `μ ∘ (Π̂ ⊗ Π̂)` on the components of the coordinate vectors;
* `blockSize_projection_calculus_range`: the last sentence of Lemma 17.19 in full, on the range of `Pr`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.BlockSizeCalculus

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix Word
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre)
open SymPlGH.Evaluation.Ordinary.RegularFermionFibre (relTensorVec_sum_left relTensorVec_smul_left
  relTensorVec_zero_left ofEquiv_unitary)
open SymPlGH.Evaluation.Symmetric
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn gradingOp)
open SymPlGH.Paper.CoordsMatrices (passage_superComp)
open scoped Kronecker

section ReadingRange

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

set_option hygiene false in
local notation "RF" => (R.fermionFibre Mv).pairFibre

variable (B : FermionBraiding d f ε) {N : Word L} {m m' : ℕ} (U : Fin m → (𝟙_ Q ⟶ R.w N))
  (V : Fin m' → (f ⟶ R.w N)) {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) (Pr : F.homSpan N N)
  (c : F.homSpan (.tensor N N) (.tensor N N))
  {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}

set_option hygiene false in
local notation "sC" => R.superComp Mv (B.leftFermion Mv) U V eqv s

variable (hu : ∀ i i', U i' ≫ d.adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
  (hw : ∀ j j', V j' ≫ d.adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
  (hee : ∀ i j, (λ_ (𝟙_ Q)).inv ≫ (U i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
  (heo : ∀ i j, (λ_ f).inv ≫ (U i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
  (hoe : ∀ i j, (ρ_ f).inv ≫ (V i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
  (hoo : ∀ i j, ε.inv ≫ (V i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
  (hshape : ∀ a b k, M a b k ≠ 0 → GeneratedReading.ptPar a + GeneratedReading.ptPar b = GeneratedReading.ptPar k)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))
  (hPa : ∀ b, ((RF).map Pr b b)ᴴ = (RF).map Pr b b)
  (hPP : ∀ b, (RF).map Pr b b * (RF).map Pr b b = (RF).map Pr b b)
  (hfix : ∀ b x, (RF).map Pr b b *ᵥ sC x b = sC x b)
  (honto : ∀ b v, (RF).map Pr b b *ᵥ v = v → ∃ x, v = sC x b)
  (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (GeneratedReading.ptPar k) * x (eqv k))
  (hs : s ≠ 0)
  (hη : R.e₀.inv ≫ R.G η = ∑ k, e (.inl k) • U k) (he : ∀ j, e (.inr j) = 0)
  (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k)
  (hsum : ∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j = R.G Pr)
  (hU : ∀ i, R.PointPasses (U i) (R.G c)) (hV : ∀ j, R.OddPointPasses B.toHalfBraiding (V j) (R.G c))

include hu hw hee heo hoe hoo hshape hmulA hPa hPP hfix honto hs hη he hue hsum in
/-- **The coordinates of the cup `κ`** at a face label `b` are the cup `μ† u` of the coordinate
superalgebra, read on the components of the coordinate vectors, up to `|s|⁻²`. -/
theorem cupKappa_mulVec_range (b : J₀) :
    (RF).map (cupKappa μ η Pr) b b *ᵥ Pi.single ((RF).unitPt b) 1 =
      (RF).J N N b b *ᵥ ((star s * s)⁻¹ • ∑ a, ∑ a', A.cupVec (a, a') •
        relTensorVec (I₁ := fun k => (RF).Idx N b k) (I₂ := fun k => (RF).Idx N k b) b (sC (Pi.single a 1) b) (sC (Pi.single a' 1) b)) := by
  have hss : star s * s ≠ 0 := mul_ne_zero (star_ne_zero.mpr hs) hs
  set K := ((RF).J N N b b)ᴴ *ᵥ ((RF).map (cupKappa μ η Pr) b b *ᵥ Pi.single ((RF).unitPt b) 1) with hK
  have hJK : (RF).map (cupKappa μ η Pr) b b *ᵥ Pi.single ((RF).unitPt b) 1 = (RF).J N N b b *ᵥ K := by
    rw [hK, mulVec_mulVec, ((RF).j_unitary N N b b).2, one_mulVec]
  rw [hJK]
  congr 1
  -- the pairing of `K` with joined vectors
  have pair : ∀ (c' : J₀) (X : (RF).Idx N b c' → ℂ) (Y : (RF).Idx N c' b → ℂ),
      star (relTensorVec c' X Y) ⬝ᵥ K =
        star ((RF).leftMul μ (((RF).map Pr b c')ᴴ *ᵥ X) b (((RF).map Pr c' b)ᴴ *ᵥ Y)) ⬝ᵥ (RF).unitVec η b := by
    intro c' X Y
    have hκ : (RF).map (cupKappa μ η Pr) b b =
        (RF).map (tensorS Pr Pr) b b * (((RF).map μ b b)ᴴ * (RF).map η b b) := by
      rw [cupKappa, map_compS, map_compS, map_adjS]
    have hT : ((RF).map (tensorS Pr Pr) b b)ᴴ = (RF).map (tensorS (adjS Pr) (adjS Pr)) b b := by
      rw [← map_adjS]
      congr 1
      exact Subtype.ext (Matrix.conjTranspose_kronecker _ _)
    rw [hK, star_dot_conjTranspose_mulVec, hκ, ← mulVec_mulVec, ← conjTranspose_conjTranspose
      ((RF).map (tensorS Pr Pr) b b), star_dot_conjTranspose_mulVec, hT, map_tensorS_J, map_adjS, map_adjS,
      ← mulVec_mulVec, star_dot_conjTranspose_mulVec]
    rfl
  refine ext_star_relTensorVec_dot _ _ fun c' i j => ?_
  rw [pair]
  by_cases hc : c' = b
  · subst hc
    rw [hPa c']
    obtain ⟨x, hx⟩ := honto c' ((RF).map Pr c' c' *ᵥ Pi.single i 1) (by rw [mulVec_mulVec, hPP])
    obtain ⟨y, hy⟩ := honto c' ((RF).map Pr c' c' *ᵥ Pi.single j 1) (by rw [mulVec_mulVec, hPP])
    have self (v w : (RF).Idx N c' c' → ℂ) :
        star ((RF).map Pr c' c' *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ ((RF).map Pr c' c' *ᵥ w) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hPa]
    have hX : ∀ z, star (Pi.single i 1 : (RF).Idx N c' c' → ℂ) ⬝ᵥ sC z c' = star (sC x c') ⬝ᵥ sC z c' :=
      fun z => by rw [← hfix c' z, ← self, hx, hfix]
    have hY : ∀ z, star (Pi.single j 1 : (RF).Idx N c' c' → ℂ) ⬝ᵥ sC z c' = star (sC y c') ⬝ᵥ sC z c' :=
      fun z => by rw [← hfix c' z, ← self, hy, hfix]
    rw [hx, hy, R.leftMul_superComp Mv (B.leftFermion Mv) μ U V hee heo hoe hoo hshape eqv s hmulA,
      ← R.superComp_unit Mv (B.leftFermion Mv) U V eqv s hs η hη he hue c',
      R.dot_superComp Mv (B.leftFermion Mv) hu hw eqv s, Algebra.inner_mul_unit_eq_cup]
    simp only [dotProduct_smul, dotProduct_sum, RegularFibre.relTensorVec_dot_self, hX, hY,
      R.dot_superComp Mv (B.leftFermion Mv) hu hw eqv s, Algebra.inner_coord_single, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    field_simp
  · have h0 : (RF).map Pr b c' = 0 :=
      pairFibre_map_off_zero Mv R (B.leftFermion Mv) U V Pr hsum (Ne.symm hc)
    rw [h0, conjTranspose_zero, zero_mulVec, leftMul_zero_left, star_zero, zero_dotProduct]
    simp only [dotProduct_smul, dotProduct_sum, RegularFibre.relTensorVec_dot_ne (Ne.symm hc), smul_zero,
      Finset.sum_const_zero]

include hu hw hee heo hoe hoo hshape hmulA hPa hPP hfix honto hγ hs hη he hue hsum hU hV in
/-- **The coordinates of `Π̂` are the projection `Π`** of Lemma 17.19: at every face label `b`, `Π̂`
sends the component of a coordinate vector `z` to the component of `sep z`. -/
theorem projHat_superComp_range (b : J₀) (z : Fin A.N → ℂ) :
    (RF).map (projHat s μ η Pr c) b b *ᵥ sC z b = sC (A.sep *ᵥ z) b := by
  have hγd := γ_eq_diagonal eqv hγ
  have hss : star s * s ≠ 0 := mul_ne_zero (star_ne_zero.mpr hs) hs
  have key : ∀ a a', (RF).map Pr b b *ᵥ ((RF).map μ b b *ᵥ ((RF).map (tensorS μ (idS N)) b b *ᵥ
      ((RF).map (assocInvS N N N) b b *ᵥ ((RF).map (tensorS (idS N) c) b b *ᵥ ((RF).map (assocS N N N) b b *ᵥ
        ((RF).J (.tensor N N) N b b *ᵥ relTensorVec (I₁ := fun k => (RF).Idx (.tensor N N) b k)
          (I₂ := fun k => (RF).Idx N k b) b ((RF).J N N b b *ᵥ
          relTensorVec (I₁ := fun k => (RF).Idx N b k) (I₂ := fun k => (RF).Idx N k b) b (sC (Pi.single a 1) b) (sC (Pi.single a' 1) b)) (sC z b))))))) =
      sC (A.mul (A.mul (Pi.single a 1) (if coordPar eqv a' then A.γ *ᵥ z else z)) (Pi.single a' 1)) b := by
    intro a a'
    have hg : (if coordPar eqv a' then gradingOp ((R.fermionFibre Mv).pairPar N b b) else 1) *ᵥ sC z b =
        sC (if coordPar eqv a' then A.γ *ᵥ z else z) b := by
      split_ifs
      · exact R.superComp_gradingOp Mv (B.leftFermion Mv) U V eqv s hγ z b
      · exact one_mulVec _
    have l1 := R.leftMul_superComp Mv (B.leftFermion Mv) μ U V hee heo hoe hoo hshape eqv s hmulA
      (Pi.single a 1) (if coordPar eqv a' then A.γ *ᵥ z else z) b
    have l2 := R.leftMul_superComp Mv (B.leftFermion Mv) μ U V hee heo hoe hoo hshape eqv s hmulA
      (A.mul (Pi.single a 1) (if coordPar eqv a' then A.γ *ᵥ z else z)) (Pi.single a' 1) b
    rw [RegularFibre.leftMul] at l1 l2
    rw [map_assocS, map_tensorS_J, map_idS, one_mulVec,
      passage_superComp Mv R B c U V eqv s hU hV hγ (Pi.single a' 1) (coordPar eqv a')
        (Algebra.parity_single hγd a') b b (sC z b), hg,
      map_assocInvS, map_tensorS_J, map_idS, one_mulVec, l1, l2, hfix b _]
  rw [projHat, map_smulS, Matrix.smul_mulVec]
  rw [map_compS, map_compS, map_compS, map_compS, map_compS, map_compS, map_compS]
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec]
  rw [map_unitLInvS, map_tensorS_J, map_idS, one_mulVec,
    cupKappa_mulVec_range Mv R B U V eqv s μ η Pr hu hw hee heo hoe hoo hshape hmulA hPa hPP hfix honto hs hη he hue hsum b]
  simp (config := { proj := false }) only [Matrix.mulVec_smul, Matrix.mulVec_sum, relTensorVec_smul_left, relTensorVec_sum_left, key]
  rw [smul_smul, mul_inv_cancel₀ hss, one_smul, ← Algebra.sum_cup_mul_eq_sep hγd z]
  simp (config := { proj := false }) only [← R.superCompLin_apply Mv (B.leftFermion Mv) U V eqv s, map_sum, map_smul]

include B hsum in
/-- **The coordinates of `Π̂` vanish between different face labels.** -/
theorem projHat_off_range {a b : J₀} (hab : a ≠ b) : (RF).map (projHat s μ η Pr c) a b = 0 := by
  rw [projHat, map_smulS, map_compS, pairFibre_map_off_zero Mv R (B.leftFermion Mv) U V Pr hsum hab,
    zero_mul, smul_zero]

include hu hw hee heo hoe hoo hshape hmulA hPa hPP hfix honto hγ hs hη he hue hsum hU hV in
/-- **The coordinates of the product restricted to the range of `Π`**: `μ ∘ (Π̂ ⊗ Π̂)` sends the joined
components of `x` and `y` to the component of `(sep x) (sep y)`. -/
theorem prodHat_superComp_range (b : J₀) (x y : Fin A.N → ℂ) :
    (RF).map (prodHat s μ η Pr c) b b *ᵥ ((RF).J N N b b *ᵥ relTensorVec (I₁ := fun k => (RF).Idx N b k) (I₂ := fun k => (RF).Idx N k b) b (sC x b) (sC y b)) =
      sC (A.mul (A.sep *ᵥ x) (A.sep *ᵥ y)) b := by
  have l := R.leftMul_superComp Mv (B.leftFermion Mv) μ U V hee heo hoe hoo hshape eqv s hmulA
    (A.sep *ᵥ x) (A.sep *ᵥ y) b
  rw [RegularFibre.leftMul] at l
  rw [prodHat, map_compS, ← mulVec_mulVec, map_tensorS_J,
    projHat_superComp_range Mv R B U V eqv s μ η Pr c hu hw hee heo hoe hoo hshape hmulA hPa hPP hfix honto hγ hs hη he hue hsum
      hU hV b x,
    projHat_superComp_range Mv R B U V eqv s μ η Pr c hu hw hee heo hoe hoo hshape hmulA hPa hPP hfix honto hγ hs hη he hue hsum
      hU hV b y, l]

include hu hw hee heo hoe hoo hshape hmulA hPa hPP hfix honto hγ hs hη he hue hsum hU hV in
/-- **Lemma 17.19, the last sentence**: the orthogonal projection `Π` of `𝒜₀` onto the span of the units
of its summands is a map of the scalar calculus of grade zero, and so is the product of `𝒜₀` restricted
to its range.

In the coordinates read through orthonormal super points `U`, `V` resolving the projection `Pr` of the
wire `N`, with the product `μ`, the unit `η` and the passage `c` of `N` through itself, and for a
special coordinate superalgebra `A` with its block units `Z`: the separability operator `sep` of `A`
is the orthogonal projection onto the span of the block units; the map `projHat` of the calculus has
at every face label the coordinates `sep` and between different face labels the coordinates zero;
the product of two elements of the range lies in the range; and the map `prodHat = μ ∘ (Π̂ ⊗ Π̂)` of
the calculus has the coordinates of the product restricted to the range. -/
theorem blockSize_projection_calculus_range (hsp : A.m * A.mᴴ = 1) (Z : A.EvenBlocks) :
    (LinearMap.IsProj (Submodule.span ℂ (Set.range Z.z)) (Matrix.toLin' A.sep) ∧ A.sepᴴ = A.sep) ∧
    (∀ b z, (RF).map (projHat s μ η Pr c) b b *ᵥ sC z b = sC (A.sep *ᵥ z) b) ∧
    (∀ a b, a ≠ b → (RF).map (projHat s μ η Pr c) a b = 0) ∧
    (∀ x y, A.sep *ᵥ A.mul (A.sep *ᵥ x) (A.sep *ᵥ y) = A.mul (A.sep *ᵥ x) (A.sep *ᵥ y)) ∧
    (∀ b x y, (RF).map (prodHat s μ η Pr c) b b *ᵥ ((RF).J N N b b *ᵥ relTensorVec (I₁ := fun k => (RF).Idx N b k) (I₂ := fun k => (RF).Idx N k b) b (sC x b) (sC y b)) =
      sC (A.mul (A.sep *ᵥ x) (A.sep *ᵥ y)) b) := by
  have hP := Z.isProj_sep hsp
  refine ⟨⟨hP, FinSuperStarAlgebra.sep_conjTranspose⟩, fun b z => ?_, fun a b hab => ?_, fun x y => ?_,
    fun b x y => ?_⟩
  · exact projHat_superComp_range Mv R B U V eqv s μ η Pr c hu hw hee heo hoe hoo hshape hmulA hPa hPP hfix honto hγ hs hη he hue
      hsum hU hV b z
  · exact projHat_off_range Mv R B U V s μ η Pr c hsum hab
  · have hx : A.sep *ᵥ x ∈ Submodule.span ℂ (Set.range Z.z) := by
      rw [← Matrix.toLin'_apply]; exact hP.map_mem x
    have hy : A.sep *ᵥ y ∈ Submodule.span ℂ (Set.range Z.z) := by
      rw [← Matrix.toLin'_apply]; exact hP.map_mem y
    rw [← Matrix.toLin'_apply]
    exact hP.map_id _ (FinSuperStarAlgebra.mul_mem_span_blocks Z hx hy)
  · exact prodHat_superComp_range Mv R B U V eqv s μ η Pr c hu hw hee heo hoe hoo hshape hmulA hPa hPP hfix honto hγ hs hη he hue
      hsum hU hV b x y


end ReadingRange

end SymPlGH.Paper.BlockSizeCalculus
