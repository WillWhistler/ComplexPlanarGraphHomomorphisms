module

public import SymPlGH.Algebra.SuperStar.StarMatrixUnits

/-!
# Graded blocks along an isomorphism of finite `*`-superalgebras

Section 17 (the image of `N` is the sum, over `b` in `J_0`, of copies of `N_cat`, so its graded-simple blocks
are those of `N_cat`, at every label).

A linear bijection `φ` between two finite `*`-superalgebras carrying the product, the unit and the parity carries
even central elements, idempotents and central projections to such elements (`evenCentral_map`,
`minimalCentral_map`). So the graded blocks of the two algebras correspond (`exists_blockEquiv`): every block unit of
the first goes to exactly one block unit of the second, by a bijection of the blocks, with the same block dimension
(`k_blockEquiv`) and the same parity trace of the block corner (`blockCorner_trace_blockEquiv`), and a block unit is
minimal central exactly when its image is.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix
open scoped BigOperators

variable {A A' : FinSuperStarAlgebra} (φ : (Fin A.N → ℂ) ≃ₗ[ℂ] (Fin A'.N → ℂ))
  (hmul : ∀ x y, φ (A.mul x y) = A'.mul (φ x) (φ y))
  (hγ : ∀ x, φ (A.γ *ᵥ x) = A'.γ *ᵥ φ x)

include hmul in
/-- The inverse of an isomorphism of superstar algebras is multiplicative. -/
theorem symm_mul (x y : Fin A'.N → ℂ) : φ.symm (A'.mul x y) = A.mul (φ.symm x) (φ.symm y) := by
  apply φ.injective
  rw [LinearEquiv.apply_symm_apply, hmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

include hγ in
/-- The inverse of an isomorphism of superstar algebras commutes with the gradings. -/
theorem symm_γ (x : Fin A'.N → ℂ) : φ.symm (A'.γ *ᵥ x) = A.γ *ᵥ φ.symm x := by
  apply φ.injective
  rw [LinearEquiv.apply_symm_apply, hγ, LinearEquiv.apply_symm_apply]

include hmul hγ in
/-- **The image of an even central element is even and central.** -/
theorem evenCentral_map {t : Fin A.N → ℂ} (ht : A.EvenCentral t) : A'.EvenCentral (φ t) := by
  refine ⟨by rw [← hγ, ht.1], fun y => ?_⟩
  obtain ⟨x, rfl⟩ := φ.surjective y
  rw [← hmul, ← hmul, ht.2 x]

include hmul in
/-- **The image of a central element is central.** -/
theorem central_map {t : Fin A.N → ℂ} (ht : A.Central t) : A'.Central (φ t) := fun y => by
  obtain ⟨x, rfl⟩ := φ.surjective y
  rw [← hmul, ← hmul, ht x]

include hmul in
/-- **An element is minimal central exactly when its image is.** -/
theorem minimalCentral_map_of {p : Fin A.N → ℂ} (hp : A.MinimalCentral p) : A'.MinimalCentral (φ p) := by
  intro e he hee hep
  have he' : A.Central (φ.symm e) := by
    have h := central_map φ.symm (symm_mul φ hmul) he
    exact h
  have hee' : A.mul (φ.symm e) (φ.symm e) = φ.symm e := by rw [← symm_mul φ hmul, hee]
  have hep' : A.mul (φ.symm e) p = φ.symm e := by
    rw [← LinearEquiv.symm_apply_apply φ p, ← symm_mul φ hmul, hep]
  rcases hp _ he' hee' hep' with h | h
  · left
    rw [← LinearEquiv.apply_symm_apply φ e, h, map_zero]
  · right
    rw [← LinearEquiv.apply_symm_apply φ e, h]

include hmul in
/-- An isomorphism of superstar algebras preserves and reflects minimal central idempotents. -/
theorem minimalCentral_map (p : Fin A.N → ℂ) : A'.MinimalCentral (φ p) ↔ A.MinimalCentral p := by
  refine ⟨fun h => ?_, minimalCentral_map_of φ hmul⟩
  have h' := minimalCentral_map_of φ.symm (symm_mul φ hmul) h
  rwa [LinearEquiv.symm_apply_apply] at h'

/-- The matrix of the bijection. -/
abbrev mapMat : Matrix (Fin A'.N) (Fin A.N) ℂ := LinearMap.toMatrix' (φ : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A'.N → ℂ))

/-- The matrix of the inverse bijection. -/
abbrev mapMatInv : Matrix (Fin A.N) (Fin A'.N) ℂ :=
  LinearMap.toMatrix' (φ.symm : (Fin A'.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ))

/-- The matrix of an isomorphism acts as the isomorphism. -/
theorem mapMat_mulVec (x : Fin A.N → ℂ) : mapMat φ *ᵥ x = φ x := by
  rw [LinearMap.toMatrix'_mulVec]
  rfl

/-- The matrix of the inverse isomorphism acts as the inverse. -/
theorem mapMatInv_mulVec (x : Fin A'.N → ℂ) : mapMatInv φ *ᵥ x = φ.symm x := by
  rw [LinearMap.toMatrix'_mulVec]
  rfl

/-- The matrix of the inverse isomorphism is a left inverse of the matrix of the isomorphism. -/
theorem mapMatInv_mul_mapMat : mapMatInv φ * mapMat φ = 1 :=
  mat_ext_mulVec fun x => by
    rw [← mulVec_mulVec, mapMatInv_mulVec, mapMat_mulVec, LinearEquiv.symm_apply_apply, one_mulVec]

include hmul in
/-- **The left multiplications are conjugate**: `L_{φ x} = Φ L_x Φ⁻¹`. -/
theorem leftMat_map (x : Fin A.N → ℂ) :
    A'.leftMat (φ x) = mapMat φ * A.leftMat x * mapMatInv φ :=
  mat_ext_mulVec fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mapMatInv_mulVec, leftMat_mulVec, mapMat_mulVec, leftMat_mulVec, hmul,
      LinearEquiv.apply_symm_apply]

include hγ in
/-- An isomorphism conjugates one grading operator into the other. -/
theorem γ_map : A'.γ = mapMat φ * A.γ * mapMatInv φ :=
  mat_ext_mulVec fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mapMatInv_mulVec, mapMat_mulVec, hγ, LinearEquiv.apply_symm_apply]

include hmul in
/-- **The trace of a left multiplication is kept.** -/
theorem trace_leftMat_map (x : Fin A.N → ℂ) : (A'.leftMat (φ x)).trace = (A.leftMat x).trace := by
  rw [leftMat_map φ hmul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, mapMatInv_mul_mapMat,
    Matrix.mul_one]

include hmul hγ in
/-- **The trace of the parity times a left multiplication is kept.** -/
theorem trace_γ_leftMat_map (x : Fin A.N → ℂ) :
    (A'.γ * A'.leftMat (φ x)).trace = (A.γ * A.leftMat x).trace := by
  rw [leftMat_map φ hmul, γ_map φ hγ]
  have e : mapMat φ * A.γ * mapMatInv φ * (mapMat φ * A.leftMat x * mapMatInv φ) =
      mapMat φ * (A.γ * A.leftMat x * mapMatInv φ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (mapMatInv φ) (mapMat φ), mapMatInv_mul_mapMat, Matrix.one_mul]
  rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, mapMatInv_mul_mapMat, Matrix.mul_one]

namespace EvenBlocks

/-- **The dimension of a block is the trace of the multiplication by its unit.** -/
theorem k_eq_trace (Z : A.EvenBlocks) (l : Fin Z.r) : (Z.k l : ℂ) = (A.leftMat (Z.z l)).trace := by
  rw [← Z.range l, Matrix.trace_mul_comm, Z.iso l, trace_one, Fintype.card_fin]

/-- **The parity trace of a block corner is the trace of the parity times the multiplication by its unit.** -/
theorem blockCorner_trace (Z : A.EvenBlocks) (l : Fin Z.r) :
    (Z.blockCorner l).γ.trace = (A.γ * A.leftMat (Z.z l)).trace := by
  change ((Z.V l)ᴴ * A.γ * Z.V l).trace = _
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Z.range l]

end EvenBlocks

/-- **A family of block units**: even central, orthogonal idempotents, nonzero, summing to the unit, each minimal
among the even central idempotents. -/
def IsBlockFamily (A : FinSuperStarAlgebra) {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → Fin A.N → ℂ) : Prop :=
  (∀ i, A.EvenCentral (w i)) ∧ (∀ i j, A.mul (w i) (w j) = if i = j then w i else 0) ∧ (∀ i, w i ≠ 0) ∧
    ∑ i, w i = A.u ∧ ∀ i e, A.EvenCentral e → A.mul e e = e → A.mul e (w i) = e → e = 0 ∨ e = w i

/-- The vectors of a family of even blocks form a block family. -/
theorem EvenBlocks.is_block_family (Z : A.EvenBlocks) : A.IsBlockFamily Z.z :=
  ⟨Z.central, Z.orth, Z.ne, Z.sum, fun l _ he hee hez => Z.z_minimal l he hee hez⟩

section Family

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A block family is injective. -/
theorem IsBlockFamily.inj {w : ι → Fin A.N → ℂ} (hw : A.IsBlockFamily w) {i i' : ι} (h : w i = w i') : i = i' := by
  by_contra hne
  have h1 := hw.2.1 i i'
  rw [ite_eq_right hne, ← h, hw.2.1, ite_eq_left rfl] at h1
  exact hw.2.2.1 i h1

/-- **Two families of block units have the same members.** -/
theorem IsBlockFamily.exists_eq {w : ι → Fin A.N → ℂ} {v : κ → Fin A.N → ℂ} (hw : A.IsBlockFamily w)
    (hv : A.IsBlockFamily v) (i : ι) : ∃ j, v j = w i := by
  set e := w i
  have hec : A.EvenCentral e := hw.1 i
  have hee : A.mul e e = e := by rw [hw.2.1, ite_eq_left rfl]
  have hsum : ∑ j, A.mul e (v j) = e := by rw [← mul_sum, hv.2.2.2.1, mul_one']
  obtain ⟨j, hj⟩ : ∃ j, A.mul e (v j) ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact hw.2.2.1 i (show e = 0 by rw [← hsum]; exact Finset.sum_eq_zero fun j _ => h j)
  refine ⟨j, ?_⟩
  have hvj : A.mul (v j) (v j) = v j := by rw [hv.2.1, ite_eq_left rfl]
  set f := A.mul e (v j) with hf
  have hfc : A.EvenCentral f := evenCentral_mul hec (hv.1 j)
  have hff : A.mul f f = f := by
    rw [hf, mul_assoc', ← mul_assoc' (v j), ← (hv.1 j).2 e, mul_assoc', hvj, ← mul_assoc', hee]
  have hfz : A.mul f (v j) = f := by rw [hf, mul_assoc', hvj]
  have hfe : A.mul f e = f := by rw [hf, mul_assoc', ← (hv.1 j).2 e, ← mul_assoc', hee]
  have h1 : f = v j := (hv.2.2.2.2 j f hfc hff hfz).resolve_left hj
  have h2 : f = e := (hw.2.2.2.2 i f hfc hff hfe).resolve_left hj
  rw [← h1, h2]

/-- **Two families of block units are numbered alike**, by a unique bijection. -/
theorem IsBlockFamily.exists_equiv {w : ι → Fin A.N → ℂ} {v : κ → Fin A.N → ℂ} (hw : A.IsBlockFamily w)
    (hv : A.IsBlockFamily v) : ∃ σ : ι ≃ κ, ∀ i, v (σ i) = w i := by
  choose f hf using hw.exists_eq hv
  choose g hg using hv.exists_eq hw
  have hfi : Function.Injective f := fun i i' h => hw.inj (by rw [← hf, ← hf, h])
  have hgi : Function.Injective g := fun j j' h => hv.inj (by rw [← hg, ← hg, h])
  have hc : Fintype.card ι = Fintype.card κ :=
    le_antisymm (Fintype.card_le_of_injective f hfi) (Fintype.card_le_of_injective g hgi)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi, hc⟩), hf⟩

include hmul hγ in
/-- **The image of a family of block units is a family of block units.** -/
theorem IsBlockFamily.map {w : ι → Fin A.N → ℂ} (hw : A.IsBlockFamily w) (hu : φ A.u = A'.u) :
    A'.IsBlockFamily fun i => φ (w i) := by
  refine ⟨fun i => evenCentral_map φ hmul hγ (hw.1 i), fun i j => ?_, fun i h => hw.2.2.1 i (φ.injective
    (by rw [map_zero]; exact h)), by rw [← map_sum, hw.2.2.2.1, hu], fun i e he hee hez => ?_⟩
  · rw [← hmul, hw.2.1, apply_ite φ, map_zero]
  · have hpc : A.EvenCentral (φ.symm e) := evenCentral_map φ.symm (symm_mul φ hmul) (symm_γ φ hγ) he
    have hpp : A.mul (φ.symm e) (φ.symm e) = φ.symm e := by rw [← symm_mul φ hmul, hee]
    have hpz : A.mul (φ.symm e) (w i) = φ.symm e := by
      rw [← LinearEquiv.symm_apply_apply φ (w i), ← symm_mul φ hmul, hez]
    rcases hw.2.2.2.2 i _ hpc hpp hpz with h | h
    · left
      rw [← LinearEquiv.apply_symm_apply φ e, h, map_zero]
    · right
      rw [← LinearEquiv.apply_symm_apply φ e, h]

end Family

namespace EvenBlocks

variable (Z : A.EvenBlocks) (Z' : A'.EvenBlocks)

include hmul hγ in
/-- **The block units of two isomorphic algebras correspond by a bijection of the blocks.** -/
theorem exists_blockEquiv (hu : φ A.u = A'.u) : ∃ σ : Fin Z.r ≃ Fin Z'.r, ∀ l, Z'.z (σ l) = φ (Z.z l) :=
  (Z.is_block_family.map φ hmul hγ hu).exists_equiv Z'.is_block_family

include hmul in
/-- **Corresponding blocks have one dimension.** -/
theorem k_blockEquiv {σ : Fin Z.r ≃ Fin Z'.r} (hσ : ∀ l, Z'.z (σ l) = φ (Z.z l)) (l : Fin Z.r) :
    Z'.k (σ l) = Z.k l := by
  have h := k_eq_trace Z' (σ l)
  rw [hσ, trace_leftMat_map φ hmul, ← k_eq_trace] at h
  exact_mod_cast h

include hmul hγ in
/-- **Corresponding block corners have one parity trace.** -/
theorem blockCorner_trace_blockEquiv {σ : Fin Z.r ≃ Fin Z'.r} (hσ : ∀ l, Z'.z (σ l) = φ (Z.z l)) (l : Fin Z.r) :
    (Z'.blockCorner (σ l)).γ.trace = (Z.blockCorner l).γ.trace := by
  rw [blockCorner_trace, blockCorner_trace, hσ, trace_γ_leftMat_map φ hmul hγ]

include hmul in
/-- **A block unit is minimal central exactly when the corresponding one is.** -/
theorem minimalCentral_blockEquiv {σ : Fin Z.r ≃ Fin Z'.r} (hσ : ∀ l, Z'.z (σ l) = φ (Z.z l)) (l : Fin Z.r) :
    A'.MinimalCentral (Z'.z (σ l)) ↔ A.MinimalCentral (Z.z l) := by
  rw [hσ, minimalCentral_map φ hmul]

end EvenBlocks

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
