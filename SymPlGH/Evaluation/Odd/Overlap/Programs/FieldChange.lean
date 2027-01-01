module

public import SymPlGH.Evaluation.Odd.Overlap.Collection
public import SymPlGH.Statement.CoefficientFieldEmbedding
public import SymPlGH.Evaluation.Odd.Record.SiteRingMaps

/-!
# Changing the record field of (Theorem 15.22)

Theorem 15.22 (the tensors are algebraic in fixed coordinates, and all fixed algebraic data lie
in one number field; Theorem 12.10). The
algorithm may work in a fixed number field containing the record field: square roots for
orthonormal corner bases and roots of unity for the terminal coset phases are adjoined once.

* `SpinorList.map`, `ActualCollection.map`: the spinor list and the actual collection read in an
  overfield `L′` through an embedding `ι` compatible with the conjugations; the collection is
  closed under nonzero scalars of `L′` and keeps whole finite type.
* `overlapValue_map`: the overlap of the mapped data is the image of the overlap.
* `overlapProgramOfMap`: an overlap program over `L′` gives one over `L`, by a fixed
  rational-linear retraction of `ι`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Matrix SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L L' : ExactFieldPresentation} {S : SiteAlphabet}

/-- The spinor list read in an overfield. -/
@[reducible] def SpinorList.map (spinors : SpinorList L S) (ι : L.K →+* L'.K) : SpinorList L' S where
  size := spinors.size
  sites := spinors.sites
  coeff k ℓ := ι (spinors.coeff k ℓ)

/-- Field embeddings preserve signs. -/
theorem signOf_map (ι : L.K →+* L'.K) (e : ZMod 2) : ι (signOf L e) = signOf L' e := by
  unfold signOf; split_ifs <;> simp

/-- Field embeddings preserve signs. -/
theorem sgn_map (ι : L.K →+* L'.K) (e : ZMod 2) : ι (sgn L.K e) = sgn L'.K e :=
  SymPlGH.Evaluation.Odd.Record.ringHom_sgn ι e

/-- The product value of spinors mapped along a field embedding is the image of the product value. -/
theorem productValue_map (spinors : SpinorList L S) (ι : L.K →+* L'.K) {word : List (Fin S.types)}
    (bl : List (Block spinors.size)) (x : Assignment word) :
    productValue (spinors.map ι) bl x = ι (productValue spinors bl x) := by
  unfold productValue
  rw [map_mul, signOf_map, map_list_prod, List.map_map]
  rfl

/-- **The overlap of the mapped data is the image of the overlap.** -/
theorem overlapValue_map (spinors : SpinorList L S) (conj : L.K →+* L.K) (ι : L.K →+* L'.K)
    (conj' : L'.K →+* L'.K) (hι : ∀ z, ι (conj z) = conj' (ι z))
    (raw : RawProductPair S spinors.size) :
    overlapValue (spinors.map ι) conj' raw = ι (overlapValue spinors conj raw) := by
  unfold overlapValue
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [productValue_map, productValue_map, map_mul, hι]

/-- A rational-linear retraction of `ι` on presented coordinates. -/
def retractionOf (ι : L.K →+* L'.K) :
    L'.toValueCodecPresentation.K →ₗ[ℚ] L.toValueCodecPresentation.K :=
  let e : L.toValueCodecPresentation.K →ₐ[ℚ] L'.toValueCodecPresentation.K := ι.toRatAlgHom
  SymPlGH.Statement.fieldEmbeddingRetraction L.toValueCodecPresentation
    L'.toValueCodecPresentation e

/-- The retraction of a field embedding inverts it on its image. -/
theorem retractionOf_apply (ι : L.K →+* L'.K) (z : L.K) : retractionOf ι (ι z) = z :=
  SymPlGH.Statement.fieldEmbeddingRetraction_apply L.toValueCodecPresentation
    L'.toValueCodecPresentation
    (ι.toRatAlgHom : L.toValueCodecPresentation.K →ₐ[ℚ] L'.toValueCodecPresentation.K) z

/-- **An overlap program over an overfield gives one over the record field.** -/
def overlapProgramOfMap (spinors : SpinorList L S) (conj : L.K →+* L.K) (ι : L.K →+* L'.K)
    (conj' : L'.K →+* L'.K) (hι : ∀ z, ι (conj z) = conj' (ι z))
    (P : OverlapProgram (spinors.map ι) conj') : OverlapProgram spinors conj where
  program :=
    (SymPlGH.Statement.rationalLinearProgram L'.toValueCodecPresentation L.toValueCodecPresentation
      (retractionOf ι)).comp P.program
  correct inst := by
    have h1 : P.program.run inst = ι (overlapValue spinors conj inst.val) :=
      (P.correct inst).trans (overlapValue_map spinors conj ι conj' hι inst.val)
    change retractionOf ι (P.program.run inst) = _
    rw [h1]
    exact retractionOf_apply ι _

/-! ### The collection over an overfield -/

namespace ActualCollection

variable {conj : L.K →+* L.K}

/-- Entries of a product of site tensors. -/
theorem siteTensor_mul_apply {L₀ : ExactFieldPresentation} {X Y Z : List (Fin S.types)}
    (g : SiteTensor L₀ S Y Z) (f : SiteTensor L₀ S X Y) (z : WordSiteIdx S Z) (x : WordSiteIdx S X) :
    (g * f) z x = ∑ y, g z y * f y x := rfl

/-- Multiplying by the parity operator on the right multiplies each column by its parity sign. -/
theorem sum_parity_right {L₀ : ExactFieldPresentation} {X Y : List (Fin S.types)}
    (M : SiteTensor L₀ S X Y) (y : WordSiteIdx S Y) (x : WordSiteIdx S X) :
    ∑ w, M y w * (parityOp X : SiteTensor L₀ S X X) w x = M y x * sgn L₀.K (wordParity S x) := by
  rw [Finset.sum_eq_single x]
  · simp [parityOp]
  · intro w _ hw; simp [parityOp, hw]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Multiplying by the parity operator on the left multiplies each row by its parity sign. -/
theorem sum_parity_left {L₀ : ExactFieldPresentation} {X Y : List (Fin S.types)}
    (M : SiteTensor L₀ S X Y) (y : WordSiteIdx S Y) (x : WordSiteIdx S X) :
    ∑ w, (parityOp Y : SiteTensor L₀ S Y Y) y w * M w x = sgn L₀.K (wordParity S y) * M y x := by
  rw [Finset.sum_eq_single y]
  · simp [parityOp]
  · intro w _ hw; simp [parityOp, Ne.symm hw]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The evenness of a tensor, entrywise. -/
theorem even_entry {L₀ : ExactFieldPresentation} {X Y : List (Fin S.types)} (M : SiteTensor L₀ S X Y)
    (h : M * parityOp X = parityOp Y * M) (y : WordSiteIdx S Y) (x : WordSiteIdx S X) :
    M y x * sgn L₀.K (wordParity S x) = sgn L₀.K (wordParity S y) * M y x := by
  have := congrFun (congrFun h y) x
  change ∑ w, M y w * (parityOp X : SiteTensor L₀ S X X) w x =
    ∑ w, (parityOp Y : SiteTensor L₀ S Y Y) y w * M w x at this
  rwa [sum_parity_right, sum_parity_left] at this

/-- A tensor whose entries respect parity commutes with the parity operators. -/
theorem even_of_entry {L₀ : ExactFieldPresentation} {X Y : List (Fin S.types)} (M : SiteTensor L₀ S X Y)
    (h : ∀ y x, M y x * sgn L₀.K (wordParity S x) = sgn L₀.K (wordParity S y) * M y x) :
    M * parityOp X = parityOp Y * M := by
  ext y x
  change ∑ w, M y w * (parityOp X : SiteTensor L₀ S X X) w x =
    ∑ w, (parityOp Y : SiteTensor L₀ S Y Y) y w * M w x
  rw [sum_parity_right, sum_parity_left]
  exact h y x

/-- Field embeddings commute with site Kronecker products. -/
theorem map_siteKron (ι : L.K →+* L'.K) {X Y X' Y' : List (Fin S.types)}
    (A : SiteTensor L S X Y) (B : SiteTensor L S X' Y') :
    (siteKron A B).map ι = siteKron (A.map ι) (B.map ι) :=
  SymPlGH.Evaluation.Odd.Record.map_siteKron_ringHom ι A B

/-- Field embeddings fix the site swaps. -/
theorem map_siteSwap (ι : L.K →+* L'.K) (t t' : Fin S.types) :
    (siteSwap t t' : SiteTensor L S _ _).map ι = siteSwap t t' :=
  SymPlGH.Evaluation.Odd.Record.map_siteSwap_ringHom ι t t'

/-- Field embeddings fix the site multiplications. -/
theorem map_siteMul (ι : L.K →+* L'.K) (t : Fin S.types) :
    (siteMul t : SiteTensor L S _ _).map ι = siteMul t :=
  SymPlGH.Evaluation.Odd.Record.map_siteMul_ringHom ι t

/-- Field embeddings fix the site units. -/
theorem map_siteUnit (ι : L.K →+* L'.K) (t : Fin S.types) :
    (siteUnit t : SiteTensor L S _ _).map ι = siteUnit t :=
  SymPlGH.Evaluation.Odd.Record.map_siteUnit_ringHom ι t

/-- Field embeddings fix the site traces. -/
theorem map_siteTrace (ι : L.K →+* L'.K) (t : Fin S.types) :
    (siteTrace t : SiteTensor L S _ _).map ι = siteTrace t :=
  SymPlGH.Evaluation.Odd.Record.map_siteTrace_ringHom ι t

/-- Field embeddings fix the parity operators. -/
theorem map_parityOp (ι : L.K →+* L'.K) (X : List (Fin S.types)) :
    (parityOp X : SiteTensor L S X X).map ι = parityOp X :=
  SymPlGH.Evaluation.Odd.Record.map_parityOp_ringHom ι X

/-- Nonzero scalar multiples span the same projective ray. -/
theorem ray_smul {V : Type} [AddCommGroup V] [Module L'.K V] (c : L'.K) (hc : c ≠ 0) (v : V) :
    SymPlGH.projectiveRay L'.K (c • v) = SymPlGH.projectiveRay L'.K v :=
  Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) v

/-- **The actual collection read in an overfield**: nonzero multiples of the images of members. -/
def map (C : ActualCollection L S conj) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
    (hι : ∀ z, ι (conj z) = conj' (ι z))
    (hconj' : ∀ z, L'.complexEmbedding (conj' z) = starRingEnd ℂ (L'.complexEmbedding z)) :
    ActualCollection L' S conj' where
  actual X Y := {g | ∃ c : L'.K, c ≠ 0 ∧ ∃ f ∈ C.actual X Y, g = c • f.map ι}
  conj_embedding := hconj'
  id_mem X := ⟨1, one_ne_zero, 1, C.id_mem X, by rw [one_smul, Matrix.map_one ι (map_zero ι) (map_one ι)]⟩
  comp_mem f g := by
    rintro ⟨c, hc, f0, hf0, rfl⟩ ⟨d, hd, g0, hg0, rfl⟩
    refine ⟨d * c, mul_ne_zero hd hc, g0 * f0, C.comp_mem _ _ hf0 hg0, ?_⟩
    ext z x
    rw [siteTensor_mul_apply]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, siteTensor_mul_apply, map_sum,
      map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  tensor_mem f g := by
    rintro ⟨c, hc, f0, hf0, rfl⟩ ⟨d, hd, g0, hg0, rfl⟩
    refine ⟨c * d, mul_ne_zero hc hd, siteKron f0 g0, C.tensor_mem _ _ hf0 hg0, ?_⟩
    rw [map_siteKron]
    ext y x
    simp [siteKron, Matrix.kroneckerMap_apply]
    ring
  adj_mem f := by
    rintro ⟨c, hc, f0, hf0, rfl⟩
    refine ⟨conj' c, (map_ne_zero conj').mpr hc, siteAdj conj f0, C.adj_mem _ hf0, ?_⟩
    ext y x
    simp [siteAdj, hι]
  smul_mem c' f hc' := by
    rintro ⟨c, hc, f0, hf0, rfl⟩
    exact ⟨c' * c, mul_ne_zero hc' hc, f0, hf0, by rw [mul_smul]⟩
  swap_mem t t' := ⟨1, one_ne_zero, siteSwap t t', C.swap_mem t t', by rw [one_smul, map_siteSwap]⟩
  mul_mem t := ⟨1, one_ne_zero, siteMul t, C.mul_mem t, by rw [one_smul, map_siteMul]⟩
  unit_mem t := ⟨1, one_ne_zero, siteUnit t, C.unit_mem t, by rw [one_smul, map_siteUnit]⟩
  trace_mem t := ⟨1, one_ne_zero, siteTrace t, C.trace_mem t, by rw [one_smul, map_siteTrace]⟩
  even f := by
    rintro ⟨c, hc, f0, hf0, rfl⟩
    refine even_of_entry _ fun y x => ?_
    have := congrArg ι (even_entry f0 (C.even _ hf0) y x)
    simp only [map_mul, sgn_map] at this
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    linear_combination c * this
  finite X Y := by
    let G : Submodule L.K (SiteTensor L S X Y) → Submodule L'.K (SiteTensor L' S X Y) :=
      fun r => Submodule.span L'.K ((fun f : SiteTensor L S X Y => f.map ι) '' r)
    refine ((C.finite X Y).image G).subset ?_
    rintro _ ⟨g, ⟨c, hc, f, hf, rfl⟩, rfl⟩
    refine ⟨SymPlGH.projectiveRay L.K f, ⟨f, hf, rfl⟩, ?_⟩
    rw [ray_smul c hc]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hh
      refine Submodule.mem_span_singleton.mpr ⟨ι a, ?_⟩
      ext y x
      simp
    · apply Submodule.span_le.mpr
      rintro _ rfl
      exact Submodule.subset_span ⟨f, Submodule.mem_span_singleton_self f, rfl⟩

/-- Field embeddings compatible with the conjugations commute with density vectors. -/
theorem densityVector_map (spinors : SpinorList L S) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
    (hι : ∀ z, ι (conj z) = conj' (ι z)) (k : Fin spinors.size) :
    densityVector (spinors.map ι) conj' k = (densityVector spinors conj k).map ι := by
  ext y u
  simp [densityVector, hι, signOf_map]

/-- The mapped spinors have actual densities in the mapped collection. -/
theorem spinorsActual_map (C : ActualCollection L S conj) (spinors : SpinorList L S)
    (hsp : C.SpinorsActual spinors) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
    (hι : ∀ z, ι (conj z) = conj' (ι z))
    (hconj' : ∀ z, L'.complexEmbedding (conj' z) = starRingEnd ℂ (L'.complexEmbedding z)) :
    (C.map ι conj' hι hconj').SpinorsActual (spinors.map ι) := by
  intro k
  obtain ⟨c, hc, hmem⟩ := hsp k
  refine ⟨ι c, (map_ne_zero ι).mpr hc, 1, one_ne_zero, c • densityVector spinors conj k, hmem, ?_⟩
  rw [densityVector_map spinors ι conj' hι, one_smul]
  ext y u
  simp

end ActualCollection

end SymPlGH.Evaluation.Odd.Overlap
