module

public import SymPlGH.Paper.Section13DiagramsCentralMapsCoords
public import SymPlGH.Paper.Section15PairsOfLoopsOverSummands

/-!
# Algebra maps of codes in coordinates (Section 13)

In coordinates of the diagrams with central maps every product is COPY and every unit the constant column. So a
central map `φ` from a code `a` to a code `b` that keeps the units and the products is read as an indicator matrix:
there is a map `π` from the labels of `b` to the labels of `a` with `φ (δ_i) = Σ_{π x = i} δ_x`
(`Coords.read_algebraMap`). Two such maps into one code `b`, read against the product of `b` and the counit, count the
labels of `b` over a pair of labels of `a` (`Coords.read_pairCount`); with a map of pairs or a state of pairs inserted,
the count is weighted by its reading (`Coords.read_pairCount_weighted`, `Coords.read_pairCount_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace FrobCodeFamily.CentralMaps

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {E : F.CentralMaps} (C : E.Coords)

/-- The reading of a map between one-letter words, in the coordinates of the two codes. -/
def Coords.entry {a b : σ} (φ : E.letter a ⟶ E.letter b) (x : C.X b) (i : C.X a) : ℂ :=
  C.read [a] [b] φ ((wordOne C.X b).symm x) ((wordOne C.X a).symm i)

/-- **A map of codes keeping the unit and the product is an indicator matrix in coordinates.** -/
theorem Coords.read_algebraMap {a b : σ} (φ : E.letter a ⟶ E.letter b) (hu : E.unit a ≫ φ = E.unit b)
    (hm : E.mul a ≫ φ = (φ ⊗ₘ φ) ≫ E.mul b) :
    ∃ π : C.X b → C.X a, ∀ x i, C.entry φ x i = if π x = i then 1 else 0 := by
  classical
  have hU := congrArg (C.read [] [b]) hu
  rw [C.read_comp, C.read_unit, C.read_unit] at hU
  have hM := congrArg (C.read [a, a] [b]) hm
  rw [C.read_comp, C.read_comp, C.read_mul] at hM
  erw [C.read_mul b, C.read_kron φ φ] at hM
  have hsum : ∀ x, ∑ i, C.entry φ x i = 1 := by
    intro x
    have e := congrFun (congrFun hU ((wordOne C.X b).symm x)) ()
    erw [Matrix.mul_apply, ← (wordOne C.X a).symm.sum_comp] at e
    simpa [Matrix.submatrix_apply, unitColumn, Coords.entry] using e
  have hidem : ∀ i j x, C.entry φ x i * C.entry φ x j = if i = j then C.entry φ x i else 0 := by
    intro i j x
    have e := congrFun (congrFun hM ((wordOne C.X b).symm x)) ((wordTwo C.X a a).symm (i, j))
    rw [Matrix.mul_apply, Matrix.mul_apply, ← (wordOne C.X a).symm.sum_comp,
      ← (wordTwo C.X b b).symm.sum_comp] at e
    have hw : ∀ y y' : C.X b, wordAppend C.X [b] [b] ((wordTwo C.X b b).symm (y, y')) =
        ((wordOne C.X b).symm y, (wordOne C.X b).symm y') := fun _ _ => rfl
    have hw' : wordAppend C.X [a] [a] ((wordTwo C.X a a).symm (i, j)) =
        ((wordOne C.X a).symm i, (wordOne C.X a).symm j) := rfl
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, copyProduct, hw, hw',
      Matrix.kroneckerMap_apply] at e
    rw [Fintype.sum_prod_type] at e
    by_cases hij : i = j
    · subst hij
      simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] at e
      simp only [Coords.entry, ite_true]
      exact e.symm
    · simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', hij] at e
      simp only [Coords.entry, hij, ite_false]
      rw [← e, if_neg (Ne.symm hij)]
  obtain ⟨π, hπ, -⟩ := SymPlGH.Paper.Section15.copy_reading_fibres (fun i x => C.entry φ x i) hidem hsum
  exact ⟨π, fun x i => hπ i x⟩

/-- **Two maps of codes into one code count its labels over the pairs of labels**: if `φ_L, φ_R : a → b` keep the
units and the products and the counit of `b` after the product of `φ_L ⊗ φ_R` is `κ` times the pair of counits of `a`,
then in coordinates the labels of `b` lie over the pairs `(π_L x, π_R x)` of labels of `a`, `κ` of them over each
pair. -/
theorem Coords.read_pairCount {a b : σ} (φL φR : E.letter a ⟶ E.letter b)
    (huL : E.unit a ≫ φL = E.unit b) (hmL : E.mul a ≫ φL = (φL ⊗ₘ φL) ≫ E.mul b)
    (huR : E.unit a ≫ φR = E.unit b) (hmR : E.mul a ≫ φR = (φR ⊗ₘ φR) ≫ E.mul b) (κ : ℂ)
    (hD : (φL ⊗ₘ φR) ≫ E.mul b ≫ (Diag.monoidalDagger E).adjoint (E.unit b) =
      κ • (((Diag.monoidalDagger E).adjoint (E.unit a) ⊗ₘ (Diag.monoidalDagger E).adjoint (E.unit a)) ≫
        (λ_ (𝟙_ E.Diag)).hom)) :
    ∃ πL πR : C.X b → C.X a, (∀ x i, C.entry φL x i = if πL x = i then 1 else 0) ∧
      (∀ x i, C.entry φR x i = if πR x = i then 1 else 0) ∧
      ∀ i j, ((Finset.univ.filter fun x => πL x = i ∧ πR x = j).card : ℂ) = κ := by
  classical
  obtain ⟨πL, hL⟩ := C.read_algebraMap φL huL hmL
  obtain ⟨πR, hR⟩ := C.read_algebraMap φR huR hmR
  refine ⟨πL, πR, hL, hR, fun i j => ?_⟩
  have hl : (λ_ (𝟙_ E.Diag)).hom = 𝟙 _ := by
    rw [Diag.leftUnitor_hom]
    rfl
  rw [hl, Category.comp_id] at hD
  have h := congrArg (C.read [a, a] []) hD
  rw [C.read_comp, C.read_comp] at h
  erw [C.read_adjoint, C.read_unit, C.read_mul b, C.read_kron φL φR, map_smul,
    C.read_kron ((Diag.monoidalDagger E).adjoint (E.unit a)) ((Diag.monoidalDagger E).adjoint (E.unit a)),
    C.read_adjoint, C.read_unit] at h
  have e := congrFun (congrFun h ()) ((wordTwo C.X a a).symm (i, j))
  erw [Matrix.mul_apply, ← (wordTwo C.X b b).symm.sum_comp] at e
  have hw : ∀ y y' : C.X b, wordAppend C.X [b] [b] ((wordTwo C.X b b).symm (y, y')) =
      ((wordOne C.X b).symm y, (wordOne C.X b).symm y') := fun _ _ => rfl
  have hw' : wordAppend C.X [a] [a] ((wordTwo C.X a a).symm (i, j)) =
      ((wordOne C.X a).symm i, (wordOne C.X a).symm j) := rfl
  simp only [Matrix.submatrix_apply, hw, hw', Matrix.kroneckerMap_apply, Matrix.smul_apply] at e
  have hUC : ∀ y y' : C.X b,
      (((unitColumn (C.X b)).submatrix (wordOne C.X b) id)ᴴ *
        (copyProduct (C.X b)).submatrix (wordOne C.X b) (wordTwo C.X b b) :
          Matrix (wordOf C.X []) (wordOf C.X [b, b]) ℂ)
        () ((wordTwo C.X b b).symm (y, y')) = if y = y' then 1 else 0 := by
    intro y y'
    erw [Matrix.mul_apply, ← (wordOne C.X b).symm.sum_comp]
    simp only [Matrix.submatrix_apply, Matrix.conjTranspose_apply, unitColumn, Matrix.of_apply, star_one,
      one_mul, Equiv.apply_symm_apply, copyProduct]
    by_cases h : y = y'
    · subst h; simp
    · simp [h]; exact fun h' => h h'.symm
  have hfun : (fun z => (((unitColumn (C.X b)).submatrix (wordOne C.X b) id)ᴴ *
        (copyProduct (C.X b)).submatrix (wordOne C.X b) (wordTwo C.X b b) :
          Matrix (wordOf C.X []) (wordOf C.X [b, b]) ℂ) () ((wordTwo C.X b b).symm z)) =
      fun z => if z.1 = z.2 then 1 else 0 := funext fun z => hUC z.1 z.2
  have e3 : ∑ x : C.X b × C.X b, (if x.1 = x.2 then (1 : ℂ) else 0) *
      (C.read [a] [b] φL ((wordOne C.X b).symm x.1) ((wordOne C.X a).symm i) *
        C.read [a] [b] φR ((wordOne C.X b).symm x.2) ((wordOne C.X a).symm j)) = κ := by
    have e4 := e.trans (by
      erw [Matrix.smul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
      simp only [unitColumn, Matrix.submatrix, Matrix.conjTranspose, Matrix.map, Matrix.transpose]
      show κ • (star (1 : ℂ) * star (1 : ℂ)) = κ
      simp : _ = κ)
    rw [← e4]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    exact (hUC x.1 x.2).symm
  rw [Fintype.sum_prod_type] at e3
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e3
  rw [← e3, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 := hL x i
  have h2 := hR x j
  simp only [Coords.entry] at h1 h2
  rw [h1, h2]
  split_ifs <;> simp_all

/-- **The count with a state inserted**: if the counit of `b` after the product of `φ_L ⊗ φ_R` is `κ p^*` for a state
`p` of `a ⊗ a`, the number of the labels of `b` over `(i, j)` is `κ` times the conjugate of the reading of `p` at
`(i, j)`. -/
theorem Coords.read_pairCount_state {a b : σ} (φL φR : E.letter a ⟶ E.letter b)
    (huL : E.unit a ≫ φL = E.unit b) (hmL : E.mul a ≫ φL = (φL ⊗ₘ φL) ≫ E.mul b)
    (huR : E.unit a ≫ φR = E.unit b) (hmR : E.mul a ≫ φR = (φR ⊗ₘ φR) ≫ E.mul b) (κ : ℂ)
    (p : 𝟙_ E.Diag ⟶ E.letter a ⊗ E.letter a)
    (hD : (φL ⊗ₘ φR) ≫ E.mul b ≫ (Diag.monoidalDagger E).adjoint (E.unit b) = κ • (Diag.monoidalDagger E).adjoint p) :
    ∃ πL πR : C.X b → C.X a, (∀ x i, C.entry φL x i = if πL x = i then 1 else 0) ∧
      (∀ x i, C.entry φR x i = if πR x = i then 1 else 0) ∧
      ∀ i j, ((Finset.univ.filter fun x => πL x = i ∧ πR x = j).card : ℂ) =
        κ * star (C.read [] [a, a] p ((wordTwo C.X a a).symm (i, j)) ()) := by
  classical
  obtain ⟨πL, hL⟩ := C.read_algebraMap φL huL hmL
  obtain ⟨πR, hR⟩ := C.read_algebraMap φR huR hmR
  refine ⟨πL, πR, hL, hR, fun i j => ?_⟩
  have h := congrArg (C.read [a, a] []) hD
  rw [C.read_comp, C.read_comp] at h
  erw [C.read_adjoint, C.read_unit, C.read_mul b, C.read_kron φL φR, map_smul, C.read_adjoint] at h
  have e := congrFun (congrFun h ()) ((wordTwo C.X a a).symm (i, j))
  erw [Matrix.mul_apply, ← (wordTwo C.X b b).symm.sum_comp] at e
  have hw : ∀ y y' : C.X b, wordAppend C.X [b] [b] ((wordTwo C.X b b).symm (y, y')) =
      ((wordOne C.X b).symm y, (wordOne C.X b).symm y') := fun _ _ => rfl
  have hw' : wordAppend C.X [a] [a] ((wordTwo C.X a a).symm (i, j)) =
      ((wordOne C.X a).symm i, (wordOne C.X a).symm j) := rfl
  simp only [Matrix.submatrix_apply, hw, hw', Matrix.kroneckerMap_apply, Matrix.smul_apply] at e
  have hUC : ∀ y y' : C.X b,
      (((unitColumn (C.X b)).submatrix (wordOne C.X b) id)ᴴ *
        (copyProduct (C.X b)).submatrix (wordOne C.X b) (wordTwo C.X b b) :
          Matrix (wordOf C.X []) (wordOf C.X [b, b]) ℂ)
        () ((wordTwo C.X b b).symm (y, y')) = if y = y' then 1 else 0 := by
    intro y y'
    erw [Matrix.mul_apply, ← (wordOne C.X b).symm.sum_comp]
    simp only [Matrix.submatrix_apply, Matrix.conjTranspose_apply, unitColumn, Matrix.of_apply, star_one,
      one_mul, Equiv.apply_symm_apply, copyProduct]
    by_cases h : y = y'
    · subst h; simp
    · simp [h]; exact fun h' => h h'.symm
  have hfun : (fun z => (((unitColumn (C.X b)).submatrix (wordOne C.X b) id)ᴴ *
        (copyProduct (C.X b)).submatrix (wordOne C.X b) (wordTwo C.X b b) :
          Matrix (wordOf C.X []) (wordOf C.X [b, b]) ℂ) () ((wordTwo C.X b b).symm z)) =
      fun z => if z.1 = z.2 then 1 else 0 := funext fun z => hUC z.1 z.2
  have e3 : ∑ x : C.X b × C.X b, (if x.1 = x.2 then (1 : ℂ) else 0) *
      (C.read [a] [b] φL ((wordOne C.X b).symm x.1) ((wordOne C.X a).symm i) *
        C.read [a] [b] φR ((wordOne C.X b).symm x.2) ((wordOne C.X a).symm j)) =
        κ * star (C.read [] [a, a] p ((wordTwo C.X a a).symm (i, j)) ()) := by
    have e4 := e.trans (by
      erw [Matrix.smul_apply, Matrix.conjTranspose_apply]
      rfl : _ = κ * star (C.read [] [a, a] p ((wordTwo C.X a a).symm (i, j)) ()))
    rw [← e4]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    exact (hUC x.1 x.2).symm
  rw [Fintype.sum_prod_type] at e3
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e3
  rw [← e3, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 := hL x i
  have h2 := hR x j
  simp only [Coords.entry] at h1 h2
  rw [h1, h2]
  split_ifs <;> simp_all

/-- **The weighted count**: with a map `P` of pairs of labels of `a` inserted before the pair of counits, the number of
the labels of `b` over `(i, j)` is `κ` times the column sum of the reading of `P` at `(i, j)`. -/
theorem Coords.read_pairCount_weighted {a b : σ} (φL φR : E.letter a ⟶ E.letter b)
    (huL : E.unit a ≫ φL = E.unit b) (hmL : E.mul a ≫ φL = (φL ⊗ₘ φL) ≫ E.mul b)
    (huR : E.unit a ≫ φR = E.unit b) (hmR : E.mul a ≫ φR = (φR ⊗ₘ φR) ≫ E.mul b) (κ : ℂ)
    (P : E.letter a ⊗ E.letter a ⟶ E.letter a ⊗ E.letter a)
    (hD : (φL ⊗ₘ φR) ≫ E.mul b ≫ (Diag.monoidalDagger E).adjoint (E.unit b) =
      κ • (P ≫ ((Diag.monoidalDagger E).adjoint (E.unit a) ⊗ₘ (Diag.monoidalDagger E).adjoint (E.unit a)) ≫
        (λ_ (𝟙_ E.Diag)).hom)) :
    ∃ πL πR : C.X b → C.X a, (∀ x i, C.entry φL x i = if πL x = i then 1 else 0) ∧
      (∀ x i, C.entry φR x i = if πR x = i then 1 else 0) ∧
      ∀ i j, ((Finset.univ.filter fun x => πL x = i ∧ πR x = j).card : ℂ) =
        κ * ∑ z, C.read [a, a] [a, a] P z ((wordTwo C.X a a).symm (i, j)) := by
  classical
  obtain ⟨πL, hL⟩ := C.read_algebraMap φL huL hmL
  obtain ⟨πR, hR⟩ := C.read_algebraMap φR huR hmR
  refine ⟨πL, πR, hL, hR, fun i j => ?_⟩
  have hl : (λ_ (𝟙_ E.Diag)).hom = 𝟙 _ := by
    rw [Diag.leftUnitor_hom]
    rfl
  rw [hl, Category.comp_id] at hD
  have h := congrArg (C.read [a, a] []) hD
  rw [C.read_comp, C.read_comp] at h
  erw [C.read_adjoint, C.read_unit, C.read_mul b, C.read_kron φL φR, map_smul, C.read_comp,
    C.read_kron ((Diag.monoidalDagger E).adjoint (E.unit a)) ((Diag.monoidalDagger E).adjoint (E.unit a)),
    C.read_adjoint, C.read_unit] at h
  have e := congrFun (congrFun h ()) ((wordTwo C.X a a).symm (i, j))
  erw [Matrix.mul_apply, ← (wordTwo C.X b b).symm.sum_comp] at e
  have hw : ∀ y y' : C.X b, wordAppend C.X [b] [b] ((wordTwo C.X b b).symm (y, y')) =
      ((wordOne C.X b).symm y, (wordOne C.X b).symm y') := fun _ _ => rfl
  have hw' : wordAppend C.X [a] [a] ((wordTwo C.X a a).symm (i, j)) =
      ((wordOne C.X a).symm i, (wordOne C.X a).symm j) := rfl
  simp only [Matrix.submatrix_apply, hw, hw', Matrix.kroneckerMap_apply, Matrix.smul_apply] at e
  have hUC : ∀ y y' : C.X b,
      (((unitColumn (C.X b)).submatrix (wordOne C.X b) id)ᴴ *
        (copyProduct (C.X b)).submatrix (wordOne C.X b) (wordTwo C.X b b) :
          Matrix (wordOf C.X []) (wordOf C.X [b, b]) ℂ)
        () ((wordTwo C.X b b).symm (y, y')) = if y = y' then 1 else 0 := by
    intro y y'
    erw [Matrix.mul_apply, ← (wordOne C.X b).symm.sum_comp]
    simp only [Matrix.submatrix_apply, Matrix.conjTranspose_apply, unitColumn, Matrix.of_apply, star_one,
      one_mul, Equiv.apply_symm_apply, copyProduct]
    by_cases h : y = y'
    · subst h; simp
    · simp [h]; exact fun h' => h h'.symm
  have hfun : (fun z => (((unitColumn (C.X b)).submatrix (wordOne C.X b) id)ᴴ *
        (copyProduct (C.X b)).submatrix (wordOne C.X b) (wordTwo C.X b b) :
          Matrix (wordOf C.X []) (wordOf C.X [b, b]) ℂ) () ((wordTwo C.X b b).symm z)) =
      fun z => if z.1 = z.2 then 1 else 0 := funext fun z => hUC z.1 z.2
  have e3 : ∑ x : C.X b × C.X b, (if x.1 = x.2 then (1 : ℂ) else 0) *
      (C.read [a] [b] φL ((wordOne C.X b).symm x.1) ((wordOne C.X a).symm i) *
        C.read [a] [b] φR ((wordOne C.X b).symm x.2) ((wordOne C.X a).symm j)) =
        κ * ∑ z, C.read [a, a] [a, a] P z ((wordTwo C.X a a).symm (i, j)) := by
    have e4 := e.trans (by
      erw [Matrix.smul_apply, Matrix.mul_apply]
      refine congrArg (fun t : ℂ => κ • t) ?_
      refine Finset.sum_congr rfl fun z _ => ?_
      erw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
      simp only [unitColumn, Matrix.submatrix, Matrix.conjTranspose, Matrix.map, Matrix.transpose]
      show star (1 : ℂ) * star (1 : ℂ) * _ = _
      simp : _ = κ * ∑ z, C.read [a, a] [a, a] P z ((wordTwo C.X a a).symm (i, j)))
    rw [← e4]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    exact (hUC x.1 x.2).symm
  rw [Fintype.sum_prod_type] at e3
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e3
  rw [← e3, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 := hL x i
  have h2 := hR x j
  simp only [Coords.entry] at h1 h2
  rw [h1, h2]
  split_ifs <;> simp_all

end FrobCodeFamily.CentralMaps

end SymPlGH.Evaluation.Odd.Codes
