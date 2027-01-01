module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreFibre
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTags
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGradeCore
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreUnits
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutTags
public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteCentre

/-!
# The tag families of the records assembly at the cut

Theorem 17.23 (at a fixed fibre label the projectors are `P_g`, `L_i`, `R_j`; the rank argument on `A`; a tag
specifies a full opened point), Lemma 17.27 (homogeneous matrix units; a corner acted on by two full matrix
algebras), Lemma 17.19 (the tags `P_g L_i R_j`).

Matrix units of the blocks of the neutral algebra (`StateMatrixUnits`) with nonzero blocks are linearly independent
(`StateMatrixUnits.linearIndependent`); in the span of orthonormal points, at least as many as the points, every
combination of the points is a combination of them (`StateMatrixUnits.exists_coeffs`). The endomorphisms of the unit
need not be scalars (at the cut of an orbit they are the functions on the orbit), but they act on a label by a scalar
(`stateBeside_unitEnd`), so beside every label the corners of the diagonal units are lines
(`StateMatrixUnits.corner_beside`). The dimensions of the blocks of a finite `*`-algebra add up to its dimension
(`EvenBlocks.sum_k`). A fibre whose images lie in the span of finitely many vectors has rank at most their number
(`rank_fibreMor_le_card`), and the corner of a grade factor between two projections whose corners beside the labels are
lines is spanned by one arrow at every pair of labels (`stateCorner_eq_smul_beside`, `stateCorner_line`).

At the cut the tags of a letter (`cutGy`) are the refined tags on `A` and a single tag elsewhere; the tags in the fibre
(`cutTagFib`) are the components of the controlled projector of `A` at the opened points and the identities elsewhere,
with the rank bounds `cutM`, the grades `cutGrOf` of the grade indices, the partner tags `cutIotaA` (inverse grade,
blocks exchanged, through the inverse grade index `Palette.gradeIdxInv`), the blocks `cutBlkOf` and the tag indices
`cutTagIx`.
When the components of `A` are the fibres of a complete family of orthogonal self-adjoint idempotents of the strand
with the label supports of their grades (`cutTagFamilies_of`), they form tag families; at the product points of the
opened points and the normalized block points the tags `P_g L_i R_j` of the strand are such a family
(`cutTagFamilies`), of rank at most `B * B` for matrix units of size `B` (`cutTagA_rank`). A coordinate of a typed `X`
or its dual steps its labels by a grade (`cutX_shift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

universe u v

section Corner

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

/-- The product of two states is linear in its first state. -/
theorem prodStates_sum_smul_left {κ : Type} [Fintype κ] (a : κ → ℂ) (x : κ → (𝟙_ Q ⟶ R.w αA))
    (z : 𝟙_ Q ⟶ R.w αA) :
    prodStates P words R (∑ i, a i • x i) z = ∑ i, a i • prodStates P words R (x i) z := by
  rw [prodStates_eq_comp_lmulA]
  have h : lmulA P words R (∑ i, a i • x i) = ∑ i, a i • lmulA P words R (x i) :=
    (map_sum (lmulLinA P words R) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul (lmulLinA P words R) _ _)
  rw [h, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Linear.comp_smul, prodStates_eq_comp_lmulA]

/-- The product of two states is linear in its second state. -/
theorem prodStates_sum_smul_right {κ : Type} [Fintype κ] (a : κ → ℂ) (x : κ → (𝟙_ Q ⟶ R.w αA))
    (z : 𝟙_ Q ⟶ R.w αA) :
    prodStates P words R z (∑ i, a i • x i) = ∑ i, a i • prodStates P words R z (x i) := by
  rw [prodStates_eq_comp_rmulA]
  have h : rmulA P words R (∑ i, a i • x i) = ∑ i, a i • rmulA P words R (x i) :=
    (map_sum (rmulLinA P words R) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul (rmulLinA P words R) _ _)
  rw [h, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Linear.comp_smul, prodStates_eq_comp_rmulA]

/-- The product of states is associative. -/
theorem prodStates_assoc (x y z : 𝟙_ Q ⟶ R.w αA) :
    prodStates P words R (prodStates P words R x y) z = prodStates P words R x (prodStates P words R y z) := by
  rw [prodStates_eq_comp_rmulA P words R (prodStates P words R x y) z, prodStates_eq_comp_rmulA P words R x y,
    Category.assoc, rmulA_comp, ← prodStates_eq_comp_rmulA]

/-- The product of states with a zero left factor is zero. -/
theorem prodStates_zero_left (z : 𝟙_ Q ⟶ R.w αA) : prodStates P words R 0 z = 0 := by
  rw [prodStates_eq_comp_lmulA, show lmulA P words R 0 = 0 from map_zero (lmulLinA P words R),
    Limits.comp_zero]

/-- The product of states with a zero right factor is zero. -/
theorem prodStates_zero_right (z : 𝟙_ Q ⟶ R.w αA) : prodStates P words R z 0 = 0 := by
  rw [prodStates_eq_comp_rmulA, show rmulA P words R 0 = 0 from map_zero (rmulLinA P words R),
    Limits.comp_zero]

/-- **A matrix unit between two diagonal units of its block** is the unit itself, and every other unit vanishes
there. -/
theorem StateMatrixUnits.sandwich {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w αA)}
    (hf : StateMatrixUnits P words R f)
    (i : Blk) (p q : Fin B) (x : Blk × Fin B × Fin B) :
    prodStates P words R (f i p p) (prodStates P words R (f x.1 x.2.1 x.2.2) (f i q q)) =
      if x = (i, p, q) then f i p q else 0 := by
  obtain ⟨i', r, t⟩ := x
  rw [hf.mul i' r t i q q]
  by_cases h : i' = i ∧ t = q
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl⟩, hf.mul]
    by_cases hr : p = r
    · subst hr
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
    · rw [ite_eq_right fun h => hr h.2, ite_eq_right fun h => hr (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1.symm]
  · rw [ite_eq_right h, prodStates_zero_right, ite_eq_right]
    intro he
    simp only [Prod.mk.injEq] at he
    exact h ⟨he.1, he.2.2⟩

/-- The coefficients of a combination of matrix units are read off between diagonal units. -/
theorem StateMatrixUnits.sandwich_sum {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w αA)}
    (hf : StateMatrixUnits P words R f)
    (a : Blk × Fin B × Fin B → ℂ) (i : Blk) (p q : Fin B) :
    prodStates P words R (f i p p) (prodStates P words R (∑ x, a x • f x.1 x.2.1 x.2.2) (f i q q)) =
      a (i, p, q) • f i p q := by
  rw [prodStates_sum_smul_left, prodStates_sum_smul_right]
  simp only [hf.sandwich, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (i, p, q), ite_eq_left (Finset.mem_univ _)]

/-- **The matrix units of a block with nonzero unit are nonzero.** -/
theorem StateMatrixUnits.ne_zero {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w αA)}
    (hf : StateMatrixUnits P words R f)
    (hne : ∀ i, ∑ p, f i p p ≠ 0) (i : Blk) (p q : Fin B) : f i p q ≠ 0 := by
  intro h0
  have hpp : f i p p = 0 := by
    have e := hf.mul i p q i q p
    rw [ite_eq_left ⟨rfl, rfl⟩, h0, prodStates_zero_left] at e
    exact e.symm
  apply hne i
  refine Finset.sum_eq_zero fun r _ => ?_
  have hrp : f i r p = 0 := by
    have e := hf.mul i r p i p p
    rw [ite_eq_left ⟨rfl, rfl⟩, hpp, prodStates_zero_right] at e
    exact e.symm
  have e := hf.mul i r p i p r
  rw [ite_eq_left ⟨rfl, rfl⟩, hrp, prodStates_zero_left] at e
  exact e.symm

/-- **Matrix units with nonzero blocks are linearly independent.** -/
theorem StateMatrixUnits.linearIndependent {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w αA)}
    (hf : StateMatrixUnits P words R f) (hne : ∀ i, ∑ p, f i p p ≠ 0) :
    LinearIndependent ℂ fun x : Blk × Fin B × Fin B => f x.1 x.2.1 x.2.2 := by
  rw [Fintype.linearIndependent_iff]
  intro a ha x
  have h := hf.sandwich_sum a x.1 x.2.1 x.2.2
  rw [ha, prodStates_zero_left, prodStates_zero_right] at h
  exact (smul_eq_zero.mp h.symm).resolve_right (hf.ne_zero hne _ _ _)

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

/-- **Matrix units spanning a space of points of their number span the points**: matrix units with nonzero blocks in
the span of `k` orthonormal points, at least `k` of them, give every combination of the points as a combination of
the units. -/
theorem StateMatrixUnits.exists_coeffs {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w αA)}
    (hf : StateMatrixUnits P words R f) (hne : ∀ i, ∑ p, f i p p ≠ 0)
    {k : ℕ} (u : Fin k → (𝟙_ Q ⟶ R.w αA)) (hfu : ∀ i p q, ∃ x, f i p q = coordPt u x)
    (hdim : k ≤ Fintype.card Blk * (B * B)) (x : Fin k → ℂ) :
    ∃ a : Blk × Fin B × Fin B → ℂ, coordPt u x = ∑ y, a y • f y.1 y.2.1 y.2.2 := by
  set F : Blk × Fin B × Fin B → (𝟙_ Q ⟶ R.w αA) := fun y => f y.1 y.2.1 y.2.2 with hF
  have hle : Submodule.span ℂ (Set.range F) ≤ LinearMap.range (coordPt u) := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hfu y.1 y.2.1 y.2.2
    exact ⟨z, hz.symm⟩
  have hfr : Module.finrank ℂ (LinearMap.range (coordPt u)) ≤
      Module.finrank ℂ (Submodule.span ℂ (Set.range F)) := by
    rw [finrank_span_eq_card (hf.linearIndependent hne)]
    refine (LinearMap.finrank_range_le (coordPt u)).trans ?_
    rw [Module.finrank_fin_fun]
    simpa [Fintype.card_prod, Fintype.card_fin] using hdim
  have heq := Submodule.eq_of_le_of_finrank_le hle hfr
  have hmem : coordPt u x ∈ Submodule.span ℂ (Set.range F) := heq ▸ ⟨x, rfl⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  exact ⟨a, ha.symm⟩

/-- **A state with an endomorphism of the unit in front, beside a label**, is the state beside the label times the
scalar by which the endomorphism acts on the label. -/
theorem stateBeside_unitEnd {Lab : Type} (Pl : PointedLabels d Lab) (c : Lab) (φ : 𝟙_ Q ⟶ 𝟙_ Q) {X : Q}
    (t : 𝟙_ Q ⟶ X) :
    stateBeside (φ ≫ t) (Pl.obj c) =
      Pl.coeff c ((λ_ (Pl.obj c)).inv ≫ (φ ▷ Pl.obj c) ≫ (λ_ (Pl.obj c)).hom) • stateBeside t (Pl.obj c) := by
  have h := Pl.coeff_spec c ((λ_ (Pl.obj c)).inv ≫ (φ ▷ Pl.obj c) ≫ (λ_ (Pl.obj c)).hom)
  have e : stateBeside (φ ≫ t) (Pl.obj c) =
      ((λ_ (Pl.obj c)).inv ≫ (φ ▷ Pl.obj c) ≫ (λ_ (Pl.obj c)).hom) ≫ (λ_ (Pl.obj c)).inv ≫ (t ▷ Pl.obj c) := by
    unfold stateBeside
    rw [comp_whiskerRight]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [e]
  conv_lhs => rw [h]
  rw [Linear.smul_comp, Category.id_comp]
  rfl

/-- **The corners of the diagonal matrix units beside a label are lines** (the minimality of the diagonal units at a
fixed label, Lemma 17.27): under the hypotheses of `StateMatrixUnits.exists_coeffs`, for every state `s` fixed by the
projection onto the points, the state `e s e` beside a label is a multiple of `e` beside the label; the endomorphisms
of the unit in the coordinates of `s` act on the label by scalars. -/
theorem StateMatrixUnits.corner_beside {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w αA)}
    (hf : StateMatrixUnits P words R f) (hne : ∀ i, ∑ p, f i p p ≠ 0)
    {k : ℕ} (u : Fin k → (𝟙_ Q ⟶ R.w αA)) (hfu : ∀ i p q, ∃ x, f i p q = coordPt u x)
    (hdim : k ≤ Fintype.card Blk * (B * B)) {Lab : Type} (Pl : PointedLabels d Lab) (c : Lab) (i : Blk) (p : Fin B)
    {s : 𝟙_ Q ⟶ R.w αA} (hs : s ≫ pointsProj d u = s) :
    ∃ ν : ℂ, stateBeside (s ≫ lmulA P words R (f i p p) ≫ rmulA P words R (f i p p)) (Pl.obj c) =
      ν • stateBeside (f i p p) (Pl.obj c) := by
  have hcorn : ∀ n, ∃ a : ℂ, u n ≫ lmulA P words R (f i p p) ≫ rmulA P words R (f i p p) = a • f i p p := by
    intro n
    obtain ⟨a, ha⟩ := hf.exists_coeffs hne u hfu hdim (Pi.single n 1)
    rw [coordPt_single] at ha
    refine ⟨a (i, p, p), ?_⟩
    rw [← Category.assoc, ← prodStates_eq_comp_lmulA, ← prodStates_eq_comp_rmulA, prodStates_assoc, ha,
      hf.sandwich_sum]
  choose a ha using hcorn
  have hs' : s = ∑ n, (s ≫ d.adjoint (u n)) ≫ u n := by
    conv_lhs => rw [← hs]
    rw [pointsProj, Preadditive.comp_sum]
    simp only [Category.assoc]
  have hsum : ∀ (g : Fin k → (𝟙_ Q ⟶ R.w αA)) (U : Q), stateBeside (∑ n, g n) U = ∑ n, stateBeside (g n) U :=
    fun g U => by
      unfold stateBeside
      rw [CategoryTheory.sum_whiskerRight, Preadditive.comp_sum]
  refine ⟨∑ n, a n * Pl.coeff c ((λ_ (Pl.obj c)).inv ≫ ((s ≫ d.adjoint (u n)) ▷ Pl.obj c) ≫
    (λ_ (Pl.obj c)).hom), ?_⟩
  have e : s ≫ lmulA P words R (f i p p) ≫ rmulA P words R (f i p p) =
      ∑ n, a n • ((s ≫ d.adjoint (u n)) ≫ f i p p) := by
    conv_lhs => rw [hs']
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Category.assoc, ha, Linear.comp_smul]
  rw [e, hsum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [stateBeside_smul, stateBeside_unitEnd Pl c, smul_smul]

end Corner

end SymPlGH.Evaluation.Ordinary.Palette

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]

variable [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

namespace GeneratedReading

variable {d : MonoidalDagger Q} {Lab : Type} (Pl : PointedLabels d Lab) {L : Type} {F : Alphabet L}
  (Rd : GeneratedReading d F) [Fintype Lab] [DecidableEq Lab]

/-- **The rank of the fibre of an endomorphism whose fibre maps into the span of finitely many vectors is at most
their number.** -/
theorem rank_fibreMor_le_card {X : Word L} (G : Rd.w X ⟶ Rd.w X) (a b : Lab) {ι : Type} [Fintype ι]
    (x₀ : ι → (Pl.obj a ⟶ Rd.w X ⊗ Pl.obj b))
    (h : ∀ x : Pl.obj a ⟶ Rd.w X ⊗ Pl.obj b, ∃ c : ι → ℂ, x ≫ (G ▷ Pl.obj b) = ∑ i, c i • x₀ i) :
    (Rd.fibreMor Pl G a b).rank ≤ Fintype.card ι := by
  set v : ι → (Pl.Idx a (Rd.w X ⊗ Pl.obj b) → ℂ) :=
    fun i => coord (Rd.basis Pl X a b) ((Pl.rowState a).vector _ (x₀ i)) with hv
  have hle : LinearMap.range (Rd.fibreMor Pl G a b).mulVecLin ≤ Submodule.span ℂ (Set.range v) := by
    rintro _ ⟨c, rfl⟩
    rw [Matrix.mulVecLin_apply, Rd.fibreMor_mulVec]
    obtain ⟨c', hc'⟩ := h (((Pl.rowState a).vector _).symm (decode (Rd.basis Pl X a b) c))
    have e : (Pl.rowState a).right (G ▷ Pl.obj b) (decode (Rd.basis Pl X a b) c) =
        ∑ i, c' i • (Pl.rowState a).vector _ (x₀ i) := by
      conv_lhs => rw [← ((Pl.rowState a).vector _).apply_symm_apply (decode (Rd.basis Pl X a b) c)]
      rw [ComplexDagger.RowState.right_vector, hc', map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    have hcoord : coord (Rd.basis Pl X a b) (∑ i, c' i • (Pl.rowState a).vector _ (x₀ i)) =
        ∑ i, c' i • v i := by
      funext j
      simp only [hv, coord, inner_sum, inner_smul_right, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [e, hcoord]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  calc (Rd.fibreMor Pl G a b).rank = Module.finrank ℂ (LinearMap.range (Rd.fibreMor Pl G a b).mulVecLin) :=
      (Matrix.finrank_range_mulVecLin _).symm
    _ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range v)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card ι := finrank_range_le_card v

end GeneratedReading

end SymPlGH.Evaluation.Symmetric

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open scoped Matrix

/-- **The dimensions of the blocks add up to the dimension of the algebra.** -/
theorem EvenBlocks.sum_k {A : FinSuperStarAlgebra} (Z : A.EvenBlocks) : ∑ l, Z.k l = A.N := by
  have h : ((∑ l, Z.k l : ℕ) : ℂ) = (A.N : ℂ) := by
    push_cast
    calc ∑ l, (Z.k l : ℂ) = ∑ l, Matrix.trace (Z.V l * (Z.V l)ᴴ) := Finset.sum_congr rfl fun l _ => by
          rw [Matrix.trace_mul_comm, Z.iso l, Matrix.trace_one, Fintype.card_fin]
      _ = Matrix.trace (A.leftMat (∑ l, Z.z l)) := by
          rw [map_sum, Matrix.trace_sum]
          exact Finset.sum_congr rfl fun l _ => by rw [Z.range]
      _ = A.N := by rw [Z.sum, leftMat_u, Matrix.trace_one, Fintype.card_fin]
  exact_mod_cast h

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

universe u v

section CornerLine

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  {Pl : PointedLabels d Lab}

/-- **The corner of a grade factor between two diagonal projections is spanned by one arrow, from the corners at
the labels** (Lemma 17.27, the rank argument on `A` at a fixed pair of labels): the corner argument of
`stateCorner_eq_smul`, with the one-dimensional corners of `e` and `f` asked only beside the labels. -/
theorem stateCorner_eq_smul_beside_ofF {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)}
    (HG : GradeFactorsA P words R gr) {mulIdx : Fin D → Fin D → Fin D}
    (hmul : GradedMulR P words R gr mulIdx) {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
    (hunit : unitReadA P words R ≫ gr t₀ = unitReadA P words R) {inv : Fin D → Fin D}
    (hinvl : ∀ t, mulIdx (inv t) t = t₀) (hinvr : ∀ t, mulIdx t (inv t) = t₀)
    (huniq : ∀ h t, mulIdx h t = t₀ → h = inv t)
    (hspan : ∀ (c : Lab) (u : Pl.obj c ⟶ R.w αA ⊗ Pl.obj c), u ≫ (gr t₀ ▷ Pl.obj c) = u →
      ∃ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s ∧ u = stateBeside s (Pl.obj c))
    {e f : 𝟙_ Q ⟶ R.w αA} (hf : f ≫ gr t₀ = f)
    (hecorner : ∀ (c : Lab) (s : 𝟙_ Q ⟶ R.w αA), s ≫ gr t₀ = s → ∃ ν : ℂ,
      stateBeside (s ≫ lmulA P words R e ≫ rmulA P words R e) (Pl.obj c) = ν • stateBeside e (Pl.obj c))
    (hfadj : d.adjoint (rmulA P words R f) = rmulA P words R f)
    (hfcorner : ∀ (c : Lab) (s : 𝟙_ Q ⟶ R.w αA), s ≫ gr t₀ = s → ∃ ν : ℂ,
      stateBeside (s ≫ lmulA P words R f ≫ rmulA P words R f) (Pl.obj c) = ν • stateBeside f (Pl.obj c))
    {t : Fin D} {a b : Lab} {x z : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b}
    (hxt : x ≫ (gr t ▷ _) = x) (hxe : x ≫ (lmulA P words R e ▷ _) = x)
    (hxf : x ≫ (rmulA P words R f ▷ _) = x) (hzt : z ≫ (gr t ▷ _) = z)
    (hze : z ≫ (lmulA P words R e ▷ _) = z) (hzf : z ≫ (rmulA P words R f ▷ _) = z) (hx0 : x ≠ 0) :
    ∃ c : ℂ, z = c • x := by
  obtain ⟨y', hy'⟩ : ∃ y', y' = rinvA P words R x ≫ (gr (inv t) ▷ Pl.obj a) := ⟨_, rfl⟩
  have hy't : y' ≫ (gr (inv t) ▷ _) = y' := by
    rw [hy', Category.assoc, ← comp_whiskerRight, HG.idem]
  have hrf : rinvA P words R x ≫ (lmulA P words R f ▷ _) = rinvA P words R x := by
    rw [← rinvA_rmulA P words R x hfadj, hxf]
  have hy'f : y' ≫ (lmulA P words R f ▷ _) = y' := by
    rw [hy', Category.assoc, ← comp_whiskerRight,
      (GradeFactorsA.comm_neutral P words R HG hmul hl hr hf (inv t)).1, comp_whiskerRight, ← Category.assoc,
      hrf]
  obtain ⟨u, hu⟩ : ∃ u, u = fprodA P words R y' x := ⟨_, rfl⟩
  have hut : u ≫ (gr t₀ ▷ _) = u := by
    have := fprodA_grade P words R hmul hy't hxt
    rwa [hinvl, ← hu] at this
  have hul : u ≫ (lmulA P words R f ▷ _) = u := by
    rw [hu, ← fprodA_stateBeside_left, ← fprodA_assoc, fprodA_stateBeside_left, hy'f]
  have hur : u ≫ (rmulA P words R f ▷ _) = u := by
    rw [hu, ← fprodA_stateBeside_right, fprodA_assoc, fprodA_stateBeside_right, hxf]
  obtain ⟨s, hs, hus⟩ := hspan b u hut
  obtain ⟨ν, hν⟩ := hfcorner b s hs
  have huν : u = ν • stateBeside f (Pl.obj b) := by
    rw [← hur, ← hul, hus, stateBeside_comp, stateBeside_comp, Category.assoc, hν]
  have hsingle : fprodA P words R (rinvA P words R x) x ≫ (d.adjoint (unitReadA P words R) ▷ _) =
      u ≫ (d.adjoint (unitReadA P words R) ▷ _) := by
    have hv : rinvA P words R x = ∑ h, rinvA P words R x ≫ (gr h ▷ Pl.obj a) := by
      rw [← Preadditive.comp_sum, ← sum_whiskerRight, HG.total, id_whiskerRight, Category.comp_id]
    conv_lhs => rw [hv]
    rw [fprodA_sum_left, Preadditive.sum_comp, Finset.sum_eq_single (inv t), ← hy', ← hu]
    · intro h _ hne
      refine counit_grade_eq_zero_ofF P words R HG hunit (h := mulIdx h t) (fun heq => hne (huniq h t heq)) ?_
      exact fprodA_grade P words R hmul (by rw [Category.assoc, ← comp_whiskerRight, HG.idem]) hxt
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hν0 : ν ≠ 0 := by
    intro h0
    have key := fprodA_rinvA_counit P words R x
    rw [← Category.assoc, hsingle, huν, h0, zero_smul, Limits.zero_comp, Limits.zero_comp] at key
    exact hx0 (eq_zero_of_rinvA P words R (eq_zero_of_comp_adjoint_self Pl key.symm))
  have step2 : ∃ cz : ℂ, fprodA P words R z (y' ≫ (rmulA P words R e ▷ _)) = cz • stateBeside e (Pl.obj a) := by
    obtain ⟨w, hw⟩ : ∃ w, w = fprodA P words R z y' := ⟨_, rfl⟩
    have hwt : w ≫ (gr t₀ ▷ _) = w := by
      have := fprodA_grade P words R hmul hzt hy't
      rwa [hinvr, ← hw] at this
    have hwl : w ≫ (lmulA P words R e ▷ _) = w := by
      rw [hw, ← fprodA_stateBeside_left, ← fprodA_assoc, fprodA_stateBeside_left, hze]
    obtain ⟨s', hs', hws⟩ := hspan a w hwt
    obtain ⟨cz, hcz⟩ := hecorner a s' hs'
    refine ⟨cz, ?_⟩
    rw [← fprodA_stateBeside_right, ← fprodA_assoc, ← hw, fprodA_stateBeside_right, ← hwl, hws, stateBeside_comp,
      stateBeside_comp, Category.assoc, hcz]
  obtain ⟨cz, hcz⟩ := step2
  have hyx : fprodA P words R (y' ≫ (rmulA P words R e ▷ _)) x = u := by
    rw [← fprodA_stateBeside_right, fprodA_assoc, fprodA_stateBeside_left, hxe, hu]
  have h3 := fprodA_assoc P words R z (y' ≫ (rmulA P words R e ▷ _)) x
  rw [hcz, hyx, huν, fprodA_smul_left, fprodA_smul_right, fprodA_stateBeside_left, fprodA_stateBeside_right, hxe,
    hzf] at h3
  refine ⟨ν⁻¹ * cz, ?_⟩
  rw [mul_smul, h3, smul_smul, inv_mul_cancel₀ hν0, one_smul]

/-- **The corner of a grade factor between two minimal projections is a line** at every pair of labels: some arrow
spans the images of all arrows under it (the corner argument at the labels, `stateCorner_eq_smul_beside`). -/
theorem stateCorner_line_ofF {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)}
    (HG : GradeFactorsA P words R gr) {mulIdx : Fin D → Fin D → Fin D}
    (hmul : GradedMulR P words R gr mulIdx) {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
    (hunit : unitReadA P words R ≫ gr t₀ = unitReadA P words R) {inv : Fin D → Fin D}
    (hinvl : ∀ t, mulIdx (inv t) t = t₀) (hinvr : ∀ t, mulIdx t (inv t) = t₀)
    (huniq : ∀ h t, mulIdx h t = t₀ → h = inv t)
    (hspan : ∀ (c : Lab) (u : Pl.obj c ⟶ R.w αA ⊗ Pl.obj c), u ≫ (gr t₀ ▷ Pl.obj c) = u →
      ∃ s : 𝟙_ Q ⟶ R.w αA, s ≫ gr t₀ = s ∧ u = stateBeside s (Pl.obj c))
    {e f : 𝟙_ Q ⟶ R.w αA} (he : e ≫ gr t₀ = e) (hf : f ≫ gr t₀ = f)
    (hee : lmulA P words R e ≫ lmulA P words R e = lmulA P words R e)
    (hecorner : ∀ (c : Lab) (s : 𝟙_ Q ⟶ R.w αA), s ≫ gr t₀ = s → ∃ ν : ℂ,
      stateBeside (s ≫ lmulA P words R e ≫ rmulA P words R e) (Pl.obj c) = ν • stateBeside e (Pl.obj c))
    (hff : rmulA P words R f ≫ rmulA P words R f = rmulA P words R f)
    (hfadj : d.adjoint (rmulA P words R f) = rmulA P words R f)
    (hfcorner : ∀ (c : Lab) (s : 𝟙_ Q ⟶ R.w αA), s ≫ gr t₀ = s → ∃ ν : ℂ,
      stateBeside (s ≫ lmulA P words R f ≫ rmulA P words R f) (Pl.obj c) = ν • stateBeside f (Pl.obj c))
    (t : Fin D) (a b : Lab) :
    ∃ v : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b, ∀ x : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b, ∃ c : ℂ,
      x ≫ ((gr t ≫ lmulA P words R e ≫ rmulA P words R f) ▷ Pl.obj b) = c • v := by
  have cl := GradeFactorsA.comm_neutral P words R HG hmul hl hr he t
  have cr := GradeFactorsA.comm_neutral P words R HG hmul hl hr hf t
  have hGt : (gr t ≫ lmulA P words R e ≫ rmulA P words R f) ≫ gr t =
      gr t ≫ lmulA P words R e ≫ rmulA P words R f := by
    simp only [Category.assoc]
    rw [← cr.2, ← Category.assoc (lmulA P words R e), ← cl.1, Category.assoc, ← Category.assoc (gr t) (gr t),
      HG.idem]
  have hGe : (gr t ≫ lmulA P words R e ≫ rmulA P words R f) ≫ lmulA P words R e =
      gr t ≫ lmulA P words R e ≫ rmulA P words R f := by
    simp only [Category.assoc]
    rw [← lmulA_comm_rmulA, reassoc_of% hee]
  have hGf : (gr t ≫ lmulA P words R e ≫ rmulA P words R f) ≫ rmulA P words R f =
      gr t ≫ lmulA P words R e ≫ rmulA P words R f := by
    simp only [Category.assoc]
    rw [hff]
  have memb : ∀ (v : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b) (H : R.w αA ⟶ R.w αA),
      (gr t ≫ lmulA P words R e ≫ rmulA P words R f) ≫ H = gr t ≫ lmulA P words R e ≫ rmulA P words R f →
      (v ≫ ((gr t ≫ lmulA P words R e ≫ rmulA P words R f) ▷ _)) ≫ (H ▷ _) =
        v ≫ ((gr t ≫ lmulA P words R e ≫ rmulA P words R f) ▷ _) := fun v H hH => by
    rw [Category.assoc, ← comp_whiskerRight, hH]
  by_cases hall : ∀ x : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b,
      x ≫ ((gr t ≫ lmulA P words R e ≫ rmulA P words R f) ▷ _) = 0
  · exact ⟨0, fun x => ⟨0, by rw [hall x, zero_smul]⟩⟩
  · push Not at hall
    obtain ⟨x₁, hx₁⟩ := hall
    exact ⟨_, fun z' => stateCorner_eq_smul_beside_ofF HG hmul hl hr hunit hinvl hinvr huniq hspan hf hecorner
      hfadj hfcorner (memb x₁ _ hGt) (memb x₁ _ hGe) (memb x₁ _ hGf) (memb z' _ hGt) (memb z' _ hGe)
      (memb z' _ hGf) hx₁⟩

end CornerLine

end SymPlGH.Evaluation.Ordinary.Palette

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading statePalette readANorm
  recordZPointsA PointsOrth MulCoords UnitCoords GradeTagsA GradedMulR statePinA unitReadA lmulA rmulA StateMatrixUnits
  tagA centreBlockState GradeFactorsA)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]

/-! ## The tags of the letters -/

section Index

variable (n : ℕ)

/-- **The number of tags of a letter**: `n` on `A`, one on the other letters. -/
def cutGyN (y : PLetter Lf.period) : ℕ := if y = cutL .even then n else 1

/-- **The tags of a letter at the cut**: the opened points on `A`, a single tag on the other letters. -/
abbrev cutGy (y : PLetter Lf.period) : Type := Fin (cutGyN n y)

/-- The tags of `A` are the opened points. -/
def cutGyA : cutGy (Lf := Lf) n (cutL .even) ≃ Fin n := finCongr (ite_eq_left rfl)

/-- The tags of a letter equal to `A` are the opened points. -/
def cutGyAt {y : PLetter Lf.period} (hy : y = cutL .even) : cutGy n y ≃ Fin n := finCongr (ite_eq_left hy)

/-- Letters other than the strand carry a single tag at the cut. -/
theorem cutGyN_ne {y : PLetter Lf.period} (hy : y ≠ cutL .even) : cutGyN n y = 1 := ite_eq_right hy

/-- **The tag index of a letter at an opened point**: the opened point on `A`, the single tag elsewhere. -/
def cutTagIx (x : Fin (Fintype.card (CompiledLetter Lf.period))) (v : Fin n) :
    cutGy n (some ((compiledLetterIdx Lf.period).symm x)) :=
  if h : some ((compiledLetterIdx Lf.period).symm x) = cutL .even then (cutGyAt n h).symm v
  else (finCongr (cutGyN_ne n h)).symm 0

/-- The tag index of the strand at the cut sends `v` to the preimage of `v` under `cutGyA n`. -/
theorem cutTagIx_even (v : Fin n) : cutTagIx (Lf := Lf) n (compiledLetterIdx Lf.period .even) v = (cutGyA n).symm v :=
  dite_eq_left rfl

/-- The tag index map at the cut is injective. -/
theorem cutTagIx_injective : Function.Injective (cutTagIx (Lf := Lf) n (compiledLetterIdx Lf.period .even)) :=
  fun v v' h => (cutGyA n).symm.injective ((cutTagIx_even n v).symm.trans (h.trans (cutTagIx_even n v')))

/-- Letters other than the strand have at most one tag at the cut. -/
theorem cutGy_subsingleton {y : PLetter Lf.period} (hy : y ≠ cutL .even) : Subsingleton (cutGy n y) := by
  unfold cutGy
  rw [cutGyN_ne n hy]
  infer_instance

end Index

section Grades

variable {Gl : Type} [_root_.Group Gl] {D : ℕ} (gtr : Fin D → Gl) (hgtr : Function.Bijective gtr)

/-- The inverse index of the inverse index is the index. -/
theorem gradeIdxInv_gradeIdxInv (t : Fin D) : Palette.gradeIdxInv hgtr (Palette.gradeIdxInv hgtr t) = t :=
  hgtr.1 (by rw [Palette.gradeIdxInv_apply hgtr, Palette.gradeIdxInv_apply hgtr, inv_inv])

/-- **The inverse grade indices invert the index product** when the grades read it as the group law and the
neutral index is a left unit. -/
theorem gradeIdxInv_mulIdx {mulIdx : Fin D → Fin D → Fin D} (hm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t) {t₀ : Fin D}
    (hl : ∀ k, mulIdx t₀ k = k) :
    (∀ t, mulIdx (Palette.gradeIdxInv hgtr t) t = t₀) ∧ (∀ t, mulIdx t (Palette.gradeIdxInv hgtr t) = t₀) ∧
      ∀ h t, mulIdx h t = t₀ → h = Palette.gradeIdxInv hgtr t := by
  have h1 : gtr t₀ = 1 := by
    have h := hm t₀ t₀
    rw [hl] at h
    exact mul_eq_left.mp h.symm
  refine ⟨fun t => hgtr.1 ?_, fun t => hgtr.1 ?_, fun h t he => hgtr.1 ?_⟩
  · rw [hm, Palette.gradeIdxInv_apply hgtr, inv_mul_cancel, h1]
  · rw [hm, Palette.gradeIdxInv_apply hgtr, mul_inv_cancel, h1]
  · have h2 := congrArg gtr he
    rw [hm, h1] at h2
    rw [Palette.gradeIdxInv_apply hgtr]
    exact eq_inv_of_mul_eq_one_left h2

variable (r : ℕ)

/-- **The partner of a refined tag** `(t, (i, j))`: the inverse grade with the two blocks exchanged. -/
def tagSwap (w : Fin (D * (r * r))) : Fin (D * (r * r)) :=
  finProdFinEquiv (Palette.gradeIdxInv hgtr (finProdFinEquiv.symm w).1,
    finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2,
      (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1))

/-- Swapping tags is an involution. -/
theorem tagSwap_tagSwap (w : Fin (D * (r * r))) : tagSwap gtr hgtr r (tagSwap gtr hgtr r w) = w := by
  simp only [tagSwap, Equiv.symm_apply_apply, gradeIdxInv_gradeIdxInv]
  apply finProdFinEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  refine Prod.ext rfl ?_
  apply finProdFinEquiv.symm.injective
  rw [Equiv.symm_apply_apply]

/-- **The grades of the tags**: the grade of the grade index of a refined tag on `A`, the unit elsewhere. -/
def cutGrOf : ∀ y : PLetter Lf.period, cutGy (D * (r * r)) y → Gl :=
  fun y g => if hy : y = cutL .even then gtr (finProdFinEquiv.symm (cutGyAt _ hy g)).1 else 1

/-- **The partner tags**: the partner of the refined tag on `A`, the tag itself elsewhere. -/
def cutIotaA : ∀ y : PLetter Lf.period, cutGy (D * (r * r)) y → cutGy (D * (r * r)) y :=
  fun y g => if hy : y = cutL .even then (cutGyAt _ hy).symm (tagSwap gtr hgtr r (cutGyAt _ hy g)) else g

/-- **The two blocks of a refined tag of `A`.** -/
def cutBlkOf (g : cutGy (Lf := Lf) (D * (r * r)) (cutL .even)) : Fin r × Fin r :=
  ((finProdFinEquiv.symm (finProdFinEquiv.symm (cutGyA _ g)).2).1,
    (finProdFinEquiv.symm (finProdFinEquiv.symm (cutGyA _ g)).2).2)

/-- The grade of a tag of the strand at the cut is `gtr` applied to the first component of its
    decoded index. -/
theorem cutGrOf_even (g : cutGy (Lf := Lf) (D * (r * r)) (cutL .even)) :
    cutGrOf gtr r (cutL .even) g = gtr (finProdFinEquiv.symm (cutGyA _ g)).1 :=
  dite_eq_left rfl

/-- The tag involution of the strand at the cut acts on a tag through `tagSwap` on its decoded
    index. -/
theorem cutIotaA_even (g : cutGy (Lf := Lf) (D * (r * r)) (cutL .even)) :
    cutIotaA gtr hgtr r (cutL .even) g = (cutGyA _).symm (tagSwap gtr hgtr r (cutGyA _ g)) :=
  dite_eq_left rfl

/-- The core grade of a refined tag: the grade of its grade index. -/
abbrev cutTagTr (w : Fin (D * (r * r))) : Gl := gtr (finProdFinEquiv.symm w).1

/-- The grade of the strand tag with index `v` is `cutTagTr gtr r v`. -/
theorem cutGrOf_tagIx (v : Fin (D * (r * r))) :
    cutGrOf (Lf := Lf) gtr r (cutL .even) (cutTagIx _ (compiledLetterIdx Lf.period .even) v) = cutTagTr gtr r v := by
  rw [cutGrOf_even, cutTagIx_even, Equiv.apply_symm_apply]

/-- The tag involution of the strand at the cut is an involution. -/
theorem cutIotaA_involutive : Function.Involutive (cutIotaA (Lf := Lf) gtr hgtr r (cutL .even)) := fun g => by
  rw [cutIotaA_even, cutIotaA_even, Equiv.apply_symm_apply, tagSwap_tagSwap, Equiv.symm_apply_apply]

/-- The tag involution inverts grades. -/
theorem cutGrOf_iotaA (g : cutGy (Lf := Lf) (D * (r * r)) (cutL .even)) :
    cutGrOf gtr r (cutL .even) (cutIotaA gtr hgtr r (cutL .even) g) = (cutGrOf gtr r (cutL .even) g)⁻¹ := by
  rw [cutGrOf_even, cutGrOf_even, cutIotaA_even, Equiv.apply_symm_apply]
  simp only [tagSwap, Equiv.symm_apply_apply, Palette.gradeIdxInv_apply hgtr]

/-- The tag involution swaps the block: the block of the image of `g` under the tag involution is
    the swap of the block of `g`. -/
theorem cutBlkOf_iotaA (g : cutGy (Lf := Lf) (D * (r * r)) (cutL .even)) :
    cutBlkOf r (cutIotaA gtr hgtr r (cutL .even) g) = (cutBlkOf r g).swap := by
  simp only [cutBlkOf, cutIotaA_even, Equiv.apply_symm_apply, tagSwap, Equiv.symm_apply_apply, Prod.swap_prod_mk]

end Grades

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading statePalette readANorm
  recordZPointsA PointsOrth MulCoords UnitCoords GradeTagsA GradedMulR statePinA unitReadA lmulA rmulA StateMatrixUnits
  tagA centreBlockState GradeFactorsA)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))

/-! ## The strand read in the range of `A` -/

section Strand

/-- The strand read in the range of `A` is self-adjoint with the strand. -/
theorem strandConj_adjoint (T : R.w αA ⟶ R.w αA) :
    (DaggerKaroubi.monoidalDagger d).adjoint (strandConj pd R T) =
      strandConj pd R ((DaggerKaroubi.monoidalDagger d).adjoint T) := by
  have key : ∀ (c : CompiledLetter Lf.period) (hc : c = .even),
      (DaggerKaroubi.monoidalDagger d).adjoint (strandConjAt pd R c hc T) =
        strandConjAt pd R c hc ((DaggerKaroubi.monoidalDagger d).adjoint T) := by
    intro c hc
    subst hc
    change (DaggerKaroubi.monoidalDagger d).adjoint (cutIncl pd R .even ≫ T ≫ cutOut pd R .even) =
      cutIncl pd R .even ≫ _ ≫ cutOut pd R .even
    rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
      adjoint_cutIncl_even, adjoint_cutOut_even, Category.assoc]
  exact key _ cutL_even_eq

/-- The identity of the strand read in the range of `A` is the identity. -/
theorem strandConj_id : strandConj pd R (𝟙 (R.w αA)) = 𝟙 _ := by
  have key : ∀ (c : CompiledLetter Lf.period) (hc : c = .even), strandConjAt pd R c hc (𝟙 _) = 𝟙 _ := by
    intro c hc
    subst hc
    change cutIncl pd R .even ≫ 𝟙 _ ≫ cutOut pd R .even = 𝟙 _
    rw [Category.id_comp, cutIncl_out_even]
  exact key _ cutL_even_eq

/-- The zero of the strand read in the range of `A` is zero. -/
theorem strandConj_zero : strandConj pd R (0 : R.w αA ⟶ R.w αA) = 0 := by
  have key : ∀ (c : CompiledLetter Lf.period) (hc : c = .even), strandConjAt pd R c hc 0 = 0 := by
    intro c hc
    subst hc
    change cutIncl pd R .even ≫ 0 ≫ cutOut pd R .even = 0
    rw [Limits.zero_comp, Limits.comp_zero]
  exact key _ cutL_even_eq

/-- The strand read in the range of `A` keeps the label support. -/
theorem strandConj_labelSupport {T : R.w αA ⟶ R.w αA} {σ : Lab → Lab} (hT : Pl.LabelSupport T σ) :
    Pl.LabelSupport (strandConj pd R T) σ := by
  have key : ∀ (c : CompiledLetter Lf.period) (hc : c = .even), Pl.LabelSupport (strandConjAt pd R c hc T) σ := by
    intro c hc
    subst hc
    exact PointedLabels.LabelSupport.conj Pl hT (cutIncl pd R .even) (cutOut pd R .even)
  exact key _ cutL_even_eq

/-- **The rank of the fibre of the strand read in the range of `A` is at most the number of arrows spanning the
images under the strand.** -/
theorem strandConj_rank_le {T : R.w αA ⟶ R.w αA} {a b : Lab} {ι : Type} [Fintype ι]
    (x₀ : ι → (Pl.obj a ⟶ R.w αA ⊗ Pl.obj b))
    (h : ∀ x : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b, ∃ c : ι → ℂ, x ≫ (T ▷ Pl.obj b) = ∑ i, c i • x₀ i) :
    ((cutReadingB pd R).fibreMor Pl (strandConj pd R T) a b).rank ≤ Fintype.card ι := by
  have key : ∀ (c : CompiledLetter Lf.period) (hc : c = .even),
      ((cutReadingB pd R).fibreMor Pl (strandConjAt pd R c hc T) a b).rank ≤ Fintype.card ι := by
    intro c hc
    subst hc
    refine GeneratedReading.rank_fibreMor_le_card Pl (cutReadingB pd R) _ a b
      (fun i => x₀ i ≫ (cutOut pd R .even ▷ Pl.obj b)) fun x => ?_
    obtain ⟨c, hc⟩ := h (x ≫ (cutIncl pd R .even ▷ Pl.obj b))
    refine ⟨c, ?_⟩
    change x ≫ ((cutIncl pd R .even ≫ T ≫ cutOut pd R .even) ▷ Pl.obj b) = _
    rw [comp_whiskerRight, comp_whiskerRight]
    simp only [← Category.assoc]
    rw [hc, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [Linear.smul_comp]
  exact key _ cutL_even_eq

end Strand

/-! ## The tag families -/

section Families

variable {n : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) n)

/-- **The tags of the letters in the fibre at the cut**: on `A` the components of the controlled projector of `A`
at the opened points, the identity on the other letters. -/
def cutTagFib : ∀ y : PLetter Lf.period, cutGy n y → ∀ a b : Lab,
    Matrix ((cutFibre pd R Pl).Idx (.letter y) a b) ((cutFibre pd R Pl).Idx (.letter y) a b) ℂ :=
  fun y g a b => if hy : y = cutL .even then by
    subst hy
    exact codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ a b
      (cutGyA n g)
  else 1

/-- The tag fibre map of the strand at the cut is the fibre map of its tag projection. -/
theorem cutTagFib_even (g : cutGy n (cutL (Lf := Lf) .even)) (a b : Lab) :
    cutTagFib pd R Pl O (cutL .even) g a b =
      codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ a b
        (cutGyA n g) := by
  unfold cutTagFib
  rw [dite_eq_left rfl]

/-- The tags of `A` are the readings of the components of the controlled projector of `A`. -/
theorem cutTagFib_even_of {F : Fin n → ∀ a b : Lab, Matrix ((cutFibre pd R Pl).Idx (.letter (cutL .even)) a b)
      ((cutFibre pd R Pl).Idx (.letter (cutL .even)) a b) ℂ}
    (hF : ∀ w a b, codeCompOf (cutCodeFibre pd R Pl O)
      ⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ a b w = F w a b)
    (g : cutGy n (cutL (Lf := Lf) .even)) (a b : Lab) : cutTagFib pd R Pl O (cutL .even) g a b = F (cutGyA n g) a b :=
  (cutTagFib_even pd R Pl O g a b).trans (hF _ a b)

/-- The tag fibre map of a letter other than the strand is the identity. -/
theorem cutTagFib_ne {y : PLetter Lf.period} (hy : y ≠ cutL .even) (g : cutGy n y) (a b : Lab) :
    cutTagFib pd R Pl O y g a b = 1 := by
  unfold cutTagFib
  rw [dite_eq_right hy]

/-- **The rank bounds of the tags**: `B * B` on `A`, the largest fibre dimension on the other letters. -/
def cutM (B : ℕ) (y : PLetter Lf.period) : ℕ :=
  if y = cutL .even then B * B
  else Finset.univ.sup fun ab : Lab × Lab => Fintype.card ((cutFibre pd R Pl).Idx (.letter y) ab.1 ab.2)

/-- The fibre bound of the strand at the cut is `B * B`. -/
theorem cutM_even (B : ℕ) : cutM pd R Pl B (cutL .even) = B * B := ite_eq_left rfl

/-- The fibre bound of a letter other than the strand bounds its fibre sizes. -/
theorem cutM_ne (B : ℕ) {y : PLetter Lf.period} (hy : y ≠ cutL .even) (l l' : Lab) :
    Fintype.card ((cutFibre pd R Pl).Idx (.letter y) l l') ≤ cutM pd R Pl B y := by
  unfold cutM
  rw [ite_eq_right hy]
  have h := Finset.le_sup (f := fun ab : Lab × Lab => Fintype.card ((cutFibre pd R Pl).Idx (.letter y) ab.1 ab.2))
    (Finset.mem_univ (l, l'))
  exact h

/-- **The tag families of the fibre at the cut from tags of the strand**: when the components of the controlled
projector of `A` are the fibres of a complete family of orthogonal self-adjoint idempotents of the strand read in the
range of `A`, each with the label support of the grade of its grade index and of rank at most `B * B`, the tags of the
letters form tag families. -/
theorem cutTagFamilies_of {Gl : Type} [_root_.Group Gl] [MulAction Gl Lab] {D r : ℕ} (gtr : Fin D → Gl) {B : ℕ}
    (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) (D * (r * r)))
    (T : Fin (D * (r * r)) → (R.w αA ⟶ R.w αA))
    (hF : ∀ w a b, codeCompOf (cutCodeFibre pd R Pl O)
      ⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ a b w =
        (cutReadingB pd R).fibreMor Pl (strandConj pd R (T w)) a b)
    (hadj : ∀ w, (DaggerKaroubi.monoidalDagger d).adjoint (T w) = T w)
    (hcomp : ∀ w w', T w ≫ T w' = if w = w' then T w else 0) (hsum : ∑ w, T w = 𝟙 _)
    (hrank : ∀ w a b, ((cutReadingB pd R).fibreMor Pl (strandConj pd R (T w)) a b).rank ≤ B * B)
    (hsupp : ∀ w, Pl.LabelSupport (T w) fun a => gtr (finProdFinEquiv.symm w).1 • a) :
    TagFamilies (cutFibre pd R Pl) (cutGy (D * (r * r))) (cutTagFib pd R Pl O) (cutM pd R Pl B) (cutGrOf gtr r)
      (· = cutL .even) := by
  have hA := cutTagFib_even_of pd R Pl O hF
  have hFm : ∀ {S S' : R.w αA ⟶ R.w αA} (a b : Lab), S = S' →
      (cutReadingB pd R).fibreMor Pl (strandConj pd R S) a b =
        (cutReadingB pd R).fibreMor Pl (strandConj pd R S') a b := fun a b h => by rw [h]
  have hmul2 : ∀ (w w' : Fin (D * (r * r))) (a b : Lab),
      (cutReadingB pd R).fibreMor Pl (strandConj pd R (T w)) a b *
          (cutReadingB pd R).fibreMor Pl (strandConj pd R (T w')) a b =
        (cutReadingB pd R).fibreMor Pl (strandConj pd R (if w' = w then T w' else 0)) a b :=
    fun w w' a b => (GeneratedReading.fibreMor_comp Pl (cutReadingB pd R) _ _ a b).symm.trans
      (((congrArg (fun S => (cutReadingB pd R).fibreMor Pl S a b) (strandConj_comp pd R _ _))).trans
        (hFm a b (hcomp w' w)))
  refine ⟨fun y g a b => ?_, fun y g a b => ?_, fun y g h a b hgh => ?_, fun y a b => ?_, fun y g a b => ?_,
    fun y hy g a b hne => ?_⟩
  · by_cases hy : y = cutL .even
    · subst hy
      rw [hA]
      exact (GeneratedReading.conjTranspose_fibreMor Pl (cutReadingB pd R) _ a b).trans
        ((congrArg (fun S => (cutReadingB pd R).fibreMor Pl S a b) (strandConj_adjoint pd R _)).trans
          (hFm a b (hadj _)))
    · rw [cutTagFib_ne pd R Pl O hy]
      exact Matrix.conjTranspose_one
  · by_cases hy : y = cutL .even
    · subst hy
      rw [hA]
      exact (hmul2 _ _ a b).trans (hFm a b (ite_eq_left rfl))
    · rw [cutTagFib_ne pd R Pl O hy]
      exact Matrix.one_mul 1
  · by_cases hy : y = cutL .even
    · subst hy
      have hne : cutGyA _ h ≠ cutGyA _ g := fun e => hgh ((cutGyA _).injective e).symm
      rw [hA, hA]
      exact (hmul2 _ _ a b).trans ((hFm a b (ite_eq_right hne)).trans
        ((congrArg (fun S => (cutReadingB pd R).fibreMor Pl S a b) (strandConj_zero pd R)).trans
          (GeneratedReading.fibreMor_zero Pl (cutReadingB pd R) _ _ a b)))
    · exact absurd ((cutGy_subsingleton _ hy).elim g h) hgh
  · by_cases hy : y = cutL .even
    · subst hy
      refine (Finset.sum_congr rfl fun g _ => hA g a b).trans ?_
      refine (Equiv.sum_comp (cutGyA (D * (r * r)))
          (fun w => (cutReadingB pd R).fibreMor Pl (strandConj pd R (T w)) a b)).trans ?_
      refine (GeneratedReading.fibreMor_sum Pl (cutReadingB pd R) _ _ a b).symm.trans ?_
      refine (congrArg (fun S => (cutReadingB pd R).fibreMor Pl S a b) (strandConj_sum pd R _ _)).trans ?_
      refine (hFm a b hsum).trans ?_
      refine (congrArg (fun S => (cutReadingB pd R).fibreMor Pl S a b) (strandConj_id pd R)).trans ?_
      exact GeneratedReading.fibreMor_id Pl (cutReadingB pd R) _ a b
    · refine (Finset.sum_congr rfl fun g _ => cutTagFib_ne pd R Pl O hy g a b).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, cutGyN_ne _ hy, one_smul]
  · by_cases hy : y = cutL .even
    · subst hy
      rw [hA, cutM_even]
      exact hrank _ a b
    · rw [cutTagFib_ne pd R Pl O hy, Matrix.rank_one]
      exact cutM_ne pd R Pl B hy a b
  · subst hy
    rw [cutGrOf_even]
    by_contra hb
    apply hne
    rw [hA]
    exact GeneratedReading.fibreMor_eq_zero_of_support Pl (cutReadingB pd R)
      (strandConj_labelSupport pd R Pl (hsupp _)) hb

end Families

/-! ## The tag families at the product points of the strand -/

section Tags

variable {D : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
    (R.w (Word.letter (none : PLetter Lf.period))) D)
  {k : ℕ} {u : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks) {cg : ℂ}
  (horth : PointsOrth R u) (hmul : MulCoords R u Mp) (hunit : UnitCoords R u ev)
  (HF : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
  {shift : Fin D → Lab → Lab} (HG : GradeTagsA _ _ R Pl (fun t => cg • statePinA _ _ R O₀ t) shift)
  {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
  {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
  (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) u (cg • statePinA _ _ R O₀ t₀) (Palette.mulReadA _ _ R))
  (hNunit : unitReadA _ _ R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u = unitReadA _ _ R)
  {Dk : ℕ}
  (zr : ∀ i, centrePt u (Zb.z i) Dk ≫ R.G pd.Z.proj = centrePt u (Zb.z i) Dk)
  (zo : ∀ i j, centrePt u (Zb.z j) Dk ≫ (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) =
    if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) ≫ centrePt u (Zb.z i) Dk =
    R.G pd.Z.proj)
  (hpassZ : ∀ j, R.PointPasses (centrePt u (Zb.z j) Dk)
    (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some CompiledLetter.even))))

include HG in
/-- **A tag of the strand has the label support of its grade index.** -/
theorem tagA_labelSupport (w : Fin (D * (Zb.r * Zb.r))) :
    Pl.LabelSupport (tagA R O₀ u laws hn Zb cg w) (shift (finProdFinEquiv.symm w).1) := by
  have h := PointedLabels.LabelSupport.conj Pl (HG.supp (finProdFinEquiv.symm w).1) (𝟙 _)
    (lmulA _ _ R (centreBlockState u laws hn Zb (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1) ≫
      rmulA _ _ R (centreBlockState u laws hn Zb (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2))
  rw [Category.id_comp] at h
  exact h

include horth hmul hunit HG hgm hl hr hP0 hNunit hpassZ in
/-- **The tag families of the fibre at the cut** (Lemma 17.19 and Theorem 17.23): at the product points of the opened
points of the code and the normalized block points, the components of the controlled projector of `A` are, at every
pair of labels, a complete family of orthogonal projections, each stepping the labels by the grade of its tag, of
rank at most `B * B` when the fibres of the tags of the strand are; the identities on the other letters. -/
theorem cutTagFamilies (hsN : sN ≠ 0) (hD : Dk ≠ 0) {cX cV : ℂ}
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z (readANorm cg sN Dk) cX cV ((compiledLetterIdx Lf.period).symm x))
    {Gl : Type} [CommGroup Gl] [MulAction Gl Lab] (gtr : Fin D → Gl) (hshift : ∀ t a, shift t a = gtr t • a)
    {B : ℕ} (hrank : ∀ (w : Fin (D * (Zb.r * Zb.r))) (a b : Lab),
      ((cutReadingB pd R).fibreMor Pl (strandConj pd R (tagA R O₀ u laws hn Zb cg w)) a b).rank ≤ B * B) :
    TagFamilies (cutFibre pd R Pl) (cutGy (D * (Zb.r * Zb.r)))
      (cutTagFib pd R Pl (n := D * (Zb.r * Zb.r)) (recordZPointsA pd.Z O₀ laws hn Zb zr zo zs)) (cutM pd R Pl B)
      (cutGrOf gtr Zb.r) (· = cutL .even) :=
  cutTagFamilies_of pd R Pl gtr _ _
    (cutTagA_fibre pd R Pl O₀ laws hn Zb horth hmul hunit HG hgm hl hr hP0 hNunit zr zo zs hpassZ hsN hD h_rq)
    (Palette.tagA_adjoint laws hn Zb horth hmul hunit HG hgm hl hr hP0 hNunit hsN)
    (Palette.tagA_comp laws hn Zb horth hmul HG hgm hl hr hP0)
    (Palette.tagA_sum laws hn Zb horth hunit HG hNunit hsN) hrank
    fun w => by
      have h := tagA_labelSupport R Pl O₀ (u := u) (cg := cg) laws hn Zb HG w
      rwa [show shift (finProdFinEquiv.symm w).1 = fun a => gtr (finProdFinEquiv.symm w).1 • a from
        funext (hshift _)] at h

include horth HF hgm hl hr hP0 hNunit in
/-- **The tags of the strand read in the range of `A` have rank at most `B * B`** at every pair of labels
(Lemma 17.27, the rank argument on `A`): a tag `P_g L_i R_j` is the sum over the diagonal matrix units `e` of block
`i` and `f` of block `j` of `P_g L_e R_f`, each a corner of a grade factor between two minimal projections, a line
(`stateCorner_line`). The diagonal units are minimal as the matrix units, of blocks of dimension `B²`, span the
neutral states (`StateMatrixUnits.corner`; the dimensions of the blocks add up to the number of points,
`EvenBlocks.sum_k`) beside every label (`StateMatrixUnits.corner_beside`). -/
theorem cutTagA_rank_ofF (hsN : sN ≠ 0) (hdual : ∀ c, Pl.HasDual c)
    {inv : Fin D → Fin D} (hinvl : ∀ t, mulIdx (inv t) t = t₀) (hinvr : ∀ t, mulIdx t (inv t) = t₀)
    (huniq : ∀ h t, mulIdx h t = t₀ → h = inv t) {B_ : ℕ} {f : Fin Zb.r → Fin B_ → Fin B_ → (𝟙_ _ ⟶ R.w αA)}
    (hf : StateMatrixUnits _ _ R f) (hblk : ∀ l, ∑ p, f l p p = centreBlockState u laws hn Zb l)
    (hfu : ∀ l p q, ∃ x, f l p q = coordPt u x) (hk : ∀ l, Zb.k l = B_ ^ 2) (w : Fin (D * (Zb.r * Zb.r)))
    (a b : Lab) :
    ((cutReadingB pd R).fibreMor Pl (strandConj pd R (tagA R O₀ u laws hn Zb cg w)) a b).rank ≤ B_ * B_ := by
  have h1 : 𝟙 (𝟙_ (DaggerKaroubi d.toComplexDagger)) ≠ 0 := fun h0 => Pl.id_ne a (by
    calc 𝟙 (Pl.obj a) = (λ_ (Pl.obj a)).inv ≫ (𝟙 (𝟙_ _) ▷ Pl.obj a) ≫ (λ_ (Pl.obj a)).hom := by
          rw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
      _ = 0 := by rw [h0, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero])
  have hdim : k ≤ Fintype.card (Fin Zb.r) * (B_ * B_) := by
    have hs := Zb.sum_k
    have hN : (coordAlgebra laws hn).N = k := rfl
    simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hN] at hs
    rw [Fintype.card_fin, ← sq]
    exact hs.ge
  have hP : ∀ s : 𝟙_ _ ⟶ R.w αA, s ≫ (cg • statePinA _ _ R O₀ t₀) = s → s ≫ pointsProj _ u = s :=
    fun s hs => hP0.state s hs
  have hfP : ∀ l p q, f l p q ≫ pointsProj _ u = f l p q := fun l p q => by
    obtain ⟨x, hx⟩ := hfu l p q
    rw [hx]
    exact coordPt_comp_pointsProj horth x
  have hfG : ∀ l p q, f l p q ≫ (cg • statePinA _ _ R O₀ t₀) = f l p q := fun l p q => by
    exact hP0.of_proj (hfP l p q)
  have hne : ∀ l, ∑ p, f l p p ≠ 0 := fun l h0 => by
    rw [hblk] at h0
    apply Zb.ne l
    have h2 : coordPt u (sN • Palette.centreBlockCoord laws hn Zb l) = coordPt u 0 := by
      rw [map_zero]
      exact h0
    exact (smul_eq_zero.mp (coordPt_injective horth h1 h2)).resolve_left hsN
  have hunit' : unitReadA _ _ R ≫ (cg • statePinA _ _ R O₀ t₀) = unitReadA _ _ R := by
    exact hP0.of_proj hNunit
  have hline : ∀ pq : Fin B_ × Fin B_, ∃ v : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b, ∀ x : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b,
      ∃ c : ℂ, x ≫ (((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        lmulA _ _ R (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 pq.1 pq.1) ≫
          rmulA _ _ R (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 pq.2 pq.2)) ▷ Pl.obj b) = c • v :=
    fun pq => Palette.stateCorner_line_ofF HF hgm hl hr hunit' hinvl hinvr huniq
      (fun c v hv => Pl.fixedFibre_eq_stateBeside (hdual c) v hv) (hfG _ _ _) (hfG _ _ _)
      (by rw [Palette.lmulA_comp, hf.mul, ite_eq_left ⟨rfl, rfl⟩])
      (fun c s hs => hf.corner_beside hne u hfu hdim Pl c _ _ (hP s hs))
      (by rw [Palette.rmulA_comp, hf.mul, ite_eq_left ⟨rfl, rfl⟩])
      (by rw [Palette.rmulA_adjoint, hf.starR])
      (fun c s hs => hf.corner_beside hne u hfu hdim Pl c _ _ (hP s hs)) _ a b
  choose v hv using hline
  have hT : tagA R O₀ u laws hn Zb cg w = ∑ pq : Fin B_ × Fin B_, (cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
      lmulA _ _ R (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 pq.1 pq.1) ≫
        rmulA _ _ R (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 pq.2 pq.2) := by
    unfold Palette.tagA
    rw [← hblk, ← hblk, Palette.lmulA_sum, Palette.rmulA_sum, Fintype.sum_prod_type]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_comm
  refine (strandConj_rank_le pd R Pl v fun x => ?_).trans (by simp)
  choose c hc using fun pq => hv pq x
  refine ⟨c, ?_⟩
  rw [hT, CategoryTheory.sum_whiskerRight, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun pq _ => hc pq

include horth HG hgm hl hr hP0 hNunit in
/-- The same with grade factors carrying label supports. -/
theorem cutTagA_rank (hsN : sN ≠ 0) (hdual : ∀ c, Pl.HasDual c)
    {inv : Fin D → Fin D} (hinvl : ∀ t, mulIdx (inv t) t = t₀) (hinvr : ∀ t, mulIdx t (inv t) = t₀)
    (huniq : ∀ h t, mulIdx h t = t₀ → h = inv t) {B : ℕ} {f : Fin Zb.r → Fin B → Fin B → (𝟙_ _ ⟶ R.w αA)}
    (hf : StateMatrixUnits _ _ R f) (hblk : ∀ l, ∑ p, f l p p = centreBlockState u laws hn Zb l)
    (hfu : ∀ l p q, ∃ x, f l p q = coordPt u x) (hk : ∀ l, Zb.k l = B ^ 2) (w : Fin (D * (Zb.r * Zb.r)))
    (a b : Lab) :
    ((cutReadingB pd R).fibreMor Pl (strandConj pd R (tagA R O₀ u laws hn Zb cg w)) a b).rank ≤ B * B :=
  cutTagA_rank_ofF (HF := HG.factors) (hsN := hsN) (hdual := hdual) (inv := inv) (hinvl := hinvl) (hinvr := hinvr)
      (huniq := huniq) (B_ := B) (f := f) (hf := hf) (hblk := hblk) (hfu := hfu) (hk := hk) (w := w) (a := a) (b := b)
      (horth := horth) (hgm := hgm) (hl := hl) (hr := hr) (hP0 := hP0) (hNunit := hNunit) (O₀ := O₀) (Pl := Pl)
      (R := R) (Zb := Zb) (hn := hn) (laws := laws) (pd := pd)

include HG in
/-- **A coordinate of a typed `X` or its dual at the cut steps its labels by a grade** (the field `hxShift`): through
the range of the letter it is a coordinate of the letter of the palette, which has a left inverse into `A ⊗ A`
(`exists_step_of_pair`). -/
theorem cutX_shift {Gl : Type} [_root_.Group Gl] [MulAction Gl Lab] (gtr : Fin D → Gl)
    (hshift : ∀ t a, shift t a = gtr t • a) (o : Bool) (l l' : Lab)
    (i : (cutFibre pd R Pl).Idx (.letter (cutL (.odd o))) l l') : ∃ g : Gl, g • l = l' := by
  have key : ∀ (c : CompiledLetter Lf.period) (hc : c = .odd o),
      Pl.Idx l ((cutReadingB pd R).w (.letter (some c)) ⊗ Pl.obj l') → ∃ g : Gl, g • l = l' := by
    intro c hc j
    subst hc
    let e : (cutReadingB pd R).w (.letter (some (CompiledLetter.odd o))) ≅
        R.w (.letter (some (CompiledLetter.odd o))) :=
      ⟨cutIncl pd R _, cutOut pd R _,
        GeneratedReading.rangeIncl_out (Palette.stateZRealization _ _ pd.Z) (Palette.stateZRealization_expands pd.Z)
          R _,
        Palette.recordZ_rangeOut_incl pd.Z R _⟩
    have hfr := (GeneratedReading.vecIso Pl l (whiskerRightIso e (Pl.obj l'))).finrank_eq
    exact Palette.exists_step_of_pair gtr HG hshift (Palette.statePair _ _ o) (Palette.statePairInv _ _ o)
      (Palette.statePairInv_mul_statePair _ _ o) (Fin.cast hfr j)
  exact key _ ((compiledLetterIdx Lf.period).symm_apply_apply _) i

end Tags

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
