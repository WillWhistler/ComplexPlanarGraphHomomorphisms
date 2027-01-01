module

public import SymPlGH.Paper.Section15CutsFiniteTest

/-!
# Section 15.12, step 15.p.9.cuts: the finite test with isometries up to a positive factor

The proof of Lemma 15.44(iii) carries every object of grade zero into a juxtaposition of the parts of grade zero
of the two-letter strings by a map of `𝔉₀` that is an isometry up to a positive factor, `f^* f = c 1` with
`c > 0`. This file states the finite test with that input.

* `f0Map_adjoint_mul`: for a map `f : X → Z` of `𝔉₀`, the map `f^* f : X → X` lies in `𝔉₀`.
* `isLiftOf_smul_one`: `c 1` lifts to `c 1`.
* `lift_isometry_factor`: the lift of a map of `𝔉₀` with `f^* f = c 1` satisfies `f^♮* f^♮ = c 1` (L2).
* `actsAlike_of_injective`: a map of bimodules with `f^* f = c 1`, `c ≠ 0`, carries the agreement of the two
  actions back to its source.
* `printedCuts_of_twoLetterParts_factor`: **the finite test** (clause (CU); step 15.p.9.cuts), with the
  embeddings of Lemma 15.44(iii) isometric up to a positive factor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Agree

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}
  {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

/-- **A map of bimodules with `f^* f = c 1`, `c ≠ 0`, carries the agreement back** to its source. -/
theorem actsAlike_of_injective {B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X}
    {B' : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X'} {f : Matrix X' X ℂ}
    (hf : ∀ η, f * B.l η = B'.l η * f ∧ f * B.r η = B'.r η * f) {c : ℂ} (hc : c ≠ 0)
    (hiso : fᴴ * f = c • (1 : Matrix X X ℂ)) {z : F.Tup sort → ℂ} (h : ActsAlike B' z) : ActsAlike B z := by
  have e : f * B.l z = f * B.r z := by rw [(hf z).1, (hf z).2, h]
  have e2 : (fᴴ * f) * B.l z = (fᴴ * f) * B.r z := by rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc]
  rw [hiso, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at e2
  exact smul_right_injective _ hc e2

end Agree

section Cuts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

section OnePlace

variable {M d sort} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

theorem GradeZeroRange.proj_herm (X : GradeZeroRange M d sort pc FP) : (X.incl * X.inclᴴ)ᴴ = X.incl * X.inclᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- **`f^* f` is a map of `𝔉₀`** for every map `f : X → Z` of `𝔉₀`. -/
theorem f0Map_adjoint_mul {X Z : GradeZeroRange M d sort pc FP} {f : Matrix Z.Xo X.Xo ℂ} (hf : F0Map X Z f) :
    F0Map X X (fᴴ * f) := by
  obtain ⟨g, hg, hc, rfl⟩ := hf
  have hca : gᴴ * (Z.incl * Z.inclᴴ) = (X.incl * X.inclᴴ) * gᴴ := by
    have := congrArg Matrix.conjTranspose hc
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at this ⊢
    exact this.symm
  refine ⟨gᴴ * g, FineMap.comp hg (FineMap.adjoint hg), ?_, ?_⟩
  · rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hca, Matrix.mul_assoc]
  · have e : (Z.inclᴴ * g * X.incl)ᴴ * (Z.inclᴴ * g * X.incl) =
        X.inclᴴ * (gᴴ * (Z.incl * Z.inclᴴ)) * g * X.incl := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e, hca]
    simp only [← Matrix.mul_assoc]
    rw [X.iso, Matrix.one_mul]

/-- **`c 1` lifts to `c 1`.** -/
theorem isLiftOf_smul_one {X : GradeZeroRange M d sort pc FP} (Y : Lifted X) (c : ℂ) :
    IsLiftOf Y Y (c • (1 : Matrix X.Xo X.Xo ℂ)) (c • (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) := by
  refine ⟨fun η => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  · rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- **The lift of a map of `𝔉₀` that is an isometry up to a factor** is one up to the same factor (L2): `f^♮* f^♮`
is a lift of `f^* f = c 1`, which is a map of `𝔉₀`, and `c 1` is its unique lift. -/
theorem lift_isometry_factor {X X' : GradeZeroRange M d sort pc FP} {Y : Lifted X} {Y' : Lifted X'}
    (hL2 : rule_L2 Y Y') (hL2s : rule_L2 Y Y) {f : Matrix X'.Xo X.Xo ℂ} (hf : F0Map X X' f) {c : ℂ}
    (hiso : fᴴ * f = c • (1 : Matrix X.Xo X.Xo ℂ)) {fl : Matrix Y'.Λ.L Y.Λ.L ℂ} (hfl : IsLiftOf Y Y' f fl) :
    flᴴ * fl = c • (1 : Matrix Y.Λ.L Y.Λ.L ℂ) := by
  have h1 : IsLiftOf Y Y (fᴴ * f) (flᴴ * fl) := isLiftOf_comp hfl (hL2.2.1 f fl hf hfl)
  obtain ⟨u, -, hu⟩ := hL2s.1 (fᴴ * f) (f0Map_adjoint_mul hf)
  have h2 : IsLiftOf Y Y (fᴴ * f) (c • (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) := by
    rw [hiso]; exact isLiftOf_smul_one Y c
  exact (hu _ h1).trans (hu _ h2).symm

end OnePlace

variable {ι : Type} (pcOf : ι → CodeFamily.Tup (shoreFamily M) sort → ℂ)
  (FP : ∀ (c : ι) (T : List Bool), FinePasses (shoreKindCharts M) sort (shoreFineWires M d) (pcOf c) (padded T))

/-- **The finite test** (clause (CU); step 15.p.9.cuts), with the embeddings of the proof of Lemma 15.44(iii)
isometric up to a positive factor: a central element of `𝒩` lies in `𝒞` as soon as its two actions agree on the
lift, at every place, of the parts of grade zero of the two strings `F_L F_L` and `F_R F_R`. The inputs: lifts
exist at every place (Lemma 15.43); the rules (L2) for maps and for products; every object of grade zero is
carried into a juxtaposition of the parts of grade zero of the two-letter strings by a map `f` of `𝔉₀` with
`f^* f = c 1`, `c > 0` (Lemma 15.44, proof of (iii)). -/
theorem printedCuts_of_twoLetterParts_factor
    (hex : ∀ (c : ι) (X : GradeZeroRange M d sort (pcOf c) (FP c)), Nonempty (Lifted X))
    (hL2 : ∀ (c : ι) (X X' : GradeZeroRange M d sort (pcOf c) (FP c)) (Y : Lifted X) (Y' : Lifted X'),
      rule_L2 Y Y')
    (hprod : ∀ (c : ι) (X X' X'' : GradeZeroRange M d sort (pcOf c) (FP c)) (Y : Lifted X) (Y' : Lifted X')
      (Y'' : Lifted X''), rule_L2_product Y Y' Y'')
    (hemb : ∀ (c : ι) (X : GradeZeroRange M d sort (pcOf c) (FP c)),
      ∃ Z : GradeZeroRange M d sort (pcOf c) (FP c), TwoLetterGenerated Z ∧
        ∃ (f : Matrix Z.Xo X.Xo ℂ) (r : ℝ), 0 < r ∧ F0Map X Z f ∧ fᴴ * f = (r : ℂ) • (1 : Matrix X.Xo X.Xo ℂ))
    {z : G → ℂ} (hz : ListCentral M sort z)
    (h2 : ∀ (c : ι) (X : GradeZeroRange M d sort (pcOf c) (FP c)), IsTwoLetterPart X →
      ∀ Y : Lifted X, ActsAlike Y.Λ.bim z) :
    PrintedCuts M d sort pcOf FP z := by
  refine ⟨hz, fun c X Y => ?_⟩
  obtain ⟨Z, hZ, f, r, hr, hf, hiso⟩ := hemb c X
  obtain ⟨YZ⟩ := hex c Z
  obtain ⟨fl, hfl, -⟩ := (hL2 c X Z Y YZ).1 f hf
  have hfl1 := lift_isometry_factor (hL2 c X Z Y YZ) (hL2 c X X Y Y) hf hiso hfl
  exact actsAlike_of_injective hfl.1 (by exact_mod_cast hr.ne') hfl1
    (actsAlike_of_generated (hex c) (hprod c) hz (h2 c) Z hZ YZ)

end Cuts

end SymPlGH.Paper.Section15Steps
