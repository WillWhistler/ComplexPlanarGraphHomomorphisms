module

public import SymPlGH.Paper.BooleanCSPAffineForms
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGraphDichotomy
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLiteralAffineLanguage
public import SymPlGH.Problem.Binary.BinaryAffineCoordinates

/-!
# Theorem 2.6 with the affine class of the paper

Theorem 2.6 of the paper (Cai and Fu, Theorem 6.1′) describes the affine class as
the functions that are a scalar times `i^{Q(x)}` on an affine subspace of `𝔽₂ⁿ` and
zero off it, where `Q` is a polynomial of degree at most two with coefficients
modulo four whose mixed coefficients are even. The library's dichotomy
`caiFuPlanarBooleanCSPGraphDichotomy` uses the form of the source: a list of
linear equations over `𝔽₂` for the support and a sum of affine forms over `𝔽₂`,
read as integers, for the exponent (`IsCFGWBinaryAffine`).

* `exists_affineSubspace_iff_rows`, `exists_rows_iff_affineSubspace`: the solution
  sets of finite systems of affine equations over `𝔽₂` are exactly the affine
  subspaces of `𝔽₂ⁿ`, the empty one included.
* `isCFGWBinaryAffine_iff_printed`: a signature is in the affine class of the
  source if and only if it is in the affine class of the paper.
* `caiFuPlanarBooleanCSPDichotomy_printed`: the dichotomy with the affine class
  of the paper.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.Core SymPlGH.GHStatement
open scoped BigOperators Classical

variable {n : ℕ}

/-- The points of `𝔽₂ⁿ` that satisfy a list of affine equations `⟨r, x⟩ = b`. -/
def rowSolutions (rows : List ((Fin n → ZMod 2) × ZMod 2)) (x : Fin n → ZMod 2) : Prop :=
  ∀ row ∈ rows, affineCoefficientLinear row.1 x = row.2

/-- **The solution set of a finite system of affine equations over `𝔽₂` is an
affine subspace** (empty if the system has no solution). -/
theorem exists_affineSubspace_iff_rows (rows : List ((Fin n → ZMod 2) × ZMod 2)) :
    ∃ A : AffineSubspace (ZMod 2) (Fin n → ZMod 2), ∀ x, x ∈ A ↔ rowSolutions rows x := by
  classical
  by_cases hne : ∃ x₀, rowSolutions rows x₀
  · obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨AffineSubspace.mk' x₀
      (⨅ row ∈ rows, LinearMap.ker (affineCoefficientLinear row.1)), fun x => ?_⟩
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, map_sub, sub_eq_zero]
    constructor
    · intro h row hrow
      rw [h row hrow]
      exact hx₀ row hrow
    · intro h row hrow
      rw [h row hrow, hx₀ row hrow]
  · refine ⟨⊥, fun x => ?_⟩
    simp only [AffineSubspace.notMem_bot, false_iff]
    exact fun h => hne ⟨x, h⟩

/-- A linear form on `𝔽₂ⁿ` is the form of its coefficient row. -/
theorem linearForm_eq_coefficientLinear (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (x : Fin n → ZMod 2) :
    φ x = affineCoefficientLinear (fun i => φ (fun j => if i = j then 1 else 0)) x := by
  conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ φ x]
  simp only [affineCoefficientLinear, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Every affine subspace of `𝔽₂ⁿ` is the solution set of a finite system of
affine equations**, the empty subspace included. -/
theorem exists_rows_iff_affineSubspace (A : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    ∃ rows : List ((Fin n → ZMod 2) × ZMod 2), ∀ x, x ∈ A ↔ rowSolutions rows x := by
  classical
  by_cases hne : ∃ x₀, x₀ ∈ A
  · obtain ⟨x₀, hx₀⟩ := hne
    let W := A.direction
    let coeffs := (Finset.univ.filter fun c : Fin n → ZMod 2 =>
      ∀ w ∈ W, affineCoefficientLinear c w = 0).toList
    refine ⟨coeffs.map fun c => (c, affineCoefficientLinear c x₀), fun x => ?_⟩
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ x, vsub_eq_sub,
      ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    simp only [rowSolutions, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Submodule.mem_dualAnnihilator]
    constructor
    · intro h c hc
      have hc' := (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2
      have e := h (affineCoefficientLinear c) hc'
      rwa [map_sub, sub_eq_zero] at e
    · intro h φ hφ
      rw [linearForm_eq_coefficientLinear φ, map_sub, sub_eq_zero]
      refine h _ (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
      intro w hw
      rw [← linearForm_eq_coefficientLinear φ w]
      exact hφ w hw
  · refine ⟨[(0, 1)], fun x => ?_⟩
    simp only [rowSolutions, List.mem_singleton, forall_eq]
    constructor
    · intro hx
      exact absurd ⟨x, hx⟩ hne
    · intro h
      simp [affineCoefficientLinear] at h

/-- The affine class of the source on `𝔽₂ⁿ`: a scalar times `i` to a sum of affine
forms, on the solution set of affine equations, and zero off it. -/
def IsRowsAffine (h : (Fin n → ZMod 2) → ℂ) : Prop :=
  ∃ (scalar : ℂ) (rows : List ((Fin n → ZMod 2) × ZMod 2))
    (terms : List (AffineParityCoefficientTerm n)),
    ∀ x, h x = if rowSolutions rows x then
      scalar * fourthPhase Complex.I (affineCoefficientRawExponent terms x) else 0

/-- The affine class of the paper on `𝔽₂ⁿ`: a scalar times `i^{Q(x)}` on an affine
subspace and zero off it, with `Q` of degree at most two with coefficients modulo
four and even mixed coefficients. -/
def IsQuadraticAffine (h : (Fin n → ZMod 2) → ℂ) : Prop :=
  ∃ (c : ℂ) (A : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (Q : MvPolynomial (Fin n) (ZMod 4)), EvenMixedQuadratic Q ∧
    ∀ x, h x = if x ∈ A then c * Complex.I ^ (booleanEval Q x).val else 0

/-- **The two affine classes agree.** -/
theorem isRowsAffine_iff_isQuadraticAffine (h : (Fin n → ZMod 2) → ℂ) :
    IsRowsAffine h ↔ IsQuadraticAffine h := by
  classical
  constructor
  · rintro ⟨scalar, rows, terms, hh⟩
    obtain ⟨A, hA⟩ := exists_affineSubspace_iff_rows rows
    obtain ⟨Q, hQ, hφ⟩ := (exists_affineForms_iff_evenMixedQuadratic
      (affineCoefficientRawExponent terms)).1
        (affineFormsRealizable_of_terms _ terms fun _ => rfl)
    refine ⟨scalar, A, Q, hQ, fun x => ?_⟩
    rw [hh x, ← hφ x]
    exact if_congr (hA x).symm rfl rfl
  · rintro ⟨c, A, Q, hQ, hh⟩
    obtain ⟨rows, hrows⟩ := exists_rows_iff_affineSubspace A
    obtain ⟨forms, hforms⟩ := (exists_affineForms_iff_evenMixedQuadratic (booleanEval Q)).2
      ⟨Q, hQ, fun _ => rfl⟩
    refine ⟨c, rows, forms.map affineFormTerm, fun x => ?_⟩
    rw [hh x, ← affineFormsExponent_eq_rawExponent, ← hforms x]
    exact if_congr (hrows x) rfl rfl

/-- A statement about all words `x ∈ {0,1}ⁿ`, read through their bit vectors, is a
statement about all of `𝔽₂ⁿ`. -/
theorem forall_word_iff_forall_bits (g : (Fin n → Fin 2) → ℂ) (R : (Fin n → ZMod 2) → ℂ) :
    (∀ x, g x = R (binaryWordBits x)) ↔ ∀ y, g ((binaryWordBitsEquiv n).symm y) = R y := by
  constructor
  · intro h y
    rw [h, binaryWordBits_wordBitsEquiv_symm]
  · intro h x
    have e := h (binaryWordBits x)
    rwa [show (binaryWordBitsEquiv n).symm (binaryWordBits x) = x from
      (binaryWordBitsEquiv n).symm_apply_apply x] at e

/-- **A signature is in the affine class of the source if and only if it is in the
affine class of the paper**: a scalar times `i^{Q(x)}` on an affine subspace of
`𝔽₂ⁿ` (`x` the bit vector of the word) and zero off it, with `Q` a polynomial of
degree at most two with coefficients modulo four whose mixed coefficients are
even. -/
theorem isCFGWBinaryAffine_iff_printed (f : SymPlGH.Statement.Signature ℂ 2) :
    IsCFGWBinaryAffine Complex.I f ↔
      ∃ (c : ℂ) (A : AffineSubspace (ZMod 2) (Fin f.arity → ZMod 2))
        (Q : MvPolynomial (Fin f.arity) (ZMod 4)), EvenMixedQuadratic Q ∧
        ∀ x : Fin f.arity → Fin 2, f.table x =
          if binaryWordBits x ∈ A then c * Complex.I ^ (booleanEval Q (binaryWordBits x)).val
          else 0 := by
  have hsupp (rows : List ((Fin f.arity → ZMod 2) × ZMod 2)) (x : Fin f.arity → Fin 2) :
      BinaryAffineSupport rows x ↔ rowSolutions rows (binaryWordBits x) := by
    unfold BinaryAffineSupport rowSolutions
    simp only [binaryAffineRowEval_eq_coefficientLinear]
  have left : IsCFGWBinaryAffine Complex.I f ↔
      IsRowsAffine (fun y => f.table ((binaryWordBitsEquiv f.arity).symm y)) := by
    unfold IsCFGWBinaryAffine IsRowsAffine
    refine exists_congr fun scalar => exists_congr fun rows => exists_congr fun terms => ?_
    rw [← forall_word_iff_forall_bits f.table (fun y => if rowSolutions rows y then
      scalar * fourthPhase Complex.I (affineCoefficientRawExponent terms y) else 0)]
    exact forall_congr' fun x => by rw [if_congr (hsupp rows x) rfl rfl]
  rw [left, isRowsAffine_iff_isQuadraticAffine]
  unfold IsQuadraticAffine
  refine exists_congr fun c => exists_congr fun A => exists_congr fun Q => and_congr Iff.rfl ?_
  exact (forall_word_iff_forall_bits f.table (fun y => if y ∈ A then
    c * Complex.I ^ (booleanEval Q y).val else 0)).symm

end SymPlGH.Paper

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Complexity SymPlGH.Paper
open SymPlGH.GHStatement (binaryWordBits)
open scoped Classical

/-- The affine class of the paper for a language: every symbol, read in the
complex numbers, is a scalar times `i^{Q(x)}` on an affine subspace of `𝔽₂ⁿ` and
zero off it, with `Q` of degree at most two with coefficients modulo four whose
mixed coefficients are even. -/
def PrintedAffineClass (P : Presentation 2) (language : WeightedLanguage P.K 2) : Prop :=
  ∀ label : Fin language.signatureCount,
    ∃ (c : ℂ) (A : AffineSubspace (ZMod 2) (Fin (language.arity label) → ZMod 2))
      (Q : MvPolynomial (Fin (language.arity label)) (ZMod 4)), EvenMixedQuadratic Q ∧
      ∀ x : Fin (language.arity label) → Fin 2,
        presentationComplexEmbedding P (language.signature label x) =
          if binaryWordBits x ∈ A then
            c * Complex.I ^ (booleanEval Q (binaryWordBits x)).val
          else 0

theorem nonempty_complexAffineData_iff_printed (P : Presentation 2)
    (language : WeightedLanguage P.K 2) :
    Nonempty (FixedLanguageCaiFuComplexAffineData P language) ↔
      PrintedAffineClass P language :=
  (fixedLanguageCaiFuComplexAffine_iff_coefficientClass P language).trans
    (forall_congr' fun _ => isCFGWBinaryAffine_iff_printed _)

/-- The three easy classes of Theorem 2.6: products of unary functions and of
the relations `x = y`, `x ≠ y`; the affine class of the paper; and the languages
whose Walsh transforms are matchgate signatures. -/
def PrintedEasyClass (P : Presentation 2) (language : WeightedLanguage P.K 2) : Prop :=
  FixedLanguageProductType P language ∨ PrintedAffineClass P language ∨
    FixedLanguageCaiFuH2MDiskGraphClass P language

/-- **Theorem 2.6** (Cai and Fu, Theorem 6.1′) with the affine class of the paper:
for every finite language of Boolean functions over an exact presentation, the
planar #CSP is in FP if the language lies in one of the three easy classes, the
affine class being that of the functions `c · [x ∈ 𝒜] · i^{Q(x)}` with `Q` of degree
at most two with coefficients modulo four and even mixed coefficients; and
otherwise it is hard. -/
theorem caiFuPlanarBooleanCSPDichotomy_printed (P : Presentation 2)
    (language : WeightedLanguage P.K 2) :
    (PrintedEasyClass P language ∧
        InFP (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
          (valueBitEncoding P) (fixedLanguageRawPlanarIncidenceCSPValue P language)) ∨
      (¬ PrintedEasyClass P language ∧ FixedLanguageRawPlanarIncidenceCSPTuringHard P language) := by
  have h := caiFuPlanarBooleanCSPGraphDichotomy P language
  have e : CaiFuLiteralComplexGraphEasyClass P (FixedLanguageCaiFuH2MDiskGraphClass P) language ↔
      PrintedEasyClass P language := by
    unfold CaiFuLiteralComplexGraphEasyClass PrintedEasyClass
    rw [nonempty_complexAffineData_iff_printed]
  unfold CaiFuPlanarBooleanCSPGraphAlternatives at h
  simp only [] at h
  rwa [e] at h

end SymPlGH.Bridge
