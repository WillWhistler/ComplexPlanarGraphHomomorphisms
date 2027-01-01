module

public import SymPlGH.Hardness.Sorted.CyclesExtractSource

/-!
# The Boolean source of the extraction with any non-degenerate Ising binary

Lemma 27.12, last paragraph. `extractionLanguageZ` pairs the
gate with Walsh transform `φ` with the Ising binary of scale `s` and
off-diagonal ratio `z`. If `s ≠ 0`, `z ≠ 0`, `z⁴ ≠ 1` and `φ` is not a
matchgate, its planar Boolean CSP is adaptively hard, and a costed finite
query from it to a public problem makes that problem hard. The extraction
networks use the ratio read from the one-constraint factorization of the
Ising constraint of the class.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.Statement SymPlGH.Problem SymPlGH.Bridge SymPlGH.Core
open SymPlGH.Reduction.Exact
open SymPlGH.SheetSelector SymPlGH.IsingProbes PlanarHom.Complexity
open SymPlGH.GHStatement (HasBinaryMatchgateIdentities)
open scoped BigOperators Classical

def extractionArityZ (n : ℕ) : Fin 2 → ℕ :=
  Fin.cases (motive := fun _ : Fin 2 => ℕ) 2 (fun _ => n)

/-- The language of the extraction with the Ising binary of scale `s` and
ratio `z`. -/
def extractionLanguageZ (P : Presentation 2) {n : ℕ} (φ : Finset (Fin n) → P.K) (s z : P.K) :
    WeightedLanguage P.K 2 where
  signatureCount := 2
  arity := extractionArityZ n
  signature := fun label => Fin.cases
    (motive := fun i : Fin 2 => (Fin (extractionArityZ n i) → Fin 2) → P.K)
    (scaledIsingBooleanSignature P s z).table
    (fun _ x => extractionGateTable φ x) label

/-- For a one-bit signature that is not a matchgate and an Ising weight with `z ^ 4 ≠ 1`, the
    extraction language is Turing-hard. See Lemma 27.12. -/
theorem extractionLanguageZ_turingHard (P : Presentation 2) {n : ℕ} (φ : Finset (Fin n) → P.K)
    (s z : P.K) (hs : s ≠ 0) (hz : z ≠ 0) (hz4 : z ^ 4 ≠ 1)
    (notMatchgate : ¬ CaiFuMatchgateIdentities φ) :
    FixedLanguageRawPlanarIncidenceCSPTuringHard P (extractionLanguageZ P φ s z) := by
  let : CharZero P.K := algebraRat.charZero P.K
  let L := extractionLanguageZ P φ s z
  let j0 : Fin L.signatureCount := (0 : Fin 2)
  let j1 : Fin L.signatureCount := (1 : Fin 2)
  have binary : fixedLanguageSymbolSignature P L j0 = scaledIsingBooleanSignature P s z := rfl
  rcases fixedLanguage_scaledIsingSymbol_chart_or_turingHard P L j0 s z binary hs hz hz4 with
    ⟨chart, _⟩ | ⟨_, hard⟩
  · have h := (fixedLanguageCaiFuH2MIdentityClass_iff_chart P L).mpr chart j1
    change HasBinaryMatchgateIdentities
      (⟨n, caiFuFullHadamard (extractionGateTable φ)⟩ : SymPlGH.Statement.Signature P.K 2) at h
    have hid := (caiFuMatchgateIdentities_iff_hasBinaryMatchgateIdentities P _).mpr h
    apply (notMatchgate _).elim
    have read : caiFuMatchgateOccupiedTable P
        (⟨n, caiFuFullHadamard (extractionGateTable φ)⟩ : SymPlGH.Statement.Signature P.K 2) = φ := by
      funext S
      unfold caiFuMatchgateOccupiedTable
      change caiFuFullHadamard (extractionGateTable φ) _ = φ S
      rw [caiFuFullHadamard_extractionGateTable, cubeSupport_binaryWordOfSupport]
    rw [read] at hid
    exact hid
  · exact hard

/-- A costed finite query from the extraction source to a public GH
problem makes that problem Turing hard. -/
theorem isTuringHard_of_extractionQueryZ (P : Presentation 2) {n : ℕ} (φ : Finset (Fin n) → P.K)
    (s z : P.K) (hs : s ≠ 0) (hz : z ≠ 0) (hz4 : z ^ 4 ≠ 1)
    (notMatchgate : ¬ CaiFuMatchgateIdentities φ) {q : ℕ}
    (target : SymPlGH.GHStatement.Presentation q)
    (reduce : StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P (extractionLanguageZ P φ s z))
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (valueBitEncoding P) (numberFieldEncoding target.field.planarHomBasis).toFinEncoding
      (fixedLanguageRawPlanarIncidenceCSPValue P (extractionLanguageZ P φ s z))
      (SymPlGH.GHStatement.value target)) :
    SymPlGH.GHStatement.IsTuringHard target := by
  apply SymPlGH.GHStatement.isTuringHard_of_structuredGHAdaptive target
  intro problem
  let verifier : SymPlGH.Statement.CountingProblem :=
    ⟨problem.witnessLength, problem.accepts, problem.verifier⟩
  obtain ⟨outer⟩ := extractionLanguageZ_turingHard P φ s z hs hz hz4 notMatchgate verifier
  exact ⟨outer.compOfOracleOutputSize reduce []
    (SymPlGH.GHStatement.ghFieldValue_polynomialOutputSize target)⟩

/-- **The ratio of an Ising binary with Walsh eigenvalues `(1, ρ)`**, `|ρ| = 1/3`,
is non-degenerate. -/
theorem isingRatio_ok (ρ : ℂ) (hρ : ‖ρ‖ = 1 / 3) :
    1 + ρ ≠ 0 ∧ (1 - ρ) / (1 + ρ) ≠ 0 ∧ ((1 - ρ) / (1 + ρ)) ^ 4 ≠ 1 := by
  have h1 : 1 + ρ ≠ 0 := by
    intro h
    have : ρ = -1 := by linear_combination h
    rw [this] at hρ; norm_num at hρ
  have h2 : 1 - ρ ≠ 0 := by
    intro h
    have : ρ = 1 := by linear_combination -h
    rw [this] at hρ; norm_num at hρ
  refine ⟨h1, div_ne_zero h2 h1, fun h4 => ?_⟩
  set z := (1 - ρ) / (1 + ρ) with hz
  have hρz : ρ * (1 + z) = 1 - z := by
    rw [hz]; field_simp; ring
  have hfac : (z - 1) * (z + 1) * (z ^ 2 + 1) = 0 := by linear_combination h4
  rcases mul_eq_zero.mp hfac with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have : z = 1 := by linear_combination h
      rw [this] at hρz
      have : ρ = 0 := by linear_combination hρz / 2
      rw [this] at hρ; norm_num at hρ
    · have : z = -1 := by linear_combination h
      rw [this] at hρz
      norm_num at hρz
  · -- `z = ±i` gives `ρ = ∓i`, of modulus one
    have hnorm : ‖z‖ = 1 := by
      have : ‖z‖ ^ 2 = 1 := by
        have h' : z ^ 2 = -1 := by linear_combination h
        rw [← norm_pow, h', norm_neg, norm_one]
      nlinarith [norm_nonneg z]
    have hz1 : 1 + z ≠ 0 := by
      intro h0
      have : z = -1 := by linear_combination h0
      rw [this] at h; norm_num at h
    have hρ' : ρ = (1 - z) / (1 + z) := by
      field_simp; linear_combination hρz
    have hnum : ‖1 - z‖ = ‖1 + z‖ := by
      have h' : z ^ 2 = -1 := by linear_combination h
      have hsq : ‖1 - z‖ ^ 2 = ‖1 + z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        have hre : z.re = 0 := by
          have hr := congrArg Complex.re h'
          have hi := congrArg Complex.im h'
          simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
          rcases mul_eq_zero.mp (show z.re * z.im = 0 by linarith) with h0 | h0
          · exact h0
          · rw [h0] at hr; nlinarith [sq_nonneg z.re]
        simp [Complex.normSq_apply, hre]
      nlinarith [norm_nonneg (1 - z), norm_nonneg (1 + z)]
    rw [hρ', norm_div, hnum, div_self (norm_ne_zero_iff.mpr hz1)] at hρ
    norm_num at hρ

end SymPlGH.Hardness.Sorted.Cycles
