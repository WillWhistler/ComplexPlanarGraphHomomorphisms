module

public import SymPlGH.Problem.CrossAmplitudeFamily
public import SymPlGH.Problem.CrossKernelFamily
public import SymPlGH.Problem.CrossKernelNormalization
public import SymPlGH.Problem.TypedIncidenceFiniteQuery
public import SymPlGH.Problem.Source.SourceDomainWordExpansionBatch
public import SymPlGH.Problem.TwoSorted.TwoSortedTypedPublicFiniteQuery
public import SymPlGH.Problem.PrimeIsingTypedSideTables
public import SymPlGH.Problem.Source.SourceDomainAliasBatch
/-!
# The finite normalized language of a zero-free block

The binary roster contains the torsion phase and the normalized
kernel at each specified substitution. The unary roster contains
both shore amplitudes and their inverses at each substitution. The
reduction to the original block uses finite compositions on the
named mixed-code languages.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.HomogeneousSourceOrientation
open PlanarHom.TypedBipartiteContext
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

variable {l r k₁ k₂ d : ℕ} {J : Type} [Fintype J]

/-- Parameter list followed by its coordinatewise inverses. -/
abbrev signedLaurentParameters {K : Type} [Field K] {n : ℕ}
    (z : Fin n → J → Kˣ) : Fin (n + n) → J → Kˣ :=
  Fin.addCases z (fun i j => (z i j)⁻¹)

/-- The input has only normalized labels and the declared shore of
each vertex. No degree restriction is imposed. -/
abbrev NormalizedCrossInput (n : ℕ) :=
  {g : MixedCode // EncodedGraph (CrossBinaryPolicies (1 + n))
    (ChartAmplitudePolicies emptyPolicies (n + n)) g}

/-- The bit encoding of `NormalizedCrossInput n`. -/
def normalizedCrossBits (n : ℕ) : SymPlGH.BitEncoding (NormalizedCrossInput n) :=
  SymPlGH.BitEncoding.restrict encoding.toFinEncoding
    (EncodedGraph (CrossBinaryPolicies (1 + n)) (ChartAmplitudePolicies emptyPolicies (n + n)))

variable (P : Presentation l r) (hzero : ∀ x y, P.block x y ≠ 0)
variable (data : CrossGeneratorData P J)
variable (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
variable (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
variable (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ)
variable (β : Fin d → J → Multiplicative ℤ)
variable (chart : ∀ x y, data.exponent (crossEntryGroup P hzero x y) =
  α (eL x).1 * δ (eR y).1 *
    ∏ i : Fin d, if (eL x).2 i = (eR y).2 i then 1 else β i)

/-- The phase is label zero and the kernels follow it in parameter order. -/
def normalizedCrossTables (n : ℕ) (z : Fin n → J → P.field.Kˣ) :
    Fin (1 + n) → Matrix (Fin (l + r)) (Fin (l + r)) P.field.K :=
  crossKernelFamily (fun _ : Fin 1 => symmetricBlock (crossGeneratorPhase P hzero data))
    eL eR β n z

/-- Each parameter supplies a left/right pair, then the inverse
parameter list supplies the corresponding inverse pairs. -/
def normalizedCrossUnaries (n : ℕ) (z : Fin n → J → P.field.Kˣ) :
    Fin (0 + 2 * (n + n)) → Fin (l + r) → P.field.K :=
  chartAmplitudeFamily (fun i : Fin 0 => i.elim0) eL eR α δ
    (n + n) (signedLaurentParameters z) (signedLaurentParameters z)

/-- The value of a normalized cross gadget. -/
def normalizedCrossValue (n : ℕ) (z : Fin n → J → P.field.Kˣ)
    (g : NormalizedCrossInput n) : P.field.K :=
  totalEvaluation (normalizedCrossTables P hzero data eL eR β n z)
    (extendedUnaries (normalizedCrossUnaries P eL eR α δ n z) (crossDomains l r))
    (fun _ => 1) g.val

include chart in
/-- The full finite normalized language has an exact costed reduction
to the original typed block. The finite parameter values are fixed
constants in the presented coefficient field. -/
def normalizedCrossToOriginalFiniteQuery [Nonempty (Fin l)] [Nonempty (Fin r)]
    (n : ℕ) (z : Fin n → J → P.field.Kˣ) :
    StructuredFiniteQuery (normalizedCrossBits n) crossTypedBits
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (normalizedCrossValue P hzero data eL eR α δ β n z) (crossTypedValue P) := by
  let D := crossDomains l r
  let W := signedLaurentParameters z
  let U := normalizedCrossUnaries P eL eR α δ n z
  let T := ChartAmplitudePolicies emptyPolicies (n + n)
  let phase : Matrix (Fin (l + r)) (Fin (l + r)) P.field.K :=
    symmetricBlock (crossGeneratorPhase P hzero data)
  let M₀ : Fin 1 → Matrix (Fin (l + r)) (Fin (l + r)) P.field.K :=
    fun _ => P.symmetricBlockPresentation.interaction.table
  let M := appendOne M₀ phase
  let pay := chartAmplitudeFamilyAppendStructuredFiniteQuery P hzero data eL eR α δ β chart
    (fun i : Fin 0 => i.elim0) emptyPolicies (n + n) W W
  have phaseReduction := crossPhaseAppendStructuredFiniteQuery P hzero data M₀ U D
    sidePolicies T 0 rfl
  have phasePolicy : appendOne sidePolicies (sidePolicies 0) = CrossBinaryPolicies 2 := by
    funext i
    fin_cases i <;> rfl
  rw [phasePolicy] at phaseReduction
  let inverseLabel (i : Fin n) : Fin 2 → Fin (0 + 2 * (n + n)) :=
    chartAmplitudeLabel (n + n) (Fin.natAdd n i)
  have hAllowed (i : Fin n) (tag : Fin 2) : T (inverseLabel i tag) tag :=
    chartAmplitudeLabel_policy emptyPolicies (n + n) (Fin.natAdd n i) tag
  have hRead (i : Fin n) (tag : Fin 2) (c : Fin (l + r)) (hc : c ∈ D tag) :
      U (inverseLabel i tag) c = inverseLaurentShoreGauge eL eR α δ (z i) c := by
    have h := chartAmplitudeLabel_value (fun i : Fin 0 => i.elim0) eL eR α δ
      (n + n) W W (Fin.natAdd n i) tag c hc
    have inv : W (Fin.natAdd n i) = fun j => (z i j)⁻¹ := Fin.addCases_right _
    rw [inv] at h
    have same : shoreGauge (fun x => laurentValue (fun j => (z i j)⁻¹) (α (eL x).1))
        (fun y => laurentValue (fun j => (z i j)⁻¹) (δ (eR y).1)) =
        inverseLaurentShoreGauge eL eR α δ (z i) := by
      simp only [inverseLaurentShoreGauge, laurentValue_inv]
    exact h.trans (congrFun same c)
  let kernels := crossKernelFamilyAppendStructuredFiniteQuery P hzero data eL eR α δ β chart
    M U T 0 (appendOne_old M₀ phase 0) n z inverseLabel hAllowed hRead
  let inc : Fin (1 + n) → Fin (2 + n) :=
    Fin.addCases (fun _ : Fin 1 => Fin.castAdd n (Fin.last 1)) (Fin.natAdd 2)
  have useNormalized := domainBinaryRelabelStructuredFiniteQuery P.field.planarHomBasis inc
    (crossKernelFamily M eL eR β n z) U (fun _ => 1) D
    (CrossBinaryPolicies (1 + n)) (CrossBinaryPolicies (2 + n)) T (fun _ _ _ h => h)
  let onlyPhase : Fin 1 → Matrix (Fin (l + r)) (Fin (l + r)) P.field.K := fun _ => phase
  have names : crossKernelFamily M eL eR β n z ∘ inc =
      normalizedCrossTables P hzero data eL eR β n z := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro l
      simp only [Function.comp_apply, inc, Fin.addCases_left]
      exact (crossKernelFamily_old M eL eR β n z (Fin.last 1)).trans
        ((appendOne_aux M₀ phase).trans
          (crossKernelFamily_old onlyPhase eL eR β n z l).symm)
    · intro l
      simp only [Function.comp_apply, inc, Fin.addCases_right]
      exact (crossKernelFamily_aux M eL eR β n z l).trans
        (crossKernelFamily_aux onlyPhase eL eR β n z l).symm
  rw [names] at useNormalized
  exact pay.comp (phaseReduction.comp (kernels.comp useNormalized))

include chart in
/-- The finite normalized problem queries the original public GH source. -/
def normalizedCrossToPublicFiniteQuery [Nonempty (Fin l)] [Nonempty (Fin r)]
    (n : ℕ) (z : Fin n → J → P.field.Kˣ) :
    StructuredFiniteQuery (normalizedCrossBits n)
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (normalizedCrossValue P hzero data eL eR α δ β n z)
      (value P.symmetricBlockPresentation) :=
  (crossTypedPublicFieldFiniteQuery P).comp
    (normalizedCrossToOriginalFiniteQuery P hzero data eL eR α δ β chart n z)

end SymPlGH.TwoSorted
