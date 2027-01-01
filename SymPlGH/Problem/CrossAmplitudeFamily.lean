module

public import SymPlGH.Problem.CrossAmplitudesFromChart
public import SymPlGH.Problem.CrossNormalizedKernelFiniteQuery

/-!
# Finite families of Laurent amplitude pairs

Both labels of each fixed substitution pair have a named position
and a checked shore policy. A fixed finite family uses a finite
composition of the pair reductions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.HomogeneousSourceOrientation
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

variable {l r k₁ k₂ d : ℕ} {J : Type} [Fintype J]

/-- Append finitely many pairs after the existing unary roster. -/
def chartAmplitudeFamily {K : Type} [Field K] {u : ℕ}
    (U : Fin u → Fin (l + r) → K)
    (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
    (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
    (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ) :
    (n : ℕ) → (Fin n → J → Kˣ) → (Fin n → J → Kˣ) →
      Fin (u + 2 * n) → Fin (l + r) → K
  | 0, _, _ => U
  | n + 1, zL, zR =>
    appendChartAmplitudes (chartAmplitudeFamily U eL eR α δ n
      (zL ∘ Fin.castSucc) (zR ∘ Fin.castSucc))
      eL eR α δ (zL (Fin.last n)) (zR (Fin.last n))

/-- The placement policies follow the same order as the amplitude family. -/
def ChartAmplitudePolicies {u : ℕ} (T : Fin u → Fin 2 → Prop) :
    (n : ℕ) → Fin (u + 2 * n) → Fin 2 → Prop
  | 0 => T
  | n + 1 => AppendShorePolicies (ChartAmplitudePolicies T n)

/-- Locate one member's specified shore in a finite appended family. -/
def chartAmplitudeLabel {u : ℕ} : (n : ℕ) → Fin n → Fin 2 → Fin (u + 2 * n)
  | 0, i, _ => i.elim0
  | n + 1, i, tag => Fin.lastCases (spareShoreLabel tag)
      (fun j => Fin.castAdd 2 (chartAmplitudeLabel n j tag)) i

/-- The amplitude label of `(i, tag)` satisfies the chart amplitude policy at `tag`. -/
theorem chartAmplitudeLabel_policy {u : ℕ} (T : Fin u → Fin 2 → Prop)
    (n : ℕ) (i : Fin n) (tag : Fin 2) :
    ChartAmplitudePolicies T n (chartAmplitudeLabel n i tag) tag := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ ?_ i
    · simpa only [ChartAmplitudePolicies, chartAmplitudeLabel, Fin.lastCases_last] using
        spareShoreLabel_policy (ChartAmplitudePolicies T n) tag
    · intro j
      have h : Fin.castAdd 2 (chartAmplitudeLabel (u := u) n j tag) =
          Fin.castAdd 1 (Fin.castAdd 1 (chartAmplitudeLabel n j tag)) := rfl
      simpa only [ChartAmplitudePolicies, chartAmplitudeLabel, Fin.lastCases_castSucc, h,
        AppendShorePolicies, appendOne_old] using ih j

/-- On the permitted shore, the named amplitude is its exact Laurent value. -/
theorem chartAmplitudeLabel_value {K : Type} [Field K] {u : ℕ}
    (U : Fin u → Fin (l + r) → K)
    (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
    (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
    (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ)
    (n : ℕ) (zL zR : Fin n → J → Kˣ) (i : Fin n)
    (tag : Fin 2) (c : Fin (l + r)) (hc : c ∈ crossDomains l r tag) :
    chartAmplitudeFamily U eL eR α δ n zL zR (chartAmplitudeLabel n i tag) c =
      shoreGauge (fun x => laurentValue (zL i) (α (eL x).1))
        (fun y => laurentValue (zR i) (δ (eR y).1)) c := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ ?_ i
    · simpa only [chartAmplitudeFamily, chartAmplitudeLabel, Fin.lastCases_last,
        appendChartAmplitudes] using
        appendShoreTables_on_domains
          (chartAmplitudeFamily U eL eR α δ n (zL ∘ Fin.castSucc) (zR ∘ Fin.castSucc))
          (fun x => laurentValue (zL (Fin.last n)) (α (eL x).1))
          (fun y => laurentValue (zR (Fin.last n)) (δ (eR y).1)) tag c hc
    · intro j
      have h : Fin.castAdd 2 (chartAmplitudeLabel (u := u) n j tag) =
          Fin.castAdd 1 (Fin.castAdd 1 (chartAmplitudeLabel n j tag)) := rfl
      simpa only [chartAmplitudeFamily, chartAmplitudeLabel, Fin.lastCases_castSucc,
        appendChartAmplitudes, appendShoreTables, h, appendOne_old, Function.comp_apply] using
          ih (zL ∘ Fin.castSucc) (zR ∘ Fin.castSucc) j

/-- A fixed family of Laurent substitutions supplies all its named
amplitudes, in the original posed field and degree policy. -/
def chartAmplitudeFamilyAppendStructuredFiniteQuery
    (P : Presentation l r) [Nonempty (Fin l)] [Nonempty (Fin r)]
    (hzero : ∀ x y, P.block x y ≠ 0) (data : CrossGeneratorData P J)
    (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
    (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
    (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ)
    (β : Fin d → J → Multiplicative ℤ)
    (chart : ∀ x y, data.exponent (crossEntryGroup P hzero x y) =
      α (eL x).1 * δ (eR y).1 *
      ∏ i : Fin d, if (eL x).2 i = (eR y).2 i then 1 else β i)
    {u : ℕ} (U : Fin u → Fin (l + r) → P.field.K) (T : Fin u → Fin 2 → Prop)
    (n : ℕ) (zL zR : Fin n → J → P.field.Kˣ) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph sidePolicies (ChartAmplitudePolicies T n)))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph sidePolicies T))
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph sidePolicies (ChartAmplitudePolicies T n) g} =>
        totalEvaluation (fun _ : Fin 1 => P.symmetricBlockPresentation.interaction.table)
          (extendedUnaries (chartAmplitudeFamily U eL eR α δ n zL zR) (crossDomains l r))
          (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph sidePolicies T g} =>
        totalEvaluation (fun _ : Fin 1 => P.symmetricBlockPresentation.interaction.table)
          (extendedUnaries U (crossDomains l r)) (fun _ => 1) g.val) := by
  induction n with
  | zero =>
    exact domainBinaryRelabelStructuredFiniteQuery P.field.planarHomBasis id
      (fun _ : Fin 1 => P.symmetricBlockPresentation.interaction.table)
      U (fun _ => 1) (crossDomains l r) sidePolicies sidePolicies T (fun _ _ _ h => h)
  | succ n ih =>
    exact (ih (zL ∘ Fin.castSucc) (zR ∘ Fin.castSucc)).comp
      (chartAmplitudesAppendStructuredFiniteQuery P hzero data eL eR α δ β chart
        (chartAmplitudeFamily U eL eR α δ n (zL ∘ Fin.castSucc) (zR ∘ Fin.castSucc))
        (ChartAmplitudePolicies T n) (zL (Fin.last n)) (zR (Fin.last n)))

end SymPlGH.TwoSorted
