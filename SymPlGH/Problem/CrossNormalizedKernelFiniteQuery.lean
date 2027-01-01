module

public import SymPlGH.Problem.CrossKernelNormalization
public import SymPlGH.Problem.PrimeAmplitudePublicFiniteQuery

/-!
# Appending a normalized cross interaction

A fixed Laurent label is paid by the original block. Its inverse
amplitude marks then give the normalized Ising kernel, with the old
binary and unary labels retained in both languages.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FixedRealRootRestrictions
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

variable {l r k₁ k₂ d : ℕ} {J : Type} [Fintype J]
variable (P : Presentation l r) (hzero : ∀ x y, P.block x y ≠ 0)
variable (data : CrossGeneratorData P J)
variable (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
variable (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
variable (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ)
variable (β : Fin d → J → Multiplicative ℤ)
variable (chart : ∀ x y, data.exponent (crossEntryGroup P hzero x y) =
  α (eL x).1 * δ (eR y).1 *
    ∏ i : Fin d, if (eL x).2 i = (eR y).2 i then 1 else β i)

def skipAux {b : ℕ} : Fin (b + 1) → Fin (b + 1 + 1) :=
  Fin.addCases (Fin.castAdd 2) (fun _ : Fin 1 => Fin.last (b + 1))

theorem appendOne_comp_skipAux {A : Type} {b : ℕ} (M : Fin b → A) (S K : A) :
    appendOne (appendOne M S) K ∘ skipAux = appendOne M K := by
  funext label
  refine Fin.addCases ?_ ?_ label
  · intro l
    have h : Fin.castAdd 2 l = Fin.castAdd 1 (Fin.castAdd 1 l) := rfl
    simp only [Function.comp_apply, skipAux, Fin.addCases_left, h, appendOne_old]
  · intro l
    simp only [Function.comp_apply, skipAux, appendOne, Fin.addCases_right]
    exact appendOne_aux (appendOne M S) K

include chart in
/-- Adjoin the normalized kernel with the source's original cross interaction
and the two matching inverse amplitude tables already in the language. -/
def crossNormalizedKernelAppendStructuredFiniteQuery
    {b u : ℕ} (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) P.field.K)
    (U : Fin u → Fin (l + r) → P.field.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (old : Fin b) (select : Fin 2 → Fin u) (z : J → P.field.Kˣ)
    (hOld : M old = P.symmetricBlockPresentation.interaction.table)
    (hT : ∀ tag, T (select tag) tag)
    (hU : ∀ tag c, c ∈ crossDomains l r tag →
      U (select tag) c = inverseLaurentShoreGauge eL eR α δ z c) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (B old)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation (appendOne M (symmetricBlock (crossIsingKernel eL eR β z)))
          (extendedUnaries U (crossDomains l r)) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U (crossDomains l r)) (fun _ => 1) g.val) := by
  let D := crossDomains l r
  let S := crossLaurentInteraction P hzero data z
  let K : Matrix (Fin (l + r)) (Fin (l + r)) P.field.K :=
    symmetricBlock (crossIsingKernel eL eR β z)
  let M' := appendOne M S
  let B' := appendOne B (B old)
  let laurent := crossLaurentAppendStructuredFiniteQuery P hzero data M U D B T old hOld z
  let kernel := crossIsingKernelAppendStructuredFiniteQuery P hzero data eL eR α δ β chart
    M' U B' T (Fin.last b) select z (appendOne_aux M S) hT hU
  have hp : B' (Fin.last b) = B old := appendOne_aux B (B old)
  rw [hp] at kernel
  have aliasPolicy (i : Fin (b + 1)) (x y : Fin 2) :
      appendOne B (B old) i x y → appendOne B' (B old) (skipAux i) x y := by
    have h := congrFun (appendOne_comp_skipAux B (B old) (B old)) i
    change appendOne B' (B old) (skipAux i) = appendOne B (B old) i at h
    rw [h]
    exact id
  have renamed := domainBinaryRelabelStructuredFiniteQuery P.field.planarHomBasis
    skipAux (appendOne M' K) U (fun _ => 1) D (appendOne B (B old))
    (appendOne B' (B old)) T aliasPolicy
  have hM : appendOne M' K ∘ skipAux = appendOne M K :=
    appendOne_comp_skipAux M S K
  rw [hM] at renamed
  exact laurent.comp (kernel.comp renamed)

/-- The two appended labels have distinct names, independent of the
sizes of the two colour carriers. -/
def spareShoreLabel {u : ℕ} (tag : Fin 2) : Fin (u + 1 + 1) :=
  if tag = 0 then Fin.castAdd 1 (Fin.last u) else Fin.last (u + 1)

/-- The spare shore label is given the appended shore policies. -/
theorem spareShoreLabel_policy {u : ℕ} (T : Fin u → Fin 2 → Prop) (tag : Fin 2) :
    AppendShorePolicies T (spareShoreLabel tag) tag := by
  fin_cases tag
  · change AppendShorePolicies T (spareShoreLabel 0) 0
    simp [spareShoreLabel, AppendShorePolicies]
  · change AppendShorePolicies T (spareShoreLabel 1) 1
    simp [spareShoreLabel, AppendShorePolicies]

/-- The padded left and right labels agree with the unpadded
amplitudes at every admissible endpoint colour. -/
theorem appendShoreTables_on_domains {K : Type} [Field K] {u : ℕ}
    (U : Fin u → Fin (l + r) → K) (a : Fin l → K) (b : Fin r → K)
    (tag : Fin 2) (c : Fin (l + r)) (hc : c ∈ crossDomains l r tag) :
    appendShoreTables U (leftShoreTable a) (rightShoreTable b) (spareShoreLabel tag) c =
      shoreGauge a b c := by
  revert hc
  fin_cases tag
  · change c ∈ crossDomains l r 0 → appendShoreTables U
      (leftShoreTable a) (rightShoreTable b) (spareShoreLabel 0) c = shoreGauge a b c
    simp only [spareShoreLabel, eq_self, ite_true, appendShoreTables, appendOne_old, appendOne_aux]
    refine Fin.addCases ?_ ?_ c
    · intro x _
      simp only [leftShoreTable, shoreGauge, Fin.addCases_left]
    · intro y h
      simp [crossDomains, Bipartite.domains] at h
  · change c ∈ crossDomains l r 1 → appendShoreTables U
      (leftShoreTable a) (rightShoreTable b) (spareShoreLabel 1) c = shoreGauge a b c
    simp only [spareShoreLabel, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      appendShoreTables, appendOne_aux]
    refine Fin.addCases ?_ ?_ c
    · intro x h
      simp [crossDomains, Bipartite.domains] at h
    · intro y _
      simp only [rightShoreTable, shoreGauge, Fin.addCases_right]

end SymPlGH.TwoSorted
