module

public import SymPlGH.Problem.CrossNormalizedKernelFiniteQuery

/-!
# Finite families of normalized cross interactions

Each fixed kernel is appended using its own inverse amplitude
labels. The original interaction remains at its known position
through every stage of the finite reduction.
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

/-- Every binary label has the same cross-shore placement rule. -/
abbrev CrossBinaryPolicies (b : ℕ) : Fin b → Fin 2 → Fin 2 → Prop := fun _ => crossPolicy

theorem append_cross_policies (b : ℕ) :
    appendOne (CrossBinaryPolicies b) crossPolicy = CrossBinaryPolicies (b + 1) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    exact appendOne_old (CrossBinaryPolicies b) crossPolicy j
  · intro j
    exact Fin.addCases_right j

/-- Extend a fixed binary roster by its Ising kernels in parameter order. -/
def crossKernelFamily {K : Type} [Field K] {b : ℕ}
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) K)
    (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
    (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
    (β : Fin d → J → Multiplicative ℤ) :
    (n : ℕ) → (Fin n → J → Kˣ) → Fin (b + n) → Matrix (Fin (l + r)) (Fin (l + r)) K
  | 0, _ => M
  | n + 1, z =>
    appendOne (crossKernelFamily M eL eR β n (z ∘ Fin.castSucc))
      (symmetricBlock (crossIsingKernel eL eR β (z (Fin.last n))))

/-- The cross kernel family on old indices is the original family. -/
theorem crossKernelFamily_old {K : Type} [Field K] {b : ℕ}
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) K)
    (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
    (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
    (β : Fin d → J → Multiplicative ℤ)
    (n : ℕ) (z : Fin n → J → Kˣ) (i : Fin b) :
    crossKernelFamily M eL eR β n z (Fin.castAdd n i) = M i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (appendOne_old (crossKernelFamily M eL eR β n (z ∘ Fin.castSucc))
      (symmetricBlock (crossIsingKernel eL eR β (z (Fin.last n))))
      (Fin.castAdd n i)).trans (ih (z ∘ Fin.castSucc))

/-- On the auxiliary index `i`, the cross kernel family is the symmetric block of the cross Ising
    kernel at the torus point `z i`. -/
theorem crossKernelFamily_aux {K : Type} [Field K] {b : ℕ}
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) K)
    (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
    (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
    (β : Fin d → J → Multiplicative ℤ)
    (n : ℕ) (z : Fin n → J → Kˣ) (i : Fin n) :
    crossKernelFamily M eL eR β n z (Fin.natAdd b i) =
      symmetricBlock (crossIsingKernel eL eR β (z i)) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ ?_ i
    · exact appendOne_aux (crossKernelFamily M eL eR β n (z ∘ Fin.castSucc))
        (symmetricBlock (crossIsingKernel eL eR β (z (Fin.last n))))
    · intro j
      exact (appendOne_old (crossKernelFamily M eL eR β n (z ∘ Fin.castSucc))
        (symmetricBlock (crossIsingKernel eL eR β (z (Fin.last n))))
        (Fin.natAdd b j)).trans (ih (z ∘ Fin.castSucc) j)

/-- Adjoin a finite family of normalized kernels with all inverse
amplitudes named in the existing unary roster. -/
def crossKernelFamilyAppendStructuredFiniteQuery
    (P : Presentation l r) (hzero : ∀ x y, P.block x y ≠ 0) (data : CrossGeneratorData P J)
    (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
    (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
    (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ)
    (β : Fin d → J → Multiplicative ℤ)
    (chart : ∀ x y, data.exponent (crossEntryGroup P hzero x y) =
      α (eL x).1 * δ (eR y).1 *
      ∏ i : Fin d, if (eL x).2 i = (eR y).2 i then 1 else β i)
    {b u : ℕ} (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) P.field.K)
    (U : Fin u → Fin (l + r) → P.field.K) (T : Fin u → Fin 2 → Prop)
    (old : Fin b) (hOld : M old = P.symmetricBlockPresentation.interaction.table)
    (n : ℕ) (z : Fin n → J → P.field.Kˣ) (select : Fin n → Fin 2 → Fin u)
    (hT : ∀ i tag, T (select i tag) tag)
    (hU : ∀ i tag c, c ∈ crossDomains l r tag →
      U (select i tag) c = inverseLaurentShoreGauge eL eR α δ (z i) c) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (CrossBinaryPolicies (b + n)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (CrossBinaryPolicies b) T))
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (CrossBinaryPolicies (b + n)) T g} =>
        totalEvaluation (crossKernelFamily M eL eR β n z)
          (extendedUnaries U (crossDomains l r)) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph (CrossBinaryPolicies b) T g} =>
        totalEvaluation M (extendedUnaries U (crossDomains l r)) (fun _ => 1) g.val) := by
  induction n with
  | zero =>
    exact domainBinaryRelabelStructuredFiniteQuery P.field.planarHomBasis id
      M U (fun _ => 1) (crossDomains l r) (CrossBinaryPolicies b) (CrossBinaryPolicies b) T
      (fun _ _ _ h => h)
  | succ n ih =>
    let prev := crossKernelFamily M eL eR β n (z ∘ Fin.castSucc)
    have hPrev : prev (Fin.castAdd n old) = P.symmetricBlockPresentation.interaction.table :=
      (crossKernelFamily_old M eL eR β n (z ∘ Fin.castSucc) old).trans hOld
    have step := crossNormalizedKernelAppendStructuredFiniteQuery P hzero data eL eR α δ β chart
      prev U (CrossBinaryPolicies (b + n)) T (Fin.castAdd n old) (select (Fin.last n))
        (z (Fin.last n)) hPrev (hT (Fin.last n)) (hU (Fin.last n))
    change StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne (CrossBinaryPolicies (b + n)) crossPolicy) T))
      _ _ _ _ _ at step
    rw [append_cross_policies] at step
    exact (ih (z ∘ Fin.castSucc) (select ∘ Fin.castSucc)
      (fun i => hT i.castSucc) (fun i => hU i.castSucc)).comp step

end SymPlGH.TwoSorted
