/-
Extracted from `planar-homomorphisms-lean/PlanarHom/MixedEvaluationFieldMap.lean`, commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.MixedEvaluationSemantics
public import PlanarHom.PrescribedDomains

/-! Coefficient ring maps commute with raw mixed-language evaluation. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PlanarHom.Complexity.MixedCode
variable {C K L : Type} [Fintype C] [CommSemiring K] [CommSemiring L]
variable {binaryTypes unaryTypes : ℕ}

omit [Fintype C] in
@[simp] theorem map_binaryValue (φ : K →+* L) (vertices : ℕ)
    (M : Fin binaryTypes → Matrix C C K) (σ : Fin vertices → C) (e : ℕ × (ℕ × ℕ)) :
    φ (binaryValue vertices binaryTypes M σ e) =
      binaryValue vertices binaryTypes (fun l i j => φ (M l i j)) σ e := by
  unfold binaryValue
  split <;> simp

omit [Fintype C] in
@[simp] theorem map_unaryValue (φ : K →+* L) (vertices : ℕ)
    (U : Fin unaryTypes → C → K) (σ : Fin vertices → C) (e : ℕ × ℕ) :
    φ (unaryValue vertices unaryTypes U σ e) =
      unaryValue vertices unaryTypes (fun l i => φ (U l i)) σ e := by
  unfold unaryValue
  split <;> simp

/-- Exact transport of the original weighted mixed partition function through a
ring homomorphism. Loops, multiplicity, zeros, unaries and isolates remain in place. -/
theorem map_evaluate (φ : K →+* L) (g : MixedCode) (hg : g.Valid binaryTypes unaryTypes)
    (M : Fin binaryTypes → Matrix C C K) (U : Fin unaryTypes → C → K) (w : C → K) :
    φ (g.evaluate hg M U w) =
      g.evaluate hg (fun l i j => φ (M l i j)) (fun l i => φ (U l i)) (fun i => φ (w i)) := by
  simp only [evaluate, map_sum, map_mul, map_prod, map_list_prod, List.map_map,
    Function.comp_def, map_binaryValue, map_unaryValue]

end PlanarHom.Complexity.MixedCode

namespace PlanarHom.PrescribedDomains
open Complexity Complexity.MixedCode
attribute [local instance] Classical.propDecidable

variable {C K L : Type} [CommSemiring K] [CommSemiring L]
variable {binaryTypes unaryTypes domainTypes : ℕ}

/-- Intrinsic domain indicators are unchanged by a coefficient map. -/
@[simp] theorem map_indicator (φ : K →+* L) (D : Set C) (c : C) :
    φ (indicator (R := K) D c) = indicator (R := L) D c := by
  by_cases h : c ∈ D <;> simp [indicator, h]

/-- Coefficient maps commute with evaluation restricted by vertex domains. -/
theorem map_evaluateRestricted [Fintype C] (φ : K →+* L) (g : MixedCode)
    (hg : g.Valid binaryTypes unaryTypes)
    (M : Fin binaryTypes → Matrix C C K) (U : Fin unaryTypes → C → K) (w : C → K)
    (D : Fin domainTypes → Set C) (δ : Fin g.vertices → Fin domainTypes) :
    φ (evaluateRestricted g hg M U w D δ) =
      evaluateRestricted g hg (fun l i j => φ (M l i j)) (fun l i => φ (U l i))
        (fun i => φ (w i)) D δ := by
  unfold evaluateRestricted
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  split <;> simp only [map_mul, map_prod, map_list_prod, List.map_map,
    Function.comp_def, map_binaryValue, map_unaryValue, map_zero]

/-- Reserved unary indicators retain their prescribed-domain meaning under
coefficient maps. -/
theorem map_extendedUnaries (φ : K →+* L) (U : Fin unaryTypes → C → K)
    (D : Fin domainTypes → Set C) :
    (fun l c => φ (extendedUnaries U D l c)) =
      extendedUnaries (fun l c => φ (U l c)) D := by
  funext l c
  refine Fin.addCases ?_ ?_ l
  · intro i
    simp [extendedUnaries]
  · intro i
    by_cases h : c ∈ D i <;> simp [extendedUnaries, indicator, h]

end PlanarHom.PrescribedDomains
