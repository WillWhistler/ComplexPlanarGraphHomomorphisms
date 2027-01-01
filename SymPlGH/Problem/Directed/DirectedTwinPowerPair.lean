module

public import SymPlGH.Problem.Directed.DirectedTwinPathFiniteQuery

/-!
# Two paid directed powers from a cross and its copy mask

Two fixed bundles can be adjoined jointly. Any power uses a positive
number of copy occurrences chosen to complete the supplied phase
period.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

variable {d l r : ℕ} {Y K : Type} [Fintype Y] [Field K] [Algebra ℚ K]

/-- Pay both directed powers in the same original typed context. -/
def directedTwinCrossPowerPairAppendStructuredFiniteQuery
    (site : Fin l → Cube d) (right : Fin r ≃ Cube d × Y)
    (a : Fin l → K) (c : Fin r → K) (Ψ V : Cube d → Cube d → K)
    {b u dimension : ℕ} (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) K)
    (U : Fin u → Fin (l + r) → K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (source copy : Fin b)
    (hSource : M source = torsionTwinCrossTable site right a c Ψ V)
    (hCopy : M copy = torsionTwinCopyTable site right a c Ψ)
    (sourcePolicy : B source 0 1) (copyPolicy : B copy 1 0)
    (period m n : ℕ) (periodPositive : 0 < period)
    (leftPhase : ∀ x, a x ^ period = 1) (rightPhase : ∀ z, c z ^ period = 1)
    (diagonalPhase : ∀ s, Ψ s s ^ period = 1) :
    let row (x y : Fin 2) := x = 0 ∧ y = 0
    let B₂ := appendOne (appendOne B row) row
    let F k := directedTwinCrossTable (r := r) (Y := Y) site a Ψ V k
    let M₂ := appendOne (appendOne M (F m)) (F n)
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B₂ T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B₂ T g} =>
        totalEvaluation M₂ (extendedUnaries U (crossDomains l r)) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U (crossDomains l r)) (fun _ => 1) g.val) := by
  let row (x y : Fin 2) := x = 0 ∧ y = 0
  let F k := directedTwinCrossTable (r := r) (Y := Y) site a Ψ V k
  let M₁ := appendOne M (F m)
  let B₁ := appendOne B row
  have copies (k : ℕ) : 0 < period * (k + 1) - k := by
    have h := Nat.mul_le_mul_right (k + 1) periodPositive
    omega
  have divides (k : ℕ) : period ∣ k + (period * (k + 1) - k) := by
    have h := copies k
    rw [show k + (period * (k + 1) - k) = period * (k + 1) by omega]
    exact dvd_mul_right _ _
  let first := directedTwinCrossAppendStructuredFiniteQuery site right a c Ψ V basis
    M U B T source copy hSource hCopy sourcePolicy copyPolicy
    (copies m) (divides m) leftPhase rightPhase diagonalPhase
  let second := directedTwinCrossAppendStructuredFiniteQuery site right a c Ψ V basis
    M₁ U B₁ T (source.castAdd 1) (copy.castAdd 1)
    (by simpa only [M₁, appendOne_old] using hSource)
    (by simpa only [M₁, appendOne_old] using hCopy)
    (by simpa only [B₁, appendOne_old] using sourcePolicy)
    (by simpa only [B₁, appendOne_old] using copyPolicy)
    (copies n) (divides n) leftPhase rightPhase diagonalPhase
  exact first.comp second

end SymPlGH.TwoSorted
