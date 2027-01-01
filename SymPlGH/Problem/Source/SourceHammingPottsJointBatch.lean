/-
Adapted from `planar-homomorphisms-lean/PlanarHom/HammingPottsToSource.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceLabelAliasBatch
public import PlanarHom.HammingPottsToSource

/-! The selected tensor becomes a new binary label in the retained
source language through fixed unary and binary label aliases. -/

@[expose] public section

noncomputable section
namespace PlanarHom.HammingPottsToSource
open Complexity Complexity.MixedCode FiniteLanguageAliases
open SymPlGH.Reduction.Exact
variable {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
variable {q bt ut dimension : ℕ}

/-- Costed embedding of a one-label tensor language into the full
companion language with an appended selected label. -/
def toJointTargetStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K)
    (B : Matrix (Fin q) (Fin q) K) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding
        (MixedCode.PlanarValid 1 0))
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding
        (MixedCode.PlanarValid (bt+1) ut))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => B)
          (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid (bt+1) ut} =>
        totalEvaluation (appendOne M B) U (fun _ => 1) g.val) := by
  let rb := binaryRelabelStructuredFiniteQuery basis
    (fun _ : Fin 1 => Fin.last bt) (appendOne M B) U (fun _ => 1)
  let ru := unaryRelabelStructuredFiniteQuery basis
    (fun u : Fin 0 => u.elim0) (fun _ : Fin 1 => B) U (fun _ => 1)
  have hM : (appendOne M B ∘ (fun _ : Fin 1 => Fin.last bt)) =
      (fun _ : Fin 1 => B) := by
    funext label
    simp [appendOne_aux]
  have hU : U ∘ (fun u : Fin 0 => u.elim0) =
      (fun u : Fin 0 => u.elim0) := by
    funext label
    exact label.elim0
  rw [hM] at rb
  rw [hU] at ru
  exact rb.comp ru

end PlanarHom.HammingPottsToSource
