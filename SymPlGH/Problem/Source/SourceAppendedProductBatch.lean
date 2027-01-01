module

public import SymPlGH.Problem.Source.SourceUnaryProductBatch
public import SymPlGH.Problem.Source.SourceBinaryProductBatch
public import SymPlGH.Problem.Source.SourceLabelAliasBatch
public import PlanarHom.FiniteLanguageJointReductions

/-!
# Costed appended product interpolation

An interpolated label must coexist with every original label. The new
slot is first replaced by a duplicate of a selected old slot, then the
duplicate is relabeled back to that old slot. Both stages are certified
finite-query reductions, so their composition retains physical query
writers and exact field-answer recovery.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.Complexity
open PlanarHom.ProductCompatibility
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
variable {q dimension b u : ℕ}

/-- Append one unary constraint when its values are product-readable
from an existing unary label. All original labels remain available. -/
def unaryAppendProductStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K)
    (U : Fin u → Fin q → K) (w : Fin q → K)
    (N : Fin q → K) (old : Fin u)
    (hzero : ∀ i, U old i = 0 → N i = 0)
    (hproducts : HasProductMaps (U old) N) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid b (u + 1)))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid b u))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid b (u + 1)} =>
        totalEvaluation M (appendOne U N) w g.val)
      (fun g : {g : MixedCode // g.PlanarValid b u} =>
        totalEvaluation M U w g.val) := by
  let replaced := unaryProductStructuredFiniteQuery basis M
    (appendOne U (U old)) (appendOne U N) w (Fin.last u)
    (fun label h => appendOne_eq_of_ne_aux U N (U old) label h)
    (by simpa only [appendOne_aux] using hzero)
    (by simpa only [appendOne_aux] using hproducts)
  let aliased := unaryRelabelStructuredFiniteQuery basis
    (aliasAux old) M U w
  have hsource :
      StructuredFiniteQuery
        (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
          (PlanarValid b (u + 1)))
        (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
          (PlanarValid b u))
        (numberFieldEncoding basis).toFinEncoding
        (numberFieldEncoding basis).toFinEncoding
        (fun g : {g : MixedCode // g.PlanarValid b (u + 1)} =>
          totalEvaluation M (appendOne U (U old)) w g.val)
        (fun g : {g : MixedCode // g.PlanarValid b u} =>
          totalEvaluation M U w g.val) := by
    simpa only [comp_aliasAux] using aliased
  exact hsource.comp replaced

/-- Append one binary constraint when its edge products are readable
from an existing binary label, preserving every original label. -/
def binaryAppendProductStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K)
    (U : Fin u → Fin q → K) (w : Fin q → K)
    (N : Matrix (Fin q) (Fin q) K) (old : Fin b)
    (hzero : ∀ i j, M old i j = 0 → N i j = 0)
    (hproducts : HasProductMaps
      (fun p : Fin q × Fin q => M old p.1 p.2)
      (fun p : Fin q × Fin q => N p.1 p.2)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid (b + 1) u))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid b u))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid (b + 1) u} =>
        totalEvaluation (appendOne M N) U w g.val)
      (fun g : {g : MixedCode // g.PlanarValid b u} =>
        totalEvaluation M U w g.val) := by
  let replaced := binaryProductStructuredFiniteQuery basis
    (appendOne M (M old)) (appendOne M N) U w (Fin.last b)
    (fun label h => appendOne_eq_of_ne_aux M N (M old) label h)
    (by simpa only [appendOne_aux] using hzero)
    (by simpa only [appendOne_aux] using hproducts)
  let aliased := binaryRelabelStructuredFiniteQuery basis
    (aliasAux old) M U w
  have hsource :
      StructuredFiniteQuery
        (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
          (PlanarValid (b + 1) u))
        (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
          (PlanarValid b u))
        (numberFieldEncoding basis).toFinEncoding
        (numberFieldEncoding basis).toFinEncoding
        (fun g : {g : MixedCode // g.PlanarValid (b + 1) u} =>
          totalEvaluation (appendOne M (M old)) U w g.val)
        (fun g : {g : MixedCode // g.PlanarValid b u} =>
          totalEvaluation M U w g.val) := by
    simpa only [comp_aliasAux] using aliased
  exact hsource.comp replaced

end PlanarHom.Complexity.MixedCode
