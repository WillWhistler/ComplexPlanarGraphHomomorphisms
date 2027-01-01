module

public import SymPlGH.Problem.Paid.PaidGramSupportResources
public import SymPlGH.Problem.Source.SourceAppendedProductBatch
public import SymPlGH.Problem.Source.SourceActualTwinBatch
public import SymPlGH.Problem.Public.PublicMixedFiniteQuery
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent

/-!
# Public queries for a mixed label's squared modulus

A paid ordered mixed label may be Hermitian without being symmetric.
Its entrywise product with its transpose is symmetric, and its
products are read through the original label's product classes. The
result is an exact planar public query in the original coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.TwoSorted
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

/-- The symmetric squared-modulus presentation in the supplied field. -/
def hermitianModulusSquarePresentation {C : Type} {q : ℕ}
    (F : ExactFieldPresentation) (M : Matrix C C F.K) (e : Fin q ≃ C) :
    Presentation q where
  field := F
  interaction := {
    table i j := gramModulusSquare M (e i) (e j)
    symmetric i j := mul_comm (M (e i) (e j)) (M (e j) (e i)) }

/-- A Hermitian realisation makes the presented entries the actual
complex squared moduli of the placed mixed label. -/
theorem hermitianModulusSquarePresentation_read {C : Type} {q : ℕ}
    (F : ExactFieldPresentation) (M : Matrix C C F.K) (e : Fin q ≃ C)
    (hermitian : ∀ i j, F.complexEmbedding (M j i) = star (F.complexEmbedding (M i j)))
    (i j : Fin q) :
    F.complexEmbedding ((hermitianModulusSquarePresentation F M e).interaction.table i j) =
      ((‖F.complexEmbedding (M (e i) (e j))‖ ^ 2 : ℝ) : ℂ) := by
  change F.complexEmbedding (M (e i) (e j) * M (e j) (e i)) = _
  rw [map_mul, hermitian (e i) (e j)]
  simpa only [Complex.star_def, Complex.ofReal_pow] using
    Complex.mul_conj' (F.complexEmbedding (M (e i) (e j)))

/-- Selecting and renumbering one Hermitian mixed label and taking its
squared modulus produces a costed reduction for the literal public problem. -/
def hermitianModulusSquarePublicFiniteQuery
    {C : Type} [Fintype C] {q b hostColours : ℕ}
    (host : Presentation hostColours) (F : ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (selected : Fin b) (e : Fin q ≃ C)
    (hermitian : ∀ i j, F.complexEmbedding (M selected j i) =
      star (F.complexEmbedding (M selected i j)))
    (access : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid b 0))
      publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid b 0} =>
        totalEvaluation M (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val)
      (value host)) :
    PublicFiniteQuery (hermitianModulusSquarePresentation F (M selected) e) host := by
  classical
  let H : Matrix (Fin q) (Fin q) F.K := fun i j => M selected (e i) (e j)
  let N := gramModulusSquare H
  let U : Fin 0 → (Fin q → F.K) := fun u => u.elim0
  let one := fun _ : Fin 1 => H
  let selectOld := binaryRelabelStructuredFiniteQuery F.planarHomBasis
    (fun _ : Fin 1 => selected) M (fun u : Fin 0 => u.elim0) (fun _ => 1)
  let rename := PlanarHom.ActualTwins.reindexStructuredFiniteQuery F.planarHomBasis
    (M selected) (fun _ => 1) e
  let append := binaryAppendProductStructuredFiniteQuery F.planarHomBasis
    one U (fun _ => 1) N 0 (by
      intro i j zero
      change H i j = 0 at zero
      simp [N, gramModulusSquare, zero])
    (gramModulusSquare_hasProductMaps H F.complexEmbedding (fun i j => hermitian (e i) (e j)))
  let selectNew := binaryRelabelStructuredFiniteQuery F.planarHomBasis
    (fun _ : Fin 1 => Fin.last 1) (appendOne one N) U (fun _ => 1)
  have selectedTable : appendOne one N ∘ (fun _ : Fin 1 => Fin.last 1) =
      (fun _ : Fin 1 => N) := funext (fun _ => appendOne_aux _ _)
  have selectNew' : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 2 0))
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => N) U (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid 2 0} =>
        totalEvaluation (appendOne one N) U (fun _ => 1) g.val) := by
    simpa only [selectedTable] using selectNew
  let P := hermitianModulusSquarePresentation F (M selected) e
  exact access.comp (selectOld.comp (rename.comp (append.comp
    (selectNew'.comp (publicToOneLabelMixedFiniteQuery P)))))

end SymPlGH.GHStatement
