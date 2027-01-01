module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.FieldPresentationReductions
public import PlanarHom.FisherExpansionMachines

/-!
# Costed field transport for planar mixed queries

An unchanged planar graph is one query in either coefficient field.
The source's rational-coordinate machines compute the fixed embedding
and a linear retraction on its image. The retraction is used only on
answers known to lie in that image.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.FixedFieldEncodingTransport
open SymPlGH.Reduction.Exact

variable {C K L : Type} [Fintype C]
  [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
variable {d e bt ut : ℕ}

/-- Map every fixed matrix, unary and background weight into another
number field, converting the original-field answer by a physical
rational-coordinate program. -/
def fieldMapStructuredFiniteQuery
    (bK : Module.Basis (Fin d) ℚ K)
    (bL : Module.Basis (Fin e) ℚ L)
    (φ : K →ₐ[ℚ] L)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K) (w : C → K) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid bt ut))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid bt ut))
      (numberFieldEncoding bL).toFinEncoding
      (numberFieldEncoding bK).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation
          (fun label i j => φ (M label i j))
          (fun label i => φ (U label i)) (fun i => φ (w i)) g.val)
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation M U w g.val) := by
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding bL) (numberFieldEncoding bK)
    (PlanarValid bt ut) (PlanarValid bt ut)
    (totalEvaluation
      (fun label i j => φ (M label i j))
      (fun label i => φ (U label i)) (fun i => φ (w i)))
    (totalEvaluation M U w)
    (fun g => [g]) (fun _ answers => φ answers.sum)
  · exact PlanarHom.FisherCodeMachines.fp_singleton encoding
  · exact ((fp_snd encoding (numberFieldEncoding bK).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum bK)).comp
      (fp_fieldEmbedding bK bL φ)
  · intro g hg query hquery
    have he : query = g := List.mem_singleton.mp hquery
    subst query
    exact hg
  · intro g hg
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid M U w g hg.1,
      totalEvaluation_valid
        (fun label i j => φ (M label i j))
        (fun label i => φ (U label i)) (fun i => φ (w i)) g hg.1]
    simpa [AlgHom.toRingHom] using map_evaluate φ.toRingHom g hg.1 M U w

/-- Decode mapped-field answers back into the original fixed field.
The computed linear retraction is only applied to the true embedded
partition value. -/
def fieldDescentStructuredFiniteQuery
    (bK : Module.Basis (Fin d) ℚ K)
    (bL : Module.Basis (Fin e) ℚ L)
    (φ : K →ₐ[ℚ] L)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K) (w : C → K) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid bt ut))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid bt ut))
      (numberFieldEncoding bK).toFinEncoding
      (numberFieldEncoding bL).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation M U w g.val)
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation
          (fun label i j => φ (M label i j))
          (fun label i => φ (U label i)) (fun i => φ (w i)) g.val) := by
  let witness := exists_fp_leftInverse bK bL φ.toLinearMap φ.injective
  let inverse := Classical.choose witness
  have hinverse := (Classical.choose_spec witness).1
  have hfp := (Classical.choose_spec witness).2
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding bK) (numberFieldEncoding bL)
    (PlanarValid bt ut) (PlanarValid bt ut)
    (totalEvaluation M U w)
    (totalEvaluation
      (fun label i j => φ (M label i j))
      (fun label i => φ (U label i)) (fun i => φ (w i)))
    (fun g => [g]) (fun _ answers => inverse answers.sum)
  · exact PlanarHom.FisherCodeMachines.fp_singleton encoding
  · exact ((fp_snd encoding (numberFieldEncoding bL).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum bL)).comp hfp
  · intro g hg query hquery
    have he : query = g := List.mem_singleton.mp hquery
    subst query
    exact hg
  · intro g hg
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid M U w g hg.1,
      totalEvaluation_valid
        (fun label i j => φ (M label i j))
        (fun label i => φ (U label i)) (fun i => φ (w i)) g hg.1]
    have hmap : φ (g.evaluate hg.1 M U w) =
        g.evaluate hg.1
          (fun label i j => φ (M label i j))
          (fun label i => φ (U label i)) (fun i => φ (w i)) := by
      simpa [AlgHom.toRingHom] using map_evaluate φ.toRingHom g hg.1 M U w
    rw [← hmap]
    exact hinverse _

end PlanarHom.Complexity.MixedCode
