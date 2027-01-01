module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import SymPlGH.Problem.Source.SourceFieldBatch
public import PlanarHom.FieldPresentationReductions
public import PlanarHom.PrescribedDomainQueryPromises
public import PlanarHom.FisherExpansionMachines

/-!
# Exact field transport for prescribed-domain GH languages

The unchanged encoded graph remains in the same typed domain and policy
promise. Source-paid programs map answers into a larger field and retract
true embedded answers to the original field.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.FixedFieldEncodingTransport
open PlanarHom.PrescribedDomains
open SymPlGH.Reduction.Exact
variable {C K L : Type} [Fintype C]
  [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
variable {d e bt ut dt : ℕ}

/-- A prescribed-domain evaluation in the generated field reduces to the
same typed graph evaluated in a supplied overfield, with exact bit costs. -/
def domainFieldDescentStructuredFiniteQuery
    (bK : Module.Basis (Fin d) ℚ K)
    (bL : Module.Basis (Fin e) ℚ L)
    (φ : K →ₐ[ℚ] L)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K) (w : C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding bK).toFinEncoding
      (numberFieldEncoding bL).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) w g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation
          (fun l i j => φ (M l i j))
          (extendedUnaries (fun l i => φ (U l i)) D)
          (fun i => φ (w i)) g.val) := by
  let witness := exists_fp_leftInverse bK bL φ.toLinearMap φ.injective
  let inverse := Classical.choose witness
  have hinverse := (Classical.choose_spec witness).1
  have hfp := (Classical.choose_spec witness).2
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding bK) (numberFieldEncoding bL)
    (EncodedGraph B T) (EncodedGraph B T)
    (totalEvaluation M (extendedUnaries U D) w)
    (totalEvaluation
      (fun l i j => φ (M l i j))
      (extendedUnaries (fun l i => φ (U l i)) D)
      (fun i => φ (w i)))
    (fun g => [g]) (fun _ answers => inverse answers.sum)
  · exact PlanarHom.FisherCodeMachines.fp_singleton encoding
  · exact ((fp_snd encoding (numberFieldEncoding bL).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum bL)).comp hfp
  · intro g hg query hquery
    have he : query = g := List.mem_singleton.mp hquery
    subst query
    exact hg
  · intro g hg
    have hv := (hg.planarValid B T).1
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid M (extendedUnaries U D) w g hv,
      totalEvaluation_valid
        (fun l i j => φ (M l i j))
        (extendedUnaries (fun l i => φ (U l i)) D)
        (fun i => φ (w i)) g hv]
    have hmap : φ (g.evaluate hv M (extendedUnaries U D) w) =
        g.evaluate hv (fun l i j => φ (M l i j))
          (extendedUnaries (fun l i => φ (U l i)) D)
          (fun i => φ (w i)) := by
      have hext : (fun l i => φ.toRingHom (extendedUnaries U D l i)) =
          extendedUnaries (fun l i => φ.toRingHom (U l i)) D :=
        map_extendedUnaries φ.toRingHom U D
      have h := map_evaluate φ.toRingHom g hv M (extendedUnaries U D) w
      rw [hext] at h
      simpa [AlgHom.toRingHom] using h
    rw [← hmap]
    exact hinverse _
/-- Evaluate a typed language in its original field using a physical
embedding of the answer into the supplied larger field. -/
def domainFieldMapStructuredFiniteQuery
    (bK : Module.Basis (Fin d) ℚ K)
    (bL : Module.Basis (Fin e) ℚ L)
    (φ : K →ₐ[ℚ] L)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K) (w : C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding bL).toFinEncoding
      (numberFieldEncoding bK).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation
          (fun l i j => φ (M l i j))
          (extendedUnaries (fun l i => φ (U l i)) D)
          (fun i => φ (w i)) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) w g.val) := by
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding bL) (numberFieldEncoding bK)
    (EncodedGraph B T) (EncodedGraph B T)
    (totalEvaluation
      (fun l i j => φ (M l i j))
      (extendedUnaries (fun l i => φ (U l i)) D)
      (fun i => φ (w i)))
    (totalEvaluation M (extendedUnaries U D) w)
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
    have hv := (hg.planarValid B T).1
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid M (extendedUnaries U D) w g hv,
      totalEvaluation_valid
        (fun l i j => φ (M l i j))
        (extendedUnaries (fun l i => φ (U l i)) D)
        (fun i => φ (w i)) g hv]
    have hext : (fun l i => φ.toRingHom (extendedUnaries U D l i)) =
        extendedUnaries (fun l i => φ.toRingHom (U l i)) D :=
      map_extendedUnaries φ.toRingHom U D
    have h := map_evaluate φ.toRingHom g hv M (extendedUnaries U D) w
    rw [hext] at h
    simpa [AlgHom.toRingHom] using h

end PlanarHom.Complexity.MixedCode
