module

public import SymPlGH.Problem.Marked.MarkedBodyValue
public import SymPlGH.Problem.Marked.MarkedChordInterpolation
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleResiduePalette
public import PlanarHom.EdgeGadgetNetworkReduction

/-!
# Fixed-template payment for marked interpolation samples

A single finite template bank is applied once per occurrence in the
sample record. A stable partition gathers the ordinary mark rows before
the appended shore tags. The certificate states that the resulting
graph has the original marked residue language.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.EdgeSubstitution PlanarHom.FixedGadgetNetwork
open PlanarHom.TypedBipartiteContext (crossPolicy)
open PlanarHom.FixedRealRootRestrictions.Bipartite (domains)
open PlanarHom.RadialPotts.Numeric (fp_lt)
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {l r : ℕ}

private abbrev fields (P : Presentation l r) := P.leftFields.length + P.rightFields.length

/-- Repartition ordinary marks and reserved labels stably. The graph's
ordered incidence list is copied unchanged. -/
def normalizeMarkedBody (ordinary : ℕ) (g : MixedCode) : MixedCode :=
  { g with unaries :=
    g.unaries.filter (fun row => decide (row.2 < ordinary)) ++
    g.unaries.filter (fun row => !(decide (row.2 < ordinary))) }

/-- Normalizing a marked body is polynomial-time computable. -/
theorem fp_normalizeMarkedBody (ordinary : ℕ) :
    FP encoding encoding (normalizeMarkedBody ordinary) := by
  let N := BitEncoding.nat
  let Entry := N.prod N
  have test : FP Entry BitEncoding.bool (fun p : ℕ × ℕ => decide (p.2 < ordinary)) :=
    fp_lt (fp_snd N N) (fp_const Entry N ordinary)
  have positive := fp_unaries.comp (PlanarHom.ListFilterMachines.fp_filter Entry _ test)
  have negative := fp_unaries.comp (PlanarHom.ListFilterMachines.fp_filter Entry _
    (test.comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.bool not)))
  have rows := (positive.pair negative).comp (PlanarHom.ListMutationMachines.fp_append Entry)
  exact (fp_vertices.pair (fp_edges.pair rows)).transportOutput (fun _ => rfl)

private theorem filtered_product {A K : Type} [CommMonoid K] (rows : List A)
    (select : A → Bool) (value : A → K) :
    (((rows.filter select ++ rows.filter (fun a => !(select a))).map value)).prod =
      (rows.map value).prod := by
  simp only [List.map_append, List.prod_append]
  induction rows with
  | nil => simp
  | cons a rows ih =>
    cases hit : select a <;>
      simp [hit, ← ih, mul_assoc, mul_left_comm]

/-- Normalizing a marked body does not change its evaluation. -/
theorem normalizeMarkedBody_evaluate {K C : Type} [Fintype C] [CommSemiring K]
    {b u : ℕ} (g : MixedCode) (ordinary : ℕ)
    (valid : g.Valid b u) (validNorm : (normalizeMarkedBody ordinary g).Valid b u)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K) :
    (normalizeMarkedBody ordinary g).evaluate validNorm M U (fun _ => 1) =
      g.evaluate valid M U (fun _ => 1) := by
  unfold evaluate
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  exact filtered_product _ _ _

abbrev U_markedSubstitutionSample (P : Presentation l r) :=
  extendedUnaries P.fieldUnary (domains colourSide)

abbrev M_markedSubstitutionSample (P : Presentation l r) : Fin 1 → Matrix (Fin (l+r)) (Fin (l+r)) P.field.K :=
  fun _ => Matrix.of (symmetricBlock P.block)

private abbrev fieldBits (P : Presentation l r) :=
  (numberFieldEncoding P.field.planarHomBasis).toFinEncoding

end SymPlGH.TwoSorted
