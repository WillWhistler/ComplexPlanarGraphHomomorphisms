module

public import SymPlGH.Hardness.Sorted.HolantInterpolationAccess
public import SymPlGH.Hardness.Sorted.HolantTiedPoint

/-!
# Product interpolation on plane Holant codes

Lemma 21.2 at the level of plane Holant codes: `HolantProductInterpolation`
holds. The costed query of `HolantInterpolationAccess` answers every plane
code over the palette extended by `N` from plane codes over the palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.HolantLadder

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open PlanarHom.ProductCompatibility PlanarHom.ExponentProductTables
open PlanarHom.ProductInterpolationPreparationMachines
open scoped BigOperators Classical

variable {d : ℕ} (P : Presentation d) (B N : Fin d → Fin d → P.K)

/-- **The recovery identity**: the Lagrange recovery over the classes of
products, applied to the query values, is the value of the code. -/
theorem interpolation_correct (L : LadderData P.palette B) (zero : ∀ x y, B x y = 0 → N x y = 0)
    (products : HasProductMaps (fun p : Fin d × Fin d => B p.1 p.2) (fun p => N p.1 p.2))
    (input : PlaneInput (appended P N)) :
    interpolationRecover P B N (input, (interpolationQueries P B N L input).map (planarHolantTarget P)) =
      planarHolantTarget (appended P N) input := by
  let m := (markedRows P.palette input.val).length
  have values : (interpolationQueries P B N L input).map (planarHolantTarget P) =
      List.ofFn (fun h : Fin (classCount P B N input) => ∑ σ, restWeight P.palette input.val σ *
        ((markedWord P.palette input.val σ).map (pairTable B)).prod ^ (h.val + 1)) := by
    unfold interpolationQueries
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext h
    have v := oneQuery_value P B N L input (List.replicate h.val ())
    rw [List.length_replicate] at v
    rw [Function.comp_apply]
    exact v
  unfold interpolationRecover
  rw [values]
  change PlanarHom.LagrangeRecoveryMachines.recover (pairTable B)
    (PlanarHom.LagrangeRecoveryListSemantics.computedInput (pairTable B) (pairTable N) m
      (List.ofFn _)) = holant (P.palette.extend [binaryOfColours N] []) input.val
  refine (PlanarHom.LagrangeRecoveryListSemantics.recover_computed_table (pairTable B) (pairTable N) m
    (fun h => ∑ σ, restWeight P.palette input.val σ *
      ((markedWord P.palette input.val σ).map (pairTable B)).prod ^ (h.val + 1))).trans ?_
  have compatible : Compatible (pairTable B) (pairTable N) :=
    (compatible_of_hasProductMaps _ _ products).comp finProdFinEquiv.symm
  rw [evaluateReplacement_words (pairTable B) (pairTable N) compatible
    (fun i hz => zero _ _ hz) m (markedWord P.palette input.val)
    (markedWord_length P.palette input.val N input.property.1) (restWeight P.palette input.val)]
  rw [holant_extend_binary P.palette input.val N input.property.1]

/-- **The costed product interpolation query.** -/
def interpolationQuery (L : LadderData P.palette B) (zero : ∀ x y, B x y = 0 → N x y = 0)
    (products : HasProductMaps (fun p : Fin d × Fin d => B p.1 p.2) (fun p => N p.1 p.2)) :
    StructuredFiniteQuery (planeInputBitEncoding (appended P N)) (planeInputBitEncoding P)
      (valueBitEncoding (appended P N)) (valueBitEncoding P)
      (planarHolantTarget (appended P N)) (planarHolantTarget P) where
  queries := interpolationQueries P B N L
  recover input answers := interpolationRecover P B N (input, answers)
  correct := interpolation_correct P B N L zero products
  queryProgram := interpolationQueryProgram P B N L
  recoveryProgram := interpolationRecoverProgram P B N
  queryProgram_run := interpolationQueryProgram_run P B N L
  recoveryProgram_run _ := rfl

/-- **Product interpolation on plane Holant codes** (for Theorem 37.6). -/
theorem holantProductInterpolation : HolantProductInterpolation := by
  intro h d host F pal B N hB eq id zero products access
  obtain ⟨L⟩ := nonempty_ladderData pal B hB eq id
  obtain ⟨query⟩ := access
  exact ⟨query.comp (interpolationQuery (exactPresentation F pal) B N L zero products)⟩

end SymPlGH.Hardness.Sorted.HolantLadder

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.TwoSorted SymPlGH.IsingProbes SymPlGH.MixedTriangles PlanarHom.Complexity.MixedCode
open PlanarHom.Boolean (Cube)

end SymPlGH.Hardness.Sorted.Cycles
