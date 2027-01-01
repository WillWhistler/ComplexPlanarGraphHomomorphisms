module

public import SymPlGH.Problem.Mixed.MixedPowerDiamondChord
public import SymPlGH.Problem.Marked.MarkedBinaryPower

/-!
# The fielded chord retains its exact pinned coefficients

In strip coordinates the two pins are fixed before summing the
private assignments. The same oriented field weights can therefore
be used at the diamond's two internal centres.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag_finSumFinEquiv)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin 2 → Bool} (G : ResidueBoundaryGadget R word)

/-- The mark weight at a literal strip vertex, including the
original support condition on its colour. -/
def stripMarkedWeight (v : Bool ⊕ G.StripPrivate) (x : Fin l ⊕ Fin r) : P.field.K :=
  if shoreSide x = G.stripSide v then
    Sum.elim (gradedProductTable P.leftFields (G.stripLeftRows v))
      (gradedProductTable P.rightFields (G.stripRightRows v)) x else 0

/-- The original chord with both pins fixed, in its strip order. -/
def stripMarkedCoefficient (u v : Fin l ⊕ Fin r) : P.field.K :=
  ∑ η : G.StripPrivate → Fin l ⊕ Fin r,
    (∏ j, G.stripMarkedWeight j (extend u v η j)) *
      ∏ e, symmetricShoreTable P.block (extend u v η (G.stripGraph.src e))
        (extend u v η (G.stripGraph.dst e))

/-- Reindexing the literal marks and occurrences to the strip
leaves its pinned coefficient over the original field intact. -/
theorem stripMarkedCoefficient_eq_tensor (u v : Fin l ⊕ Fin r) :
    G.stripMarkedCoefficient u v = G.tensor ![u,v] := by
  let pins : Fin 2 → Fin l ⊕ Fin r := ![u,v]
  let kernel : Matrix (Fin (l+r)) (Fin (l+r)) P.field.K := symmetricBlock P.block
  have read := G.occurrenceSum_eq_tensor pins
  rw [weightedPinnedGraphValue_reindex G.stripIncidence.symm] at read
  let W (j : Bool ⊕ G.StripPrivate) (x : Fin (l+r)) := G.stripMarkedWeight j (finSumFinEquiv.symm x)
  have weight : (fun v => sideSupportedWeight (shoreSide v) (mergeShoreWeights
      (fun a => gradedProductTable P.leftFields (G.input.leftMarks a))
      (fun b => gradedProductTable P.rightFields (G.input.rightMarks b)) v)) ∘
      G.stripIncidence.symm.vertex.symm = W := by
    funext j x
    obtain ⟨c,rfl⟩ := finSumFinEquiv.surjective x
    rcases atVertex : G.stripVertex j with a | a <;> rcases c with c | c
    all_goals
      change sideSupportedWeight (shoreSide (G.stripVertex j)) (mergeShoreWeights
        (fun a => gradedProductTable P.leftFields (G.input.leftMarks a))
        (fun b => gradedProductTable P.rightFields (G.input.rightMarks b)) (G.stripVertex j)) _ = _
      simp only [W,stripMarkedWeight,stripSide,sideSupportedWeight,stripLeftRows,stripRightRows,atVertex,
        mergeShoreWeights,Equiv.symm_apply_apply,shoreSide,boolShoreTag,nativeColourTag_finSumFinEquiv,
        Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,Fin.zero_ne_one,
        show (1 : Fin 2) ≠ 0 from Ne.symm Fin.zero_ne_one,ite_false,ite_true]
    all_goals simp
  have ports : G.stripIncidence.symm.vertex ∘ G.ports = binaryStripPorts _ := by
    funext i
    change G.stripVertex.symm (G.ports i) = binaryStripPorts _ i
    rw [← G.stripVertex_port i, Equiv.symm_apply_apply]
  first | rw [weight,ports] at read | (rw [weight] at read; dsimp only at read; rw [ports] at read)
  let split := finTwoEquiv.symm.sumCongr (Equiv.refl G.StripPrivate)
  change weightedPinnedGraphValue G.stripGraph kernel W (binaryStripPorts _) (finSumFinEquiv ∘ pins) = _ at read
  rw [weightedPinnedGraphValue_reindex (G.stripGraph.reindexEquiv split (Equiv.refl _))] at read
  have newPorts : split ∘ binaryStripPorts G.StripPrivate = Sum.inl :=
    funext fun i => congrArg Sum.inl (finTwoEquiv.symm_apply_apply i)
  change weightedPinnedGraphValue (G.stripGraph.reindex split (Equiv.refl _)) kernel
    (W ∘ split.symm) (split ∘ binaryStripPorts G.StripPrivate) (finSumFinEquiv ∘ pins) = _ at read
  rw [newPorts,weightedPinnedGraphValue_inl] at read
  refine Eq.trans ?_ read
  unfold stripMarkedCoefficient
  refine Finset.sum_equiv ((Equiv.refl G.StripPrivate).arrowCongr finSumFinEquiv) (fun _ => by simp) ?_
  intro η _
  let α := Sum.elim (finSumFinEquiv ∘ pins) (((Equiv.refl G.StripPrivate).arrowCongr finSumFinEquiv) η)
  have point (j : Bool ⊕ G.StripPrivate) : α (split j) = finSumFinEquiv (extend u v η j) := by
    rcases j with b | j
    · cases b <;> rfl
    · rfl
  have kernelRead (a b : Fin l ⊕ Fin r) :
      kernel (finSumFinEquiv a) (finSumFinEquiv b) = symmetricShoreTable P.block a b := by
    cases a <;> cases b <;> simp [kernel,symmetricShoreTable,forwardShoreTable]
  congr 1
  · refine Finset.prod_equiv split (fun _ => by simp) ?_
    intro j _
    change _ = W (split.symm (split j)) (α (split j))
    rw [Equiv.symm_apply_apply,point]
    simp [W]
  · apply Finset.prod_congr rfl
    intro e _
    change _ = kernel (α (split (G.stripGraph.src e))) (α (split (G.stripGraph.dst e)))
    first | rw [point,point,kernelRead] | (rw [point]; dsimp only; rw [point, kernelRead])

end SymPlGH.TwoSorted.ResidueBoundaryGadget
