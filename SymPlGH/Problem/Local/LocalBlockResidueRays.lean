module

public import SymPlGH.Problem.Local.LocalBlockClosedComponents
public import SymPlGH.Problem.Native.NativePowerRays
public import SymPlGH.Problem.TwoSorted.TwoSortedPhysicalBoundary
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedDegrees
public import PlanarHom.RegularBipartiteMultiGraphMatching

/-!
# Native residue rays of the same local block

The two typed shores share the local colour table. The pinned
sum keeps the actual ordered boundary and extends by zero at
an incorrectly typed pin. Both internal degree laws are literal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH PlanarHom PlanarHom.MultiGraph SymPlGH
open PlanarCounting.Statement (ExactFieldPresentation toPlanarHomGraph)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (shoredAssignment weight_of_pinProducts)
open scoped Classical BigOperators

variable (F : ExactFieldPresentation) {q n : ℕ} (M : Fin q → Fin q → F.K)
    (degree : ℕ) (positive : 0 < degree) {word : Fin n → Bool}

local notation "Palette" => unmarkedResiduePalette F M degree degree positive positive

def localBlockTypedRead (word : Fin n → Bool) :
    ((Fin n → Fin q) → F.K) →ₗ[F.K] ((Fin n → Fin q ⊕ Fin q) → F.K) where
  toFun f p := if ∀ i, shoreSide (p i) = word i then f (Sum.elim id id ∘ p) else 0
  map_add' f g := by
    funext p
    by_cases typed : ∀ i, shoreSide (p i) = word i <;> simp [typed]
  map_smul' a f := by
    funext p
    by_cases typed : ∀ i, shoreSide (p i) = word i <;> simp [typed]

set_option Elab.async false in
/-- On the native palette, the original unmarked numbered graph
is an ordered local block graph with exactly its old pins. -/
theorem ResidueBoundaryGadget.exists_localBlockTensor_samePins
    (G : ResidueBoundaryGadget Palette word) :
    ∃ f ∈ localBlockTensors M degree word,
      G.tensor = localBlockTypedRead F word f := by
  let graph := G.input.graph
  let g := graph.val
  let valid := Classical.choose graph.property
  let numbered := toPlanarHomGraph (g.toGraph valid)
  let ports := G.ports
  let changeNames := orderedPortVertexEquiv ports
  let N := graphWithOrderedPorts graph ports
  let rename := numbered.reindexEquiv changeNames.symm (Equiv.refl _)
  let side := orderedGraphShore graph ports
  let f (p : Fin n → Fin q) := weightedPinnedGraphValue N M (fun _ _ => 1) Sum.inl p
  obtain ⟨drawing⟩ := exists_graphWithOrderedPorts_drawing graph ports G.ordered
  refine ⟨f,?_,?_⟩
  · refine ⟨_,_,inferInstance,inferInstance,N,⟨⟨drawing.drawing,
      fun v => ?_,drawing.privateCurves,drawing.boundaryAxis,drawing.boundaryOrder⟩⟩,
      side,G.typed,orderedGraphShore_source graph ports,orderedGraphShore_target graph ports,?_,rfl⟩
    · rcases v with i | v
      · exact (drawing.boundaryAxis i).ge
      · exact (drawing.privateVertices v).le
    · intro v
      rw [← selectedDegree_univ_eq_degree,graphWithOrderedPorts_degree]
      rcases h : v.val with i | j
      · have off : Sum.inl i ∉ Set.range ports := h ▸ v.property
        have admissible := G.legal.1 i off
        rw [unmarked_leftMarks_nil F M, List.map_nil, List.sum_nil, Nat.zero_mod] at admissible
        change 0 = g.leftDegree i % degree at admissible
        have div := Nat.dvd_of_mod_eq_zero admissible.symm
        simpa only [orderedPortVertexEquiv_inr,h,TwinPhaseCompletionData.boundaryVertexDegree,Sum.elim_inl] using div
      · have off : Sum.inr j ∉ Set.range ports := h ▸ v.property
        have admissible := G.legal.2 j off
        rw [unmarked_rightMarks_nil F M, List.map_nil, List.sum_nil, Nat.zero_mod] at admissible
        change 0 = g.rightDegree j % degree at admissible
        have div := Nat.dvd_of_mod_eq_zero admissible.symm
        simpa only [orderedPortVertexEquiv_inr,h,TwinPhaseCompletionData.boundaryVertexDegree,Sum.elim_inr] using div
  · funext pins
    change G.tensor pins = if ∀ i, shoreSide (pins i) = word i then f (Sum.elim id id ∘ pins) else 0
    by_cases correct : ∀ i, shoreSide (pins i) = word i
    · let forgotten := Sum.elim id id ∘ pins
      have fits (i : Fin n) : shoreSide (pins i) = shoreSide (ports i) :=
        (correct i).trans (G.typed i).symm
      have orderPorts : rename.vertex ∘ ports = Sum.inl := by
        funext i
        exact changeNames.symm_apply_apply (.inl i)
      have renameValue := weightedPinnedGraphValue_reindex rename M (fun _ _ => 1) ports forgotten
      change weightedPinnedGraphValue numbered M (fun _ _ => 1) ports forgotten =
        weightedPinnedGraphValue N M (fun _ _ => 1) (rename.vertex ∘ ports) forgotten at renameValue
      rw [orderPorts] at renameValue
      rw [ite_eq_left correct,← show weightedPinnedGraphValue numbered M (fun _ _ => 1) ports forgotten =
        f forgotten from renameValue]
      rw [G.tensor_eq_weightedRead,weightedRead,ite_eq_left correct]
      simp only [unmarked_leftMarks_nil,unmarked_rightMarks_nil,gradedProductTable_apply,
        List.map_nil,List.prod_nil,one_mul]
      unfold GraphCode.weightedBaseValue weightedPinnedGraphValue
      simp only [Finset.prod_const_one,mul_one]
      let cost (a : (Fin g.leftVertices → Fin q) × (Fin g.rightVertices → Fin q)) : F.K :=
        (∏ e : Fin g.edges.length, M (a.1 ⟨(g.edges.get e).1,(valid e).1⟩)
          (a.2 ⟨(g.edges.get e).2,(valid e).2⟩)) *
        (∏ v, pinIndicator (boundaryLeftPin ports pins v) (a.1 v)) *
        (∏ v, pinIndicator (boundaryRightPin ports pins v) (a.2 v))
      change (∑ a, ∑ b, cost (a,b)) = _
      rw [← Fintype.sum_prod_type cost]
      let name := (Equiv.sumArrowEquivProdArrow (Fin g.leftVertices) (Fin g.rightVertices) (Fin q)).symm
      let : DecidableEq (Fin g.leftVertices ⊕ Fin g.rightVertices) := fun a b => Classical.propDecidable (a = b)
      apply Fintype.sum_equiv name
      intro a
      have matchPin (i : Fin n) : shoredAssignment a (ports i) = pins i ↔
          name a (ports i) = forgotten i := by
        have typed := fits i
        rcases d : ports i with v | v <;> rcases c : pins i with x | x <;>
          simp [name,forgotten,shoredAssignment,d,c,shoreSide,Equiv.sumArrowEquivProdArrow] at typed ⊢
      dsimp only [cost]
      rw [mul_assoc,weight_of_pinProducts ports pins fits,mul_comm]
      apply congrArg₂ (· * ·)
      · apply Finset.prod_congr rfl
        intro i _
        by_cases same : shoredAssignment a (ports i) = pins i
        · simp only [ite_eq_left same,ite_eq_left ((matchPin i).mp same)]
        · simp only [ite_eq_right same,ite_eq_right (fun h => same ((matchPin i).mpr h))]
      · exact Finset.prod_congr rfl (fun _ _ => rfl)
    · first | rw [ResidueBoundaryGadget.tensor,ite_eq_right correct,ite_eq_right correct] | (rw [ResidueBoundaryGadget.tensor]; dsimp only; rw [ite_eq_right correct, ite_eq_right correct])
      rfl

/-- The complete local ray frame for one matrix at its actual
index is a finite raw type frame for its native field-free palette. -/
theorem finite_unmarkedResidueRays_of_finite_localBlockRays
    (finite : (projectiveRay F.K '' localBlockTensors M degree word).Finite) :
    (ResidueBoundaryGadget.rays Palette word).Finite := by
  let read := localBlockTypedRead (q := q) F word
  apply (finite_projectiveRay_image F.K read _ finite).subset
  rintro _ ⟨G,_,rfl⟩
  obtain ⟨f,member,exactRead⟩ := G.exists_localBlockTensor_samePins F M degree positive
  exact ⟨read f,⟨f,member,rfl⟩,congrArg (projectiveRay F.K) exactRead.symm⟩

end SymPlGH.TwoSorted
