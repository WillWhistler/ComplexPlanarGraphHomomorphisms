module

public import SymPlGH.Problem.ExactBoundaryGrams
public import SymPlGH.Problem.Ordered.OrderedBoundaryCutRotate
public import SymPlGH.Problem.BoundaryTensorNorm

/-!
# Physical witnesses for the Grams in boundary contractions

A rotation moves the single final port to the first position.
Splitting that port, or the two initial ports of a cap, gives the
actual normalized frame in the exact coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph SymPlGH
open scoped Classical Matrix

variable {a b : ℕ} {V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [Field K]

/-- A permutation of the exposed vertices acts by the same
permutation on the pinned colours. -/
theorem boundaryGraphValue_reindex_ports {P Q : Type}
    (G : MultiGraph (P ⊕ V) E) (index : P ≃ Q)
    (W : E → Matrix C C K) (weights : C → K) (x : Q → C) :
    boundaryGraphValue (G.reindex (index.sumCongr (Equiv.refl _)) (Equiv.refl _)) W weights x =
      boundaryGraphValue G W weights (x ∘ index) := by
  have read (f : V → C) (v : P ⊕ V) :
      Sum.elim x f ((index.sumCongr (Equiv.refl _)) v) = Sum.elim (x ∘ index) f v := by
    rcases v with i | v <;> rfl
  simp only [boundaryGraphValue,MultiGraph.reindex,Equiv.refl_symm,Equiv.refl_apply,read]

private theorem splitBoundaryArray_splitBoundaryGraph
    (G : MultiGraph (Fin (a+b) ⊕ V) E) (W : E → Matrix C C K)
    (x : Fin a → C) (z : Fin b → C) :
    splitBoundaryArray (splitBoundaryGraph G) W x z =
      boundaryGraphValue G W (fun _ => 1) (Fin.append x z) := by
  let e := (Equiv.sumAssoc (Fin a) (Fin b) V)
  have read (f : V → C) (v : Fin (a+b) ⊕ V) :
      Sum.elim (Sum.elim x z) f (e.symm (splitBoundaryVertexEquiv.symm v)) =
        Sum.elim (Fin.append x z) f v := by
    rcases v with i | v
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Sum.elim_inl,Fin.append_left]
        rw [show splitBoundaryVertexEquiv.symm (.inl (Fin.castAdd b j)) =
            (.inl j : Fin a ⊕ (Fin b ⊕ V)) from
          splitBoundaryVertexEquiv.symm_apply_eq.mpr rfl]
        rfl
      · rw [Sum.elim_inl,Fin.append_right]
        rw [show splitBoundaryVertexEquiv.symm (.inl (Fin.natAdd a j)) =
            (.inr (.inl j) : Fin a ⊕ (Fin b ⊕ V)) from
          splitBoundaryVertexEquiv.symm_apply_eq.mpr rfl]
        rfl
    · rfl
  dsimp only [e] at read
  simp only [splitBoundaryArray,splitBoundaryGraph,boundaryGraphValue,MultiGraph.reindex,
    Equiv.refl_symm,Equiv.refl_apply,read]

/-- The two-port frame used by adjacent capping is an actual
retained Gram of the original ordered drawing. -/
theorem normalized_initialBoundaryArray_mem
    (conjugate : K →+* K) (tables : Set (Matrix C C K))
    (G : MultiGraph (Fin (a+b) ⊕ V) E) (D : OrderedBoundaryDrawing G)
    (W : E → Matrix C C K) (labels : ∀ e, W e ∈ tables) :
    normalizedOrdinaryReducedGram conjugate
      (initialBoundaryArray (boundaryGraphValue G W (fun _ => 1))) ∈
        normalizedOrderedBoundaryGrams conjugate tables a := by
  have array : (splitBoundaryArray (splitBoundaryGraph G) W).transpose =
      initialBoundaryArray (boundaryGraphValue G W (fun _ => 1)) := by
    ext z x
    exact splitBoundaryArray_splitBoundaryGraph G W x z
  refine ⟨b,V,E,inferInstance,inferInstance,splitBoundaryGraph G,
    ⟨SplitBoundaryDrawing.ofOrdered D⟩,W,labels,?_⟩
  simp only [orderedBoundaryReducedGram,ordinaryTraceNormalize,array,
    normalizedOrdinaryReducedGram,ordinarySquaredNorm]

/-- The Gram of a final retained port is in the initial-port frame
after the physical change of boundary cut. -/
theorem normalized_finalOnePortArray_mem
    (conjugate : K →+* K) (tables : Set (Matrix C C K))
    (G : MultiGraph (Fin (a+1) ⊕ V) E) (D : OrderedBoundaryDrawing G)
    (W : E → Matrix C C K) (labels : ∀ e, W e ∈ tables) :
    normalizedOrdinaryReducedGram conjugate
      (finalBoundaryArray (boundaryGraphValue G W (fun _ => 1))) ∈
        normalizedOrderedBoundaryGrams conjugate tables 1 := by
  let index : Fin (a+1) ≃ Fin (1+a) := finAddFlip
  have pins (x : Fin a → C) (p : Fin 1 → C) :
      Fin.append p x ∘ index = Fin.append x p := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · simp only [Function.comp_apply,index,finAddFlip_apply_castAdd,Fin.append_left,Fin.append_right]
    · simp only [Function.comp_apply,index,finAddFlip_apply_natAdd,Fin.append_left,Fin.append_right]
  let H := G.reindex (index.sumCongr (Equiv.refl V)) (Equiv.refl E)
  have array : initialBoundaryArray (boundaryGraphValue H W (fun _ => 1)) =
      finalBoundaryArray (boundaryGraphValue G W (fun _ => 1)) := by
    ext x p
    simp only [initialBoundaryArray,finalBoundaryArray,Matrix.of_apply,H,
      boundaryGraphValue_reindex_ports,pins]
  rw [← array]
  exact normalized_initialBoundaryArray_mem conjugate tables H (D.rotateBlocks (a := a) (b := 1)) W labels

end SymPlGH
