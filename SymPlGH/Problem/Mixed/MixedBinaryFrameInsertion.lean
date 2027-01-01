module

public import SymPlGH.Problem.Mixed.MixedBinaryFamilyValue
public import SymPlGH.Problem.Mixed.MixedCofacialFrame

/-!
# Neutral insertions from the mixed binary frame

A mixed network depends polynomially on each binary slot.
The physical substitution proves the claim on actual values,
and one slot at a time extends it to the closed frame.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles

open SymPlGH.TwoSorted PlanarHom.TwoTerminal SymPlGH
open scoped Classical Matrix BigOperators

variable {I E R C K : Type} [Fintype I] [Fintype E] [Fintype R] [Fintype C] [Field K]

private def edgeSlotPolynomial
    (N : TwoTerminalNetwork I E R) (M : E → Matrix C C K)
    (A : R → (Fin 3 → C) → K) (slot : E) (p : C × C) :
    MvPolynomial (C × C) K :=
  ∑ σ : I → C,
    (∏ e, if e = slot then
      MvPolynomial.X (extend p.1 p.2 σ (N.binary.src e),extend p.1 p.2 σ (N.binary.dst e))
      else MvPolynomial.C (M e (extend p.1 p.2 σ (N.binary.src e))
        (extend p.1 p.2 σ (N.binary.dst e)))) *
    MvPolynomial.C (∏ r, A r (extend p.1 p.2 σ ∘ N.ports r))

private theorem signature_update_continuous
    (N : TwoTerminalNetwork I E R) (M : E → Matrix C C K)
    (A : R → (Fin 3 → C) → K) (slot : E) :
    @Continuous _ _ (matrixFrameTopology C K) (matrixFrameTopology C K)
      (fun P => N.signature (Function.update M slot P) A) := by
  let : TopologicalSpace (Matrix C C K) := matrixFrameTopology C K
  let : TopologicalSpace (C × C → K) := affinePolynomialTopology (C × C) K
  apply continuous_induced_rng.mpr
  have read : matrixCoordinates ∘ (fun P => N.signature (Function.update M slot P) A) =
      polynomialTupleMap (edgeSlotPolynomial N M A slot) ∘ matrixCoordinates := by
    funext P x
    simp only [Function.comp_apply,matrixCoordinates,TwoTerminalNetwork.signature,
      polynomialTupleMap,edgeSlotPolynomial,map_sum,map_mul,map_prod,MvPolynomial.eval_C]
    apply Finset.sum_congr (by ext σ; simp)
    intro σ _
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    apply Finset.prod_congr rfl
    intro e _
    by_cases h : e = slot
    · subst e
      simp [matrixCoordinates]
    · simp [h,Function.update_of_ne]
  rw [read]
  exact (polynomialTupleMap_continuous _).comp continuous_induced_dom

/-- A cofacial mixed network can use points of the original
binary frame at its binary occurrences without leaving that
frame. The ternary labels remain literal supplied labels. -/
theorem TwoTerminalNetwork.signature_mem_mixedFrame
    (neutral : Set (Matrix C C K)) (ternary : Set ((Fin 3 → C) → K))
    (N : TwoTerminalNetwork I E R) (plane : PlanarEdgeGadget N.incidenceGadget)
    (M : E → Matrix C C K) (A : R → (Fin 3 → C) → K)
    (binary : ∀ e, M e ∈ mixedFrame neutral ternary) (triangles : ∀ r, A r ∈ ternary) :
    N.signature M A ∈ mixedFrame neutral ternary := by
  let : TopologicalSpace (Matrix C C K) := matrixFrameTopology C K
  let actual : Set (Matrix C C K) := {T | PlacedBinaryValue neutral ternary T}
  have admitSlots (slots : Finset E) : ∀ B : E → Matrix C C K,
      (∀ e ∈ slots, B e ∈ closure actual) →
      (∀ e ∉ slots, B e ∈ actual) → N.signature B A ∈ closure actual := by
    induction slots using Finset.induction_on with
    | empty =>
      intro B _ given
      exact subset_closure (PlacedBinaryValue.of_network_binaryValues neutral ternary N plane B A
        (fun e => given e (Finset.notMem_empty _)) triangles)
    | @insert e slots absent ih =>
      intro B finished given
      let test (P : Matrix C C K) := N.signature (Function.update B e P) A
      have closed : IsClosed (test ⁻¹' closure actual) :=
        isClosed_closure.preimage (signature_update_continuous N B A e)
      have covered : actual ⊆ test ⁻¹' closure actual := by
        intro P placed
        apply ih
        · intro q inSlots
          have distinct : q ≠ e := fun eq => absent (eq ▸ inSlots)
          rw [Function.update_of_ne distinct]
          exact finished q (Finset.mem_insert_of_mem inSlots)
        · intro q outside
          by_cases same : q = e
          · subst q
            simpa only [Function.update_self] using placed
          · rw [Function.update_of_ne same]
            exact given q (by simpa only [Finset.mem_insert,same,false_or] using outside)
      have member := closure_minimal covered closed (finished e (Finset.mem_insert_self _ _))
      change N.signature (Function.update B e (B e)) A ∈ closure actual at member
      rwa [Function.update_eq_self] at member
  exact admitSlots Finset.univ M (fun e _ => binary e) (by simp)

/-- Adjoining neutral points selected from the frame leaves the
frame unchanged. Only the binary labels are enlarged. -/
theorem mixedFrame_eq_of_neutralFrameExtension [Infinite K]
    (neutral larger : Set (Matrix C C K)) (ternary : Set ((Fin 3 → C) → K))
    (retain : neutral ⊆ larger) (admitted : larger ⊆ mixedFrame neutral ternary) :
    mixedFrame larger ternary = mixedFrame neutral ternary := by
  let : TopologicalSpace (Matrix C C K) := matrixFrameTopology C K
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    intro B placed
    obtain ⟨I',E',R',_,_,_,N,plane,M,A,scale,labels,triangles,rfl⟩ :=
      PlacedBinaryValue.exists_network placed
    exact mixedFrame_smul neutral ternary
      (N.signature_mem_mixedFrame neutral ternary plane M A (fun e => admitted (labels e)) triangles) _
  · apply closure_mono
    rintro B ⟨b,t,M,A,labels,triangles,g,pin,valid,D,scale,outer,read⟩
    exact ⟨b,t,M,A,fun e => retain (labels e),triangles,g,pin,valid,D,scale,outer,read⟩

end SymPlGH.MixedTriangles
