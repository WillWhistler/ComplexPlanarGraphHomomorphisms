module

public import SymPlGH.Problem.Actual.ActualCrossConeOperations
public import PlanarHom.ColoredEdgeGadgetJointReduction

/-!
# Transposing a typed cross gadget

Swap the exposed vertex names and keep all private tags and
edge occurrences. The drawing transports across the swap.
The transposed table belongs to the opposite typed cone.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.TypedPendant SymPlGH
open PlanarHom PlanarHom.TwoTerminal PlanarHom.TypedGadgetAppend
open scoped Classical Matrix

def swapPortNames (V : Type) : Bool ⊕ V ≃ Bool ⊕ V :=
  Equiv.sumCongr (Equiv.swap false true) (Equiv.refl V)

theorem extend_swapPortNames {V C : Type} (x y : C) (a : V → C) (v : Bool ⊕ V) :
    extend y x a (swapPortNames V v) = extend x y a v := by
  rcases v with b | v
  · cases b <;> simp [swapPortNames, extend]
  · rfl

namespace ActualBipartiteBinary

/-- The gadget with its two terminals exchanged. -/
def transpose {s t : Fin 2} (A : ActualBipartiteBinary s t) : ActualBipartiteBinary t s := by
  let e := swapPortNames (Fin A.privateVertices)
  let graph := A.graph.reindex e (Equiv.refl (Fin A.edges))
  refine ⟨A.privateVertices,A.edges,graph,A.privateTag,?_,?_⟩
  · obtain ⟨draw,outer⟩ := A.plane
    let changeNames := A.graph.reindexEquiv e (Equiv.refl (Fin A.edges))
    refine ⟨draw.transport changeNames, ?_⟩
    have transported := (draw.outerCofacial_transport_iff changeNames (.inl false) (.inl true)).mpr outer
    have left : changeNames.vertex (.inl false) = .inl true := by
      change swapPortNames _ (.inl false) = .inl true
      simp [swapPortNames]
    have right : changeNames.vertex (.inl true) = .inl false := by
      change swapPortNames _ (.inl true) = .inl false
      simp [swapPortNames]
    rw [left,right] at transported
    exact transported.symm
  · intro i
    change extend t s A.privateTag (swapPortNames _ (A.graph.src i)) ≠
      extend t s A.privateTag (swapPortNames _ (A.graph.dst i))
    rw [extend_swapPortNames,extend_swapPortNames]
    exact A.cross i

/-- One original physical cross edge with its two ordered shore tags. -/
def primitive {s t : Fin 2} (different : s ≠ t) : ActualBipartiteBinary s t :=
  ⟨0,1,PlanarHom.FixedGadgetNetwork.singleFinEdge,Fin.elim0,
    PlanarHom.FixedGadgetNetwork.singleFinEdge_planar,fun _ => different⟩

end ActualBipartiteBinary

namespace TwinPhaseCompletionData

open MvPolynomial
variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- The actual binary value of the transpose at `(y, x)` is the actual binary value at `(x, y)`. -/
theorem actualBinaryValue_transpose {s t : Fin 2} (A : ActualBipartiteBinary s t) (x y : Fin (l+r)) :
    D.actualBinaryValue A.transpose y x = D.actualBinaryValue A x y := by
  simp only [ActualBipartiteBinary.transpose, actualBinaryValue, nativeBinaryValue, coloredDomainInteraction,
    MultiGraph.reindex, Equiv.refl_symm, Equiv.refl_apply, extend_swapPortNames]
  exact Finset.sum_congr (by
    ext a
    simp
    exact Finset.mem_univ a) (fun _ _ => rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Between different shores, the primitive actual binary value is the native table. -/
theorem actualBinaryValue_primitive {s t : Fin 2} (different : s ≠ t) (x y : Fin (l+r)) :
    D.actualBinaryValue (ActualBipartiteBinary.primitive different) x y = D.nativeTable x y := by
  simp only [actualBinaryValue,nativeBinaryValue,coloredDomainInteraction, ActualBipartiteBinary.primitive]
  rw [Fintype.sum_unique]
  simp [PlanarHom.FixedGadgetNetwork.singleFinEdge, extend]

/-- The native cross table between two distinct shores lies in the actual binary cone. -/
theorem nativeTable_mem_actualBinaryCone {s t : Fin 2} (different : s ≠ t) :
    (fun p : Dom s × Dom t => F.intoQbar (D.nativeTable p.1.val p.2.val)) ∈ D.actualBinaryCone s t := by
  refine ⟨⟨1,ActualBipartiteBinary.primitive different⟩, ?_⟩
  funext p
  change 1 * F.intoQbar (D.actualBinaryValue (ActualBipartiteBinary.primitive different) p.1.val p.2.val) =
    F.intoQbar (D.nativeTable p.1.val p.2.val)
  rw [D.actualBinaryValue_primitive, one_mul]

/-- The closure of the actual binary cone is closed under transposition. -/
theorem polynomialClosure_actualBinaryCone_transpose {s t : Fin 2} {A : Dom s × Dom t → Qbar}
    (hA : A ∈ polynomialClosure (D.actualBinaryCone s t)) :
    (fun p : Dom t × Dom s => A (p.2,p.1)) ∈ polynomialClosure (D.actualBinaryCone t s) := by
  let P (p : Dom t × Dom s) : MvPolynomial (Dom s × Dom t) Qbar := X (p.2,p.1)
  have value (a : Dom s × Dom t → Qbar) (p : Dom t × Dom s) :
      polynomialTupleMap P a p = a (p.2,p.1) := eval_X _
  rw [show (fun p : Dom t × Dom s => A (p.2,p.1)) = polynomialTupleMap P A from (funext (value A)).symm]
  apply polynomialClosure_mono _ (polynomialTupleMap_closure_image P (D.actualBinaryCone s t) ⟨A,hA,rfl⟩)
  rintro _ ⟨_,⟨⟨b,G⟩,rfl⟩,rfl⟩
  refine ⟨⟨b,G.transpose⟩, ?_⟩
  funext p
  rw [value]
  change b * F.intoQbar (D.actualBinaryValue G.transpose p.1.val p.2.val) =
    b * F.intoQbar (D.actualBinaryValue G p.2.val p.1.val)
  rw [D.actualBinaryValue_transpose]

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
