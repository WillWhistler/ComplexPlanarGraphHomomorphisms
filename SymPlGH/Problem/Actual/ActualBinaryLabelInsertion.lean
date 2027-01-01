module

public import SymPlGH.Problem.PinnedEdgeInsertion
public import SymPlGH.Problem.Marked.MarkedFamilyInsertion
public import SymPlGH.Problem.Binary.BinaryFrameWithEquality

/-!
# Actual binary labels preserve the binary graph frame

Insert the labelled witnesses at their original occurrences. A
cofacial marker is kept throughout the insertion. The accumulated
nonzero scale is independent of both terminal colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal SymPlGH
open scoped Classical Matrix BigOperators

variable {C K : Type} [Fintype C] [Field K]

/-- Allowing an actual graph value as an edge label does not enlarge
the projective binary frame. -/
theorem PlanarBinaryGraphValue.of_actualLabels
    {tables augmented : Set (Matrix C C K)} {A : Matrix C C K}
    (allowed : ∀ M ∈ augmented, PlanarBinaryGraphValue tables M)
    (actual : PlanarBinaryGraphValue augmented A) :
    PlanarBinaryGraphValue tables A := by
  classical
  obtain ⟨V,E,_,_,G,plane,labels,member,a,read⟩ := actual
  choose W F WFinite FFinite H HPlane weights original scales value
    using (fun e => allowed (labels e) (member e))
  let _ : ∀ e, Fintype (W e) := WFinite
  let _ : ∀ e, Fintype (F e) := FFinite
  obtain ⟨drawing,outer⟩ := plane
  let expanded := G.insertFamily H
  let newPorts : Bool → (Bool ⊕ V) ⊕ (Σ e,W e) := Sum.inl ∘ Sum.inl
  let newLabels (e : Σ e,F e) := weights e.1 e.2
  have marker : (expanded.withEdge (newPorts false) (newPorts true)).Planar :=
    insertFamily_withEdge_planar G H HPlane (.inl false) (.inl true)
      (outer.withEdge_planar (by simp))
  have new := planarBinaryGraphValue_of_distinctMarkedPins tables expanded newLabels
    (fun e => original e.1 e.2) newPorts (by simp [newPorts]) marker
  let table := Matrix.of fun x y =>
    pinnedPlaneGraphValue expanded newLabels newPorts (pairPins x y)
  change PlanarBinaryGraphValue tables table at new
  let factor : Kˣ := a * ∏ e, scales e
  have equality : A = (factor : K) • table := by
    ext x y
    rw [read,Matrix.smul_apply,smul_eq_mul,← pinnedPlaneGraphValue_pair_eq_coloredSignature]
    have labelEq : labels = fun e => (scales e : K) • coloredSignature (H e) (weights e) (fun _ => 1) :=
      funext value
    simp only [Matrix.smul_apply,smul_eq_mul,table,Matrix.of_apply]
    have scaled := pinnedPlaneGraphValue_scaleLabels G
      (fun e => coloredSignature (H e) (weights e) (fun _ => 1))
      (fun e => (scales e : K)) Sum.inl (pairPins x y)
    rw [labelEq,scaled]
    change (a : K) * ((∏ e, (scales e : K)) *
      pinnedPlaneGraphValue G (fun e => coloredSignature (H e) (weights e) (fun _ => 1))
        Sum.inl (pairPins x y)) =
      (factor : K) * pinnedPlaneGraphValue (G.insertFamily H) newLabels newPorts (pairPins x y)
    rw [pinnedPlaneGraphValue_insertFamily G H weights Sum.inl]
    have product : (↑(∏ e, scales e) : K) = ∏ e, (scales e : K) :=
      map_prod (Units.coeHom K) _ _
    simp only [factor,Units.val_mul,product,mul_assoc]
  obtain ⟨V',E',_,_,G',plane',labels',members,c,comparison⟩ := new
  refine ⟨V',E',inferInstance,inferInstance,G',plane',labels',members,factor*c,?_⟩
  rw [equality,comparison]
  simp only [factor,smul_smul,Units.val_mul]

/-- Finite projective binary type persists under inserting arbitrary
labels with actual two-terminal realizations. -/
theorem finite_binaryGraphRays_of_actualLabels
    (tables augmented : Set (Matrix C C K))
    (allowed : ∀ M ∈ augmented, PlanarBinaryGraphValue tables M)
    (finite : (projectiveRay K '' {A | PlanarBinaryGraphValue tables A}).Finite) :
    (projectiveRay K '' {A | PlanarBinaryGraphValue augmented A}).Finite := by
  exact finite.subset (Set.image_mono (fun _ h => h.of_actualLabels allowed))

end SymPlGH
