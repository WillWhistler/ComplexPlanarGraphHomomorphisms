module

public import SymPlGH.Problem.Native.NativeBoundarySeam
public import SymPlGH.Problem.Ordered.OrderedBoundaryOperations
public import SymPlGH.Problem.Graph.GraphNormAssembly

/-!
# Literal interval joins in the ordinary graph palette

The paired cuts use one colour set on the whole graph. The same
ordered planar surgery keeps both edge-label rosters. Its value
sums all shared colours, including those of isolated seam vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open scoped Classical Matrix

variable {C K : Type} [Fintype C] [Field K] {a b c : ℕ}

/-- Actual tensors at ordered cuts. The three operations keep the
same cyclic contour, up to a change of base or a reflection. -/
structure OrderedTensorLibrary (C K : Type) [Fintype C] [Field K] where
  values : (n : ℕ) → Set ((Fin n → C) → K)
  joinSeam : ∀ {a b c : ℕ} {f : (Fin (a+b) → C) → K} {g : (Fin (c+b) → C) → K},
    f ∈ values (a+b) → g ∈ values (c+b) → boundarySeamContraction f g ∈ values (a+c)
  reflect : ∀ {a : ℕ} {f : (Fin a → C) → K}, f ∈ values a →
    (fun p => f (p ∘ Fin.rev)) ∈ values a
  rotateBlocks : ∀ {a b : ℕ} {f : (Fin (a+b) → C) → K}, f ∈ values (a+b) →
    (fun p : Fin (b+a) → C => f (p ∘ finAddFlip)) ∈ values (b+a)

/-- A tensor library is closed under casting the port count. -/
theorem OrderedTensorLibrary.cast (L : OrderedTensorLibrary C K) {u v : ℕ} (h : u = v)
    {f : (Fin u → C) → K} (actual : f ∈ L.values u) :
    (fun p : Fin v → C => f (p ∘ Fin.cast h)) ∈ L.values v := by
  subst v
  exact actual

private theorem boundaryGraphValue_oneSort
    {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
    (G : MultiGraph (I ⊕ V) E) (A : E → Matrix C C K) (pins : I → C) :
    typedBoundaryGraphValue G A (fun _ => ()) (fun _ => ()) pins =
      boundaryGraphValue G A (fun _ => 1) pins := by
  rw [typedBoundaryGraphValue_eq_pinned G A (fun _ => ()) (fun _ => ()) pins (fun _ => rfl)]
  simp only [ite_true, boundaryGraphValue]

private theorem splitSeam_oneSort
    {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin (a+b) ⊕ V) E) (A : E → Matrix C C K)
    (x : Fin a → C) (z : Fin b → C) :
    splitTypedSeamValue (splitBoundaryGraph G) A (fun _ => ()) (fun _ => ()) x z =
      boundaryGraphValue G A (fun _ => 1) (Fin.append x z) :=
  (splitTypedSeamValue_splitBoundaryGraph G A (fun _ => ()) (fun _ => ()) x z).trans
    (boundaryGraphValue_oneSort G A _)

/-- Gluing whole final intervals preserves the original palette,
with one unrestricted colour summation over the shared interval. -/
theorem ordinaryBoundaryGraphValues_joinSeam (tables : Set (Matrix C C K))
    {f : (Fin (a+b) → C) → K} {g : (Fin (c+b) → C) → K}
    (first : f ∈ orderedBoundaryGraphValues tables (a+b))
    (second : g ∈ orderedBoundaryGraphValues tables (c+b)) :
    boundarySeamContraction f g ∈ orderedBoundaryGraphValues tables (a+c) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, A, hA, rfl⟩ := first
  obtain ⟨W, F, _, _, H, ⟨T⟩, B, hB, rfl⟩ := second
  let S := boundarySeamGraph (splitBoundaryGraph G) (splitBoundaryGraph H)
  let labels := Sum.elim A B
  refine ⟨Fin b ⊕ (V ⊕ W), E ⊕ F, inferInstance, inferInstance, S,
    ⟨SplitBoundaryDrawing.joinOrderedSeam D T⟩, labels, Sum.rec hA hB, ?_⟩
  funext pins
  let x (i : Fin a) := pins (Fin.castAdd c i)
  let y (j : Fin c) := pins (Fin.natAdd a j.rev)
  have order : Fin.append x (y ∘ Fin.rev) = pins := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply, x, y, Fin.rev_rev]
  have sorts : boundarySeamSort (fun _ : Fin a ⊕ (Fin b ⊕ V) => ())
      (fun _ : Fin c ⊕ (Fin b ⊕ W) => ()) = fun _ => () :=
    funext fun _ => Subsingleton.elim _ _
  have read := typedBoundaryGraphValue_boundarySeam_all
    (fun _ => ()) (fun _ => ()) (splitBoundaryGraph G) (splitBoundaryGraph H)
    A B (fun _ => ()) (fun _ => rfl) x y
  rw [sorts, order, boundaryGraphValue_oneSort] at read
  simp only [splitSeam_oneSort] at read
  exact read.symm

/-- The empty shared interval gives disjoint placement in the original
left-to-right contour order. -/
theorem OrderedTensorLibrary.juxtapose (L : OrderedTensorLibrary C K)
    {f : (Fin a → C) → K} {g : (Fin c → C) → K}
    (first : f ∈ L.values a)
    (second : g ∈ L.values c) :
    juxtaposeBoundaryTensors f g ∈ L.values (a+c) := by
  have joined := L.joinSeam (a := a) (b := 0) (c := c) first (L.reflect second)
  have value : boundarySeamContraction (a := a) (b := 0) (c := c) f (fun p => g (p ∘ Fin.rev)) =
      juxtaposeBoundaryTensors f g := by
    funext pins
    let _ : IsEmpty (Fin 0) := inferInstance
    simp only [boundarySeamContraction, Fintype.sum_unique, juxtaposeBoundaryTensors]
    congr 1
    · congr 1
      funext i
      exact Fin.append_left _ _ i
    · congr 1
      funext i
      rw [Function.comp_apply]
      have keep : Fin.castAdd 0 i.rev = i.rev := rfl
      rw [← keep, Fin.append_left, Fin.rev_rev]
      rfl
  rwa [value] at joined

/-- Ordinary unmarked graph values have the ordered contour
operations on their existing drawings. -/
def OrderedTensorLibrary.ordinary (tables : Set (Matrix C C K)) : OrderedTensorLibrary C K where
  values := orderedBoundaryGraphValues tables
  joinSeam := ordinaryBoundaryGraphValues_joinSeam tables
  reflect := reflectBoundaryTensor_actual tables
  rotateBlocks := rotateBlockBoundaryTensor_actual tables

/-- The empty shared interval gives disjoint placement in the original
left-to-right contour order. -/
theorem juxtaposeBoundaryTensors_actual (tables : Set (Matrix C C K))
    {f : (Fin a → C) → K} {g : (Fin c → C) → K}
    (first : f ∈ orderedBoundaryGraphValues tables a)
    (second : g ∈ orderedBoundaryGraphValues tables c) :
    juxtaposeBoundaryTensors f g ∈ orderedBoundaryGraphValues tables (a+c) :=
  (OrderedTensorLibrary.ordinary tables).juxtapose first second

end SymPlGH
