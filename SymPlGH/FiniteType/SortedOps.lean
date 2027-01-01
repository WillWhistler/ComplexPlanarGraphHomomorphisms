module

public import SymPlGH.FiniteType.Comparison
public import SymPlGH.Problem.Ordinary.OrdinaryBoundaryPowerLabels

/-!
# Ordered operations on row-shore sorted tensors

Lemma 7.9, in sorted mode: the
comparison of two degree-one words on the chosen shore `L` uses only
the ordered contour operations, and these keep the row-shore sorted
tensors (`rowTensors`, defined in `SymPlGH.FiniteType.Powers`).

* `rowTensors_joinSeam`, `rowTensors_rotateBlocks`: the interval join
  (the shared marks become internal vertices of the row shore) and the
  block rotation of the cut; with the reflection this makes
  `rowLibrary`, an `OrderedTensorLibrary`.
* `rowTensors_diagCross`, `rowTensors_diagPairs`, `rowTensors_pairing_seam`:
  the sorted forms of `diag_cross`, `diagPairs`, `pairing_seam`.
* `rowTensors_replicate`: every edge occurrence replaced by a bundle of
  `k` parallel copies (used for conjugation, where the conjugate edge is
  a bundle of `h-1` parallel edges).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH
open scoped BigOperators Classical

variable {L R K : Type} [Fintype L] [Fintype R] [Field K] (B : Matrix L R K)

/-- **The interval join of two row-shore tensors** (the seam marks become
internal vertices of the row shore). -/
theorem rowTensors_joinSeam {a b c : ℕ} {f : (Fin (a + b) → L ⊕ R) → K}
    {g : (Fin (c + b) → L ⊕ R) → K} (hf : f ∈ rowTensors B (a + b))
    (hg : g ∈ rowTensors B (c + b)) :
    boundarySeamContraction f g ∈ rowTensors B (a + c) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, sG, rfl⟩ := hf
  obtain ⟨W, F, _, _, H, ⟨T⟩, sH, rfl⟩ := hg
  let Ls := Sum.elim (fun _ : Fin (a + b) => (0 : Fin 2)) sG ∘ splitBoundaryVertexEquiv
  let Rs := Sum.elim (fun _ : Fin (c + b) => (0 : Fin 2)) sH ∘ splitBoundaryVertexEquiv
  let S := boundarySeamGraph (splitBoundaryGraph (a := a) (b := b) G)
    (splitBoundaryGraph (a := c) (b := b) H)
  have hsort : boundarySeamSort Ls Rs =
      Sum.elim (fun _ => (0 : Fin 2)) (fun v => boundarySeamSort Ls Rs (.inr v)) := by
    funext u
    rcases u with i | v
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [boundarySeamSort, Ls, Fin.addCases_left, Function.comp_apply]
        rw [splitBoundaryVertexEquiv_kept]
        rfl
      · simp only [boundarySeamSort, Rs, Fin.addCases_right, Function.comp_apply]
        rw [splitBoundaryVertexEquiv_kept]
        rfl
    · rfl
  have matched : ∀ j, Ls (.inr (.inl j)) = Rs (.inr (.inl j)) := by
    intro j
    simp only [Ls, Rs, Function.comp_apply, splitBoundaryVertexEquiv_shared, Sum.elim_inl]
  refine ⟨Fin b ⊕ (V ⊕ W), E ⊕ F, inferInstance, inferInstance, S,
    ⟨SplitBoundaryDrawing.joinOrderedSeam D T⟩, fun v => boundarySeamSort Ls Rs (.inr v), ?_⟩
  funext pins
  let x (i : Fin a) := pins (Fin.castAdd c i)
  let y (j : Fin c) := pins (Fin.natAdd a j.rev)
  have order : Fin.append x (y ∘ Fin.rev) = pins := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply, x, y, Fin.rev_rev]
  have read := typedBoundaryGraphValue_boundarySeam_all Ls Rs
    (splitBoundaryGraph (a := a) (b := b) G) (splitBoundaryGraph (a := c) (b := b) H)
    (fun _ => doubleTable B) (fun _ => doubleTable B) shoreOf matched x y
  rw [order, hsort] at read
  have labels : (Sum.elim (fun _ : E => doubleTable B) (fun _ : F => doubleTable B)) =
      fun _ => doubleTable B := funext fun e => by rcases e with e | e <;> rfl
  rw [labels] at read
  rw [read]
  simp only [boundarySeamContraction]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [splitTypedSeamValue_splitBoundaryGraph, splitTypedSeamValue_splitBoundaryGraph]

/-- Moving the first block of the cut to the end. -/
theorem rowTensors_rotateBlocks {a b : ℕ} {f : (Fin (a + b) → L ⊕ R) → K}
    (hf : f ∈ rowTensors B (a + b)) :
    (fun p : Fin (b + a) → L ⊕ R => f (p ∘ finAddFlip)) ∈ rowTensors B (b + a) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, sort, rfl⟩ := hf
  exact rowTensors_portMap B G (cyclicBlockBoundaryGraph G) ⟨D.rotateBlocks⟩ finAddFlip
    finAddFlip.surjective (fun _ => rfl) (fun _ => rfl) sort

/-- Row-shore tensors with their ordered contour operations. -/
def rowLibrary : OrderedTensorLibrary (L ⊕ R) K where
  values := rowTensors B
  joinSeam := rowTensors_joinSeam B
  reflect := rowTensors_reflect B
  rotateBlocks := rowTensors_rotateBlocks B

/-- A four-mark row tensor on the diagonal `(x, y, y, x)`. -/
theorem rowTensors_diagCross {S : (Fin 4 → L ⊕ R) → K} (hS : S ∈ rowTensors B 4) :
    (fun v : Fin 2 → L ⊕ R => S ![v 0, v 1, v 1, v 0]) ∈ rowTensors B 2 := by
  have h2 := rowTensors_rotate (a := 2) B hS
  have h3 := rowTensors_gather (a := 2) (b := 1) B h2
  have h4 := rowTensors_rotate (a := 1) B h3
  have h5 := rowTensors_gather (a := 1) (b := 1) B h4
  have h6 := rowTensors_reflect B h5
  convert h6 using 1
  funext v
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A four-mark row tensor on the diagonal `(x, x, y, y)`. -/
theorem rowTensors_diagPairs {S : (Fin 4 → L ⊕ R) → K} (hS : S ∈ rowTensors B 4) :
    (fun v : Fin 2 → L ⊕ R => S ![v 0, v 0, v 1, v 1]) ∈ rowTensors B 2 := by
  have h3 := rowTensors_gather (a := 2) (b := 1) B hS
  have h4 := rowTensors_rotate (a := 1) B h3
  have h5 := rowTensors_gather (a := 1) (b := 1) B h4
  have h6 := rowTensors_reflect B h5
  convert h6 using 1
  funext v
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **The pairing of two row disk tensors** at all words `(a, x, y, rev b)`. -/
theorem rowTensors_pairing_seam {m : ℕ} {f g : (Fin (m + 1 + (m + 1)) → L ⊕ R) → K}
    (hf : f ∈ rowTensors B (m + 1 + (m + 1))) (hg : g ∈ rowTensors B (m + 1 + (m + 1))) :
    ∃ S ∈ rowTensors B 4, ∀ x y x' y' : L ⊕ R,
      S ![x, y, y', x'] = ∑ a : Fin m → L ⊕ R, ∑ b : Fin m → L ⊕ R,
        f (diskWord a x y b) * g (diskWord a x' y' b) := by
  let Lib := rowLibrary B
  have hf1 := Lib.cast (by omega : m + 1 + (m + 1) = m + (m + 2)) hf
  have hg1 := Lib.cast (by omega : m + 1 + (m + 1) = m + (m + 2)) hg
  have hf2 := Lib.rotateBlocks hf1
  have hg2 := Lib.rotateBlocks hg1
  have hf3 := Lib.cast (by omega : m + 2 + m = 2 + (m + m)) hf2
  have hg3 := Lib.cast (by omega : m + 2 + m = 2 + (m + m)) hg2
  refine ⟨_, Lib.joinSeam hf3 hg3, fun x y x' y' => ?_⟩
  simp only [boundarySeamContraction]
  rw [← (revAppendEquiv (C := L ⊕ R) m).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [revAppendEquiv_apply]
  have e1 : (fun i : Fin 2 => (![x, y, y', x'] : Fin (2 + 2) → L ⊕ R) (Fin.castAdd 2 i)) =
      ![x, y] := by
    funext i; fin_cases i <;> rfl
  have e2 : (fun j : Fin 2 => (![x, y, y', x'] : Fin (2 + 2) → L ⊕ R) (Fin.natAdd 2 j.rev)) =
      ![x', y'] := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2, ← diskWord_rotate, ← diskWord_rotate]
  rfl

/-- Typed values of a replicated graph: each occurrence becomes `k`
parallel copies, so each table is raised entrywise to the `k`-th power. -/
theorem typedBoundaryGraphValue_replicate {n : ℕ} {V E D S : Type} [Fintype V] [Fintype E]
    [Fintype D] (G : MultiGraph (Fin n ⊕ V) E) (W : Matrix D D K) (tag : D → S)
    (sort : Fin n ⊕ V → S) (k : ℕ) (x : Fin n → D) :
    typedBoundaryGraphValue (G.replicateOccurrences (fun _ => k)) (fun _ => W) tag sort x =
      typedBoundaryGraphValue G (fun _ => Matrix.of fun i j => W i j ^ k) tag sort x := by
  rw [typedBoundaryGraphValue_eq_taggedSum, typedBoundaryGraphValue_eq_taggedSum]
  refine Finset.sum_congr rfl fun f _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  simp only [MultiGraph.replicateOccurrences, Matrix.of_apply, Fintype.prod_sigma,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Bundles of `k` copies** of every edge keep a row-shore graph in
the row-shore tensors, with the table raised entrywise to the `k`-th
power. -/
theorem rowTensors_replicate {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (hD : Nonempty (OrderedBoundaryDrawing G)) (sort : V → Fin 2)
    (k : ℕ) :
    (fun x => typedBoundaryGraphValue G (fun _ => Matrix.of fun i j => doubleTable B i j ^ k)
      shoreOf (Sum.elim (fun _ => 0) sort) x) ∈ rowTensors B n := by
  obtain ⟨D⟩ := hD
  have nonnegative : ∀ v, 0 ≤ (D.drawing.point v).2 := by
    rintro (i | v)
    · rw [D.boundaryAxis i]
    · exact (D.privateVertices v).le
  obtain ⟨out, same, inside⟩ := D.drawing.exists_replicateDrawing_upperHalfPlane nonnegative
    D.privateCurves (fun _ => k)
  let placed : OrderedBoundaryDrawing (G.replicateOccurrences (fun _ => k)) :=
    ⟨out, fun i => by rw [same]; exact D.boundaryAxis i,
      by rw [same]; exact D.boundaryOrder,
      fun v => by rw [same]; exact D.privateVertices v, inside⟩
  refine ⟨V, (Σ _ : E, Fin k), inferInstance, inferInstance, G.replicateOccurrences (fun _ => k),
    ⟨placed⟩, sort, ?_⟩
  funext x
  exact (typedBoundaryGraphValue_replicate G (doubleTable B) shoreOf _ k x).symm

end SymPlGH.FiniteType
