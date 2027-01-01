module

public import SymPlGH.Problem.Marked.MarkedRectangularOperator
public import SymPlGH.Problem.Marked.MarkedDisjointUnion
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate

/-!
# Place two rectangular marked maps side by side

Two rotations of the boundary cut put both input intervals in
reverse contour order and both output intervals in forward order.
The disjoint union retains all literal ports and mark lists.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical

variable {a b c d l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

theorem flip_back_left {m n : ℕ} (i : Fin m) :
    (finAddFlip : Fin (m+n) ≃ Fin (n+m)).symm (Fin.natAdd n i) = Fin.castAdd n i :=
  (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd i n).symm

theorem flip_back_right {m n : ℕ} (i : Fin n) :
    (finAddFlip : Fin (m+n) ≃ Fin (n+m)).symm (Fin.castAdd m i) = Fin.natAdd m i :=
  (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd i m).symm

private theorem turn_cut_word {S : Type} (u : Fin c → S) (v : Fin d → S) :
    operatorContour u v ∘ (finAddFlip : Fin (c+d) ≃ Fin (d+c)).symm = Fin.append v (u ∘ Fin.rev) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Function.comp_apply,flip_back_left,flip_back_right,operatorContour,Fin.append_left,Fin.append_right]

theorem parallel_arity : (a+c)+(b+d) = c+((a+b)+d) := by omega

def parallelOrder : Fin ((a+c)+(b+d)) ≃ Fin ((a+b)+(d+c)) :=
  (finCongr parallel_arity).trans (finAddFlip : Fin (((a+b)+d)+c) ≃ Fin (c+((a+b)+d))).symm |>.trans
    (finCongr (Nat.add_assoc (a+b) d c))

theorem parallelOrder_input_left (i : Fin a) :
    (parallelOrder : Fin ((a+c)+(b+d)) ≃ Fin ((a+b)+(d+c))) (Fin.castAdd (b+d) (Fin.castAdd c i).rev) =
      Fin.castAdd (d+c) (Fin.castAdd b i.rev) := by
  have pos : Fin.cast parallel_arity (Fin.castAdd (b+d) (Fin.castAdd c i).rev) =
      Fin.natAdd c (Fin.castAdd d (Fin.castAdd b i.rev)) := by
    apply Fin.ext
    simp only [Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd,Fin.val_rev]
    omega
  change Fin.cast (Nat.add_assoc (a+b) d c)
    ((finAddFlip : Fin (((a+b)+d)+c) ≃ Fin (c+((a+b)+d))).symm (Fin.cast parallel_arity _)) = _
  rw [pos,flip_back_left]
  rfl

theorem parallelOrder_input_right (i : Fin c) :
    (parallelOrder : Fin ((a+c)+(b+d)) ≃ Fin ((a+b)+(d+c))) (Fin.castAdd (b+d) (Fin.natAdd a i).rev) =
      Fin.natAdd (a+b) (Fin.natAdd d i.rev) := by
  have pos : Fin.cast parallel_arity (Fin.castAdd (b+d) (Fin.natAdd a i).rev) =
      Fin.castAdd ((a+b)+d) i.rev := by
    apply Fin.ext
    simp only [Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd,Fin.val_rev]
    omega
  change Fin.cast (Nat.add_assoc (a+b) d c)
    ((finAddFlip : Fin (((a+b)+d)+c) ≃ Fin (c+((a+b)+d))).symm (Fin.cast parallel_arity _)) = _
  rw [pos,flip_back_right]
  apply Fin.ext
  simp only [Fin.val_cast,Fin.val_natAdd,Nat.add_assoc]

theorem parallelOrder_output_left (i : Fin b) :
    (parallelOrder : Fin ((a+c)+(b+d)) ≃ Fin ((a+b)+(d+c))) (Fin.natAdd (a+c) (Fin.castAdd d i)) =
      Fin.castAdd (d+c) (Fin.natAdd a i) := by
  have pos : Fin.cast parallel_arity (Fin.natAdd (a+c) (Fin.castAdd d i)) =
      Fin.natAdd c (Fin.castAdd d (Fin.natAdd a i)) := by
    apply Fin.ext
    simp only [Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd]
    omega
  change Fin.cast (Nat.add_assoc (a+b) d c)
    ((finAddFlip : Fin (((a+b)+d)+c) ≃ Fin (c+((a+b)+d))).symm (Fin.cast parallel_arity _)) = _
  rw [pos,flip_back_left]
  rfl

theorem parallelOrder_output_right (i : Fin d) :
    (parallelOrder : Fin ((a+c)+(b+d)) ≃ Fin ((a+b)+(d+c))) (Fin.natAdd (a+c) (Fin.natAdd b i)) =
      Fin.natAdd (a+b) (Fin.castAdd c i) := by
  have pos : Fin.cast parallel_arity (Fin.natAdd (a+c) (Fin.natAdd b i)) =
      Fin.natAdd c (Fin.natAdd (a+b) i) := by
    apply Fin.ext
    simp only [Fin.val_cast,Fin.val_natAdd]
    omega
  change Fin.cast (Nat.add_assoc (a+b) d c)
    ((finAddFlip : Fin (((a+b)+d)+c) ≃ Fin (c+((a+b)+d))).symm (Fin.cast parallel_arity _)) = _
  rw [pos,flip_back_left]
  rfl

theorem parallel_contour {S : Type} (u : Fin a → S) (v : Fin b → S) (x : Fin c → S) (y : Fin d → S) :
    Fin.append (operatorContour u v) (operatorContour x y ∘ (finAddFlip : Fin (c+d) ≃ Fin (d+c)).symm) ∘
      parallelOrder = operatorContour (Fin.append u x) (Fin.append v y) := by
  rw [turn_cut_word]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have inputs (k : Fin (a+c)) :
        (Fin.append (operatorContour u v) (Fin.append y (x ∘ Fin.rev)) ∘ parallelOrder)
          (Fin.castAdd (b+d) k.rev) = operatorContour (Fin.append u x) (Fin.append v y) (Fin.castAdd (b+d) k.rev) := by
      refine Fin.addCases (fun t => ?_) (fun t => ?_) k <;>
        simp only [Function.comp_apply,parallelOrder_input_left,parallelOrder_input_right,operatorContour,
          Fin.append_left,Fin.append_right,Fin.rev_rev]
    simpa only [Fin.rev_rev] using inputs j.rev
  · refine Fin.addCases (fun t => ?_) (fun t => ?_) j <;>
      simp only [Function.comp_apply,parallelOrder_output_left,parallelOrder_output_right,operatorContour,
        Fin.append_left,Fin.append_right]

variable {u : Fin a → Bool} {v : Fin b → Bool} {x : Fin c → Bool} {y : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R x y s t)

def parallelUnion := G.gadget.disjointMarked (H.gadget.rotateMarkedBoundary (a := c) (b := d))

theorem parallel_ordered : (G.parallelUnion H).input.graph.HasOrderedBoundary
    ((parallelOrder : Fin ((a+c)+(b+d)) ≃ Fin ((a+b)+(d+c))).toEmbedding.trans (G.parallelUnion H).ports) := by
  let A := (G.parallelUnion H).castMarkedBoundary (Nat.add_assoc (a+b) d c)
  let B := A.rotateMarkedBoundary (a := (a+b)+d) (b := c)
  exact (B.castMarkedBoundary parallel_arity).ordered

def parallelGadget : ResidueBoundaryGadget R (operatorContour (Fin.append u x) (Fin.append v y)) :=
  parallel_contour u v x y ▸ (G.parallelUnion H).reindexMarkedPorts parallelOrder (G.parallel_ordered H)

theorem parallelGadget_current (i : Fin ((a+c)+(b+d))) :
    (G.parallelGadget H).portCurrent i =
      (Fin.append G.gadget.portCurrent (H.gadget.portCurrent ∘ (finAddFlip : Fin (c+d) ≃ Fin (d+c)).symm))
        (parallelOrder i) := by
  unfold parallelGadget
  rw [ResidueBoundaryGadget.castMarkedWord_current,ResidueBoundaryGadget.reindexMarkedPorts_current]
  unfold parallelUnion
  rw [G.gadget.disjointMarked_portCurrent]
  rfl

/-- Ordered product of two independent marked maps, with the
boundary cuts and all signed currents retained. -/
def parallel : MarkedRectangularOperator R (Fin.append u x) (Fin.append v y) (Fin.append p s) (Fin.append q t) where
  gadget := G.parallelGadget H
  entry i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [G.parallelGadget_current H,parallelOrder_input_left]
      simpa only [Fin.append_left] using G.entry j
    · rw [G.parallelGadget_current H,parallelOrder_input_right]
      simpa only [Fin.append_right,Function.comp_apply,flip_back_left] using H.entry j
  exit i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [G.parallelGadget_current H,parallelOrder_output_left]
      simpa only [Fin.append_left] using G.exit j
    · rw [G.parallelGadget_current H,parallelOrder_output_right]
      simpa only [Fin.append_right,Function.comp_apply,flip_back_right] using H.exit j

/-- The exact graph and mark rows of the two components are
retained before the ordered product changes its contour. -/
theorem parallel_input :
    (G.parallel H).gadget.input =
      (G.gadget.disjointMarkedJoin (H.gadget.rotateMarkedBoundary (a := c) (b := d))).input := by
  change (G.parallelGadget H).input = _
  unfold parallelGadget
  rw [ResidueBoundaryGadget.castMarkedWord_input]
  exact G.gadget.disjointMarkedJoin_input _

private theorem parallel_port (i : Fin ((a+c)+(b+d))) :
    NativeRailPiece.localSocketNumber ((G.parallel H).gadget.ports i) =
      NativeRailPiece.localSocketNumber ((G.gadget.disjointMarkedJoin
        (H.gadget.rotateMarkedBoundary (a := c) (b := d))).ports (parallelOrder i)) := by
  change NativeRailPiece.localSocketNumber ((G.parallelGadget H).ports i) = _
  unfold parallelGadget
  rw [ResidueBoundaryGadget.castMarkedWord_portNumber]
  exact G.gadget.disjointMarkedJoin_portNumber _ _

/-- Read the two contiguous printed blocks in the product's native
rectangular contour. -/
abbrev parallelSeamPortOrder : Fin ((a+c)+(b+d)) ≃ Fin ((a+b)+(d+c)) := parallelOrder

/-- The `i`-th left entry of a parallel composition has the socket number of the matching left
    entry of the joined gadget. -/
theorem parallel_entry_left_number (i : Fin a) :
    NativeRailPiece.localSocketNumber ((G.parallel H).gadget.ports (Fin.castAdd (b+d) (Fin.castAdd c i).rev)) =
      NativeRailPiece.localSocketNumber ((G.gadget.disjointMarkedJoin
        (H.gadget.rotateMarkedBoundary (a := c) (b := d))).ports
          (Fin.castAdd (d+c) (Fin.castAdd b i.rev))) := by
  rw [parallel_port,parallelOrder_input_left]

/-- The `i`-th right entry of a parallel composition has the socket number of the matching right
    entry of the joined gadget. -/
theorem parallel_entry_right_number (i : Fin c) :
    NativeRailPiece.localSocketNumber ((G.parallel H).gadget.ports (Fin.castAdd (b+d) (Fin.natAdd a i).rev)) =
      NativeRailPiece.localSocketNumber ((G.gadget.disjointMarkedJoin
        (H.gadget.rotateMarkedBoundary (a := c) (b := d))).ports
          (Fin.natAdd (a+b) (Fin.natAdd d i.rev))) := by
  rw [parallel_port,parallelOrder_input_right]

/-- The `i`-th left exit of a parallel composition has the socket number of the matching left exit
    of the joined gadget. -/
theorem parallel_exit_left_number (i : Fin b) :
    NativeRailPiece.localSocketNumber ((G.parallel H).gadget.ports (Fin.natAdd (a+c) (Fin.castAdd d i))) =
      NativeRailPiece.localSocketNumber ((G.gadget.disjointMarkedJoin
        (H.gadget.rotateMarkedBoundary (a := c) (b := d))).ports
          (Fin.castAdd (d+c) (Fin.natAdd a i))) := by
  rw [parallel_port,parallelOrder_output_left]

/-- The `i`-th right exit of a parallel composition has the socket number of the matching right
    exit of the joined gadget. -/
theorem parallel_exit_right_number (i : Fin d) :
    NativeRailPiece.localSocketNumber ((G.parallel H).gadget.ports (Fin.natAdd (a+c) (Fin.natAdd b i))) =
      NativeRailPiece.localSocketNumber ((G.gadget.disjointMarkedJoin
        (H.gadget.rotateMarkedBoundary (a := c) (b := d))).ports
          (Fin.natAdd (a+b) (Fin.castAdd c i))) := by
  rw [parallel_port,parallelOrder_output_right]

/-- In a parallel composition, the current at the `i`-th left exit is the current of `G` at its
    `i`-th exit. -/
theorem parallel_exit_left_current (i : Fin b) :
    (G.parallel H).gadget.portCurrent (Fin.natAdd (a+c) (Fin.castAdd d i)) =
      G.gadget.portCurrent (Fin.natAdd a i) := by
  change (G.parallelGadget H).portCurrent _ = _
  rw [G.parallelGadget_current H,parallelOrder_output_left,Fin.append_left]

/-- In a parallel composition, the current at the `i`-th right exit is the current of `H` at its
    `i`-th exit. -/
theorem parallel_exit_right_current (i : Fin d) :
    (G.parallel H).gadget.portCurrent (Fin.natAdd (a+c) (Fin.natAdd b i)) =
      H.gadget.portCurrent (Fin.natAdd c i) := by
  change (G.parallelGadget H).portCurrent _ = _
  rw [G.parallelGadget_current H,parallelOrder_output_right,Fin.append_right]
  simp only [Function.comp_apply,flip_back_right]

/-- Each component reads precisely its own ordered input and
output pins in the joint tensor. -/
theorem table_parallel (x₀ : Fin a → Fin l ⊕ Fin r) (x₁ : Fin c → Fin l ⊕ Fin r)
    (y₀ : Fin b → Fin l ⊕ Fin r) (y₁ : Fin d → Fin l ⊕ Fin r) :
    (G.parallel H).table (Fin.append y₀ y₁) (Fin.append x₀ x₁) = G.table y₀ x₀ * H.table y₁ x₁ := by
  change (G.parallelGadget H).tensor (operatorContour (Fin.append x₀ x₁) (Fin.append y₀ y₁)) = _
  unfold parallelGadget
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,ResidueBoundaryGadget.reindexMarkedPorts_tensor]
  have readOrder : operatorContour (Fin.append x₀ x₁) (Fin.append y₀ y₁) ∘
      (parallelOrder : Fin ((a+c)+(b+d)) ≃ Fin ((a+b)+(d+c))).symm =
      Fin.append (operatorContour x₀ y₀) (operatorContour x₁ y₁ ∘ (finAddFlip : Fin (c+d) ≃ Fin (d+c)).symm) := by
    rw [← parallel_contour x₀ y₀ x₁ y₁]
    funext i
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
  rw [readOrder]
  unfold parallelUnion
  rw [G.gadget.disjointMarked_tensor]
  have left : Fin.append (operatorContour x₀ y₀)
      (operatorContour x₁ y₁ ∘ (finAddFlip : Fin (c+d) ≃ Fin (d+c)).symm) ∘ Fin.castAdd (d+c) =
      operatorContour x₀ y₀ := funext (Fin.append_left _ _)
  have right : Fin.append (operatorContour x₀ y₀)
      (operatorContour x₁ y₁ ∘ (finAddFlip : Fin (c+d) ≃ Fin (d+c)).symm) ∘ Fin.natAdd (a+b) =
      operatorContour x₁ y₁ ∘ (finAddFlip : Fin (c+d) ≃ Fin (d+c)).symm := funext (Fin.append_right _ _)
  rw [left,right,H.gadget.rotateMarkedBoundary_tensor]
  have later : (operatorContour x₁ y₁ ∘ (finAddFlip : Fin (c+d) ≃ Fin (d+c)).symm) ∘
      (finAddFlip : Fin (c+d) ≃ Fin (d+c)) = operatorContour x₁ y₁ := by
    funext i
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rw [later]
  rfl

end SymPlGH.TwoSorted.MarkedRectangularOperator
