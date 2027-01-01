module

public import SymPlGH.Problem.Ordered.OrderedBoundaryOperations
public import SymPlGH.Problem.Ordered.OrderedGraphPrimitives

/-!
# Ordered disks with certified graph contractions

Each disk carries its physical occurrence witness and its norm
assembly. Moving the cut only rotates the ordered boundary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical

variable {C K : Type} [Fintype C] [Field K]

/-- An actual graph tensor presented by the specified primitive
contractions. -/
structure OrderedGraphDisk (conjugate : K →+* K) (tables : Set (Matrix C C K)) (n : ℕ) where
  tensor : (Fin n → C) → K
  actual : tensor ∈ orderedBoundaryGraphValues tables n
  assembled : OrderedGraphNormAssembly conjugate tables (graphPrimitiveNorms conjugate tables)
    n tensor

namespace OrderedGraphDisk

variable {conjugate : K →+* K} {tables : Set (Matrix C C K)} {a b : ℕ}

/-- The ordered disk of a single edge carrying a table of the library. -/
def edge (A : Matrix C C K) (label : A ∈ tables) : OrderedGraphDisk conjugate tables 2 :=
  ⟨fun x => A (x 0) (x 1),boundaryEdgeTensor_actual tables A label,
    boundaryEdgeTensor_normAssembly conjugate tables A label⟩

/-- The ordered disk of a single copy vertex with `n` ports. -/
def copy [DecidableEq C] (identity : 1 ∈ tables) (n : ℕ) : OrderedGraphDisk conjugate tables n :=
  ⟨_,boundaryCopyVertex_actual tables identity n,boundaryCopyVertex_normAssembly conjugate tables n⟩

/-- An ordered disk transported along an equality of port counts. -/
def castPortCount (D : OrderedGraphDisk conjugate tables a) (width : a = b) :
    OrderedGraphDisk conjugate tables b := width ▸ D

/-- Casting the port count keeps the disk tensor. -/
@[simp] theorem tensor_castPortCount (D : OrderedGraphDisk conjugate tables a) (width : a = b)
    (pins : Fin b → C) : (D.castPortCount width).tensor pins = D.tensor (pins ∘ Fin.cast width) := by
  subst b
  rfl

/-- The ordered disk with its two port blocks exchanged, a rotation of the boundary. -/
def rotateBlocks (D : OrderedGraphDisk conjugate tables (a+b)) :
    OrderedGraphDisk conjugate tables (b+a) :=
  ⟨fun pins => D.tensor (pins ∘ finAddFlip),rotateBlockBoundaryTensor_actual tables D.actual,
    .reindex ((finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm.arrowCongr (Equiv.refl C)) D.assembled⟩

/-- Rotating the blocks swaps the disk tensor arguments. -/
@[simp] theorem tensor_rotateBlocks (D : OrderedGraphDisk conjugate tables (a+b))
    (pins : Fin (b+a) → C) : D.rotateBlocks.tensor pins = D.tensor (pins ∘ finAddFlip) := rfl

/-- The ordered disk with its boundary order reversed. -/
def reflect (D : OrderedGraphDisk conjugate tables a) : OrderedGraphDisk conjugate tables a :=
  ⟨fun pins => D.tensor (pins ∘ Fin.rev),reflectBoundaryTensor_actual tables D.actual,
    .reindex (Fin.revPerm.symm.arrowCongr (Equiv.refl C)) D.assembled⟩

/-- The tensor of a reflected ordered disk is the original tensor with the pin order reversed. -/
@[simp] theorem tensor_reflect (D : OrderedGraphDisk conjugate tables a)
    (pins : Fin a → C) : D.reflect.tensor pins = D.tensor (pins ∘ Fin.rev) := rfl

/-- The ordered disk obtained by joining two ordered disks at their final ports. -/
def joinFinal (D : OrderedGraphDisk conjugate tables (a+1))
    (R : OrderedGraphDisk conjugate tables (b+1)) :
    OrderedGraphDisk conjugate tables (a+b) :=
  ⟨joinFinalTensor D.tensor R.tensor,joinFinalTensor_actual tables D.actual R.actual,
    .join D.actual R.actual D.assembled R.assembled⟩

/-- The ordered disk obtained by capping the first two ports. -/
def capInitial (D : OrderedGraphDisk conjugate tables (2+b)) :
    OrderedGraphDisk conjugate tables b :=
  ⟨capInitialTensor D.tensor,capInitialTensor_actual tables D.actual,.cap D.actual D.assembled⟩

omit [Fintype C] in
private theorem append_comp_finAddFlip (x : Fin a → C) (y : Fin b → C) :
    Fin.append y x ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)) = Fin.append x y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply,finAddFlip_apply_castAdd,Fin.append_left,Fin.append_right]
  · simp only [Function.comp_apply,finAddFlip_apply_natAdd,Fin.append_left,Fin.append_right]

/-- Close an adjacent pair at an arbitrary cut and return the two
surviving blocks in their original order. -/
def capAdjacent (D : OrderedGraphDisk conjugate tables (a+(2+b))) :
    OrderedGraphDisk conjugate tables (a+b) :=
  (((D.rotateBlocks (a := a) (b := 2+b)).castPortCount (Nat.add_assoc 2 b a)).capInitial
    (b := b+a)).rotateBlocks (a := b) (b := a)

/-- Capping two adjacent ports contracts the disk tensor. -/
theorem tensor_capAdjacent (D : OrderedGraphDisk conjugate tables (a+(2+b)))
    (x : Fin a → C) (y : Fin b → C) :
    D.capAdjacent.tensor (Fin.append x y) =
      ∑ c : C, D.tensor (Fin.append x (Fin.append (fun _ : Fin 2 => c) y)) := by
  simp only [capAdjacent,tensor_rotateBlocks,append_comp_finAddFlip]
  change (∑ c : C, ((D.rotateBlocks (a := a) (b := 2+b)).castPortCount
    (Nat.add_assoc 2 b a)).tensor (Fin.append (fun _ : Fin 2 => c) (Fin.append y x))) = _
  simp only [tensor_castPortCount,tensor_rotateBlocks,← Fin.append_assoc,append_comp_finAddFlip]

/-- Identify the first ports of the two disks and keep the
remaining blocks in their original orders. -/
def joinHeads (D : OrderedGraphDisk conjugate tables (1+a))
    (R : OrderedGraphDisk conjugate tables (1+b)) : OrderedGraphDisk conjugate tables (a+b) :=
  (D.rotateBlocks (a := 1) (b := a)).joinFinal ((R.castPortCount (Nat.add_comm 1 b)).reflect)

/-- Joining two disks at their first ports sums the product of the tensors over the shared colour. -/
theorem tensor_joinHeads (D : OrderedGraphDisk conjugate tables (1+a))
    (R : OrderedGraphDisk conjugate tables (1+b)) (x : Fin a → C) (y : Fin b → C) :
    (D.joinHeads R).tensor (Fin.append x y) =
      ∑ c : C, D.tensor (Fin.append (fun _ : Fin 1 => c) x) *
        R.tensor (Fin.append (fun _ : Fin 1 => c) y) := by
  unfold joinHeads joinFinal joinFinalTensor
  have left : (fun i : Fin a => Fin.append x y (Fin.castAdd b i)) = x :=
    funext (Fin.append_left x y)
  have right : (fun i : Fin b => Fin.append x y (Fin.natAdd a i.rev)) = y ∘ Fin.rev :=
    funext (fun i => Fin.append_right x y i.rev)
  simp only [left,right,tensor_rotateBlocks,append_comp_finAddFlip,tensor_reflect,tensor_castPortCount]
  have reflectAppend (c : C) :
      (Fin.append (y ∘ Fin.rev) (fun _ : Fin 1 => c) ∘ Fin.rev) ∘
          Fin.cast (Nat.add_comm 1 b) =
        Fin.append (fun _ : Fin 1 => c) y := by
    rw [Fin.append_comp_rev,Function.comp_assoc]
    have twice : (y ∘ Fin.rev) ∘ Fin.rev = y := funext fun i => by
      simp only [Function.comp_apply,Fin.rev_rev]
    rw [twice]
    rfl
  simp only [reflectAppend]

/-- Substitute a disk at a specified port, cutting before the
port and following its two neighbour blocks through the join. -/
def replacePort {c : ℕ} (D : OrderedGraphDisk conjugate tables (a+(1+b)))
    (R : OrderedGraphDisk conjugate tables (1+c)) : OrderedGraphDisk conjugate tables (a+(c+b)) :=
  let source := (D.rotateBlocks (a := a) (b := 1+b)).castPortCount (Nat.add_assoc 1 b a)
  let joined := (source.joinHeads R).castPortCount (Nat.add_assoc b a c)
  (joined.rotateBlocks (a := b) (b := a+c)).castPortCount (Nat.add_assoc a c b)

/-- Replacing a port by a disk contracts the two tensors. -/
theorem tensor_replacePort {c : ℕ} (D : OrderedGraphDisk conjugate tables (a+(1+b)))
    (R : OrderedGraphDisk conjugate tables (1+c))
    (front : Fin a → C) (back : Fin b → C) (replacement : Fin c → C) :
    (D.replacePort R).tensor (Fin.append front (Fin.append replacement back)) =
      ∑ root : C, D.tensor (Fin.append front (Fin.append (fun _ : Fin 1 => root) back)) *
        R.tensor (Fin.append (fun _ : Fin 1 => root) replacement) := by
  simp only [replacePort,tensor_castPortCount,tensor_rotateBlocks,← Fin.append_assoc,
    append_comp_finAddFlip,tensor_joinHeads]

end OrderedGraphDisk
end SymPlGH
