module

public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Marked.MarkedShoreSwap

/-!
# Exchange the physical colours of a paid occupied cut

The two directed port intervals keep their order. Only the two
shore names and current components are exchanged. The occupied
coordinates, chart length and exact field payment are retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

/-- Exchange the shore name of every physical colour at the same port. -/
def swapPacketPins {l r : ℕ} (n : ℕ) :
    (Fin n → Fin l ⊕ Fin r) ≃ (Fin n → Fin r ⊕ Fin l) :=
  Equiv.piCongrRight (fun _ => Equiv.sumComm _ _)

/-- Swapping packet pins swaps the shores of every pin. -/
@[simp] theorem swapPacketPins_apply {l r n : ℕ} (x : Fin n → Fin l ⊕ Fin r) :
    swapPacketPins n x = Sum.swap ∘ x := rfl

/-- Swapping packet pins is its own inverse. -/
@[simp] theorem swapPacketPins_symm {l r : ℕ} (n : ℕ) :
    (swapPacketPins (l := l) (r := r) n).symm = swapPacketPins n := rfl

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ}
  {u : Fin n → Bool} {v : Fin m → Bool} {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent}

/-- A physical chart on the exchanged names, with the same occupied columns. -/
def swapPacketChart {X : Type*} (J : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) :
    Matrix (Fin n → Fin r ⊕ Fin l) X ℂ :=
  J.submatrix (swapPacketPins n).symm id

/-- Swapping the shores of an operator swaps the colours of its embedded table. -/
theorem MarkedRectangularOperator.table_map_swapShores (G : MarkedRectangularOperator R u v p q) :
    G.swapShores.table.map embed =
      (G.table.map embed).submatrix (swapPacketPins m).symm (swapPacketPins n).symm := by
  ext y x
  obtain ⟨y,rfl⟩ := (swapPacketPins m).surjective y
  obtain ⟨x,rfl⟩ := (swapPacketPins n).surjective x
  have table := G.table_swapShores y x
  change embed (G.swapShores.table (Sum.swap ∘ y) (Sum.swap ∘ x)) =
    embed (G.table ((swapPacketPins m).symm ((swapPacketPins m) y)) ((swapPacketPins n).symm ((swapPacketPins n) x)))
  rw [(swapPacketPins m).symm_apply_apply,(swapPacketPins n).symm_apply_apply]
  exact congrArg embed table

/-- Swapping the packet colours of a sandwich `c (K f J*)` gives the sandwich of `f` between the
    swapped charts. -/
theorem swapPacketChart_sandwich {X Y : Type*} [Fintype X] [Fintype Y]
    (J : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) (K : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ)
    (f : Matrix Y X ℂ) (c : ℂ) :
    (c • (K * f * Jᴴ)).submatrix (swapPacketPins m).symm (swapPacketPins n).symm =
      c • (swapPacketChart K * f * (swapPacketChart J)ᴴ) := by
  change c • (K * f * Jᴴ).submatrix (swapPacketPins m).symm (swapPacketPins n).symm = _
  congr 1

/-- Swapping the shores of an isometric packet chart gives an isometry. -/
theorem swapPacketChart_isometry {X : Type*} [DecidableEq X]
    (J : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) (iso : Jᴴ * J = 1) :
    (swapPacketChart J)ᴴ * swapPacketChart J = 1 := by
  unfold swapPacketChart
  rw [Matrix.conjTranspose_submatrix]
  change Jᴴ.submatrix (Equiv.refl X) (swapPacketPins n).symm *
    J.submatrix (swapPacketPins n).symm (Equiv.refl X) = 1
  rw [Matrix.submatrix_mul_equiv,iso,Matrix.submatrix_one_equiv]

/-- Swapping the packet colours of an ordered product chart gives the ordered product of the
    swapped charts. -/
theorem swapPacketChart_product {X Y : Type*}
    (J : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) (K : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ) :
    swapPacketChart (orderedProductChart J K) = orderedProductChart (swapPacketChart J) (swapPacketChart K) := by
  ext pins ⟨i,j⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := (Fin.appendEquiv n m).surjective pins
  have names : (swapPacketPins (n+m)).symm (Fin.append a b) =
      Fin.append ((swapPacketPins n).symm a) ((swapPacketPins m).symm b) := by
    funext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      simp only [swapPacketPins_symm,swapPacketPins_apply,Function.comp_apply,Fin.append_left,Fin.append_right]
  change (J ⊗ₖ K) ((Fin.appendEquiv n m).symm ((swapPacketPins _).symm (Fin.append a b))) (i,j) =
    (swapPacketChart J ⊗ₖ swapPacketChart K) ((Fin.appendEquiv n m).symm ((Fin.appendEquiv n m) (a,b))) (i,j)
  rw [names]
  change (J ⊗ₖ K)
      ((Fin.appendEquiv n m).symm ((Fin.appendEquiv n m) ((swapPacketPins n).symm a,(swapPacketPins m).symm b))) (i,j) = _
  simp only [Equiv.symm_apply_apply,Matrix.kronecker_apply,swapPacketChart,Matrix.submatrix_apply,id_eq]

/-- The same site labels on the other shore, without permuting their indices. -/
def oppositePacketColour {I : Type} (colour : I ↪ Fin l ⊕ Fin r) : I ↪ Fin r ⊕ Fin l :=
  colour.trans (Equiv.sumComm _ _).toEmbedding

/-- Swapping the packet colours of the host pin chart gives the host pin chart of the opposite
    colouring. -/
theorem swapPacketChart_host {I : Type} (colour : I ↪ Fin l ⊕ Fin r) :
    swapPacketChart (physicalPinChart (singleHostNumbering colour)) =
      physicalPinChart (singleHostNumbering (oppositePacketColour colour)) := by
  ext x i
  have coord : swapPacketPins 1 (singleHostNumbering colour i) =
      singleHostNumbering (oppositePacketColour colour) i := rfl
  change (if (swapPacketPins 1).symm x = singleHostNumbering colour i then (1 : ℂ) else 0) =
      (if x = singleHostNumbering (oppositePacketColour colour) i then 1 else 0)
  simp only [← coord,Equiv.symm_apply_eq]

namespace NativePacketCut

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Exchange both physical shores of the exact occupied chart. -/
def swapShores (A : NativePacketCut R embed u p X) :
    NativePacketCut R.transpose embed (Bool.not ∘ u) (Prod.swap ∘ p) X where
  chart := swapPacketChart A.chart
  gauge := A.gauge
  isometry := swapPacketChart_isometry A.chart A.isometry
  projector := A.projector.swapShores
  projectorScale := A.projectorScale
  projectorRead := by
    calc
      _ = (A.projector.table.map embed).submatrix (swapPacketPins n).symm (swapPacketPins n).symm :=
        A.projector.table_map_swapShores
      _ = _ := by
        rw [A.projectorRead]
        have same := swapPacketChart_sandwich A.chart A.chart (1 : Matrix X X ℂ)
          (embed (A.projectorScale : P.field.K))
        rw [Matrix.mul_one,Matrix.mul_one] at same
        exact same

variable {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y}
  {f : Matrix Y X ℂ}

/-- Pay the original marked rectangle on the two exchanged cuts. -/
def PaidMap.swapShores (F : A.PaidMap B f) : A.swapShores.PaidMap B.swapShores f where
  placed := F.placed.swapShores
  scale := F.scale
  read := by
    calc
      _ = (F.placed.table.map embed).submatrix (swapPacketPins m).symm (swapPacketPins n).symm :=
        F.placed.table_map_swapShores
      _ = _ := by
        rw [F.read]
        exact swapPacketChart_sandwich A.chart B.chart f _

end NativePacketCut

namespace NativePacketPassage

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {A : NativePacketCut R embed u p X}

theorem apply_append {a b : ℕ} {α β : Type} (f : α → β) (x : Fin a → α) (y : Fin b → α) :
    f ∘ Fin.append x y = Fin.append (f ∘ x) (f ∘ y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Function.comp_apply,Fin.append_left,Fin.append_right]

/-- Exchange the physical probe and carrier shore names, retaining
the original order, operator and field payment. -/
def swapShores (F : NativePacketPassage A side colour) :
    NativePacketPassage A.swapShores (!side) (oppositePacketColour colour) where
  operator := F.operator
  blocks := F.blocks
  placed := F.placed.swapShores.castWordsAndCurrents
    (apply_append Bool.not _ _) (apply_append Bool.not _ _)
    (apply_append Prod.swap _ _) (apply_append Prod.swap _ _)
  scale := F.scale
  read := by
    calc
      _ = F.placed.swapShores.table.map embed := congrArg (fun M => M.map embed)
        (table_castWordsAndCurrents F.placed.swapShores _ _ _ _)
      _ = (F.placed.table.map embed).submatrix (swapPacketPins (n+1)).symm (swapPacketPins (1+n)).symm :=
        F.placed.table_map_swapShores
      _ = _ := by
        rw [F.read, swapPacketChart_sandwich, swapPacketChart_product, swapPacketChart_product,
          swapPacketChart_host]
        rfl

end NativePacketPassage

end SymPlGH.TwoSorted
