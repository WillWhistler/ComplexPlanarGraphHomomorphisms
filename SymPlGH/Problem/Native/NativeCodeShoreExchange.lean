module

public import SymPlGH.Problem.Native.NativeCodeDiagramPlacement
public import SymPlGH.Problem.Native.NativePaidCutColourExchange

/-!
# Exchange the shore of a native code diagram

Every code word keeps its number of ports and its logical basis.
Relabelling the physical colours on all ports carries the five native
constructors and their exact values to the transposed presentation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {A B : Type} [Fintype A] [Fintype B]
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
  {embed : P.field.K →+* ℂ} {T : Matrix B A ℂ}

/-- Exchange the physical shores of the original supported map,
retaining its logical matrix and scale. -/
def SupportedNeutralOperator.swapShores (F : SupportedNeutralOperator (R := R) (side := side) embed J K T) :
    SupportedNeutralOperator (R := R.transpose) (side := !side) embed (swapPacketChart J) (swapPacketChart K) T where
  placed := F.placed.swapShores.castWordsAndCurrents rfl rfl rfl rfl
  scale := F.scale
  nonzero := F.nonzero
  read := by
    have read := F.placed.table_map_swapShores (embed := embed)
    rw [F.read,swapPacketChart_sandwich] at read
    exact read

omit [Fintype A] [Fintype B] in
private theorem swapPacketChart_relabel {n m : ℕ} (U : Matrix (Fin n → Fin l ⊕ Fin r) A ℂ)
    (ports : Fin n → Fin m) (labels : B → A) :
    swapPacketChart (U.submatrix (fun row => row ∘ ports) labels) =
      (swapPacketChart U).submatrix (fun row => row ∘ ports) labels := rfl

section Words

variable {D : Type} {width : ℕ}

theorem swapPacketChart_concatenate
    (X : Matrix (Fin (width*a) → Fin l ⊕ Fin r) (CodeWordIndex D a) ℂ)
    (Y : Matrix (Fin (width*b) → Fin l ⊕ Fin r) (CodeWordIndex D b) ℂ) :
    swapPacketChart (concatenateInclusions (width := width) X Y) =
      concatenateInclusions (width := width) (swapPacketChart X) (swapPacketChart Y) := by
  unfold concatenateInclusions
  rw [swapPacketChart_relabel]
  change (swapPacketChart (orderedProductChart X Y)).submatrix _ _ = _
  rw [swapPacketChart_product]
  rfl

variable [Fintype D] [DecidableEq D] {S : CodeDiagramSeed D}

/-- The original code seed and word coordinate laws survive one
simultaneous relabelling of the whole native alphabet. -/
def NativeCodeDiagramPlacement.swapShores (F : NativeCodeDiagramPlacement R side width embed S) :
    NativeCodeDiagramPlacement R.transpose (!side) width embed S where
  inclusion n := swapPacketChart (F.inclusion n)
  isometric n := swapPacketChart_isometry _ (F.isometric n)
  concatenate a b := (swapPacketChart_concatenate _ _).symm.trans (congrArg swapPacketChart (F.concatenate a b))
  empty := F.empty.swapShores
  projector := F.projector.swapShores
  mul := F.mul.swapShores
  unit := F.unit.swapShores
  vacuum := F.vacuum.swapShores
  exchange := F.exchange.swapShores

end Words

end SymPlGH.TwoSorted
