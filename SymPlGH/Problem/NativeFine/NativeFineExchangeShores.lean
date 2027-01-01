module

public import SymPlGH.Problem.Native.NativeMatrixProbeHalfBraid
public import SymPlGH.Problem.Native.NativePaidCutColourExchange
public import SymPlGH.Problem.Native.NativeNeutralIdentity
public import SymPlGH.Problem.CurrentCodeMapBank

/-!
# Physical exchanges on either shore

Exchanging the two shore names preserves the occupied matrix,
its exact payment, and the order of every cut. A neutral identity
from the signed Hadamard wire can be read in either shore chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding leftColourEmbedding_complete controlEmbedding)
open scoped Classical Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {s : Fin a → Bool} {t : Fin b → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) Y ℂ}
  {emb : P.field.K →+* ℂ}

theorem opposite_append (u : Fin a → Bool) (v : Fin b → Bool) :
    Bool.not ∘ Fin.append u v = Fin.append (Bool.not ∘ u) (Bool.not ∘ v) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [Function.comp_apply, Fin.append_left, Fin.append_right]

/-- A placed probe exchange retains the same logical matrix and
payment under the exchange of the physical shores. -/
def NativeProbeExchange.swapShores (F : NativeProbeExchange R emb s t J K) :
    NativeProbeExchange R.transpose emb (Bool.not ∘ s) (Bool.not ∘ t) (swapPacketChart J) (swapPacketChart K) where
  exchange := F.exchange
  iso := F.iso
  coiso := F.coiso
  copyLeft := F.copyLeft
  copyRight := F.copyRight
  units := F.units
  placement := F.placement.swapShores.castWordsAndCurrents (opposite_append s t) (opposite_append t s)
    (by funext i; rfl) (by funext i; rfl)
  scale := F.scale
  scaleLive := F.scaleLive
  read := by
    have same := F.placement.table_map_swapShores (embed := emb)
    rw [F.read, swapPacketChart_sandwich, swapPacketChart_product, swapPacketChart_product] at same
    rw [table_castWordsAndCurrents]
    exact same

/-- Swapping the shores of a packet chart commutes with multiplication on the right. -/
theorem swapPacketChart_mul_columns {n : ℕ} {A B : Type} [Fintype A]
    (J₀ : Matrix (Fin n → Fin l ⊕ Fin r) A ℂ) (D : Matrix A B ℂ) :
    swapPacketChart (J₀ * D) = swapPacketChart J₀ * D := rfl

/-- Swapping the shores of the physical pin chart of the left colours gives the physical pin chart
    of the control colours. -/
theorem swapPacketChart_leftColour (l r : ℕ) :
    swapPacketChart (physicalPinChart (leftColourEmbedding l r)) =
      physicalPinChart (controlEmbedding r l) :=
  swapPacketChart_host (⟨Sum.inl,Sum.inl_injective⟩ : Fin l ↪ Fin l ⊕ Fin r)

section Identities

variable {q : ℕ} {P₀ : Presentation q q} (R₀ : ResiduePalette P₀)
  (M : MarkedMirrorPlacement R₀) (positive : 0 < q)
  (powers : ∀ i j, P₀.block i j ^ M.period = 1)
  (hadamard : Matrix.IsHadamard (fun i j => P₀.field.complexEmbedding (P₀.block i j)))

local notation "E" => P₀.field.complexEmbedding
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "K₀" => physicalPinChart (controlEmbedding q q)
local notation "ls" => (fun _ : Fin 1 => false)
local notation "rs" => (fun _ : Fin 1 => true)

include M positive powers hadamard in
/-- Read the neutral left equality wire on its complete physical cut. -/
theorem ResiduePalette.paid_neutralLeftBankIdentity :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R₀.currentCodeMapBank ls ls 0 0 L L := by
  obtain ⟨G,f,live,read⟩ := exists_nativeNeutralLeftIdentity_of_hadamard R₀ positive M.period M.positive
    M.rightDivides M.leftDivides powers hadamard
  let pins := leftColourEmbedding q q
  refine ⟨G,f,live,G.table_map_numberedSupport pins pins leftColourEmbedding_complete
    leftColourEmbedding_complete E 1 f ?_⟩
  ext a b
  change E (G.table (fun _ => Sum.inl a) (fun _ => Sum.inl b)) = E f * (1 : Matrix (Fin q) (Fin q) ℂ) a b
  rw [read,Matrix.one_apply]
  split <;> simp_all

include M positive powers hadamard in
/-- The reflected construction is the neutral identity on the
whole right shore, with exactly the same physical chart convention. -/
theorem ResiduePalette.paid_neutralRightBankIdentity :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R₀.currentCodeMapBank rs rs 0 0 K₀ K₀ := by
  obtain ⟨G,f,live,read⟩ := R₀.transpose.paid_neutralLeftBankIdentity M.swapShores positive
    (fun i j => powers j i) hadamard.transpose
  have current : Prod.swap ∘ (0 : Fin 1 → R₀.transpose.PortCurrent) = (0 : Fin 1 → R₀.PortCurrent) := by
    funext i
    rfl
  let H : MarkedRectangularOperator R₀ rs rs 0 0 :=
    G.swapShores.castWordsAndCurrents (rfl : Bool.not ∘ ls = rs) rfl current current
  refine ⟨H,f,live,?_⟩
  have swapped := G.table_map_swapShores (embed := P₀.transpose.field.complexEmbedding)
  rw [read,swapPacketChart_sandwich,swapPacketChart_leftColour] at swapped
  rw [show H.table = G.swapShores.table from table_castWordsAndCurrents _ _ _ _ _]
  exact swapped

end Identities
end SymPlGH.TwoSorted
