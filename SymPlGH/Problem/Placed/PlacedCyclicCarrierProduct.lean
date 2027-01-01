module

public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndDiagonal
public import SymPlGH.Problem.Marked.MarkedChartSewing
public import SymPlGH.Problem.Marked.MarkedSameGradeDiagonal
public import SymPlGH.Problem.Marked.MarkedSuccessiveCarrierChart

/-!
# Composition on a placed cyclic carrier

Split the original colour into two numbered rails, pass the same
code through them in order, and merge the original colour again.
The currents add at the COPY. The exact mirror of the merge
supplies the two input ports at the same original currents.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {side : Bool} {code : Fin n → Bool} {g : Fin n → R.PortCurrent}
  {d e : R.PortCurrent}

local notation "Colour" => (Fin l ⊕ Fin r)
local notation "Site" => (fun _ : Fin 1 => side)
local notation "Current[" c "]" => (fun _ : Fin 1 => c)

variable (codeWire : MarkedRectangularOperator R code code g g)
  (firstWire : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) Current[d] Current[d])
  (secondWire : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) Current[e] Current[e])
  (first : MarkedRectangularOperator R (Fin.append code (fun _ : Fin 1 => side))
      (Fin.append (fun _ : Fin 1 => side) code)
    (Fin.append g Current[d]) (Fin.append Current[d] g))
  (second : MarkedRectangularOperator R (Fin.append code (fun _ : Fin 1 => side))
      (Fin.append (fun _ : Fin 1 => side) code)
    (Fin.append g Current[e]) (Fin.append Current[e] g))

/-- The placed composite has one carrier on each side of the
code, at the sum of the two original currents. -/
def placedCarrierProduct (M : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R (Fin.append code Site) (Fin.append Site code)
      (Fin.append g Current[d+e]) (Fin.append Current[d+e] g) := by
  let merge := firstWire.mergeMarkedOutputs secondWire
  let start := codeWire.parallel (merge.adjoint M)
  let middle := placedLabelThroughTwoCarriers firstWire secondWire first second
  let finish := merge.parallel codeWire
  exact (start.series middle).series finish

/-- The COPY law on the two normalized passages lifts to the
whole placed table with the exact product of its field scalars. -/
theorem table_map_placedCarrierProduct {D X : Type} [Fintype D] [Fintype X] [DecidableEq D] [DecidableEq X]
    (M : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ)
    (edge : ∀ a b, embed (P.block a b ^ (M.period-1)) = star (embed (P.block a b)))
    (left : ∀ m a, embed (P.leftFields.get (M.leftLabel m) a) = star (embed (P.leftFields.get m a)))
    (right : ∀ m b, embed (P.rightFields.get (M.rightLabel m) b) = star (embed (P.rightFields.get m b)))
    (J : Matrix (Fin n → Colour) D ℂ) (jIso : Jᴴ * J = 1)
    (pins : X ↪ (Fin 1 → Colour))
    (complete : ∀ x, (∀ i, shoreSide (x i) = side) → x ∈ Set.range pins)
    (A B T : Matrix (X × D) (D × X) ℂ)
    (s u v a b mirror : P.field.K) (mirrorRead : embed mirror = star (embed (u*v)))
    (codeRead : codeWire.table.map embed = embed s • (J * Jᴴ))
    (firstWireRead : ∀ x y, firstWire.table (pins x) (pins y) = if x = y then u else 0)
    (secondWireRead : ∀ x y, secondWire.table (pins x) (pins y) = if x = y then v else 0)
    (firstRead : let K := physicalPinChart pins
      first.table.map embed = embed a • (orderedProductChart K J * A * (orderedProductChart J K)ᴴ))
    (secondRead : let K := physicalPinChart pins
      second.table.map embed = embed b • (orderedProductChart K J * B * (orderedProductChart J K)ᴴ))
    (copies : let C := coordinateCopy (C := X)
      T * ((1 : Matrix D D ℂ) ⊗ₖ Cᴴ) =
        (Cᴴ ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage A B) :
    let K := physicalPinChart pins
    let scale := ((u*v)*s) * (((u*b)*(a*v))*(s*mirror))
    (placedCarrierProduct codeWire firstWire secondWire first second M).table.map embed =
      embed scale • (orderedProductChart K J * T * (orderedProductChart J K)ᴴ) := by
  let K := physicalPinChart pins
  let K₂ := orderedProductChart K K
  let C := coordinateCopy (C := X)
  let I := (1 : Matrix D D ℂ)
  let merge := firstWire.mergeMarkedOutputs secondWire
  let split := merge.adjoint M
  let start := codeWire.parallel split
  let middle := placedLabelThroughTwoCarriers firstWire secondWire first second
  let finish := merge.parallel codeWire
  have kIso := physicalPinChart_isometry pins
  have k₂Iso : K₂ᴴ * K₂ = 1 := orderedProductChart_isometry K K kIso kIso
  have mergeRead : merge.table.map embed = embed (u*v) • (K * Cᴴ * K₂ᴴ) :=
    table_map_mergeCarrierWires firstWire secondWire embed pins complete u v firstWireRead secondWireRead
  have splitRead : split.table.map embed = embed mirror • (K₂ * C * Kᴴ) := by
    rw [show split = merge.adjoint M from rfl,table_map_adjoint _ M embed edge left right,mergeRead,
      Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose,← mirrorRead,Matrix.mul_assoc]
  have cRead : codeWire.table.map embed = embed s • (J * I * Jᴴ) := by
    simpa only [I,Matrix.mul_one] using codeRead
  have startRead := table_map_parallel_supported codeWire split embed J J K K₂ I C s mirror cRead splitRead
  have finishRead := table_map_parallel_supported merge codeWire embed K₂ K J J Cᴴ I (u*v) s mergeRead cRead
  have readWire {c : R.PortCurrent}
      (wire : MarkedRectangularOperator R Site Site Current[c] Current[c]) (w : P.field.K)
      (value : ∀ x y, wire.table (pins x) (pins y) = if x = y then w else 0) :
      wire.table.map embed * K = embed w • (K * (1 : Matrix X X ℂ)) := by
    apply table_map_onChart_of_supported wire embed K K 1 w kIso
    apply wire.table_map_numberedSupport pins pins complete complete embed 1 w
    ext x y
    by_cases same : x = y <;> simp [Matrix.submatrix_apply,value,same]
  have inIso := orderedProductChart_isometry J K jIso kIso
  have firstAction := table_map_onChart_of_supported first embed (orderedProductChart J K)
    (orderedProductChart K J) A a inIso firstRead
  have nextAction := table_map_onChart_of_supported second embed (orderedProductChart J K)
    (orderedProductChart K J) B b inIso secondRead
  have middleRead := table_map_placedLabelThroughTwoCarriers_onChart firstWire secondWire first second
    embed J K K A B u v a b (readWire firstWire u firstWireRead) (readWire secondWire v secondWireRead)
    firstAction nextAction
  have front : (start.series middle).table.map embed =
      embed (((u*b)*(a*v))*(s*mirror)) •
        (orderedProductChart K₂ J * (successiveCarrierPassage A B * (I ⊗ₖ C)) *
          (orderedProductChart J K)ᴴ) := by
    rw [table_map_series,startRead,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,middleRead]
    simp only [Matrix.smul_mul,smul_smul,← map_mul,Matrix.mul_assoc]
    rw [mul_comm (s*mirror) ((u*b)*(a*v))]
  have all := table_map_series_supported (start.series middle) finish embed (orderedProductChart J K)
    (orderedProductChart K₂ J) (orderedProductChart K J) (successiveCarrierPassage A B * (I ⊗ₖ C))
    (Cᴴ ⊗ₖ I) (((u*b)*(a*v))*(s*mirror)) ((u*v)*s)
    (orderedProductChart_isometry K₂ J k₂Iso jIso) front finishRead
  have collapse : (Cᴴ ⊗ₖ I) * (successiveCarrierPassage A B * (I ⊗ₖ C)) = T := by
    have cIso : Cᴴ * C = 1 := coordinateCopy_isometry
    rw [← Matrix.mul_assoc,← copies, Matrix.mul_assoc,← Matrix.mul_kronecker_mul,cIso,
      show I*I = I by simp [I],Matrix.one_kronecker_one,Matrix.mul_one]
  change ((start.series middle).series finish).table.map embed = _
  rw [all,collapse]

end SymPlGH.TwoSorted.MarkedRectangularOperator
