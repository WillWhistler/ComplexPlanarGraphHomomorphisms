module

public import SymPlGH.Problem.Initial.InitialRightSiteDecoder

/-!
# The payment of an original marked point in its occupied field chart

The point and all its original marks stay in the same input graph.
The full ambient chart read follows from support at the original
shore and the supplied occupied coordinate vector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.CopyPartition
open scoped Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {X : Type} [Fintype X] [DecidableEq X] {p : Fin 1 → R.PortCurrent}

local notation "emb" => P.field.complexEmbedding
local notation "Colour" => Fin q ⊕ Fin q
local notation "site" => (fun _ : Fin 1 => true)
local notation "E" => NativePacketCut.empty R emb
local notation "J" => controlEmbedding q q

/-- Keep the actual marked point as the paid representative of
its occupied vector, with its original field multiplier one. -/
def paidOriginalMarkedPoint (A : NativePacketCut R emb site p X)
    (point : MarkedRectangularOperator R Fin.elim0 site 0 p)
    (table : Matrix (Fin q) X ℂ) (value : X → ℂ)
    (chart : A.chart = physicalPinChart (J) * table) (gauge : A.gauge = 1)
    (read : ∀ j, emb (point.table (fun _ => Sum.inr j) Fin.elim0) = (table *ᵥ value) j) :
    (E).PaidMap A (Matrix.of fun i (_ : Unit) => value i) := by
  let input : Unit ↪ (Fin 0 → Colour) := ⟨fun _ => Fin.elim0,fun _ _ _ => Subsingleton.elim _ _⟩
  let I₀ : Matrix Unit Unit ℂ := 1
  let t : Matrix X Unit ℂ := Matrix.of fun i _ => value i
  have empty_complete : ∀ pins : Fin 0 → Colour, (∀ j, shoreSide (pins j) = Fin.elim0 j) → pins ∈ Set.range input :=
    fun pins _ => ⟨(),Subsingleton.elim _ pins⟩
  have inputChart : physicalPinChart input = ((E).chart : Matrix (Fin 0 → Colour) Unit ℂ) := by
    ext a ⟨⟩
    simp only [physicalPinChart,Matrix.of_apply,Subsingleton.elim a (input ()),ite_true]
    rfl
  have exactPoint : (point.table.submatrix (J) input).map emb = emb 1 • (table * t * I₀ᴴ) := by
    ext j ⟨⟩
    simp only [map_one,one_smul,I₀,Matrix.conjTranspose_one,Matrix.mul_one,Matrix.map_apply,Matrix.submatrix_apply]
    exact read j
  refine ⟨point,1,?_⟩
  have same : (E).multiplier A 1 = 1 := by
    change emb 1 * ((A.gauge / 1 : ℂˣ) : ℂ) = _
    simp [gauge]
  rw [same,one_smul,chart]
  have result := point.table_map_numberedCode input (J) empty_complete
    (singleHostNumbering_complete (rightCarryColour q q) (rightCarryColour_complete q q))
    emb I₀ table t 1 exactPoint
  simpa only [I₀,map_one,one_smul,Matrix.mul_one,inputChart] using result

end SymPlGH.TwoSorted.NativePacketCut
