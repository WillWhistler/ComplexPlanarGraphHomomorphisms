module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderCopyProduct
public import SymPlGH.Problem.Marked.MarkedWireCopyCoproduct
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnComposition

/-!
# Product of two placed complete encoders

The original neutral wire and its marked mate supply COPY on
the control. Both original packet words remain in their order,
with their own currents and supported coordinate inclusions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition SymPlGH.TwoSorted.UniformNeutralMarkedOperator
open scoped Matrix Classical Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {side : Bool} {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {I X Z Y W : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
    (colour : I ↪ (Fin l ⊕ Fin r)) (leftPins : Y ↪ (Fin a → Fin l ⊕ Fin r))
    (rightPins : W ↪ (Fin b → Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ)

local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => neutralChannelWord side
local notation "pin" => singleHostNumbering colour
local notation "pins" => physicalChannelNumbering colour

def encoderParallel (G : MarkedRectangularOperator R site u 0 p)
    (D : MarkedRectangularOperator R site v 0 q) :
    MarkedRectangularOperator R host (Fin.append u v) 0 (Fin.append p q) :=
  (G.parallel D).castWordsAndCurrents rfl rfl (by funext i; fin_cases i <;> rfl) rfl

/-- The original encoder graphs in order, preceded by their literal control COPY. -/
def completeEncoderProduct (wire : UniformNeutralMarkedOperator R side 1 1)
    (mirror : MarkedMirrorPlacement R) (G : MarkedRectangularOperator R site u 0 p)
    (D : MarkedRectangularOperator R site v 0 q) :
    MarkedRectangularOperator R site (Fin.append u v) 0 (Fin.append p q) :=
  (wireCopyCoproduct wire mirror).series (encoderParallel G D)

/-- The literal COPY product realizes the complete encoder on
both supported packet charts with the product of the three
exact placement scalars. -/
theorem table_completeEncoderProduct
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (wire : UniformNeutralMarkedOperator R side 1 1)
    (G : MarkedRectangularOperator R site u 0 p) (D : MarkedRectangularOperator R site v 0 q)
    (J : Matrix Y X ℂ) (K : Matrix W Z ℂ) (E : Matrix X I ℂ) (F : Matrix Z I ℂ)
    (s t z : P.field.K)
    (wireRead : ∀ i j : I, wire.table (pin i) (pin j) = if i = j then t else 0)
    (readG : (G.table.submatrix leftPins pin).map embed = embed s • (J*E))
    (readD : (D.table.submatrix rightPins pin).map embed = embed z • (K*F))
    (mirror : MarkedMirrorPlacement R) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ k, embed (conjugate k) = star (embed k))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m y, embed (P.rightFields.get (mirror.rightLabel m) y) = star (embed (P.rightFields.get m y))) :
    ((completeEncoderProduct wire mirror G D).table.submatrix (returnAppendPins leftPins rightPins) pin).map embed =
      embed ((s*z)*conjugate (t^2)) • ((J ⊗ₖ K) * checkerboardEncoderCopyProduct E F) := by
  let A := encoderParallel G D
  have pinOrder : (fun x : I × I => Fin.append (pin x.1) (pin x.2)) =
      (pins : I × I → Fin 2 → Fin l ⊕ Fin r) := by
    funext x i
    fin_cases i <;> rfl
  have pair : (A.table.submatrix (returnAppendPins leftPins rightPins) pins).map embed =
      embed (s*z) • ((J ⊗ₖ K) * (E ⊗ₖ F)) := by
    rw [show A.table = (G.parallel D).table from table_castWordsAndCurrents _ _ _ _ _, ← pinOrder]
    change ((G.parallel D).table.submatrix (fun y : Y × W => Fin.append (leftPins y.1) (rightPins y.2))
      (fun x : I × I => Fin.append (pin x.1) (pin x.2))).map embed = _
    rw [table_map_parallel_submatrix G D embed,readG,readD,Matrix.smul_kronecker,
      Matrix.kronecker_smul,smul_smul,map_mul,Matrix.mul_kronecker_mul]
  have copy := table_map_wireCopyCoproduct wire mirror colour embed t wireRead conjugate compatible edge left right
  rw [completeEncoderProduct, table_series_submatrix _ _ _ _ _ (physicalChannelNumbering_complete colour complete),
    Matrix.map_mul,pair,copy,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← map_mul,
    Matrix.mul_assoc,checkerboardEncoderCopyProduct]

end SymPlGH.TwoSorted.MarkedRectangularOperator
