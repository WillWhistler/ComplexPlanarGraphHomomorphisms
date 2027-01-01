module

public import SymPlGH.Core.CarrierPassageChartLaws
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening

/-!
# The unit flip in changed host coordinates

The chart acts only on the carrier. A base insertion moves
through the chart at both ends, and the empty base passage
is unchanged by a unitary change of carrier coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker

variable {U V X Y : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

local notation "Id[" A "]" => (1 : Matrix A A ℂ)

/-- A rectangular operation on the base remains natural
after the same carrier change at the two ends. -/
theorem MatrixPassNatural.transport_carrier_chart (chart : Matrix Y X ℂ)
    {source : Matrix (X × U) (U × X) ℂ} {target : Matrix (X × V) (V × X) ℂ}
    {base : Matrix V U ℂ} (natural : MatrixPassNatural source target base) :
    MatrixPassNatural (transportCodePassage chart source) (transportCodePassage chart target) base := by
  unfold MatrixPassNatural transportCodePassage at *
  have input :
      (Id[V] ⊗ₖ chartᴴ) * (base ⊗ₖ Id[Y]) = (base ⊗ₖ Id[X]) * (Id[U] ⊗ₖ chartᴴ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have output :
      (chart ⊗ₖ Id[V]) * (Id[X] ⊗ₖ base) = (Id[Y] ⊗ₖ base) * (chart ⊗ₖ Id[U]) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  calc
    _ = (chart ⊗ₖ Id[V]) * (target * (base ⊗ₖ Id[X])) * (Id[U] ⊗ₖ chartᴴ) := by
      simp only [Matrix.mul_assoc, input]
    _ = _ := by rw [natural, ← Matrix.mul_assoc (chart ⊗ₖ Id[V]), output]; simp only [Matrix.mul_assoc]

omit [Fintype V] [DecidableEq V] in
/-- Changing both ends of a passage by a unitary chart
preserves its source isometry. -/
theorem transportCodePassage_isometry (chart : Matrix Y X ℂ)
    (pass : Matrix (X × U) (U × X) ℂ)
    (chartSource : chartᴴ * chart = 1) (chartTarget : chart * chartᴴ = 1)
    (passSource : passᴴ * pass = 1) :
    (transportCodePassage chart pass)ᴴ * transportCodePassage chart pass = 1 := by
  let L := chart ⊗ₖ Id[U]
  let R := Id[U] ⊗ₖ chartᴴ
  have source : Lᴴ * L = Id[X × U] := by
    dsimp only [L]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, chartSource, Matrix.one_kronecker_one]
  have target : Rᴴ * R = Id[U × Y] := by
    dsimp only [R]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      chartTarget, Matrix.one_kronecker_one]
  change (L * pass * R)ᴴ * (L * pass * R) = 1
  calc
    _ = Rᴴ * (passᴴ * (Lᴴ * L) * pass) * R := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by first | rw [source, Matrix.mul_one, passSource, Matrix.mul_one, target] | (rw [source]; dsimp only; rw [Matrix.mul_one, passSource, Matrix.mul_one, target])

omit [Fintype Y] in
/-- The unitary carrier chart preserves the empty flip. -/
theorem transportCodePassage_empty (chart : Matrix Y X ℂ) (target : chart * chartᴴ = Id[Y]) :
    transportCodePassage chart (unitCarrierPassage (H := X)) = unitCarrierPassage (H := Y) := by
  let outX := Equiv.prodUnique X Unit
  let inX := Equiv.uniqueProd X Unit
  let outY := Equiv.prodUnique Y Unit
  let inY := Equiv.uniqueProd Y Unit
  have left : chart ⊗ₖ Id[Unit] = chart.submatrix outY outX := by
    ext ⟨y,a⟩ ⟨x,b⟩
    cases a
    cases b
    exact mul_one (chart y x)
  have right : Id[Unit] ⊗ₖ chartᴴ = chartᴴ.submatrix inX inY := by
    ext ⟨a,x⟩ ⟨b,y⟩
    cases a
    cases b
    exact one_mul (chartᴴ x y)
  change ((chart ⊗ₖ Id[Unit]) * Id[X].submatrix outX inX) * (Id[Unit] ⊗ₖ chartᴴ) =
    Id[Y].submatrix outY inY
  rw [left, right, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.mul_one, target]

private theorem successive_empty_carrier_passage {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] :
    successiveCarrierPassage (unitCarrierPassage (H := A)) (unitCarrierPassage (H := B)) =
      unitCarrierPassage (H := A × B) := by
  ext ⟨⟨a,b⟩,u⟩ ⟨v,⟨x,y⟩⟩
  cases u
  cases v
  rw [successiveCarrierPassage_apply]
  simp only [Fintype.sum_unique, unitCarrierPassage, Matrix.submatrix_apply]
  exact congrFun (congrFun Matrix.one_kronecker_one (a,b)) (x,y)

/-- The two supplied shore unit flips give the flip on their
ordered word, then on the transported host carrier. -/
theorem transportCodePassage_successiveUnit
    {Z H : Type*} [Fintype Z] [DecidableEq Z] [Fintype H] [DecidableEq H]
    (chart : Matrix H (X × Z) ℂ) (chartTarget : chart * chartᴴ = 1)
    (first : Matrix (X × U) (U × X) ℂ) (second : Matrix (Z × U) (U × Z) ℂ)
    (unit : Matrix U Unit ℂ)
    (left : MatrixPassNatural unitCarrierPassage first unit)
    (right : MatrixPassNatural unitCarrierPassage second unit) :
    MatrixPassNatural unitCarrierPassage
      (transportCodePassage chart (successiveCarrierPassage first second)) unit := by
  have pair := left.successiveCarrier right
  rw [successive_empty_carrier_passage] at pair
  have transport := pair.transport_carrier_chart chart
  rw [transportCodePassage_empty chart chartTarget] at transport
  exact transport

end SymPlGH.CopyPartition
