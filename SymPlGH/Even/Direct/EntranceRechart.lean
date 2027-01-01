module

public import SymPlGH.Problem.Marked.MarkedProbeChoiRead
public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Core.SquareBundlePassage
public import SymPlGH.Even.Direct.LetterCoordinates

/-!
# A packet read in other orthonormal coordinates of the same range

See Theorem 14.1. The letter of a packet is the range of
its placed projector; any isometry `J'` with the same range projection `J' J'ᴴ = J Jᴴ` is a chart
of the same letter. The placed projector and the placed passages are unchanged; the passage
operators are transported by the unitary `B = J'ᴴ J` (`transportCodePassage`), so their blocks
are `B h_{j i} Bᴴ`, again a magic array.

* `NativePacketCut.rechart`, `NativePacketPassage.rechart`, `NativeMarkedSourcePacket.rechart`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}

/-- The ordered product chart times a Kronecker product is the product chart of the products. -/
theorem orderedProductChart_mul_kronecker {a b : ℕ} {X₁ Y₁ X₂ Y₂ : Type} [Fintype X₁] [Fintype Y₁]
    [Fintype X₂] [Fintype Y₂] (A : Matrix (Fin a → Fin l ⊕ Fin r) X₁ ℂ) (B : Matrix (Fin b → Fin l ⊕ Fin r) Y₁ ℂ)
    (U : Matrix X₁ X₂ ℂ) (V : Matrix Y₁ Y₂ ℂ) :
    orderedProductChart A B * (U ⊗ₖ V) = orderedProductChart (A * U) (B * V) := by
  unfold orderedProductChart
  rw [Matrix.mul_kronecker_mul]
  ext y c
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

namespace NativePacketCut

/-- **Algebraic orthonormal coordinates of a letter** (Theorem 14.1): the range projection of an
occupied cut is its placed projector divided by the field scale, so it has algebraic entries
when the field embeds algebraically, and its range has algebraic orthonormal coordinates. -/
theorem exists_algebraicChart (A : NativePacketCut R embed u p X) (algebraic : ∀ x, IsAlgebraic ℚ (embed x)) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (J : Matrix (Fin n → Fin l ⊕ Fin r) S ℂ),
      Jᴴ * J = 1 ∧ J * Jᴴ = A.chart * A.chartᴴ ∧ ∀ y s, IsAlgebraic ℚ (J y s) := by
  apply SymPlGH.Record.Direct.exists_algebraicRangeChart A.chart A.isometry
  intro y z
  have e := congrFun (congrFun A.projectorRead y) z
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at e
  have hs : embed (A.projectorScale : P.field.K) ≠ 0 := (map_ne_zero embed).2 A.projectorScale.ne_zero
  have read : (A.chart * A.chartᴴ) y z = embed (A.projector.table y z * (A.projectorScale : P.field.K)⁻¹) := by
    rw [map_mul, map_inv₀, e, mul_comm, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  rw [read]
  exact algebraic _

/-- **The same letter in other coordinates**: an isometry with the same range projection is a
chart of the same occupied cut, with the same placed projector. -/
def rechart (A : NativePacketCut R embed u p X) (J : Matrix (Fin n → Fin l ⊕ Fin r) Y ℂ) (iso : Jᴴ * J = 1)
    (range : J * Jᴴ = A.chart * A.chartᴴ) : NativePacketCut R embed u p Y where
  chart := J
  isometry := iso
  gauge := A.gauge
  projector := A.projector
  projectorScale := A.projectorScale
  projectorRead := by rw [A.projectorRead, range]

end NativePacketCut

/-- The comparison of the two charts of one letter, `B = J'ᴴ J`. -/
def chartComparison (A : NativePacketCut R embed u p X) (J : Matrix (Fin n → Fin l ⊕ Fin r) Y ℂ) : Matrix Y X ℂ :=
  Jᴴ * A.chart

omit [DecidableEq Y] in
/-- The chart comparison is an isometry. -/
theorem chartComparison_iso (A : NativePacketCut R embed u p X) (J : Matrix (Fin n → Fin l ⊕ Fin r) Y ℂ)
    (range : J * Jᴴ = A.chart * A.chartᴴ) : (chartComparison A J)ᴴ * chartComparison A J = 1 := by
  unfold chartComparison
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc J,
    range, Matrix.mul_assoc, A.isometry, Matrix.mul_one, A.isometry]

/-- The chart comparison is a coisometry. -/
theorem chartComparison_coiso (A : NativePacketCut R embed u p X) (J : Matrix (Fin n → Fin l ⊕ Fin r) Y ℂ)
    (iso : Jᴴ * J = 1) (range : J * Jᴴ = A.chart * A.chartᴴ) : chartComparison A J * (chartComparison A J)ᴴ = 1 := by
  unfold chartComparison
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc A.chart,
    ← range, Matrix.mul_assoc, iso, Matrix.mul_one, iso]

omit [DecidableEq Y] in
/-- The new chart times the comparison is the old chart. -/
theorem chart_chartComparison (A : NativePacketCut R embed u p X) (J : Matrix (Fin n → Fin l ⊕ Fin r) Y ℂ)
    (range : J * Jᴴ = A.chart * A.chartᴴ) : J * chartComparison A J = A.chart := by
  unfold chartComparison
  rw [← Matrix.mul_assoc, range, Matrix.mul_assoc, A.isometry, Matrix.mul_one]

namespace NativePacketPassage

variable {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}

/-- **A passage read in the new chart**: the same placed crossing; the operator is transported
by the chart comparison. -/
def rechart {A : NativePacketCut R embed u p X} (W : NativePacketPassage A side colour)
    (J : Matrix (Fin n → Fin l ⊕ Fin r) Y ℂ) (iso : Jᴴ * J = 1) (range : J * Jᴴ = A.chart * A.chartᴴ) :
    NativePacketPassage (A.rechart J iso range) side colour where
  operator := transportCodePassage (chartComparison A J) W.operator
  blocks := W.blocks.transport_unitary _ (chartComparison_iso A J range) (chartComparison_coiso A J iso range)
  placed := W.placed
  scale := W.scale
  read := by
    rw [W.read]
    congr 1
    change _ = orderedProductChart J _ * ((chartComparison A J ⊗ₖ (1 : Matrix I I ℂ)) * W.operator *
      ((1 : Matrix I I ℂ) ⊗ₖ (chartComparison A J)ᴴ)) * (orderedProductChart _ J)ᴴ
    have left := orderedProductChart_mul_kronecker J (physicalPinChart (singleHostNumbering colour))
      (chartComparison A J) (1 : Matrix I I ℂ)
    have right := orderedProductChart_mul_kronecker (physicalPinChart (singleHostNumbering colour)) J
      (1 : Matrix I I ℂ) (chartComparison A J)
    rw [chart_chartComparison A J range, Matrix.mul_one] at left right
    have right' := congrArg Matrix.conjTranspose right
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at right'
    rw [← right', ← left]
    simp only [Matrix.mul_assoc]

end NativePacketPassage

namespace NativeMarkedSourcePacket

variable {U : Type} {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource (P := P) (I := I) R false true lc rc embed} {a b : U}

/-- **A packet read in other coordinates of the same letter**: the source cube is transported by
the same unitary. -/
def rechart (A : NativeMarkedSourcePacket source a b u p X) (J : Matrix (Fin n → Fin l ⊕ Fin r) Y ℂ)
    (iso : Jᴴ * J = 1) (range : J * Jᴴ = A.cut.chart * A.cut.chartᴴ) :
    NativeMarkedSourcePacket source a b u p Y where
  cut := A.cut.rechart J iso range
  left := A.left.rechart J iso range
  right := A.right.rechart J iso range
  cube := checkerboardSourceCube_transportUnitary _ (chartComparison_iso A.cut J range)
    (chartComparison_coiso A.cut J iso range) _ _ _ _ A.cube

end NativeMarkedSourcePacket

end SymPlGH.TwoSorted
