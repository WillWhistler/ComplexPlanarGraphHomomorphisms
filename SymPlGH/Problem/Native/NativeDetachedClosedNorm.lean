module

public import SymPlGH.Problem.Native.NativeBlackLeafTipTrace
public import SymPlGH.Problem.Native.NativeDetachedBankChoice

/-!
# The reflected norm of a detached root

The original marked rectangle bends its input in reverse order. Sewing
its reflection on the whole bent cut gives the Gram trace in occupied
coordinates, with the two original field and chart multipliers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r

/-- Close both physical intervals against their reflected copies. -/
def closeSquaredNorm (G : MarkedRectangularOperator R u v p q) (mirror : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) Fin.elim0 Fin.elim0 Fin.elim0 :=
  G.bendInput.series (G.bendInput.adjoint mirror)

private def reversePins (n : ℕ) : (Fin n → Colour) ≃ (Fin n → Colour) where
  toFun x := x ∘ Fin.rev
  invFun x := x ∘ Fin.rev
  left_inv x := by funext i; simp only [Function.comp_apply, Fin.rev_rev]
  right_inv x := by funext i; simp only [Function.comp_apply, Fin.rev_rev]

/-- Every pair of old input and output assignments occurs once in the
closed graph, including when either interval is empty. -/
theorem closeSquaredNorm_read (G : MarkedRectangularOperator R u v p q)
    (mirror : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ)
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m y, embed (P.rightFields.get (mirror.rightLabel m) y) = star (embed (P.rightFields.get m y))) :
    embed ((G.closeSquaredNorm mirror).table Fin.elim0 Fin.elim0) =
      ((G.table.map embed)ᴴ * G.table.map embed).trace := by
  classical
  let bend := G.bendInput.table.map embed
  have closed : (G.closeSquaredNorm mirror).table.map embed = bendᴴ * bend := by
    rw [closeSquaredNorm, table_map_series, table_map_adjoint _ mirror embed edge left right]
  have read := congrFun (congrFun closed Fin.elim0) Fin.elim0
  rw [Matrix.map_apply, Matrix.mul_apply] at read
  rw [read]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  let order := (Equiv.prodCongr (Equiv.refl (Fin b → Colour)) (reversePins a)).trans
    (Fin.appendEquiv b a)
  rw [← Equiv.sum_comp order]
  simp only [Matrix.conjTranspose_apply, bend, Matrix.map_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change star (embed (G.bendInput.table (Fin.append y (x ∘ Fin.rev)) Fin.elim0)) *
    embed (G.bendInput.table (Fin.append y (x ∘ Fin.rev)) Fin.elim0) = _
  rw [G.table_bendInput]

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted

open Matrix
open scoped Matrix

variable {C D X Y : Type*} [Fintype C] [Fintype D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Isometric charts contribute no factor to the closed Gram trace. -/
theorem trace_scaledChartGram (J : Matrix C X ℂ) (K : Matrix D Y ℂ)
    (f : Matrix Y X ℂ) (c : ℂ) (source : Jᴴ * J = 1) (target : Kᴴ * K = 1) :
    ((c • (K * f * Jᴴ))ᴴ * (c • (K * f * Jᴴ))).trace =
      (star c * c) * (fᴴ * f).trace := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  have gram : (K * f * Jᴴ)ᴴ * (K * f * Jᴴ) = J * (fᴴ * f) * Jᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul]
    calc
      _ = J * (fᴴ * ((Kᴴ * K) * f)) * Jᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by first | rw [target, Matrix.one_mul] | (rw [target]; dsimp only; rw [Matrix.one_mul])
  first | rw [gram, Matrix.trace_mul_comm, ← Matrix.mul_assoc Jᴴ, source, Matrix.one_mul] | (rw [gram, Matrix.trace_mul_comm, ← Matrix.mul_assoc Jᴴ, source]; dsimp only; rw [Matrix.one_mul])

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open Matrix
open scoped Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y} {f : Matrix Y X ℂ}

/-- Sewing the physical rectangle and its reflection cancels both
isometric charts. The squared modulus of the physical multiplier
retains the complete payment. -/
theorem closeSquaredNorm_read (F : A.PaidMap B f)
    (mirror : MarkedMirrorPlacement R)
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m y, embed (P.rightFields.get (mirror.rightLabel m) y) = star (embed (P.rightFields.get m y))) :
    let c := A.multiplier B F.scale
    embed ((F.placed.closeSquaredNorm mirror).table Fin.elim0 Fin.elim0) =
      (star c * c) * (fᴴ * f).trace := by
  intro c
  rw [F.placed.closeSquaredNorm_read mirror embed edge left right, F.read]
  exact trace_scaledChartGram A.chart B.chart f c A.isometry B.isometry

end SymPlGH.TwoSorted.NativePacketCut.PaidMap

namespace SymPlGH.TwoSorted.NativeFringePlacement

open SymPlGH.CopyPartition Matrix
open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X U : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {A : NativeMarkedSourcePacket source one one u p X}
  {side : Bool} {H : CheckerboardEncoderControl R side (if side then rc else lc) embed}

end SymPlGH.TwoSorted.NativeFringePlacement
