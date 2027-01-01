module

public import SymPlGH.Problem.NativePacket.NativePacketGenuinePair
public import SymPlGH.Problem.NativePacket.NativePacketAdjoint
public import SymPlGH.Problem.NativePacket.NativePacketOrderedReindex
public import SymPlGH.Core.PartialTraceIsometricSupport

/-!
# Partial trace over the original signed packet

The closed interval uses its own projected cup and reflected
cap. Its signed dual carries the opposite currents in reversed
order, so the exterior trace leaves the retained cut unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Kronecker Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I U X : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  (B : NativePacketCut R emb u p U) (A : NativePacketCut R emb v q X)
  (control : CheckerboardEncoderControl R side colour emb)

local notation "Void" => (empty R emb)
local notation "Pairing" => pairingRow (1 : Matrix X X ℂ)

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] in
def rightVacuumChart : (B.tensor Void).OrderedReindex B where
  arity := rfl
  labels := (Equiv.prodUnique U Unit).symm
  shore := by
    change Fin.append u (fun z : Fin 0 => z.elim0) = u
    rw [Fin.append_elim0]
    rfl
  currents := by
    change Fin.append p (0 : Fin 0 → R.PortCurrent) = p
    rw [show (0 : Fin 0 → R.PortCurrent) = Fin.elim0 from Subsingleton.elim _ _,Fin.append_elim0]
    rfl
  gauge := mul_one _
  chart := by
    ext pins x
    change (orderedProductChart B.chart emptyPacketChart) pins (x,()) = B.chart pins x
    let y : Fin 0 → Fin l ⊕ Fin r := Fin.elim0
    have joined : Fin.append pins y = pins := by dsimp [y]; rw [Fin.append_elim0]; rfl
    have read : (orderedProductChart B.chart emptyPacketChart) (Fin.append pins y) (x,()) =
        B.chart pins x := by
      change (B.chart ⊗ₖ emptyPacketChart)
        ((Fin.appendEquiv a 0).symm ((Fin.appendEquiv a 0) (pins,y))) (x,()) = _
      rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
      exact mul_one _
    rwa [joined] at read

/-- The literal partial trace is a paid map on the retained
cut, including the original gauge and all coefficients of its
two genuine ends. -/
def partialTraceLast {f : Matrix (U × X) (U × X) ℂ}
    (F : (B.tensor A).PaidMap (B.tensor A) f) : B.PaidMap B (traceSecondFactor f) := by
  let cup := A.genuineCup
  have gauge : emb (1 : P.field.K) =
      star (((A.tensor A.dual).gauge / (Void).gauge : ℂˣ) : ℂ) *
        (((A.tensor A.dual).gauge / (Void).gauge : ℂˣ) : ℂ) := by
    change emb (1 : P.field.K) = star (↑((A.gauge*A.gauge⁻¹) / (1 : ℂˣ)) : ℂ) *
      (↑((A.gauge*A.gauge⁻¹) / (1 : ℂˣ)) : ℂ)
    simp
  let cap₀ := cup.adjointOfGauge control.mirror control.conjugate control.compatible
    control.edge control.left control.right 1 gauge
  have capRead : (Pairing)ᴴᴴ = Pairing := Matrix.conjTranspose_conjTranspose _
  let cap : (A.tensor A.dual).PaidMap Void Pairing :=
    ⟨cap₀.placed,cap₀.scale,cap₀.read.trans (congrArg (fun m =>
      (A.tensor A.dual).multiplier Void cap₀.scale • ((Void).chart * m * (A.tensor A.dual).chartᴴ)) capRead)⟩
  let start := ((PaidMap.identity B).tensor cup).associateOutputLeft
  let folded := (B.rightVacuumChart).input (start.series (F.closePairedEnd cap))
  refine ⟨folded.placed,folded.scale,folded.read.trans (congrArg (fun m =>
    B.multiplier B folded.scale • (B.chart * m * B.chartᴴ)) ?_)⟩
  ext y x
  change (closePairedEndMatrix f (pairingRow (1 : Matrix X X ℂ)) *
    (((1 : Matrix U U ℂ) ⊗ₖ (pairingRow (1 : Matrix X X ℂ))ᴴ).submatrix (Equiv.prodAssoc U X X) id)) y (x,()) =
      ∑ i, f (y,i) (x,i)
  have capRead (u : U) (i j : X) :
      closePairedEndMatrix f (pairingRow (1 : Matrix X X ℂ)) y ((u,i),j) = f (y,j) (u,i) := by
    rw [closePairedEndMatrix_apply]
    simp only [pairingRow,Matrix.one_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [capRead,Matrix.submatrix_apply,Equiv.prodAssoc_apply,id_eq,Matrix.kronecker_apply,
    Matrix.conjTranspose_apply,pairingRow,Matrix.one_apply,apply_ite,star_one,star_zero]
  simp only [mul_ite,mul_one,mul_zero]
  have step (z : U) (i : X) :
      (∑ j : X, if i = j then (if z = x then f (y,j) (z,i) else 0) else 0) =
        if z = x then f (y,i) (z,i) else 0 := by
    simp
  simp only [step,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end SymPlGH.TwoSorted.NativePacketCut
