module

public import SymPlGH.Problem.NativePacket.NativePacketGenuinePair
public import SymPlGH.Problem.NativePacket.NativePacketAdjoint
public import SymPlGH.Problem.NativePacket.NativePacketPrefixCup
public import SymPlGH.Core.ProbeHalfBraidDualRail

/-!
# The genuine mate through the dual of a signed letter

The code is kept in the same original chart. Bending the two
letter ends of the reflected passage reverses its currents and
retains their physical order on the dual word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH SymPlGH.NativeOwner CopyPartition Matrix
open scoped Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X C : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {Q : NativePacketCut R emb u p C} {A : NativePacketCut R emb v q X}
  {f : Matrix (X × C) (C × X) ℂ} (F : (Q.tensor A).PaidMap (A.tensor Q) f)
  (control : CheckerboardEncoderControl R side colour emb)

local notation "Empty" => (empty R emb)
local notation "Pair" => pairingRow (1 : Matrix X X ℂ)

/-- Two genuine ends of the letter and the reflected original
passage give the physical opposite rail on the same code. -/
def genuineCarrierMate :
    (Q.tensor A.dual).PaidMap (A.dual.tensor Q) (bendInverseRail f) := by
  have halfGauge : emb (1 : P.field.K) =
      star (((A.tensor Q).gauge / (Q.tensor A).gauge : ℂˣ) : ℂ) *
        (((A.tensor Q).gauge / (Q.tensor A).gauge : ℂˣ) : ℂ) := by
    change emb (1 : P.field.K) = star (↑((A.gauge * Q.gauge) / (Q.gauge * A.gauge)) : ℂ) *
      (↑((A.gauge * Q.gauge) / (Q.gauge * A.gauge)) : ℂ)
    rw [mul_comm A.gauge Q.gauge]
    simp
  let reversed := F.adjointOfGauge control.mirror control.conjugate control.compatible
    control.edge control.left control.right 1 halfGauge
  let leftCap := A.genuineCap control
  have leftGauge : emb (1 : P.field.K) =
      star (((Empty).gauge / (A.dual.tensor A).gauge : ℂˣ) : ℂ) *
        (((Empty).gauge / (A.dual.tensor A).gauge : ℂˣ) : ℂ) := by
    change emb (1 : P.field.K) = star (↑((1 : ℂˣ) / (A.gauge⁻¹*A.gauge)) : ℂ) *
      (↑((1 : ℂˣ) / (A.gauge⁻¹*A.gauge)) : ℂ)
    simp
  let cup := leftCap.adjointOfGauge control.mirror control.conjugate control.compatible
    control.edge control.left control.right 1 leftGauge
  let rightCup := A.genuineCup
  have rightGauge : emb (1 : P.field.K) =
      star (((A.tensor A.dual).gauge / (Empty).gauge : ℂˣ) : ℂ) *
        (((A.tensor A.dual).gauge / (Empty).gauge : ℂˣ) : ℂ) := by
    change emb (1 : P.field.K) = star (↑((A.gauge*A.gauge⁻¹) / (1 : ℂˣ)) : ℂ) *
      (↑((A.gauge*A.gauge⁻¹) / (1 : ℂˣ)) : ℂ)
    simp
  let cap₀ := rightCup.adjointOfGauge control.mirror control.conjugate control.compatible
    control.edge control.left control.right 1 rightGauge
  let cap : (A.tensor A.dual).PaidMap Empty Pair :=
    ⟨cap₀.placed,cap₀.scale,cap₀.read.trans (congrArg (fun m =>
      (A.tensor A.dual).multiplier Empty cap₀.scale •
        ((Empty).chart * m * (A.tensor A.dual).chartᴴ)) (Matrix.conjTranspose_conjTranspose _))⟩
  let opened := ((cup.tensor (identity Q)).associateOutputRight).removeEmptyInputLeft
  let coupon := (((opened.series ((identity A.dual).tensor reversed))).associateOutputLeft).closePairedEnd cap
  refine ⟨coupon.placed,coupon.scale,coupon.read.trans (congrArg (fun m =>
    (Q.tensor A.dual).multiplier (A.dual.tensor Q) coupon.scale •
      ((A.dual.tensor Q).chart * m * (Q.tensor A.dual).chartᴴ)) ?_)⟩
  let input := ((Pairᴴ ⊗ₖ (1 : Matrix C C ℂ)).submatrix (Equiv.prodAssoc X X C).symm
    (Equiv.uniqueProd C Unit).symm)
  let middle := (1 : Matrix X X ℂ) ⊗ₖ fᴴ
  have bent (x y : X) (a b : C) : (middle * input) (x,(b,y)) a = fᴴ (b,y) (x,a) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [middle,input,Matrix.kronecker_apply,Matrix.submatrix_apply,Equiv.prodAssoc_symm_apply,
      Equiv.uniqueProd_symm_apply,Matrix.conjTranspose_apply,pairingRow,Matrix.one_apply,apply_ite,star_one,star_zero,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ off
      simp [Ne.symm off]
    · simp
  ext ⟨x,b⟩ ⟨a,y⟩
  change closePairedEndMatrix ((middle * input).submatrix (Equiv.prodAssoc X C X) id) Pair (x,b) (a,y) =
    bendInverseRail f (x,b) (a,y)
  rw [closePairedEndMatrix_apply]
  simp only [Matrix.submatrix_apply,Equiv.prodAssoc_apply,id_eq,bent,pairingRow,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,bendInverseRail,
    Matrix.conjTranspose_apply]

/-- For the original one-code probe, Hermitian blocks identify
the same paid bent map in the opposite probe coordinates. -/
def genuineProbeMate (hermitian : ∀ a b, (passageBlock f a b).IsHermitian) :
    (Q.tensor A.dual).PaidMap (A.dual.tensor Q) (oppositeProbePassage f) := by
  let paid := F.genuineCarrierMate control
  exact ⟨paid.placed,paid.scale,paid.read.trans (congrArg (fun M =>
    (Q.tensor A.dual).multiplier (A.dual.tensor Q) paid.scale •
      ((A.dual.tensor Q).chart * M * (Q.tensor A.dual).chartᴴ)) (bendInverseRail_eq_opposite hermitian))⟩

end SymPlGH.TwoSorted.NativePacketCut.PaidMap
