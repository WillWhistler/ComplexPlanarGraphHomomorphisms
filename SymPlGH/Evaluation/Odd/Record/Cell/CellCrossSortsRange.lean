module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsCarry
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The carried code range lies in the range of the first code (hRW of the carried-code comparison)

See Lemma 15.17.

* `cross_of_transport'` (matrix algebra): **the comparison for a code carried along `V`, on the range `A D`**: as
  `cross_of_transport`, with the range `R_g` of the first code fixing `W (A D)`;
* `range_carry` (matrix algebra): `R = A_Q D_g` fixes `W (A D_J)` when `A_Q W A = W A`, `D_g W = W D_J`,
  `A D_J = D_J A` and `D_J` is idempotent;
* `carry_range`: the carried word of the code projection of the carried code lands in the range of the first code;
* `rangeAt_carry`: its transport read on the coordinates of the codes beside the lift, after the conjugation by `α`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Algebra

/-- **The comparison for a code carried along `V`, on the range `A D`**. -/
theorem cross_of_transport' {M N M' N' : Type} [Fintype M] [Fintype M'] [Fintype N']
    (G H K C : Matrix N M ℂ) (A Dm : Matrix M M ℂ) (Hg Cg : Matrix N' M' ℂ) (Rg : Matrix M' M' ℂ)
    (Vo : Matrix N N' ℂ) (Vi : Matrix M M' ℂ) (W : Matrix M' M ℂ)
    (hGA : G * A = H * A) (hH : H = Vo * Hg * W) (hK : K * (A * Dm) = C * (A * Dm)) (hC : C * Vi = Vo * Cg)
    (hVA : Vi * W * A = A) (hg : Cg * Rg = Hg * Rg) (hRW : Rg * (W * (A * Dm)) = W * (A * Dm)) :
    G * A * Dm = K * A * Dm := by
  have e1 : Vi * (W * (A * Dm)) = A * Dm := by
    rw [← Matrix.mul_assoc W A Dm, ← Matrix.mul_assoc Vi (W * A) Dm, ← Matrix.mul_assoc Vi W A, hVA]
  have e3 : Cg * (W * (A * Dm)) = Hg * (W * (A * Dm)) := by
    calc Cg * (W * (A * Dm)) = Cg * (Rg * (W * (A * Dm))) := by rw [hRW]
      _ = Cg * Rg * (W * (A * Dm)) := (Matrix.mul_assoc _ _ _).symm
      _ = Hg * Rg * (W * (A * Dm)) := by rw [hg]
      _ = Hg * (W * (A * Dm)) := by rw [Matrix.mul_assoc, hRW]
  calc G * A * Dm = H * A * Dm := by rw [hGA]
    _ = Vo * (Hg * (W * (A * Dm))) := by rw [hH]; simp only [Matrix.mul_assoc]
    _ = Vo * (Cg * (W * (A * Dm))) := by rw [e3]
    _ = C * (Vi * (W * (A * Dm))) := by rw [← Matrix.mul_assoc Vo Cg, ← hC, Matrix.mul_assoc]
    _ = C * (A * Dm) := by rw [e1]
    _ = K * A * Dm := by rw [← hK, Matrix.mul_assoc]

/-- **The carried range lies in the range of the first code beside the lift.** -/
theorem range_carry {M M' : Type} [Fintype M] [Fintype M'] (AQ Dg : Matrix M' M' ℂ) (W : Matrix M' M ℂ)
    (A DJ : Matrix M M ℂ) (ha : AQ * (W * A) = W * A) (hb : Dg * W = W * DJ) (hc : A * DJ = DJ * A)
    (hd : DJ * DJ = DJ) : AQ * Dg * (W * (A * DJ)) = W * (A * DJ) := by
  calc AQ * Dg * (W * (A * DJ)) = AQ * ((Dg * W) * (A * DJ)) := by simp only [Matrix.mul_assoc]
    _ = AQ * (W * (DJ * A * DJ)) := by rw [hb]; simp only [Matrix.mul_assoc]
    _ = AQ * (W * (A * (DJ * DJ))) := by rw [← hc]; simp only [Matrix.mul_assoc]
    _ = AQ * (W * A) * DJ := by rw [hd]; simp only [Matrix.mul_assoc]
    _ = W * (A * DJ) := by rw [ha, Matrix.mul_assoc]

/-- The conjugate of a product of two matrices by a unitary `α ⊗ 1` is the product of the conjugates. -/
theorem conj_mul2 {k m n o : Type} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype o] [DecidableEq o] (α : Matrix k k ℂ) (hα : αᴴ * α = 1)
    (A : Matrix (k × m) (k × n) ℂ) (B : Matrix (k × n) (k × o) ℂ) :
    (α ⊗ₖ (1 : Matrix m m ℂ)) * (A * B) * (αᴴ ⊗ₖ (1 : Matrix o o ℂ)) =
      (α ⊗ₖ (1 : Matrix m m ℂ)) * A * (αᴴ ⊗ₖ (1 : Matrix n n ℂ)) *
        ((α ⊗ₖ (1 : Matrix n n ℂ)) * B * (αᴴ ⊗ₖ (1 : Matrix o o ℂ))) := by
  have hn : (αᴴ ⊗ₖ (1 : Matrix n n ℂ)) * (α ⊗ₖ (1 : Matrix n n ℂ)) = 1 := by
    rw [← mul_kronecker_mul, hα, Matrix.one_mul, one_kronecker_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (αᴴ ⊗ₖ (1 : Matrix n n ℂ)) (α ⊗ₖ (1 : Matrix n n ℂ)), hn, Matrix.one_mul]

end Algebra

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY Notation.WAY Notation.TT Notation.TxW Notation.RRc Notation.CCc Notation.BXc

variable {c c' : Y.CellSortCode}

open scoped Notation.WuC Notation.ALc Notation.ARc Notation.RHc

variable {c c' : Y.CellSortCode}

/-- **The carried word of the projection of the carried code lands in the range of the first code**: from
`Q' = wa Q w` and `Q w wa = Q`. -/
theorem carry_range (Lg : Y.CellLiftData c) (LJ : Y.CellLiftData c')
    (w : (RY).wire (Y.sortList c) ⟶ (RY).wire (Y.sortList c'))
    (wa : (RY).wire (Y.sortList c') ⟶ (RY).wire (Y.sortList c))
    (hQ : LJ.Q = wa ≫ Lg.Q ≫ w) (hQw : Lg.Q ≫ w ≫ wa = Lg.Q) :
    (Y.sortProj c').hom ≫ wa.hom ≫ Lg.Q.hom = (Y.sortProj c').hom ≫ wa.hom := by
  have h1 : LJ.Q ≫ wa = wa ≫ Lg.Q := by
    rw [hQ]
    simp only [Category.assoc]
    rw [hQw]
  have e : Y.sortProj c' ≫ wa ≫ Lg.Q = Y.sortProj c' ≫ wa := by
    rw [← h1, ← Category.assoc, LJ.proj_Q]
  exact congrArg (fun f => f.hom) e

set_option maxHeartbeats 1600000 in
/-- **The carried code range lies in the range of the first code**, read on the coordinates of the codes beside the
lift after the conjugation by `α`: `A_Q (W A) = W A`. -/
theorem rangeAt_carry (x : Bool)
    (wi : ((RY).wire (Y.sortList c')).obj ⟶ ((RY).wire (Y.sortList c)).obj)
    (Qg : ((RY).wire (Y.sortList c)).obj ⟶ ((RY).wire (Y.sortList c)).obj)
    (hq : (Y.sortProj c').hom ≫ wi ≫ Qg = (Y.sortProj c').hom ≫ wi)
    (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) (hα : αᴴ * α = 1) :
    (ALc α (WuC c × BXc x)) * ((CTY) (Qg ▷ TxW x)).submatrix (RHc c x) (RHc c x) * (ARc α (WuC c × BXc x)) *
        ((ALc α (WuC c × BXc x)) * ((CTY) (wi ▷ TxW x)).submatrix (RHc c x) (RHc c' x) * (ARc α (WuC c' × BXc x)) *
          ((ALc α (WuC c' × BXc x)) * openWhiskerRight (BXc x) ((CTY) c'.e) * (ARc α (WuC c' × BXc x)))) =
      (ALc α (WuC c × BXc x)) * ((CTY) (wi ▷ TxW x)).submatrix (RHc c x) (RHc c' x) * (ARc α (WuC c' × BXc x)) *
          ((ALc α (WuC c' × BXc x)) * openWhiskerRight (BXc x) ((CTY) c'.e) * (ARc α (WuC c' × BXc x))) := by
  have hw : ((Y.sortProj c').hom ▷ TxW x) ≫ (wi ▷ TxW x) ≫ (Qg ▷ TxW x) =
      ((Y.sortProj c').hom ▷ TxW x) ≫ (wi ▷ TxW x) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, hq]
  have k1 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((Y.sortProj c').hom ▷ TxW x) ((wi ▷ TxW x) ≫ (Qg ▷ TxW x))
  have k2 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wi ▷ TxW x) (Qg ▷ TxW x)
  have k3 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((Y.sortProj c').hom ▷ TxW x) (wi ▷ TxW x)
  have e : (CTY) (Qg ▷ TxW x) * (CTY) (wi ▷ TxW x) * (CTY) ((Y.sortProj c').hom ▷ TxW x) =
      (CTY) (wi ▷ TxW x) * (CTY) ((Y.sortProj c').hom ▷ TxW x) :=
    ((congrArg (· * (CTY) ((Y.sortProj c').hom ▷ TxW x)) k2).symm.trans k1.symm).trans
      ((congrArg (CTY) hw).trans k3)
  have h0 := Matrix.submatrix_mul_equiv ((CTY) (Qg ▷ TxW x)) ((CTY) (wi ▷ TxW x)) (RHc c x) (RHc c x) (RHc c' x)
  have h0' := Matrix.submatrix_mul_equiv ((CTY) (Qg ▷ TxW x) * (CTY) (wi ▷ TxW x))
    ((CTY) ((Y.sortProj c').hom ▷ TxW x)) (RHc c x) (RHc c' x) (RHc c' x)
  have h3 := Matrix.submatrix_mul_equiv ((CTY) (wi ▷ TxW x)) ((CTY) ((Y.sortProj c').hom ▷ TxW x))
    (RHc c x) (RHc c' x) (RHc c' x)
  have hr := sortProjT_read Y (c := c') x
  have m := (congrArg (· * _) h0).trans (h0'.trans ((congrArg (fun M => M.submatrix (RHc c x) (RHc c' x)) e).trans
    h3.symm))
  have m2 := (congrArg (HMul.hMul (_ * _)) hr).symm.trans (m.trans (congrArg (HMul.hMul _) hr))
  have c1 := conj_mul3 α hα (((CTY) (Qg ▷ TxW x)).submatrix (RHc c x) (RHc c x))
    (((CTY) (wi ▷ TxW x)).submatrix (RHc c x) (RHc c' x)) (openWhiskerRight (BXc x) ((CTY) c'.e))
  have c2 := conj_mul2 α hα (((CTY) (wi ▷ TxW x)).submatrix (RHc c x) (RHc c' x))
    (openWhiskerRight (BXc x) ((CTY) c'.e))
  exact (Matrix.mul_assoc _ _ _).symm.trans (c1.symm.trans ((congrArg (fun M => (ALc α (WuC c × BXc x)) * M *
    (ARc α (WuC c' × BXc x))) m2).trans c2))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
