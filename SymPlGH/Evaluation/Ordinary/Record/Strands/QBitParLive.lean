module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitLiveLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The totals of the bit blocks of a homogeneous family on the live coordinates

The coordinates restrict to the read projections; at the blocks of type Q the matrix units are even, with the
grading of the bits (Lemma 17.27).

When the letter operator `Z` of the parity keeps the live coordinates on both sides and restricts to the parity of the
bit coordinates there (`LiveGens.par`), a matrix homogeneous of a degree for the parity on all coordinates restricts to
one homogeneous of that degree for the parity of the bits (`homog_live`), so its nonzero bit blocks on the live
coordinates have that total (`bitSum_live_of_homog`): the hypothesis `hpar` of the bit split of the atoms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record
open Matrix

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀}
  {G : Bool → ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ} {Z : ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ}
  {live : ∀ x, Fin (K.dim x) → Prop} [∀ x, DecidablePred (live x)]
  {C : QCoordsK (liveCoords K live)} {sec : ∀ x, Fin (C.dim₀ x) → Fin 2} {rS : Fin n → Bool}

open scoped Ribbon.Notation.em

/-- **A homogeneous matrix restricts to a homogeneous matrix on the live coordinates** for the parity of the bits,
when the parity keeps the live coordinates on both sides. -/
theorem homog_live (h : LiveGens K G Z live C sec rS) (hzc : ∀ x t s, Z x (em x t) s ≠ 0 → ∃ t', em x t' = s)
    {wo wi : List (Fin n)} (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) (off : Fin 2)
    (hX : posOp wo (fun _ => Z) * X * posOp wi (fun _ => Z) = sgnOf off • X) :
    posOp wo (fun _ => parOp C) * (X.submatrix (embW em wo) (embW em wi) :
        Matrix (WordIdx (liveCoords K live).dim wo) (WordIdx (liveCoords K live).dim wi) ℂ) *
      posOp wi (fun _ => parOp C) = sgnOf off • X.submatrix (embW em wo) (embW em wi) := by
  have hemb := liveEmb_injective K live
  have hr : restrF em (fun _ : ℕ => Z) = fun _ => parOp C := by
    funext k x t t'
    exact h.par x t t'
  have hc : ColLive em (fun _ : ℕ => Z) := fun _ x t s hs => hzc x t s hs
  have hw : RowLive em (fun _ : ℕ => Z) := fun _ x t s hs => h.zrow x t s hs
  ext j i
  have e1 := mul_posOp_restr em hemb (fun _ : ℕ => Z) hw (posOp wo (fun _ => Z) * X) j i
  have e2 : ∀ j' i', (posOp wo (fun _ => Z) * X) (embW em wo j') (embW em wi i') =
      (posOp wo (fun _ => parOp C) * (X.submatrix (embW em wo) (embW em wi) :
        Matrix (WordIdx (liveCoords K live).dim wo) (WordIdx (liveCoords K live).dim wi) ℂ)) j' i' := fun j' i' => by
    exact (posOp_mul_restr em hemb (fun _ : ℕ => Z) hc X j' i').trans
      (congrArg (fun F => (posOp wo F * X.submatrix (embW em wo) (embW em wi)) j' i') hr)
  have e3 : (posOp wo (fun _ => Z) * X).submatrix (embW em wo) (embW em wi) =
      (posOp wo (fun _ => parOp C) * (X.submatrix (embW em wo) (embW em wi) :
        Matrix (WordIdx (liveCoords K live).dim wo) (WordIdx (liveCoords K live).dim wi) ℂ)) := by
    ext j' i'
    exact e2 j' i'
  rw [e3, hr] at e1
  exact e1.symm.trans (congrFun (congrFun hX (embW em wo j)) (embW em wi i))

/-- **The nonzero bit blocks of a homogeneous matrix on the live coordinates have its degree as total** (the
hypothesis `hpar` of the bit split of the atoms). -/
theorem bitSum_live_of_homog (h : LiveGens K G Z live C sec rS)
    (hzc : ∀ x t s, Z x (em x t) s ≠ 0 → ∃ t', em x t' = s) {wo wi : List (Fin n)}
    (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) (off : Fin 2)
    (hX : posOp wo (fun _ => Z) * X * posOp wi (fun _ => Z) = sgnOf off • X)
    (j : WordIdx C.dim₀ wo) (i : WordIdx C.dim₀ wi) (y : WordIdx C.μx wo × WordIdx C.μx wi)
    (hne : bitBlk C.sp (X.submatrix (embW em wo) (embW em wi) :
      Matrix (WordIdx (liveCoords K live).dim wo) (WordIdx (liveCoords K live).dim wi) ℂ) j i y.1 y.2 ≠ 0) :
    bitSum wo wi y = off :=
  bitSum_of_homog C _ off (homog_live h hzc X off hX) j i y hne

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
