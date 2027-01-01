module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftTrace
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreLiftRead
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCup
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagCutCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagCopyGram
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The standard norm of the unit of a code of the cell at its reading (Lemma 15.17)

Lemma 15.17 (the reading at the cell).

* `η₀_normSq_eq_trace`: for a code of reads, the unit is diagonal over the pins, so the squared norm of `η₀ = U 1`
  is the trace of `U Uᴴ`; `copy_normSq_of_standard`: the copy code is standard when the code is and the pin blocks
  have the dimension of the copy;
* `RNatCell.cellWordCode_standard`: **a code of the cell whose flat trace of the projection is the flat trace of
  `u^* u` for its scaled unit reads with the standard norm**: `‖b η₀‖² = tr E`. Both traces are cut by the same
  constant from the readings (`cellRead_trace` at the projection and at `u u^*`), and the reading takes the
  composite `u^* ≫ u` to `U Uᴴ`.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

section Reads

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (R : BundleCodeReads X Y)

/-- **The squared norm of the unit of a code of reads is the trace of `U Uᴴ`**: the unit is diagonal over the pins. -/
theorem η₀_normSq_eq_trace : (R.η₀ᴴ * R.η₀) () () = (R.U * R.Uᴴ).trace := by
  have hd : ∀ p y s, s ≠ p → R.U (p, y) (s, ()) = 0 := fun p y s hs =>
    pinCut_diag_of_comm (U_comm_pinCut R) p y s () hs
  have hη : ∀ p y, R.η₀ (p, y) () = R.U (p, y) (p, ()) := by
    intro p y
    simp only [BundleCodeReads.η₀, BundleCodeReads.colA, Matrix.mul_apply, Matrix.of_apply, mul_one,
      Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton]
    exact Finset.sum_eq_single p (fun s _ hs => hd p y s hs) (fun h => absurd (Finset.mem_univ p) h)
  simp only [Matrix.mul_apply, Matrix.trace, Matrix.diag, conjTranspose_apply, hη, Fintype.sum_prod_type,
    Fintype.univ_unit, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single p (fun s _ hs => by rw [hd p y s hs, zero_mul])
    (fun h => absurd (Finset.mem_univ p) h), mul_comm]

end Reads

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.CTY Notation.CRY Notation.EDagY Notation.AWY

/-- **A code of the cell whose flat projection has the trace of `u^* u` for its scaled unit reads with the standard
norm** (Lemma 15.17): `|b|² tr (u^* ≫ u) = tr e` on the flat word gives `‖b η₀‖² = tr E` at the reading. -/
theorem cellWordCode_standard {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
    (hflat : (starRingEnd ℂ) K.b * K.b * (BimCat.mat ((AWY).adjoint u ≫ u).hom.hom).trace =
      (BimCat.mat e.hom.hom).trace) :
    ((K.b • K.reads.η₀)ᴴ * (K.b • K.reads.η₀)) () () = K.reads.E.trace := by
  obtain ⟨c, hc, hck⟩ := cellRead_trace Y
  have hk0 : (Y.O.k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
    (CodeFamily.SlotResolution.pos _ Y.O.res Y.O.full))
  have hc0 : c ≠ 0 := fun h => hk0 (by rw [← hck, h, zero_mul])
  have hu := CellWordCode.hu K
  have hg : ((AWY).adjoint u ≫ u).hom ∈ (EActY).actual := (EActY).comp_mem ((EActY).adjoint_mem hu) hu
  have hUU : (CRY) ((AWY).adjoint u ≫ u) = K.reads.U * K.reads.Uᴴ :=
    (cellLastRead_compY Y ((EActY).adjoint_mem hu) hu).trans
      (congrArg (fun N => (CRY) u * N) (cellLastRead_adjointY Y hu))
  have hE : K.reads.E = (CRY) e := CellWordCode.code_P K
  have h1 : c * (K.reads.U * K.reads.Uᴴ).trace = (BimCat.mat ((AWY).adjoint u ≫ u).hom.hom).trace :=
    (congrArg (fun N => c * N.trace) hUU).symm.trans ((hc U _ hg).trans (cellTransport_trace Y _))
  have h2 : c * K.reads.E.trace = (BimCat.mat e.hom.hom).trace := by
    rw [hE]
    exact (hc U e (CellWordCode.he K)).trans (cellTransport_trace Y e)
  have hn : ((K.b • K.reads.η₀)ᴴ * (K.b • K.reads.η₀)) () () =
      (starRingEnd ℂ) K.b * K.b * (K.reads.U * K.reads.Uᴴ).trace := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul,
      η₀_normSq_eq_trace]
    rfl
  apply mul_left_cancel₀ hc0
  rw [hn, h2, ← hflat, ← h1]
  ring

end RNatCell

end SymPlGH.Evaluation.Odd.Record
