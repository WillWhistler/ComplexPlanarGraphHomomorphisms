module

public import SymPlGH.Even.Support.BankMoves
public import SymPlGH.Problem.Native.NativeBankEntryPlacement

/-!
# The current words of a shore whose code has one atom

Theorem 42.2 (`r = dim Q`), Section 14 (: the vacuum of a
current).

When the maximal code of a shore has a single atom, every current of its bank is a line, spanned by its vacuum.
The vacuum is native (`exists_markedBankVacuum`), so every bank current is isomorphic to the unit
(`vacColumn_mem`, `shoreLetter_dominated_one`) and every word of bank currents is dominated by the unit
(`shoreDomination_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Even.Record Matrix NativeObject
  MarkedRectangularOperator
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C₀ : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (B : NativeBankShoreData C₀)

local notation "Atom" => Fin C₀.split.blockCount

/-- The vacuum of a bank current in its atom coordinates: the root atom. -/
def vacColumn : Matrix Atom Unit ℂ := Matrix.of fun a _ => (Pi.single B.root 1 : Atom → ℂ) a

/-- **The vacuum of a bank current is native** (Section 14): the projection of the two isolated unit vertices. -/
theorem vacColumn_mem (x : B.Label) :
    vacColumn D B ∈ (unitObj D.residuePalette).Hom (shoreLetter D B x) := by
  obtain ⟨G, s, read⟩ := C₀.exists_markedBankVacuum B.control B.typed B.line x.selected
  set α := C₀.codeAtomLength B.root
  have αLive : α ≠ 0 := C₀.atomChartLength_live B.root
  have sLive : D.presentation.field.complexEmbedding (s : D.presentation.field.K) ≠ 0 :=
    (map_ne_zero _).mpr s.ne_zero
  refine mem_hom_iff.2 ?_
  show (B.labelPacketCut x).chart * vacColumn D B * (emptyPacketChart (l := l) (r := r))ᴴ ∈
    nativeSpan D.residuePalette Fin.elim0 (neutralChannelWord side) 0 0
  rw [B.labelPacketCut_chart]
  have e : C₀.physicalCarriedAtomChart x.selected.representative B.root * vacColumn D B *
      (emptyPacketChart (l := l) (r := r))ᴴ =
      (D.presentation.field.complexEmbedding (s : D.presentation.field.K) * α)⁻¹ •
        G.table.map D.presentation.field.complexEmbedding := by
    ext y u
    rw [Matrix.smul_apply, Matrix.map_apply, read, unnormalized_chart D B, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul]
    simp only [vacColumn, emptyPacketChart, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      star_one, mul_one, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.univ_unique, Finset.sum_singleton]
    field_simp
    rfl
  rw [e]
  exact Submodule.smul_mem _ _ (table_mem_nativeSpan G)

/-- **A bank current of a code with one atom is dominated by the unit.** -/
theorem shoreLetter_dominated_one (one : Fintype.card Atom = 1) (x : B.Label) :
    Dominated (shoreLetter D B x) (fun _ : Unit => unitObj D.residuePalette) := by
  have hv : ((vacColumn D B)ᴴ)ᴴ * (vacColumn D B)ᴴ = (1 : Matrix Atom Atom ℂ) := by
    rw [Matrix.conjTranspose_conjTranspose]
    ext a b
    have hab : a = b := Fintype.card_le_one_iff.mp one.le a b
    have ha : a = B.root := Fintype.card_le_one_iff.mp one.le a B.root
    subst hab ha
    simp [vacColumn, Matrix.mul_apply]
  exact Dominated.of_isometry () (vacColumn D B)ᴴ
    (adjoint_mem (MirrorData.ofControl B.control) (vacColumn_mem D B x)) hv

/-- The product of two units is dominated by the unit. -/
theorem unit_tensor_dominated (Mi : MirrorData R) :
    Dominated ((unitObj R).tensor (unitObj R)) (fun _ : Unit => unitObj R) := by
  have iso := lunit_coiso (unitObj R)
  refine Dominated.of_isometry () (lunit (unitObj R))ᴴ (adjoint_mem Mi (lunit_mem (unitObj R))) ?_
  rw [Matrix.conjTranspose_conjTranspose]
  exact iso

/-- **Every word of bank currents of a shore whose code has one atom is dominated by the unit.** -/
theorem shoreDomination_one (one : Fintype.card Atom = 1) (w : List B.Label) :
    Dominated (wordObj (shoreLetter D B) w) (fun _ : Unit => unitObj D.residuePalette) := by
  induction w with
  | nil => exact Dominated.single () rfl
  | cons x w ih =>
    exact ((shoreLetter_dominated_one D B one x).tensor ih).trans fun _ =>
      unit_tensor_dominated (MirrorData.ofControl B.control)

end SymPlGH.Even.Support
