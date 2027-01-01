module

public import SymPlGH.Core.FlatProjectionColumns
public import SymPlGH.Core.Native.NativeFilledReaderAtomAction
public import SymPlGH.Problem.NonnegativeClassReturn
public import SymPlGH.Problem.Native.NativeFilledReaderCurrent

/-!
# The assigned shore equation of the occupied filled reader
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData.FilledReaderCurrent

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} {D : NativeBankShoreData C}
  {pass : Matrix (X × I) (I × X) ℂ} {ψ : X → ℂ} (F : D.FilledReaderCurrent pass ψ)

local notation "E" => F.individual.codeAtom
local notation "W" => F.placed.representative
local notation "root" => F.commonOwner D.root
local notation "Atom" => Fin C.split.blockCount
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour

/-- The inverse atom chart uses the adjoints of the original
common atom matrices, with the common index order retained. -/
def completionTable : Matrix X Atom ℂ := Matrix.of fun u g => F.coefficient (F.commonOwner g) u

omit [Nonempty I] in
/-- The original individual atom that includes the common
uniform line is the only one that carries that line. -/
theorem filled_uniform_line (a : Fin F.individual.blockCount) :
    E a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0 :=
  C.individualCodeAtomPartition_uniform F.individual F.commonOwner F.individualAtom D.root D.line a

/-- The fixed marked expectation yields the exact individual
classes, on the very same physical colour pins as the bank. -/
theorem exists_individualCodeClasses
    (native : NativeAnchoredChannel R host pins embed (normalizedGramChannel (filledReaderFactor pass ψ) 1))
    (mate : NativeAnchoredChannel R host pins embed (normalizedGramChannel (filledReaderFactor pass ψ) 1)ᴴ) :
    Nonempty (NativeSplitCodeClasses F.individual root) := by
  have initial := NativeAnchoredChannel.initial_expectation
    (physicalChannelNumbering_complete colour D.control.complete) ‹Nonempty I› D.finiteHost native mate
  exact exists_nativeSplitCodeClasses initial F.individual F.oneMultiplicity F.uniformSize root
    F.filled_uniform_line D.typed D.control.complete D.finiteHost D.finiteSite

variable [DecidableEq X]

/-- In the inverse chart the original filled state is the
completion's value on the occupied uniform coordinate. -/
theorem completionTable_root (blocks : CheckerboardBlockProjections pass) : F.completionTable.col D.root = ψ :=
  filledReader_atomCoefficient_root blocks ψ E root F.filled_uniform_line W F.placed.unit F.coefficient F.reader

omit [Nonempty I] [DecidableEq X] in
private theorem weightedReturn_entry (y x : I) :
    (W * E root) y x = star ψ ⬝ᵥ passageBlock pass y x *ᵥ ψ := by
  rw [← F.weightedReturn]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,filledReaderKraus,dotProduct,Pi.star_apply]

/-- On an occupied reader entry a common atom and the individual
atom containing it give the same coefficient after their own
class sizes are taken into account. -/
theorem occupiedAtom_scale (blocks : CheckerboardBlockProjections pass)
    (fine : NativeSplitCodeClasses F.individual root) {y x : I}
    (occupied : passageBlock pass y x *ᵥ ψ ≠ 0) (g : Atom) :
    (fine.size : ℂ) * star ((W * E (F.commonOwner g)) y x) =
      (D.size : ℂ) * star ((W * C.split.codeAtom g) y x) := by
  let A := E (F.commonOwner g)
  let B := C.split.codeAtom g
  have live : (W * E root) y x ≠ 0 := by
    rw [F.weightedReturn_entry y x]
    exact fun zero => occupied ((filledReader_overlap blocks ψ y x).2.mp zero)
  have rowSum : (W * E root) *ᵥ (1 : I → ℂ) = 1 := by
    rw [← Matrix.mulVec_mulVec,F.filled_uniform_line root,ite_eq_left rfl,F.placed.unit]
  have outside := (nonnegativeClassReturn_row fine.classes fine.size fine.sizes (E root) W fine.average
    (F.individual.codeAtom_hermitian root) ((F.individual.codeAtom_mul root root).trans (ite_eq_left rfl))
    F.placed.iso rowSum (fun y x => by rw [F.weightedReturn_entry]; exact (filledReader_overlap blocks ψ y x).1)
    live).2
  have restricted (i : I) (off : ¬ fine.classes.r i x) : W y i = 0 := by
    have zero := outside i (fun h => off (fine.classes.symm h))
    rw [F.weightedReturn_entry] at zero
    have no := (filledReader_overlap blocks ψ y i).2.mp zero
    exact readerSpatial_zero E F.individual.codeAtom_sum W F.coefficient F.coefficientCoiso
      (filledReaderKraus pass ψ) F.reader y i (fun u => congrFun no u)
  have absorbs : A * B = B :=
    (C.individualCodeAtomPartition_projector F.individual F.commonOwner F.individualAtom (F.commonOwner g) g).trans
      (ite_eq_left rfl)
  have coarseDiag := (C.flatCodeAtoms_of_uniformClassAverage D.root D.classes D.size D.sizeLive
    D.sizes D.average D.finiteSite).2.1 g x
  have localCol (i : I) (same : fine.classes.r i x) :
      (fine.size : ℂ)⁻¹ * B i x = A i x * (D.size : ℂ)⁻¹ := by
    rw [← coarseDiag]
    change (fine.size : ℂ)⁻¹ * B i x = A i x * B x x
    have read := flatProjection_subprojection_column fine.classes A B
      (F.individual.codeAtom_hermitian (F.commonOwner g))
      ((F.individual.codeAtom_mul (F.commonOwner g) (F.commonOwner g)).trans (ite_eq_left rfl))
      absorbs (inv_pos.mpr (Nat.cast_pos.mpr fine.sizeLive)) (fun i => by
        rw [Complex.ofReal_inv,Complex.ofReal_natCast]; exact fine.diagonal (F.commonOwner g) i)
      (fine.outside (F.commonOwner g)) (fine.flat (F.commonOwner g)) same
    rwa [Complex.ofReal_inv,Complex.ofReal_natCast] at read
  have product : (fine.size : ℂ)⁻¹ * (W * B) y x = (D.size : ℂ)⁻¹ * (W * A) y x := by
    simp only [Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases same : fine.classes.r i x
    · calc
        _ = W y i * ((fine.size : ℂ)⁻¹ * B i x) := by ring
        _ = W y i * (A i x * (D.size : ℂ)⁻¹) := by rw [localCol i same]
        _ = _ := by ring
    · simp only [restricted i same,zero_mul,mul_zero]
  have fineLive : (fine.size : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr fine.sizeLive.ne'
  have coarseLive : (D.size : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr D.sizeLive.ne'
  have ratio : (fine.size : ℂ) * (W * A) y x = (D.size : ℂ) * (W * B) y x := by
    field_simp [fineLive,coarseLive] at product
    linear_combination -product
  simpa only [star_mul,star_natCast,mul_comm] using congrArg star ratio

/-- Naturality at every old entry, in the original normalized
inverse atom chart. The zero block uses the same equation. -/
theorem assigned_rows (blocks : CheckerboardBlockProjections pass)
    (fine : NativeSplitCodeClasses F.individual root) (y x : I) (g : Atom) :
    passageBlock pass y x *ᵥ F.completionTable.col g =
      ((D.size : ℂ) * star ((W * C.split.codeAtom g) y x)) • (passageBlock pass y x *ᵥ ψ) := by
  let a := passageBlock pass y x *ᵥ ψ
  have exactRead := filledReader_atomCoefficient_action blocks ψ E F.individual.codeAtom_hermitian
    F.individual.codeAtom_mul (fine.size : ℂ)⁻¹ fine.diagonal W F.placed.iso F.coefficient F.reader y x
        (F.commonOwner g)
  have live : (fine.size : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr fine.sizeLive.ne'
  calc
    _ = (fine.size : ℂ) • ((fine.size : ℂ)⁻¹ • (passageBlock pass y x *ᵥ F.completionTable.col g)) := by
      rw [smul_smul,mul_inv_cancel₀ live,one_smul]
    _ = ((fine.size : ℂ) * star ((W * E (F.commonOwner g)) y x)) • a := by
      rw [show F.completionTable.col g = F.coefficient.row (F.commonOwner g) from rfl, exactRead,smul_smul]
    _ = _ := by
      by_cases zero : a = 0
      · change _ • a = _ • a
        rw [zero,smul_zero,smul_zero]
      · rw [F.occupiedAtom_scale blocks fine zero g]

end SymPlGH.TwoSorted.NativeBankShoreData.FilledReaderCurrent
