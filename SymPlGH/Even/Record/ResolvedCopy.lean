module

public import SymPlGH.Evaluation.Frames.ResolvedFrame
public import SymPlGH.Evaluation.Frames.SlotResolutionFrobenius
public import SymPlGH.Evaluation.Frames.SlotResolutionPositive
public import SymPlGH.Even.Record.EvenDatum

/-!
# The resolved frame of a slot resolution of a code family

Section 13 (in coordinates each code is the COPY algebra of a finite set; the regular range of the
frame is special dagger Frobenius; the passages of the frame through the carriers; the slot resolution),
Section 15 (the pieces of letters).

A slot resolution `R` of a code family gives the data of `ResolvedFrame`, read off the theorems of the slot
resolution:

* `CodeFamily.SlotResolution.resolvedFrame`: the compressed frame product `compMulOf`, the compressed unit and the
  slot action `α` of `R` (`SlotResolution.specialDaggerFrobenius`, the fields of `R`); `π_g` of the family
  (`CodeFamily.compPi`) and of a record datum (`ComplexRecordData.pi`) are `framePi` (`CodeFamily.compPi_eq_framePi`,
  `compPi_resolvedFrame`, `ComplexRecordData.pi_eq_framePi`);
* `EvenLetterFamily.resolvedLetters`: the pieces of letters, with the compressed cables as passages
  (`EvenLetterFamily.passage_unitary`, `passage_unit`, `passage_mul`, `passage_slotAction` on the regular range of
  `R`);
* `CodeFamily.exists_resolvedFrame`: a nonzero resolved frame exists on a frame with as many slots of each sort as
  points (`slotResolution_exists`, `SlotResolution.pos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k)

/-- **The resolved frame of a slot resolution** (Section 13): the compressed frame product and unit on the
coordinates `R.ι` of the regular range, with the slot action `R.α`. -/
def _root_.SymPlGH.Evaluation.Frames.CodeFamily.SlotResolution.resolvedFrame :
    ResolvedFrame (SlotPerm (F.slotCount sort)) k where
  mul := F.compMulOf sort R.ι
  unit := R.ιᴴ *ᵥ F.frameUnit sort
  α := R.α
  mul_assoc := R.compMulOf_assoc
  unit_mul := R.compMulOf_unit_mul
  mul_unit := R.compMulOf_mul_unit
  special := R.specialDaggerFrobenius.special
  frobenius := R.compMulOf_frobenius
  α_one := R.α_one
  α_mul := R.α_mul
  α_unitary := R.α_unitary
  α_mul_hom g i a b := by
    have h := R.α_mul_hom g i a b
    simp only [CodeFamily.compMul_eq_compMulOf] at h
    exact h
  α_unit := R.α_unit
  pi_orth g h := by
    have e := R.pi_orth g h
    simp only [CodeFamily.compPi, CodeFamily.compMul_eq_compMulOf] at e
    exact e
  pi_complete := by
    have e := R.pi_complete
    simp only [CodeFamily.compPi, CodeFamily.compMul_eq_compMulOf] at e
    exact e

/-- **`π_g` of a code family on coordinates `ι` is `framePi` of its compressed product** (Lemma 13.27). -/
theorem _root_.SymPlGH.Evaluation.Frames.CodeFamily.compPi_eq_framePi (F : CodeFamily σ) {N : ℕ}
    (sort : Fin N → σ) {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ)
    (α : SlotPerm (F.slotCount sort) → Matrix (Fin k) (Fin k) ℂ) (g : SlotPerm (F.slotCount sort)) :
    F.compPi sort ι α g = framePi (F.compMul sort ι) α g := rfl

/-- **`π_g` of the slot resolution is `framePi` of its resolved frame.** -/
theorem compPi_resolvedFrame (g : SlotPerm (F.slotCount sort)) :
    F.compPi sort R.ι R.α g = framePi R.resolvedFrame.mul R.resolvedFrame.α g := by
  rw [CodeFamily.compPi_eq_framePi, CodeFamily.compMul_eq_compMulOf]
  rfl

/-- **The pieces of letters as letters of the resolved frame** (Lemma 13.19 and Section 15): the passages are the
compressed cables of the code passages through the old letters, compressed to the pieces; the regular range of `R`
commutes with every cable. -/
def EvenLetterFamily.resolvedLetters (Λ : EvenLetterFamily F) :
    ResolvedLetters R.resolvedFrame Λ.letters Λ.dim where
  pass := Λ.passage sort R.ι
  unitary_left a := (Λ.passage_unitary R.iso (fun x => R.comm (Λ.carrier x)) a).1
  unitary_right a := (Λ.passage_unitary R.iso (fun x => R.comm (Λ.carrier x)) a).2
  pass_mul := Λ.passage_mul R.iso (fun x => R.comm (Λ.carrier x)) R.mulIn
  pass_unit := Λ.passage_unit R.iso (fun x => R.comm (Λ.carrier x))
  pass_slotAction a g := Λ.passage_slotAction (R.α g) (fun x => R.passage_slotAction (Λ.carrier x) g) a

end SymPlGH.Even.Record
