module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LineShapes
public import SymPlGH.Evaluation.Ordinary.Record.Strands.OddFrames

/-!
# Frames with reflections of the even fields, the odd fields and the odd leaves on supports

A field line is left untagged: the line permutation specifies the other incident label from either one, and its
homogeneous coordinate is unique at that pair of labels; a line endpoint on `X` satisfies `za = α(a)z`, on `A` the
actual single matrix at the endpoint can be used, and at a line endpoint the two slots are connected by the endpoint
matrix; a field `g` is the state `g` at an incoming end and the costate `conj(g)^*` at an outgoing
end (Lemmas 17.19, 17.20 and 17.27). The coupon of
a field role in the closed strand data is the program of the role at the transitions of its configuration
(`roleAtom_kernel`); the words are those of the roles (`evenField_input`, …); the nonzero entries have the shapes of
`LineShapes`. So with the forms of the atoms (their strand matrices read between the graded frames are the fibre blocks
of their maps) and the conditions on index tuples of the supports, the atoms have frames with reflections
(`evenFieldFramesOn`, `oddFieldFramesOn`, `oddLeafFramesOn`, through `gradedAtomFramesOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Words

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)

/-- Each line letter has two strands. -/
theorem sOf_line (r : Fin N) (dl : Bool) : sOf ρ (ρ.letter (.line r dl)) = 2 := by rw [sOf_letter]; rfl

/-- The input of the even field coupon is the line letter `(r, false)` followed by the strand
    letter. -/
theorem evenField_input (r : Fin N) :
    (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r))) =
      [ρ.letter (.line r false), ρ.letter .even] := by
  rw [withReaders_input_coupon, ρ.input_eq]; rfl

/-- The output of the even field coupon is the strand letter. -/
theorem evenField_output (r : Fin N) :
    (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r))) = [ρ.letter .even] := by
  rw [withReaders_output_coupon, ρ.output_eq]; rfl

/-- The input of the odd field coupon is the line letter `(r, !o)` followed by the strand letter. -/
theorem oddField_input (r : Fin N) (o : Bool) :
    (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r o))) =
      [ρ.letter (.line r (!o)), ρ.letter .even] := by
  rw [withReaders_input_coupon, ρ.input_eq]; rfl

/-- The output of the odd field coupon is the odd letter of orientation `o`. -/
theorem oddField_output (r : Fin N) (o : Bool) :
    (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r o))) = [ρ.letter (.odd o)] := by
  rw [withReaders_output_coupon, ρ.output_eq]; rfl

/-- The input of the odd leaf coupon is the line letter `(r, o)` followed by the odd letter of
    orientation `o`. -/
theorem oddLeaf_input (r : Fin N) (o : Bool) :
    (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r o))) =
      [ρ.letter (.line r o), ρ.letter (.odd o)] := by
  rw [withReaders_input_coupon, ρ.input_eq]; rfl

/-- The output of the odd leaf coupon is empty. -/
theorem oddLeaf_output (r : Fin N) (o : Bool) :
    (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r o))) = [] := by
  rw [withReaders_output_coupon, ρ.output_eq]; rfl

end Words

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin T.letters → ι) (κ : Lp.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (fr : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → Matrix (Fin n) (Fin n) Lp.K)
  (frR : Slot N T.letters T.signature.coupons → Fin d → G → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → ZMod 2)
  (plainM : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)
  (gr : ∀ y (l l' : J₀), Φ.Idx (.letter (someL σ' y)) l l' → G)
  (B : ∀ y (l l' : J₀), Matrix (Fin (sOf ρ y) → Fin n) (Φ.Idx (.letter (someL σ' y)) l l') ℂ)
  (sp : ∀ y (_ _ : J₀), G → (Fin (sOf ρ y) → Fin n) → Prop)

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
