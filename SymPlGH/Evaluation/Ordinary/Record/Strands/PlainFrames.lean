module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainShapes
public import SymPlGH.Evaluation.Ordinary.Record.Strands.OddFrames

/-!
# Frames with reflections of the exchanges and the blocks on supports

A field line is left untagged: the line permutation specifies the other incident label from either one, and its
homogeneous coordinate is unique at that pair of labels; at a line exchange both sides are followed through their
implementing matrices, and two lines pass each other by the restriction of the exchange; a neutral block then has
only line ports, and with specified labels each such block and each exchange of two lines is a
scalar (Lemmas 17.19, 17.20 and 17.27). The exchange of two lines and a block are configuration-free
roles; their programs (`progMoves_swap`,
`progMoves_block`) carry the transitions of their strands as in `PlainShapes`. With the forms of the atoms (their strand
matrices read between the graded frames are the fibre blocks of their maps) and the conditions on index tuples of the
supports (for a block: every line at its one coordinate, the label steps of the lines of the block composing to the
identity on labels, and the letters on `A` keeping its support), the atoms have frames with reflections (`swapFramesOn`,
`blockFramesOn`, through `gradedAtomFramesOn`).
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

/-- The input of the swap coupon is the line letters `ℓ` and `ℓ'`, in that order. -/
theorem swap_input (ℓ ℓ' : LineLetter N) :
    (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))) =
      [ρ.letter (CompiledLetter.ofLine ℓ), ρ.letter (CompiledLetter.ofLine ℓ')] := by
  rw [withReaders_input_coupon, ρ.input_eq]; rfl

/-- The output of the swap coupon is the line letters `ℓ'` and `ℓ`, in that order. -/
theorem swap_output (ℓ ℓ' : LineLetter N) :
    (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))) =
      [ρ.letter (CompiledLetter.ofLine ℓ'), ρ.letter (CompiledLetter.ofLine ℓ)] := by
  rw [withReaders_output_coupon, ρ.output_eq]; rfl

/-- The input of a block coupon is the strand letter. -/
theorem block_input (w : W) :
    (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w))) = [ρ.letter .even] := by
  rw [withReaders_input_coupon, ρ.input_eq]; rfl

/-- The output of a block coupon is its lines and the strand letter. -/
theorem block_output (w : W) :
    (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w))) =
      (ρ.words w).map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++ [ρ.letter .even] := by
  rw [withReaders_output_coupon, ρ.output_eq]
  simp only [CompiledRole.output, List.map_append, List.map_map, List.map_cons, List.map_nil]
  rfl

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
