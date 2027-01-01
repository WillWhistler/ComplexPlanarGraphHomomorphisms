module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitEnds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CopyStrands
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CopyStrandsEnds

/-!
# Frames with reflections of the root and the counit of the strand data

See Lemma 17.27. The root coupon of the closed strand data is
the cup of its fixed letter and the counit the cap of its letter at the unit transition, zero unless the tag of its
input reads the unit transition (`rootAtom_kernel`, `counitLetter`, `counitAtom_kernel`); when the root letter sits at
the identity transition (`TrLetter … 1 1`, as for `plainOf`), their transitions are those of `UnitEnds`. With their
forms in the graded frames (the strand matrix read between the frames is the fibre block of their maps), the root
and counit atoms have frames with reflections (`rootFramesEnds`, `counitFramesEnds`, through `gradedAtomFrames`).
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

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) {D : ℕ}
  [NeZero D] (tagTr : Fin D → G)
  (fr : Slot N T.letters T.signature.coupons → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) Lp.K)
  (frR : Slot N T.letters T.signature.coupons → Fin D → G → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config D → ZMod 2)
  (plainM : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **The letter of the counit at a configuration**: the cap at the unit transition with the slot matrix of the
configuration, zero unless the tag of its input reads the unit transition. -/
abbrev counitLetter (τ : Config D) : Matrix (Fin sd) (Fin sd) Lp.K :=
  cfgL crd (tagTr τ.1 = 1) 1 1 (fr .counitU τ.1 τ.2.1 τ.2.2)

/-- The input of the root coupon is empty. -/
theorem root_input : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root)) = [] := by
  rw [withReaders_input_coupon, ρ.input_eq]; rfl

/-- The output of the root coupon is the strand letter. -/
theorem root_output :
    (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root)) = [ρ.letter .even] := by
  rw [withReaders_output_coupon, ρ.output_eq]; rfl

/-- The input of the counit coupon is the strand letter. -/
theorem counit_input :
    (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit)) = [ρ.letter .even] := by
  rw [withReaders_input_coupon, ρ.input_eq]; rfl

/-- The output of the counit coupon is empty. -/
theorem counit_output : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit)) = [] := by
  rw [withReaders_output_coupon, ρ.output_eq]; rfl

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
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

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
