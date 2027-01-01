module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitPhaseRoles

/-!
# The twist of a field endpoint is fixed

See Lemma 17.27.

The bit relations with two port laws of one move and different signs, or with one port law fixing every bit pair and
of sign other than one, have only the zero solution (`BitRel.zero_of_two`, `BitRel.zero_of_fixed`). At an odd field the
two port laws of the generators move the same bits and their signs agree only at the twist of the line bit; at an odd
leaf the port law of the two generators on the leg fixes the bits and has the sign one only at that twist
(`role_pin_zero`). So the matrix parts of the bit split with phase bit parts of an odd field or an odd leaf vanish off
the twist of its line bit (`atomPin`, `pinLaw_qSplitAtomsL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace LabelProp

namespace BitRel

variable {β : Type} (R : BitRel β)

/-- **Two port laws of one move and different signs have only the zero solution.** -/
theorem zero_of_two (m₁ m₂ : R.ι) (hmv : ∀ y, R.mv m₁ y = R.mv m₂ y) (hs : ∀ y, R.s m₁ y ≠ R.s m₂ y) :
    ∀ B, R.Sat B → B = 0 := by
  intro B hB
  funext y
  have h1 := hB.1 m₁ y
  have h2 := hB.1 m₂ y
  rw [hmv, h2] at h1
  have h3 : (R.s m₁ y - R.s m₂ y) * B y = 0 := by rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (hs y))

/-- **A port law fixing every bit pair with a sign other than one has only the zero solution.** -/
theorem zero_of_fixed (m : R.ι) (hmv : ∀ y, R.mv m y = y) (hs : ∀ y, R.s m y ≠ 1) : ∀ B, R.Sat B → B = 0 := by
  intro B hB
  funext y
  have h1 := hB.1 m y
  rw [hmv] at h1
  have h3 : (R.s m y - 1) * B y = 0 := by rw [sub_mul, ← h1, one_mul, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (hs y))

end BitRel

end LabelProp

namespace Ribbon

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Odd.Record LabelProp
open Matrix

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {K : KronCoords T.letters J₀} (C : QCoordsK K)
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2)

/-- For `τ ≠ u`, the sign at the pin of an odd leaf is not `1`. -/
theorem sign_pin_leaf (r0 : Bool) (u τ : Fin 2) (hτ : τ ≠ u) :
    iPow (qLineExp u) * (sgnOf (τ * (if true = r0 then 1 else 0)) * sgnOf (τ * (if false = r0 then 1 else 0))) ≠
      1 := by
  fin_cases u <;> fin_cases τ <;> cases r0 <;> simp_all [iPow, qLineExp, sgnOf, f4] <;> norm_num [Complex.ext_iff]

variable (hA : C.μx (ρ.letter .even) = 2) (hXo : ∀ o, C.μx (ρ.letter (.odd o)) = 2)
  (hL : ∀ r b, C.μx (ρ.letter (.line r b)) = 1)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)
  (off : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2)

/-- **The fixed twist of an atom**: the line bit at an odd field and at an odd leaf, none at the other atoms. -/
def atomPin (uE : RefAtom (withReaders T.signature) → Fin 2 × Fin 2) (a : RefAtom (withReaders T.signature)) :
    Option (Fin 2) :=
  Fin.addCases (motive := fun _ => Option (Fin 2))
    (fun d => match roleOf d with
      | .oddField _ _ => some (uE a).1
      | .oddLeaf _ _ => some (uE a).1
      | _ => none)
    (fun _ => none) a.1

variable (Ψk : ∀ a : RefAtom (withReaders T.signature), ∀ _ _ : J₀,
      Matrix (WordIdx K.dim ((withReaders T.signature).output a.1))
        (WordIdx K.dim ((withReaders T.signature).input a.1)) ℂ)
  (uL : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2 × Fin 2)
  (hXL : ∀ a b c, ∀ r ∈ atomRels ρ roleOf (fun a' => uL a' b c) a, KHolds C sec rS (Ψk a b c) r)
  (hparL : ∀ a b c j i (y : WordIdx C.μx ((withReaders T.signature).output a.1) ×
      WordIdx C.μx ((withReaders T.signature).input a.1)),
    bitBlk C.sp (Ψk a b c) j i y.1 y.2 ≠ 0 →
      bitSum ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) y = off a b c)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
