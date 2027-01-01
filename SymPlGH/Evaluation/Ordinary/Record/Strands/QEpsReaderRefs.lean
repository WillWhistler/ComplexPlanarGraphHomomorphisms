module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsCellsSplit

/-!
# The phase bit part of a reader does not read its edge and line bits

See Lemma 17.27.

The phase bit part of the atom of the reader of a letter at a sector vector of its legs of `A` (`atomBtE`) reads
neither its edge and line bits nor its references: at two references of the reader with equal line parities the phase
bit parts agree (`atomBtE_reader_refs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

namespace Ribbon

section ReaderRefs

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Kc : KronCoords T.letters J₀} (C : QCoordsK Kc)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)

/-- **The phase bit part of a reader at two references agrees** when its line parities agree at the two references
(`hoff`): a reader reads no edge and line bits. -/
theorem atomBtE_reader_refs (x : Fin T.letters) (r r' : TagRefs)
    (off off' : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2)
    (uL uL' : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2 × Fin 2) (b c : J₀)
    (hoff : off (Fin.natAdd T.signature.coupons x, r) b c = off' (Fin.natAdd T.signature.coupons x, r') b c)
    (e : SecAtom ρ (Fin.natAdd T.signature.coupons x, r)) (τ : Fin 2) :
    atomBtE ρ rS C roleOf hcoup (tOε ρ) (tIε ρ) off uL ⟨(Fin.natAdd T.signature.coupons x, r), e⟩ b c τ =
      atomBtE ρ rS C roleOf hcoup (tOε ρ) (tIε ρ) off' uL' ⟨(Fin.natAdd T.signature.coupons x, r'), e⟩ b c τ := by
  have hL : ∀ (o : Fin 2), atomLinE ρ rS roleOf hcoup (fun a' => uL a' b c)
      (Fin.natAdd T.signature.coupons x, r) (tOε ρ _ e) (tIε ρ _ e) o =
      atomLinE ρ rS roleOf hcoup (fun a' => uL' a' b c)
        (Fin.natAdd T.signature.coupons x, r') (tOε ρ _ e) (tIε ρ _ e) o := by
    intro o
    simp only [atomLinE, atomδE, atomShiftE, Fin.addCases_right]
    rfl
  unfold atomBtE
  rw [hL, hoff]
  rfl

end ReaderRefs

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
