module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsCellsSplit

/-!
# The phase bit part of a collected block reads only the first bit of its edge and line bits

See Lemma 17.27.

The phase bit part of the atom of a collected block at a sector vector of its legs of `A` (`atomBtE`) reads the edge
and line bits of the atom only through their first bit, and the line parity of the atom: at two references of the
coupon of a collected block with equal first bits and equal line parities the phase bit parts agree
(`atomBtE_block_refs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

namespace Ribbon

section BlockRefs

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Kc : KronCoords T.letters J₀} (C : QCoordsK Kc)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)

/-- **The phase bit part of a collected block at two references agrees** when the first bits of its edge and line
bits (`hu`) and its line parities (`hoff`) agree at the two references. -/
theorem atomBtE_block_refs (hinj : ∀ k, roleOf (ρ.coupon k) = k) (w : W) (r r' : TagRefs)
    (off off' : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2)
    (uL uL' : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2 × Fin 2) (b c : J₀)
    (hu : (uL (Fin.castAdd T.letters (ρ.coupon (.block w)), r) b c).1 =
      (uL' (Fin.castAdd T.letters (ρ.coupon (.block w)), r') b c).1)
    (hoff : off (Fin.castAdd T.letters (ρ.coupon (.block w)), r) b c =
      off' (Fin.castAdd T.letters (ρ.coupon (.block w)), r') b c)
    (e : SecAtom ρ (Fin.castAdd T.letters (ρ.coupon (.block w)), r)) (τ : Fin 2) :
    atomBtE ρ rS C roleOf hcoup (tOε ρ) (tIε ρ) off uL ⟨(Fin.castAdd T.letters (ρ.coupon (.block w)), r), e⟩ b c τ =
      atomBtE ρ rS C roleOf hcoup (tOε ρ) (tIε ρ) off' uL' ⟨(Fin.castAdd T.letters (ρ.coupon (.block w)), r'), e⟩
        b c τ := by
  have hL : ∀ (o : Fin 2), atomLinE ρ rS roleOf hcoup (fun a' => uL a' b c)
      (Fin.castAdd T.letters (ρ.coupon (.block w)), r) (tOε ρ _ e) (tIε ρ _ e) o =
      atomLinE ρ rS roleOf hcoup (fun a' => uL' a' b c)
        (Fin.castAdd T.letters (ρ.coupon (.block w)), r') (tOε ρ _ e) (tIε ρ _ e) o := by
    intro o
    simp only [atomLinE, atomδE, atomShiftE, Fin.addCases_left, hinj, roleLinE, roleShiftE, roleShift, hu]
    rfl
  unfold atomBtE
  rw [hL, hoff]
  rfl

end BlockRefs

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
