module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsAtoms

/-!
# The atoms without a phase bit part

See Lemma 17.27.

The coefficients of the phase bit part of a coupon whose role carries no phase (the root, the counit, a line swap)
vanish at all sectors of the legs of `A`, edge bits and offsets (`atomLinE_unphased`), so its phase bit part reads
neither its sectors nor its edge bits (`atomBtE_unphased`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record LabelProp Strand
open Matrix

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)

/-- **A role without a phase**: the root, the counit or a line swap. -/
def Unphased : CompiledRole N W → Prop
  | .root => True
  | .counit => True
  | .swap _ _ => True
  | _ => False

/-- **The coefficients of the phase bit part of a coupon whose role has no phase vanish.** -/
theorem atomLinE_unphased (uE : RefAtom (withReaders T.signature) → Fin 2 × Fin 2) (c : Fin T.signature.coupons)
    (r : TagRefs) (hc : Unphased (roleOf c)) (tO tI : ℕ → Fin 2) (off : Fin 2) :
    atomLinE ρ rS roleOf hcoup uE (Fin.castAdd T.letters c, r) tO tI off = fun _ => 0 := by
  unfold atomLinE
  rw [Fin.addCases_left]
  revert hc
  cases roleOf c <;> intro hc <;> first | exact hc.elim | rfl

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {K : KronCoords T.letters J₀} (C : QCoordsK K)
  {E : RefAtom (withReaders T.signature) → Type} [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)]
  (tO tI : ∀ a : RefAtom (withReaders T.signature), E a → ℕ → Fin 2)
  (off : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2)

/-- **The phase bit part of a coupon whose role has no phase reads neither its sectors nor its edge bits.** -/
theorem atomBtE_unphased (uL uL' : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2 × Fin 2)
    (c : Fin T.signature.coupons) (r : TagRefs) (hc : Unphased (roleOf c)) (e e' : E (Fin.castAdd T.letters c, r))
    (b d : J₀) :
    atomBtE ρ rS C roleOf hcoup tO tI off uL ⟨(Fin.castAdd T.letters c, r), e⟩ b d =
      atomBtE ρ rS C roleOf hcoup tO tI off uL' ⟨(Fin.castAdd T.letters c, r), e'⟩ b d := by
  funext τ
  unfold atomBtE
  dsimp only
  rw [atomLinE_unphased ρ rS roleOf hcoup _ c r hc, atomLinE_unphased ρ rS roleOf hcoup _ c r hc]

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
