module

public import SymPlGH.Even.Direct.Lifted.LiftedOracleBridge
public import SymPlGH.Even.Direct.Typed.TypedElimination

/-!
# The lifts of the address ports

Lemma 14.34, at the lifts (Lemma 14.24). A port of an address read from its right
lift is read from the left lift of its word (`addrLiftR`), the lift at which the sides of the atoms of a recipe are
read. The two halves of a cap word are read at the lifts of the cap (`capLiftR`): the dual half at the lift of the cap,
the word at its left lift. The input of a cap, a dual half and its word, has trivial permutation, so a read cap sits
at its lift (`cupCapLift_cap_false`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The lifts of the address ports -/

section AddrLifts

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (outP : CExpr S → H)

/-- **The lift of an address port from its right lift** (Lemma 13.25): the left lift of its word, the lift at which
`sideDenL` reads the port. -/
def addrLiftR (lam : H) (q : ℕ × Bool) : H := permLift (outP (.identity q)) lam

/-- **The lift of a half of a cap word read at the lift of the cap** (Lemma 14.24): the dual half at the lift
of the cap, the word at the left lift of the word; the lift at which the sides of a cap and the read caps are read
(`SidesTypedLL`, `retOracle_ownerL`). -/
def capLiftR (ρ : H) (q : ℕ × Bool) : H := if q.2 then ρ else addrLiftR outP ρ q

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} (T : LiftedLetters RT R₀.letters H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A read cap sits at its lift**: the input of a cap is the dual half of a word and the word, whose lifts cancel. -/
theorem cupCapLift_cap_false (outP : CExpr R₀.signature → H)
    (houtP : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (lam : H) (a : ℕ) :
    cupCapLift outP lam (.cap (a, false)) = lam := by
  simp only [cupCapLift, Bool.not_false, permLift, houtP, outLettersC,
    wordPerm_portWordAt T X.letterOf hmate ws a true, wordPerm_portWordAt T X.letterOf hmate ws a false,
    ↓reduceIte, Bool.false_eq_true, inv_inv, mul_inv_cancel_left]

end AddrLifts

end SymPlGH.Record.Direct
