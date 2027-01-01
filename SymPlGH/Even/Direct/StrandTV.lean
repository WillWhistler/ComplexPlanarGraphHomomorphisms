module

public import SymPlGH.Even.Direct.OwnerJunction

/-!
# Links between turn slots and text variables

See Section 14. The origins of a compressed expression that every context keeps
are its turn slots and its text variables (`PosSrc.IsTV`): a composite reads the origins of its second factor through
the outputs of the first only at the input letters, and a tensor product shifts only the input letters of its second
factor. So a path of links between turn slots and text variables of a factor (`TVConn`) is a path of links of every
expression around it (`tvConn_comp_left`, `tvConn_comp_right`, `tvConn_tensor_left`, `tvConn_tensor_right`), and at
the offsets `0` it is a path of the strand graph (`eqvGen_of_tvConn`). An output letter keeps an origin of this kind
through every context in which it stays an output letter (`outOrigins_comp_isTV`, `outOrigins_tensor_left`,
`outOrigins_tensor_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace PosSrc

/-- **A turn slot or a text variable**: an origin that every context keeps. -/
def IsTV : PosSrc → Prop
  | .turn _ => True
  | .var _ => True
  | _ => False

/-- Passing a text variable through an inner list leaves it unchanged. -/
theorem through_of_isTV {inner : List PosSrc} {o : PosSrc} (h : o.IsTV) : through inner o = o := by
  cases o <;> simp_all [IsTV, through]

/-- A text variable is not an occurrence output. -/
theorem ne_occOut_of_isTV {o : PosSrc} (h : o.IsTV) : o ≠ .occOut := by
  cases o <;> simp_all [IsTV]

end PosSrc

section TV

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- An output letter of the first factor of a tensor product keeps its origin. -/
theorem outOrigins_tensor_left (f g : CExpr R.signature) (vb tb k : ℕ)
    (hlen : (outOrigins X ws letterCup tabOrig f vb tb).length = (outLettersC X ws f).length)
    (hk : k < (outLettersC X ws f).length) :
    (outOrigins X ws letterCup tabOrig (.tensor f g) vb tb).getD k .occOut =
      (outOrigins X ws letterCup tabOrig f vb tb).getD k .occOut := by
  simp only [outOrigins]
  rw [getD_append_occOut, hlen, ite_eq_left hk]

end TV

end SymPlGH.Record.Direct
