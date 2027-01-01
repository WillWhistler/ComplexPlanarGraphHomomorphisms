module

public import SymPlGH.Even.Direct.Compile.CompileReplay

/-!
# The compiled caps with the readers at the cuts of the circles

Lemma 14.34 (every strand of the expansion has a chosen start, at
an end or at a cut of a circle, with a variable `x_τ`) and Lemma 14.23 (a start reader is applied after the stored
state, directly on the indicated letter).

A circle inside an owner is cut at its first read and read there. The cap of a word at a cut is compiled as the read
layers of its cuts followed by the cap (`cutCap`): a layer is the identity on the dual half and the reader of the cut
letter on the word half, cut into the prefix, the letter and the suffix (`cutLayer`). A recipe is translated with its
caps compiled so (`translateRecipeCut`), and a node is read through it and the readers of its strand starts
(`nodeExprC`, `nodeExprReadsC`, `compressReplayC`, `compileReplayC`). With the plain caps these are the expressions of
the replay (`nodeExprC_plain`, `nodeExprReadsC_plain`, `compressReplayC_plain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-! ## The compiled caps with their readers -/

/-- **The read layer of a cut of a cap** (Lemma 14.34): on the input of the cap of the word at `A`, the
identity on the dual half and the reader of the letter `a` on the word half, cut into its prefix, the letter and its
suffix at the addresses `t`. -/
def cutLayer (a : Fin n) (A : ℕ) (t : ℕ × ℕ × ℕ) : CExpr S :=
  .tensor (.identity (A, true)) (readPiece a ((t.1, false), (t.2.1, false), (t.2.2, false)))

/-- **The compiled cap of a word with the readers of its cuts**: the read layers of the cuts, then the cap. -/
def cutCap (letter : ℕ × Bool → Fin n) (A : ℕ) : List (ℕ × ℕ × ℕ) → CExpr S
  | [] => .cap (A, false)
  | t :: ts => .comp (cutLayer (letter (t.2.1, false)) A t) (cutCap letter A ts)

/-- **An owner recipe translated with compiled caps** (for Theorem 29.2): as `translateRecipeAt`,
the cap of the word at `w`
compiled as `capOf w`. -/
def translateRecipeCut (ra : ℕ → ℕ) (couponOf : ℕ → ℕ → ℕ → CExpr S) (capOf : ℕ → CExpr S) :
    SymPlGH.Record.Direct.Expr → CExpr S
  | .coupon l s t => couponOf l (ra s) (ra t)
  | .identity w => .identity (ra w, false)
  | .cup w => .cup (ra w, false)
  | .cap w => capOf w
  | .comp f g => .comp (translateRecipeCut ra couponOf capOf f) (translateRecipeCut ra couponOf capOf g)
  | .tensor f g => .tensor (translateRecipeCut ra couponOf capOf f) (translateRecipeCut ra couponOf capOf g)

/-- With the plain caps the translation is `translateRecipeAt`. -/
theorem translateRecipeCut_plain (ra : ℕ → ℕ) (couponOf : ℕ → ℕ → ℕ → CExpr S) :
    ∀ r : SymPlGH.Record.Direct.Expr,
      translateRecipeCut ra couponOf (fun w => .cap (ra w, false)) r = translateRecipeAt ra couponOf r
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f g => by
      simp only [translateRecipeCut, translateRecipeAt, translateRecipeCut_plain ra couponOf f,
        translateRecipeCut_plain ra couponOf g]
  | .tensor f g => by
      simp only [translateRecipeCut, translateRecipeAt, translateRecipeCut_plain ra couponOf f,
        translateRecipeCut_plain ra couponOf g]

section Nodes

variable {K : Type} [Field K] [StarRing K]

/-- **The expression of a node with compiled caps** (Lemma 14.34): a coupon as in `nodeExpr`, an
owner through its recipe
translated with the compiled caps `capOf`. -/
def nodeExprC (NT : NodeTables S) (T : ReplayTable K) (ws₀ ws : WordProgram) (addr ra : ℕ → ℕ)
    (capOf : ℕ → CExpr S) (v : MacroVertex) : CExpr S :=
  match v.1 with
  | .inl _ => nodeExpr NT T ws₀ ws addr ra v
  | .inr recipe => translateRecipeCut ra (couponExpr NT ws) capOf recipe

/-- **The expression of a node with compiled caps and the readers of its strand starts.** -/
def nodeExprReadsC (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
    (p : MacroState) (v : MacroVertex) : CExpr S :=
  withReads (fun q => X.letterOf ((portWordAt (compressWords progOf addrOf p) q).headD (0,false)))
    (readEnd (compressDeco progOf addrOf p)) (progOf p).length (addrOf p) v.2 (startPieces progOf addrOf p)
    (nodeExprC NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p) (capOf p) v)

/-- **The compressed expression of a state with the readers at the cuts** (Section 12). -/
def compressReplayC (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
    (p : MacroState) : CExpr S :=
  closeNodes (progOf p).length (eliminate (progOf p).length (addrOf p) p.1.ribbonNames.length
    (drawingNodes p.1 (nodeExprReadsC X NT T progOf addrOf raOf capOf p)))

/-- **The compiled expression of a state with the readers at the cuts** (proof side): the closed expansion of
`compressReplayC`. -/
def compileReplayC (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
    (p : MacroState) : OExpr S [] [] :=
  closedOf (CExpr.expandVars X (compressWords progOf addrOf p) (compressReplayC X NT T progOf addrOf raOf capOf p))

end Nodes

end SymPlGH.Record.Direct
