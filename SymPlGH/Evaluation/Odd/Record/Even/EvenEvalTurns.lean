module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandFlow
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalWordNodes

/-!
# The handles of the read cups and read caps at their turn slots

Lemmas 14.23, 14.34 and 14.37. A genuine cup of a
compressed expression expands to the read cup of its port word and a genuine cap to its read cap; the slots
of their reader layers are the turn slots of the node (`turnCoords`). The handle of such a node (`turnH`)
reads the selected word of its reader layer from the turn slots (`turnSel`) and evaluates the read cup
(`readCupR`) or the read cap (`readCapR`) node by node at it; its output selected word (`turnOut`) is that
of the reader layer of the read cup and empty at a read cap. At a consistent labelling whose labels at the
turn coordinates are the turn slots they satisfy the hypotheses `hturn` of `wordNodeH_represents`
(`turnH_rep`) and of `wordNodeOut_spec` (`turnOut_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr Letter Word readsOn readsSlots
  wordCup wordCap readCup readCap dualLetter portWordAt cupRep capRep)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Defs

variable {d : ℕ} (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

/-- **The selected word of a reader layer at the turn slots**: its output on an input selected word, at the
labels whose slots are the turn slots. -/
def turnSel (ls : List (Fin R.letters)) (τ : List (Fin d)) (su : SelWord R) : SelWord R :=
  match readsLabels ls τ with
  | some ℓ => outSel couponOut (readsOn ls) ℓ su
  | none => []

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (A : SelAlg R) (T : EvenTables M hsize Λ val)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → A.Sel → Fin M.blocks → T.Entry)

/-- **The handle of the read cups and read caps** at their turn slots (Section 14). -/
def turnH : CExpr R.signature → List (Fin d) → R.Perms → A.Sel → Fin M.blocks → T.Entry
  | .cup q, τ, h, _, col =>
      readCupR X.letterOf letterCup ws A T couponOut carries leaf letterH q.1 q.2 h
        (A.lit (turnSel couponOut ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf) τ []))
        col
  | .cap q, τ, h, σ, col =>
      readCapR X.letterOf letterCap hF ws A T couponOut carries leaf q.1 q.2 h σ
        (A.lit (turnSel couponOut ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) τ
          (A.den σ)))
        col
  | _, _, _, _, _ => none

/-- **The output selected words of the read cups and read caps** at their turn slots: that of the reader
layer of a read cup, the empty word at a read cap. -/
def turnOut : CExpr R.signature → List (Fin d) → A.Sel → A.Sel
  | .cup q, τ, _ =>
      A.lit (turnSel couponOut ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf) τ [])
  | _, _, _ => A.lit []

end Defs

section Specs

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {hF : ∀ a, Forced R laws (letterCap a)} {A : SelAlg R} {T : EvenTables M hsize Λ val}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {letterH : Letter → R.Perms → A.Sel → Fin M.blocks → T.Entry}

/-- At the turn slots of a read cup, the selected word of its reader layer is the output selected word of
the read cup. -/
theorem turnSel_readCup (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (w : Word) (ℓ : Expr.Labels R.Perms R.readerCount (readCup X.letterOf letterCup w))
    (hc : R.ConsistentNode laws (readCup X.letterOf letterCup w) ℓ) (τ : List (Fin d))
    (hτ : Agrees code hr (readCup X.letterOf letterCup w) ℓ
      ((readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
        (· + (1 + Expr.arity (wordCup X.letterOf letterCup w)))) τ) :
    turnSel couponOut ((w ++ WordNode.dualWord w).map X.letterOf) τ [] =
      outSel couponOut (readCup X.letterOf letterCup w) ℓ [] := by
  have r := readsLabels_eq code hr _ ℓ.2.2 _ hc.2.1 (agrees_readCup code hr _ ℓ _ hτ)
  simp only [turnSel, r]
  change _ = outSel couponOut (readsOn _) ℓ.2.2 (outSel couponOut (wordCup X.letterOf letterCup w) ℓ.2.1 [])
  rw [outSel_readsOn_append couponOut _ ℓ.2.2 (outSel couponOut _ ℓ.2.1 []), List.drop_eq_nil_of_le
    (by rw [← List.length_map (f := Sigma.fst), ← SelWord.letters, letters_outSel couponLetters _ _ [] rfl]),
    List.append_nil]

/-- At the turn slots of a read cap, the selected word of its reader layer is the output of its reader
layer. -/
theorem turnSel_readCap (w : Word) (ℓ : Expr.Labels R.Perms R.readerCount (readCap X.letterOf letterCap w))
    (hc : R.ConsistentNode laws (readCap X.letterOf letterCap w) ℓ) (τ : List (Fin d))
    (hτ : Agrees code hr (readCap X.letterOf letterCap w) ℓ
      ((readsSlots ((WordNode.dualWord w ++ w).map X.letterOf)).map (· + 1)) τ) (su : SelWord R) :
    turnSel couponOut ((WordNode.dualWord w ++ w).map X.letterOf) τ su =
      outSel couponOut (readsOn (S := R.signature) ((WordNode.dualWord w ++ w).map X.letterOf)) ℓ.2.1 su := by
  have r := readsLabels_eq code hr _ ℓ.2.1 _ hc.1 (agrees_readCap code hr _ ℓ _ hτ)
  simp only [turnSel, r]

end Specs

end SymPlGH.Evaluation.Odd.Record
