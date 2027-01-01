module

public import SymPlGH.Even.Direct.StripRead
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandCompat
public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoMemoTr
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalTurnsOracle

/-!
# The strips over the decorated program, by their memoisation keys

Section 14 (the strip of a strand on an old word), Lemma 14.37.

A strip entry is the read cup of its word `w = leg Y` followed on its dual half by the passage of the dual rail
(`bentStripRead`). At the slots `cupSel (j, b) g` of a node of the decorated program whose port word is `w`, its entry
is the composite step of the read cup at the key `(j, b, g)` (`readCupM`) and of the tensor step of the identity of `w`
(read along the reference of the key) beside the passage of the rail through `wᵛ` (the transport of its last letter,
`trTM`, at the key `(j, !b, g)`): `stripM`. The rail coupons do not depend on the running current (`tp z M = k z`), so
the passage is the same fold whatever the current (`transportFold_const`).

The output of a strip at its oracle value is `stripOutA`: the first half, then the slot of the last letter carried to
the rail in front of the rest of the second half (`stripRead_outSel`). The oracle value of a strip has the shape
`StripShape`: the slots `cupSel (j, b) g` of a node whose port word is the first half of the target word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced ForcedR OExpr Letter Word readsOn readsSlots
  wordCup readCup dualLetter portWordAt castTarget readsPos bentStripRead StripTable transportFold transportLeaf
  DecoProgram eraseDecorated trW)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Def

variable (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (rr : Fin R.letters) (k : Letter → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input ((fun z _ => k z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr])
  (tout : ∀ x M, R.signature.output ((fun z _ => k z : Letter → ℕ → Fin R.signature.coupons) x M) = [rr, X.letterOf x])
  (P : DecoProgram) (D : DecoReading R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)

variable (laws) in
/-- **The strip at the key `(j, b, g)`** (Lemma 14.37): the composite step of the read cup of the key and of the
tensor step of the identity of the strip word beside the passage of the dual rail through its dual. -/
def stripM (j : ℕ) (b : Bool) (g h : R.Perms) (col : Fin M.blocks) : T.Entry :=
  T.compE (readCupM X.letterOf letterCup P D T couponOut carries leaf letterH idF j b g h col)
    (fun c' => T.tensE (fun c₁ => idF (1 * 1) (show (decoAlg P D).Sel from DecoSel.ref j g (!b)) c₁)
      (trTM laws X.letterOf (fun _ => rr) (fun _ M => M) (fun z _ => k z) tin tout P D T couponOut carries leaf idF
        j (!b) g 1 c'))

/-- **The output of a strip at its oracle value** `σt` (Lemma 14.24): the first `m` selected letters, then the
passage of the rail through the rest (the slot of the last letter carried to the rail in front). -/
def stripOutA (A : SelAlg R) (rr : Fin R.letters) (m : ℕ) (σt : A.Sel) : A.Sel :=
  A.cat (A.take m σt) (trOutA A rr (m - 1) (A.drop m σt))

/-- The target port of a strip node. -/
def stripPort (isStrip : ℕ → Bool) : CExpr R.signature → Option (ℕ × Bool)
  | .table l _ t => if isStrip l then some t else none
  | _ => none

end Def

section Rep

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  {X : CompressedExpansion R.signature}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {rr : Fin R.letters} {k : Letter → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input ((fun z _ => k z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr]}
  {tout : ∀ x M, R.signature.output ((fun z _ => k z : Letter → ℕ → Fin R.signature.coupons) x M) = [rr, X.letterOf x]}
  {P : DecoProgram} {D : DecoReading R} {T : EvenTables M hsize Λ val}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry}
  {idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry}

end Rep

end SymPlGH.Evaluation.Odd.Record
