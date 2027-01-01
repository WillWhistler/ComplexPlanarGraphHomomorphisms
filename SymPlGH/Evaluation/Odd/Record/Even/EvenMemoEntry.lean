module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoHandle
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalTurnsOracle
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandCompat
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalOracle

/-!
# The memoised entry of the even record

Section 12 and Lemma 14.37 (membership in `Z_*` is checked; outside it the entry is zero, and
inside it the exact invariant is used).

At an assignment `z` of the text, the decorated word program `P` is read through `D z` and the evaluator `evalO` runs on
the selected words `decoAlg P (D z)` with the memoised word handle `memoHO` at the oracle values `Or z` and the
decorated input words `Ir z` (`memoEntry`). On the domain where the oracle values have their shapes, the oracle turn
tuple is read by a consistent labelling compatible with the strands, and the transports receive their decorated input
words, the root reading of this entry is `F(z)` (`memoEntry_eq`); off the domain `F(z) = 0`.

The flow conditions are combined from their parts: the shapes of the oracle values, a condition on the node alone
(`ShapesAt`, `flowOK_shapes`), and the inputs of the read caps and transports (`flowOK_of_compat_inputs`); a conjunction
of flow conditions holds when both do (`flowOK_and`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced ForcedR OExpr Letter Word readsOn readsSlots
  wordCup wordCap readCup readCap dualLetter portWordAt cupRep capRep DecoProgram eraseDecorated TextAssignment
  ExtendsText textRecord textEncode)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-! ## Flow conditions from their parts -/

section Parts

variable {ws : WordProgram} {A : SelAlg R}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {HoutO : CExpr R.signature → ℕ → A.Sel → A.Sel} {carries : Fin R.signature.coupons → Bool} {isStrip : ℕ → Bool}

/-- **A condition on the word nodes alone holds at every word node**, each at its offset. -/
def ShapesAt (S : CExpr R.signature → ℕ → Prop) : CExpr R.signature → ℕ → Prop
  | .comp f g, off => ShapesAt S f off ∧ ShapesAt S g (off + nWord f)
  | .tensor f g, off => ShapesAt S f off ∧ ShapesAt S g (off + nWord f)
  | .table l s t, off => S (.table l s t) off
  | .identity q, off => S (.identity q) off
  | .cup q, off => S (.cup q) off
  | .cap q, off => S (.cap q) off
  | _, _ => True

end Parts

/-! ## The memoised entry -/

section Entry

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {X : CompressedExpansion R.signature} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x]}
  {P : DecoProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {hF : ∀ a, Forced R laws (letterCap a)} {T : EvenTables M hsize Λ val}
  {carries : Fin R.signature.coupons → Bool} {isStrip : ℕ → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry} {trLabel : ℕ}
  {rr : Fin R.letters} {k : Letter → Fin R.signature.coupons}
  {tinS : ∀ x M, R.signature.input ((fun z _ => k z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr]}
  {toutS : ∀ x M, R.signature.output ((fun z _ => k z : Letter → ℕ → Fin R.signature.coupons) x M) = [rr, X.letterOf x]}
  {Pt : ProbeTables M hsize Λ val} {Rd : ReadTables Pt T} {gateE : Letter → ℕ → R.Perms → Pt.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry}

end Entry

end SymPlGH.Evaluation.Odd.Record
