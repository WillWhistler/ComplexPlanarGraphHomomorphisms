module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandFlow
public import SymPlGH.Evaluation.Odd.Record.StrandSumBlind

/-!
# A nonzero record reads every strand at its carried position

Lemma 14.34 (two selections at one piece multiply by `Θ_iΘ_j = [i = j]Θ_i`), Lemma 14.36 (every circle returns to
the position of its cut) and Lemma 14.23 (the diagonal law of the cups and caps).

`StrandCompatibleC c y t σ` says that the labels given by the text tuple `y` and the turn tuple `t` read every strand at
its carried position (`flowC`): every reader and reader layer that does not directly follow an occurrence reads its
carried input position (the cut of a circle reads the position the circle returns with); the reader layer of every read
cup and read cap is diagonal (`TurnDiag`); every read cap reads the carried positions of its input. Off this, the value
at the unit of the expansion vanishes on the selection at the input positions (`LiftedLetters.unitL_sel_eq_zero` at the
trivial lifts): a reader at a wrong position meets the selection carried to it (`Θ_iΘ_j = 0`), a turn off the diagonal
vanishes by the diagonal law, and the zero passes through composites (the first arm keeps the selected parts) and tensor
products (the tensor rule on a selected input). So a consistent labelling of a closed expansion with a nonzero record is
compatible (`compatible_of_recordOf`). These are the statements of the lifted chain at the trivial lifts: there the
compatibility at the lifts is that of the datum (`strandCompatibleCL_trivial`), and so is the anchoring
(`anchoredCL_trivial`).

The physical letters of the island cores are summed, never selected (Lemmas 14.36 and 14.37): the
first arm of a composite
keeps the selected parts only off the summed letters (`KeepsSelS`, `keepsSelS_expand`). The zero still passes through
it: its image splits over the selections of its output agreeing with the carried positions off the summed letters, and
the compatibility of the second arm is the same at all of them, since no clause of it reads a summed letter
(`Expr.SumBlind`, `CExpr.SumBlindC`, `exprCompat_congr`, `strandCompatibleC_congr`).

A decoder of an island core is read at its output beside the identity of its leg (`occReadLeg`,
Lemmas 14.36 and 14.37) and
starts the strands of its outputs, as an occurrence read at its output does. Its leg is a rail, a word of summed
letters, so its reader layer fixes the output positions off the summed letters and the expansion keeps the selected
parts off them (`keepsSelS_expandS`); the vanishing and the compatibility hold for `CExpr.OccReadS`.

The clauses at a cap ask for its reader layer only when its expansion reads slots. A cap whose expansion reads no
slot, the genuine cap of a rail word, carries no position and reads no letter (Section 13): the clauses
ask nothing there. When the turns of a cap are two per letter, as at a read cap, the clauses are those of its reader
layer (`strandCompatibleC_cap_iff`, `sumBlindC_cap_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced ForcedR OExpr castTarget castSource Letter
  Word readsOn readsSlots readsPos wordCup wordCap readCup readCap wordCapAt railWord dualLetter portWordAt)
open scoped BigOperators Kronecker
open RecordDatum (trivialLetters_readerCount)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

section Compat

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)

variable (laws) in
/-- **The labels read every strand at its carried position** (Lemma 14.34); a strip entry (a label `l` with
`isStrip l`, a read cup of its word followed by the passage of the dual rail) reads its slots on the diagonal of its
read cup, as a genuine cup does. An occurrence read at its output, a decoder beside the identity of its leg included
(Lemma 14.37), starts the strands of its outputs. A cap whose expansion reads no slot, the genuine cap of a rail word,
carries no position and asks nothing (Lemmas 14.23, 14.36 and 14.37). -/
def StrandCompatibleC : CExpr R.signature → List (Fin d) → List (Fin d) → SelWord R → Prop
  | .occ _, _, _, _ => True
  | .read _, y, _, σ =>
      match y.head? with
      | some t => R.posOf σ 0 = t.val
      | none => False
  | .select ls, y, _, σ =>
      match readsLabels ls y with
      | some ℓ => R.Agree ls (R.posOf σ) (readsPos ls ℓ)
      | none => False
  | .identity _, _, _, _ => True
  | .table l s t', _, τ, σ =>
      if isStrip l then StripDiag X ws t' τ
      else
        match CExpr.expandVars X ws (.table l s t') with
        | some (⟨_, _, E⟩, _) =>
            match slotLabels (laws := laws) E τ with
            | some ℓ => ExprCompat laws couponOut carries E ℓ σ
            | none => False
        | none => True
  | .cup q, _, t, _ =>
      match readsLabels ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf) t with
      | some ℓ => TurnDiag (portWordAt ws q).length (readsPos _ ℓ)
      | none => False
  | .cap q, _, t, σ =>
      if turnCoords X letterCup ws (.cap q) = [] then True
      else
        match readsLabels ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) t with
        | some ℓ => R.Agree ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) (R.posOf σ)
            (readsPos _ ℓ) ∧ TurnDiag (portWordAt ws q).length (readsPos _ ℓ)
        | none => False
  | .comp f g, y, t, σ =>
      if occReadNode carries f g || occReadLeg carries f g then True
      else StrandCompatibleC f (y.take (nVars f)) (t.take (nTurns X ws letterCup f)) σ ∧
        StrandCompatibleC g (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f))
          (flowC (laws := laws) code X ws letterCup couponOut f (y.take (nVars f)) (t.take (nTurns X ws letterCup f)) σ)
  | .tensor f g, y, t, σ =>
      StrandCompatibleC f (y.take (nVars f)) (t.take (nTurns X ws letterCup f))
          (SelWord.move (topC code g (y.drop (nVars f))) (σ.take (inLen ws f))) ∧
        StrandCompatibleC g (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f)) (σ.drop (inLen ws f))

end Compat

/-! ## The compatibility at the trivial lifts -/

section Trivial

end Trivial

section Vanish2

variable {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool} {isStrip : ℕ → Bool}

end Vanish2

/-! ## The closed expansion: compatibility from a nonzero record, and the uniqueness of the live labelling -/

section Live

variable {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool} {isStrip : ℕ → Bool}

end Live

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section ExtendsText

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (code : R.Perms ↪ Fin d)
  (hr : ∀ a, R.readerCount a ≤ d) {X : CompressedExpansion R.signature} {ws : WordProgram}

/-- **A labelling whose selected labels are the encoded assignment extends the assignment** (the converse of
`agrees_of_extendsText`). -/
theorem extendsText_of_agrees {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (z : TextAssignment R c) (hag : Agrees code hr e ℓ ps (List.ofFn (textEncode R code hr c z))) :
    ExtendsText code hr h ℓ z := by
  have hlen : ps.length = (CExpr.varKinds c).length := (CExpr.length_varKinds X ws c h).symm
  funext j
  have hj : j.1 < (List.ofFn (textEncode R code hr c z)).length := by rw [List.length_ofFn, ← hlen]; exact j.2
  have h2 := (List.forall₂_iff_get.mp hag).2 j.1 j.2 hj
  have hb := (CExpr.expandVars_spec X ws c h).2 (ps.get j) (List.get_mem ps _)
  rw [List.getElem?_eq_getElem (by rw [Expr.length_encode]; exact hb), List.get_ofFn] at h2
  simp only [Function.comp_apply, Expr.codeTuple]
  exact Option.some.inj h2

end ExtendsText

end SymPlGH.Record.Direct
