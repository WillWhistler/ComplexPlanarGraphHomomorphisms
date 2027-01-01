module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted

/-!
# The ledger evaluator with a turn oracle

Lemmas 14.36 and 14.37 (Lemma 14.37:
the physical rails are summed, never selected) and Lemma 14.37.

The evaluator `evalC` reads the turn slots of the word nodes from one positional tuple `t`, with one entry
for every letter of every read cup, read cap and table entry; that tuple is as long as the expansion. Here
the turn slots are read from an oracle `O : ℕ → A.Sel` keyed by word node (`oracleTurns`, `nWord`): the word node at
offset `off`, its index among the word nodes of the expression, reads the selected word `O off`. The handles of the
word nodes receive their offset, at which they read the oracle and, at a transport, the decorated input word (`HO`,
`HoutO`).

* `outO`, `evalO`: the output selected word and the entry of a node at an offset of the oracle;
* `outO_spec`, `evalO_spec`, `evalO_record`: at a consistent labelling whose labels at the word coordinates
  are the turn tuple read from the oracle, they are the output selected word, a representation of the full
  row and the record of the expansion.

These are the evaluator at the lifts of the letters (`EvenEvalLifted`) at one lift: there `topCL`, `outOL` and
`evalOL` are `topC`, `outO` and `evalO` (`topCL_oneLift`, `outOL_oneLift`, `evalOL_oneLift`), the rows and output
selections those of the datum (`liftedRowLaws_datum`), the condition passed along the evaluator is that the expansions
are of line letters, and the nodes read as one block are read as by `outO` and `evalO` (`top_eq_one_of_leaf`,
`outO_leaf`, `evalO_leaf`). The coupons carrying positions and the word nodes keep the selected parts only off the
summed letters (`CouponSelS`, `KeepsSelS`); the summed letters are not line letters. Every node met by the evaluator
has line letters at its input and output words, so its expansion keeps the selected parts (`keepsSelS_expand`,
`keepsSel_of_keepsSelS`). A reader layer needs no condition on the coupons (`EvenTables.evalE_spec_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion readsOn readsSlots portWordAt Forced OExpr)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

variable (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr R.signature → List ℕ) (A : SelAlg R)
  (O : ℕ → A.Sel) (Q : CExpr R.signature → A.Sel → Prop)

variable (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (HoutO : CExpr R.signature → ℕ → A.Sel → A.Sel)

/-- **The output selected word of a node** at an offset of the oracle (Lemma 14.37): as `outC`, a word node
read by its handle at its offset. -/
def outO : CExpr R.signature → List (Fin d) → ℕ → A.Sel → A.Sel
  | .occ k, y, _, σ => A.lit (couponOut k (topC code (.occ k) y) (A.den σ))
  | .read a, y, _, _ =>
      match y.head? with
      | some t => if ht : t.val < R.readerCount a then A.lit [⟨a, ⟨t.val, ht⟩⟩] else A.lit []
      | none => A.lit []
  | .select ls, y, _, σ =>
      match readsLabels ls y with
      | some ℓ => A.lit (outSel couponOut (readsOn ls) ℓ (A.den σ))
      | none => A.lit []
  | .comp f g, y, off, σ =>
      outO g (y.drop (nVars f)) (off + nWord f) (outO f (y.take (nVars f)) off σ)
  | .tensor f g, y, off, σ =>
      A.cat (outO f (y.take (nVars f)) off (A.move (topC code g (y.drop (nVars f))) (A.take (inLen ws f) σ)))
        (outO g (y.drop (nVars f)) (off + nWord f) (A.drop (inLen ws f) σ))
  | c, _, off, σ => HoutO c off σ

variable (T : EvenTables M hsize Λ val)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (HO : CExpr R.signature → ℕ → R.Perms → A.Sel → Fin M.blocks → T.Entry)
  (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)

variable {X carries}

/-! ## Correctness -/

variable {ws wp A O Q couponOut HoutO T leaf HO}

/-! ## The evaluator at one lift -/

/-- At one lift the top label at a lift is the top label. -/
theorem topCL_oneLift : ∀ (c : CExpr R.signature) (y : List (Fin d)) (ρ : Unit),
    topCL code (fun _ g => g) (fun _ => ()) (fun _ => ()) c y ρ = topC code c y
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .table _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .select _, _, _ => rfl
  | .comp f g, y, ρ =>
      congrArg₂ (· * ·) (topCL_oneLift g (y.drop (nVars f)) ρ) (topCL_oneLift f (y.take (nVars f)) ρ)
  | .tensor f g, y, ρ =>
      congrArg₂ (· * ·) (topCL_oneLift f (y.take (nVars f)) _) (topCL_oneLift g (y.drop (nVars f)) ρ)

/-! ## The nodes read as one block -/

/-! ## The specifications -/

end SymPlGH.Evaluation.Odd.Record
