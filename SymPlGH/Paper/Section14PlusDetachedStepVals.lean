module

public import SymPlGH.Paper.Section14PlusDetachedStepAt
public import SymPlGH.Paper.Section14PlusDetachedCrossLaws
public import SymPlGH.Paper.Section14PlusDetachedValues

/-!
# The step at a detached tree of a record, from the values of the datum (proof of Lemma 14.36, with Lemma 14.43)

The core of the case of a crossing (`crossCore_of`, from the values of the parts after and before the inner disc,
`crossAfterValue_of`, `crossBeforeValue_of`) and the free parts of the bent maps of the readouts
(`bentFreeCongr_readout`) hold where the expansion is that of the datum, the pieces have their values
(`ValueHyps.pieces`), the passages append, and equal values of the datum are equal values of the summed terms. With
them the step at a detached tree of a record needs only the facts of the data at its side, the case of several further
subtrees, the values of its snake and its end, and a set of valuations imposing nothing on its keys
(`detachedStep_of_valueHyps'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum

variable {d : ℕ} {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The step at a detached tree of a record, from the values of the datum.** -/
theorem detachedStep_of_valueHyps' {Dt : PTData P.R.signature d} {X : CompressedExpansion P.R.signature}
    (A : Set (PlusVarKey → Option (Fin d))) (legT : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (cands : Bool → List Letter)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
    (H : ValueHyps Cat dimE K wk m (Record.discLeg Cat K r) r) (hold : Cat.OldWords r.program)
    (hX : X = P.X) (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames))
    (hval : ∀ {u v : List (Fin P.R.letters)} (e e' : Expr P.R.signature u v),
      Expr.value P.R.letterDim P.R.signatureMat e = Expr.value P.R.letterDim P.R.signatureMat e' →
        Expr.value Dt.dim Dt.mat e = Expr.value Dt.dim Dt.mat e')
    (hDH : ∀ s, DetHyps Cat r.program Dt X s)
    (hforest : ∀ i s, ForestConsCase Cat r.program (Record.discLeg Cat K r) Dt X i s)
    (hV : ∀ i t w m' k l, r.exprs[i]? = some (.detached t w) → (K.detached t r.program w).src = [m'] →
      Cat.eqTwo (Cat.side m') = some k → t.items = some l →
      DetValues Cat r.program Dt X (Cat.side m')
        (detTwo Cat r.program (Record.discLeg Cat K r) i (treeKeys Cat (Record.discLeg Cat K r) i (Cat.side m') t 2).2
          (Cat.side m') k) (Cat.ports r.program (dualItems l)))
    (hA : ∀ i t w, r.exprs[i]? = some (.detached t w) → ∀ (penv : ℕ → NodeParts P) (envKP : ℕ → KeyParts)
      (α : PlusVarKey → Option (Fin d)), ∃ α' ∈ A,
        ∀ key ∈ (nodeDiscKeys Cat r.program (Record.discLeg Cat K r) K legs rotD penv envKP i (.detached t w)).disc,
          α' key = α key) :
    ∀ i t w, r.exprs[i]? = some (.detached t w) →
      NodeSimStepCI' Cat K r.program Dt X A legT (Record.discLeg Cat K r) legs G cands rotT rotD i (.detached t w) :=
  detachedStep_of_valueHyps A legT legs G cands rotT rotD H hold hDH
    (fun s => crossCore_of Cat r.program Dt X s H.back (hDH s) (crossAfterValue_of Dt X s hX H.pieces hval)
      (crossBeforeValue_of Dt X s hX H.back H.pieces hPA hval))
    (fun s => bentFreeCongr_readout Dt X s hX H.back H.pieces hPA hval) hforest hV hA

end SymPlGH.Paper.Section14Record
