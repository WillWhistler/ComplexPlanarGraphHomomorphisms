module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintGated
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeReadFixed
public import SymPlGH.Evaluation.Odd.Record.PhaseAssemblyRead
public import SymPlGH.Evaluation.Odd.Record.PhaseRecipeP

/-!
# The tree part of the entry program at the record

Lemma 15.24 (with `u` the tree state inside the perimeter and `v` the
full noncrossing cup state at the same selected word, the caps give `F(z)=ζ_α(v^*u)`; the
slot tests and the printed trees; `v′ = P_U v`).

The tree format with the compressed cup tree and the slot transport `slotAct`
(`recordTreeEncodingV … R.slotAct`) is correct at every shaped input passing the gate, since every
selecting reader fixes a tree state without grows (`treeReadFixed_flat`); its tree inputs are well
formed; and its gated tree program on the records read at every letter is the printer
`phaseTreesGated_V`, whose product pair is printed by the program of the product pair of the phase
data (`PhaseRecipe.Realizes.overlapProgram`, or `exists_pairProgram` for the phase data of the
verification data).

* `recordTreeEncodingV_correct_slotAct`, `recordTreeEncodingV_correctRead`,
  `recordTreeEncodingV_validRead`; on a domain of shaped inputs `recordTreeEncodingV_correctReadOn`,
  `recordTreeEncodingV_validReadOn`.
* `phaseTreesGatedRead_V`, `phaseTreesGatedRead_ofRealizes`, `phaseTreesGatedRead_ofVerification`; on a domain
  `phaseTreesGatedReadOn_V`.
* `treeParts_ofVerification`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Overlap (RawProductPair rawProductPairBits ActualCollection)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The coefficient of the two trees is the entry at the read inputs of a domain** (Lemma 15.24: the caps
give `F(z)=ζ_α(v^*u)`), the domain lying in the domain of the phase data. -/
theorem recordTreeEncodingV_correctReadOn (P : PhaseRecipe R laws) {d : ℕ} (code : R.Perms ↪ Fin d)
    {D : ShapedInput R → Prop} (hD : ∀ x, D x → P.dom x) :
    (R.recordTreeEncodingV laws P code code.injective R.slotAct).CorrectReadOn D :=
  fun x hx hg _ => R.recordTreeEncodingV_correctAt laws P code code.injective R.slotAct x (hD x hx) hg
    fun q i hs => R.treeReadFixed_flat laws x.isTree x.treeLabels q.val i hs

/-- **The tree inputs of gated read shaped inputs of a domain are well formed**, the domain lying in the domain
of the phase data. -/
theorem recordTreeEncodingV_validReadOn (P : PhaseRecipe R laws) {d : ℕ} (code : R.Perms ↪ Fin d)
    {D : ShapedInput R → Prop} (hD : ∀ x, D x → P.dom x) :
    PhaseTreesValidReadOn (R.recordTreeEncodingV laws P code code.injective R.slotAct) D :=
  fun x hx _ _ => R.recordTreeEncodingV_validAt laws P code code.injective R.slotAct x (hD x hx)

/-- **The gated tree program on the records of a domain read at every letter** (Section 15), from a
program of the product pair of the phase data on the token word and the labels, correct on the gated shaped
inputs of the domain. -/
theorem phaseTreesGatedReadOn_V (P : PhaseRecipe R laws) {d : ℕ} (code : R.Perms ↪ Fin d)
    (hr : ∀ a, R.readerCount a ≤ d) (D : ShapedInput R → Prop)
    (ov : Program (List ExprToken × List (Fin d)) (RawProductPair P.sites P.spinors.size)
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
      (rawProductPairBits P.sites P.spinors.size))
    (hov : ∀ x : ShapedInput R, D x → x.gate → ∀ z : Fin (Expr.arity x.expr) → Fin d,
      Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
        ov.run (x.expr.tokens, List.ofFn z) = P.overlapInput x) :
    PhaseTreesGatedReadOn P code (R.recordTreeEncodingV laws P code code.injective R.slotAct) D :=
  (R.phaseTreesGatedOn_V laws P code hr D ov hov).to_read_on

end SymPlGH.Evaluation.Odd.Record
