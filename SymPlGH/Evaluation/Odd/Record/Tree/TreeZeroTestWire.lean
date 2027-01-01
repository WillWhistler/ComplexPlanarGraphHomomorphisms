module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeZeroTest
public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermMap

/-!
# The test of the tree state at the first cap on the datum with the wire

See Section 15.

On the datum `R⁺` with the wire adjoined, for an atom `e` of a whole lift of `R⁺`, one program reads from the token word
of a record entry of the domain of the wire embedding (`WembDom`) read at every position, and the codes of the labels,
whether under the gate of the root the state after the tree is nonzero at some start of the cut by `e`
(`exists_treeZeroTest_wemb`): the tree state of the domain has no grows (`shapes_of_wembDom`), and
`exists_treeZeroTest_readAll` applies at `R⁺` with the self-adjoint idempotent `e`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-- **The test of the tree state at the first cap on the domain of the wire embedding** (Section 15). -/
theorem exists_treeZeroTest_wemb (laws : R.Laws) (hWl : W.Laws) (P : Fin R.signature.coupons → Prop)
    {Wh : (R.adjoinWire W).WholeLifts (adjoinWire_laws laws hWl)} (e : Wh.Atom) (hr0 : 0 < R.rdim) {d : ℕ}
    (code : R.Perms ↪ Fin d) (hr : ∀ a, (R.adjoinWire W).readerCount a ≤ d) :
    ∃ tzP : Program (List ExprToken × List (Fin d)) Bool
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) boolBitEncoding,
      ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
        (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
        ∀ ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (Bend.readAll t) c),
          (R.adjoinWire W).topLabel _ ℓ = 1 → (R.adjoinWire W).topLabel c ℓ.2.2 = 1 →
          (R.adjoinWire W).topLabel (Bend.readAll t) ℓ.2.1 = 1 →
          (tzP.run ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ) = true ↔
            ∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (Bend.readAll t) c) ℓ
              ((R.adjoinWire W).cutStart e.1 s) 1) := by
  obtain ⟨tzP, htz⟩ := exists_treeZeroTest_readAll (adjoinWire_laws laws hWl) hr0 e.2.2.1 e.2.2.2.1 code hr
  exact ⟨tzP, fun t c hdom ℓ =>
    htz t c (shapes_of_wembDom W laws hWl (Q := fun _ => True) (fun _ _ => trivial) hdom).1 ℓ⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
