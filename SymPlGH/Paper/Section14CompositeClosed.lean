module

public import SymPlGH.Paper.Section14CompositeNodesValue

/-!
# The value of the expansion along the discs (Section 14.10, Lemma 14.43)

The composite written along the disc of the root of a closed record, flattened to a compressed expression,
closes, and its value times the fixed scalars `c₊` is the value `Z(D)` of the record
(`closedValue_eq_cplus_mul_disc`): the expansion `D⁺′` built along the family of discs of Lemma 14.43 has the
value of `D⁺`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {r : Record}

/-- **The value of the expansion along the discs** (Section 14.10, Lemma 14.43): for a closed record whose content
is a box on the empty string, under the laws of the kit at the expansion, with the fixed scalars taken out once,
the composite of the disc of the root, flattened, closes, and `Z(D) = c₊ · ι(value of D⁺′)`. -/
theorem closedValue_eq_cplus_mul_disc (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K)
    {root : ℕ} (hroot : root < r.exprs.length) (hsrc : (nodeValue K r root).src = [])
    (htgt : (nodeValue K r root).tgt = []) (hsc : r.ScalarsOnce root m) {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt Cat leg K r root = some Δ) :
    ∃ (E : OExpr P.R.signature [] []) (ps : List ℕ),
      CExpr.expandVars P.X (Cat.plusProgram r.program)
          (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)) = some (⟨[], [], E⟩, ps) ∧
        r.closedValue K root =
          r.cplus K m * P.ι (SymPlGH.Evaluation.Odd.Record.Expr.value P.R.letterDim P.R.signatureMat E () ()) := by
  obtain ⟨pd, ty, rd⟩ := (nodes_val H hnc hrot root hroot).1 Δ (by rw [← Record.discAt_eq]; exact hΔ)
  have hc := cden_flatten (dimE := dimE) H.pieces (pieceVal (Cat.plusProgram r.program))
    (kindsVal_pieceVal Cat r.program) _ ty pd.1 pd.2
  obtain ⟨E, ps, hE, hv⟩ := hc.closed (by rw [rd.1, hsrc]; rfl) (by rw [rd.2.1, htgt]; rfl)
  refine ⟨E, ps, hE, ?_⟩
  unfold Record.closedValue
  rw [rd.closed hsrc htgt, hv, scaleBelow_eq_cplus hsc]

end SymPlGH.Paper.Section14Composite
