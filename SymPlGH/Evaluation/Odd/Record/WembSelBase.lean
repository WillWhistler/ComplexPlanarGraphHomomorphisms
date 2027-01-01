module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermMap

/-!
# The words of pieces selected at the datum with the wire lie over the words

Lemma 15.17.

On the images of the shaped inputs of `R` at `R⁺ = R.adjoinWire W`, the pieces selected along a table of pieces at
`R⁺` extending a table of `R` lie over the word, when the pieces of the table of `R` lie over the images of their
letters (`treeSel_pieceOfTable_map_of_wembDom`): the selection is that of `R` on the preimage
(`treeSel_pieceOfTable_eq_wembSel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-- **The word selected at `R⁺` along a table extending that of `R` lies over the word**, on the domain, when the
pieces of the table of `R` lie over the images of their letters. -/
theorem treeSel_pieceOfTable_map_of_wembDom {laws : R.Laws} {P : Fin R.signature.coupons → Prop} {p : ℕ}
    (pa : (b : Fin (R.letters + 2)) → Option (Fin ((R.adjoinWire W).readerCount b)) → Fin p)
    (pieceAt : (b : Fin R.letters) → Option (Fin (R.readerCount b)) → Fin p)
    (hpa : ∀ b o, pa (wemb b) o = pieceAt b o) {base : Fin p → Fin (R.letters + 2)}
    (hpb : ∀ b o, base (pieceAt b o) = wemb b) {w : List (Fin (R.letters + 2))}
    {t : Expr (R.adjoinWire W).signature [] w} {c : Expr (R.adjoinWire W).signature w []}
    (hd : WembDom W laws P t c)
    (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Bend.readAll t)) :
    (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (Bend.readAll t) ℓ).map base = w := by
  rw [treeSel_pieceOfTable_eq_wembSel W pa pieceAt hpa hd ℓ]
  obtain ⟨w₀, t₀, c₀, hw, rfl, -, -, -⟩ := hd
  subst hw
  have hm : Bend.readAll (Bend.castExpr rfl rfl (wembExpr W t₀)) = wembExpr W (Bend.readAll t₀) :=
    (wembExpr_readAll W t₀).symm
  have hx : WembPre W (Bend.readAll (Bend.castExpr rfl rfl (wembExpr W t₀))) ⟨w₀, Bend.readAll t₀⟩ := ⟨rfl, hm.symm⟩
  rw [wembSel_eq W _ _ ℓ hx]
  simp [treeSel, List.map_ofFn, Function.comp_def, RecordDatum.pieceOfTable, hpb]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
