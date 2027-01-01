module

public import SymPlGH.Paper.Section14PlusLeafIdent
public import SymPlGH.Paper.Section14DiscRestrict

/-! The expansion at a disc uses the mapped port and front of that very disc. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite


variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ}

/-- The part conditions descend at every path, with no change of program. -/
theorem partsDen_at_sub {t t' : Term Letter (Piece P)} {path : List Step}
    (hd : PartsDen Cat ws t) (hs : t.sub path = some t') : PartsDen Cat ws t' := by
  induction path generalizing t with
  | nil => simp [Term.sub] at hs; exact hs ▸ hd
  | cons s path ih =>
    cases s <;> cases t <;> simp only [Term.sub, reduceCtorEq] at hs
    · exact ih (partsDen_comp_iff.mp hd).1 hs
    · exact ih (partsDen_comp_iff.mp hd).2 hs
    · exact ih (partsDen_tensor_iff.mp hd).1 hs
    · exact ih (partsDen_tensor_iff.mp hd).2 hs

/-- The same premise as the printed closed-value theorem supplies the part
conditions at every member of the family. -/
theorem partsDen_at_disc {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {r : Record}
    (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    {root : ℕ} (hroot : root < r.exprs.length) {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt Cat leg K r root = some Δ) (hv : Δ.Valid (plusKinds Cat r.program))
    {e : Disc Letter (Piece P) × List Step} (he : e ∈ Δ.family) :
    PartsDen Cat r.program (e.1.term (plusKinds Cat r.program)) := by
  have hd := ((nodes_val H hnc hrot root hroot).1 Δ (by rw [← Record.discAt_eq]; exact hΔ)).1
  exact partsDen_at_sub hd (Disc.family_sub (plusKinds Cat r.program) Δ hv e he).1

/-- The type of an expansion is fixed even at an interior subterm. -/
theorem expandVars_at_parts (h : PieceHyps Cat ws dimE) {t : Term Letter (Piece P)}
    (hd : PartsDen Cat ws t) (ht : t.Typed (plusKinds Cat ws)) {s v : Word}
    (hs : t.src (plusKinds Cat ws) = s) (hv : t.tgt (plusKinds Cat ws) = v) :
    ∃ (e : Expr P.R.signature (s.map P.X.letterOf) (v.map P.X.letterOf)) (ps : List ℕ),
      CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws t) =
        some (⟨s.map P.X.letterOf, v.map P.X.letterOf, e⟩, ps) := by
  have hK := kindsVal_pieceVal (pw := Cat.plusProgram ws) Cat ws
  have hc := cden_flatten h (pieceVal (Cat.plusProgram ws)) hK t ht hd.1 hd.2
  unfold CDen WDenotes at hc
  rw [Term.val_src hK, Term.val_tgt hK, hs, hv] at hc
  obtain ⟨e, ps, he, -⟩ := hc
  exact ⟨e, ps, he⟩

theorem expandVars_at_disc (h : PieceHyps Cat ws dimE) {d : Disc Letter (Piece P)}
    (hd : PartsDen Cat ws (d.term (plusKinds Cat ws))) (hv : d.Valid (plusKinds Cat ws)) :
    ∃ (e : Expr P.R.signature (d.port.map P.X.letterOf) ((d.front (plusKinds Cat ws)).map P.X.letterOf))
      (ps : List ℕ), CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws (d.term (plusKinds Cat ws))) =
        some (⟨d.port.map P.X.letterOf, (d.front (plusKinds Cat ws)).map P.X.letterOf, e⟩, ps) := by
  obtain ⟨ht, hs, hf⟩ := Disc.term_typed (plusKinds Cat ws) d hv
  exact expandVars_at_parts h hd ht hs hf

end SymPlGH.Paper.Section14Record
