module

public import SymPlGH.Paper.Section14PlusXcnInsert

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)


variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

private theorem xcn_placeCup_both {gs : List GeomEntry} {E : List LetterEntry} {cs : List CupRow}
    {D : NodeParts P} {v v' : LetterEntry} (h : CrossLetterPack Cat K r gs E cs) :
    (∀ d, D.disc = some d → CrossLetterPack Cat K r gs (v :: v' :: E) cs) ∧
    (∀ b, D.body = some b → CrossLetterPack Cat K r (prefE [Step.tens_l] gs)
      (prefL [Step.tens_l] (v :: v' :: E)) (cupPrefR [Step.tens_l] cs)) := by
  have h' : CrossLetterPack Cat K r gs (v :: v' :: E) cs :=
    h.mono (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  exact ⟨fun _ _ => h', fun _ _ => h'.pref _⟩

set_option maxHeartbeats 2200000 in
theorem Record.xcn_placeCup {i o p a n : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.placeCup p a n))
    (hwt : r.WellTyped K) (hlin : r.ExprsLinear) (hshape : ExprsTgtShape r.exprs)
    (hb : Backward r.program)
    (hcupW : ∀ (i p : ℕ), (r.exprs[i]? = some (ENode.cup p) ∨ ∃ a n, r.exprs[i]? = some (ENode.placeCup p a n)) →
      p < r.program.length)
    (h : Record.XcnAt Cat K r leg cands a (Record.childOff Cat K r i [Step.compL] o)) :
    Record.XcnAt Cat K r leg cands i o := by
  obtain ⟨hi,he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨hai,hwa⟩ := Record.childAt Cat K r hw he .placeCup
  unfold Record.XcnAt
  rw [Record.wrapEs', Record.bandRows, Record.letterEs']
  simp only [dite_eq_left hi, he', Record.envParts', dite_eq_left hai, ite_eq_left hai]
  rcases (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) with _ | c
  · exact ⟨fun _ _ => .empty, fun _ _ => .empty⟩
  rcases hda : (Record.partsAt' Cat leg cands K r a).disc with _ | da
  · exact ⟨fun _ _ => .empty, fun _ _ => .empty⟩
  have hs := (Record.bandRows_sound Cat K r leg cands hcupW hshape hb hwt hlin a _ hwa).1 da hda
  have hc := (Record.bandRows_complete Cat K r leg cands hshape a
    (Record.childOff Cat K r i [Step.compL] o)).1 da hda
  apply xcn_placeCup_both
  refine (h.1 da hda).insertCups ((Record.wrapEs'_cover Cat K r leg cands a _).1 da hda)
    ((Record.wrapEs'_size Cat K r leg cands a _).1 da hda) ?_ hc _ _ _ _ _ _
  intro c hc
  obtain ⟨S,hS,-⟩ := hs c hc
  exact ⟨S,hS⟩


end SymPlGH.Paper.Section14Composite
