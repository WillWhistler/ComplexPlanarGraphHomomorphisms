module

public import SymPlGH.Paper.Section14CompositeDiscsChecks
public import SymPlGH.Paper.Section14CompositeRotationDisc
public import SymPlGH.Paper.Section14RecordFormCodesTargets

/-!
# The disc of the map of a rotation exists (Section 14.10, Lemma 14.43, 'The map of a form')

The map of a rotation has its disc when the map of its form has one and its two sides are read (`nodeDisc_rotMap`):
the cuts of the items fall between items, since the node has its items, and the letters that the rotation moves are
those of nodes of the program (`rotMap_cut_nodes`), since the map of the form has a disc and so is no transport.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} {Cat : PlusCatalogue P} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit}

/-! ## The map of a rotation -/

/-- **The letters that a rotation moves are those of nodes of the program**: the target of the map of the form, which
has a disc and so is no transport, consists of nodes of the program, when the expressions have the shape for their
targets and read every node once. -/
theorem rotMap_cut_nodes {R : Record} (hT : R.WellTyped K) (hlin : R.ExprsLinear) (hs : ExprsTgtShape R.exprs)
    {j : ℕ} {Δ : Disc Letter (Piece P)} (hΔ : (Record.partsAt Cat leg K R j).disc = some Δ)
    {lJ : List Item × List Item} (hl : R.exprLegs K j = some lJ) {k : ℕ} {cJ : List Item × List Item}
    (hc : splitItems R.program k lJ.2 = some cJ) : cJ.1.all (itemIsNode R.program) = true := by
  have hj := Record.lt_of_partsAt_disc Cat leg K R hΔ
  have hnt : ∀ e, R.exprs[j]? = some e → e.isTransport = false := by
    intro e he
    cases e with
    | transport p w inv =>
        have hpa := partsAt_at (Cat := Cat) (leg := leg) (K := K) he
        rw [hpa] at hΔ; simp [nodeParts] at hΔ
    | _ => rfl
  have hn := exprLegs_tgt_nodeItems hlin hs j hnt lJ.1 lJ.2 hl
  obtain ⟨src', tgt', hl', -, -, hin⟩ := hT j hj
  rw [hl] at hl'
  have e2 : lJ.2 = tgt' := (Prod.mk.inj (Option.some.inj hl')).2
  obtain ⟨hsplit, -⟩ := splitItems_spec' _ _ _ _ hc
  rw [List.all_eq_true]
  intro it hit
  have hit' : it ∈ lJ.2 := by rw [hsplit]; exact List.mem_append_left _ hit
  obtain ⟨p, b, rfl⟩ := hn it hit'
  have := hin _ (List.mem_append_right _ (e2 ▸ hit'))
  simpa [itemIsNode, Item.InProgram] using this

/-- **The sides of a rotation are read** at the node `i`: for the cuts of the items of the two sides and of the map of
the form, both sides give their parts. -/
def Record.RotRead (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
    (R : Record) (i tR tL j k : ℕ) : Prop :=
  ∀ lR lL lJ cJ cR cL cLt cRt, R.exprLegs K tR = some lR → R.exprLegs K tL = some lL → R.exprLegs K j = some lJ →
    splitItems R.program k lJ.2 = some cJ →
    splitItems R.program ((itemsWord R.program lR.1).length - k) lR.1 = some cR →
    splitItems R.program ((itemsWord R.program lL.1).length - k) lL.1 = some cL →
    splitItems R.program k lL.2 = some cLt → splitItems R.program k lR.2 = some cRt →
    (rotSidePieces Cat R.program leg K i 0 3 (WordNode.dualWord (Cat.pws R.program (Cat.ports R.program cJ.1)))
        (itemsWord R.program cR.1) (itemsWord R.program cRt.2)).isSome ∧
      (rotSidePieces Cat R.program leg K i 1 2 (WordNode.dualWord (Cat.pws R.program (Cat.ports R.program cJ.1)))
        (itemsWord R.program cL.1) (itemsWord R.program cLt.2)).isSome

/-- **The map of a rotation has its disc** when the map of its form has one and its sides are read. -/
theorem nodeDisc_rotMap {R : Record} (hT : R.WellTyped K) (hlin : R.ExprsLinear) (hs : ExprsTgtShape R.exprs)
    {i tR tL j k : ℕ} (he : R.exprs[i]? = some (.rotMap tR tL j k))
    (hJ : (Record.partsAt Cat leg K R j).disc.isSome) (hrd : Record.RotRead Cat leg K R i tR tL j k) :
    Record.NodeDisc Cat leg K R i := by
  have hi := lt_of_getElem?_some he
  obtain ⟨S, T, hL, -, -, -⟩ := hT i hi
  rw [legs_at he] at hL
  simp only [ENode.legs, Option.bind_eq_some_iff] at hL
  obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt, -⟩ := hL
  obtain ⟨hRi, hR⟩ := envSome' hxR
  obtain ⟨hLi, hL'⟩ := envSome' hxL
  obtain ⟨hJi, hJ'⟩ := envSome' hxJ
  obtain ⟨dJ, hdJ⟩ := Option.isSome_iff_exists.mp hJ
  have hall := rotMap_cut_nodes hT hlin hs hdJ hJ' hcJ
  obtain ⟨h1, h2⟩ := hrd xR xL xJ cJ cR cL cLt cRt hR hL' hJ' hcJ hcR hc_l hcLt hcRt
  obtain ⟨oR, hoR⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨oL, hoL⟩ := Option.isSome_iff_exists.mp h2
  have hpa := partsAt_at (Cat := Cat) (leg := leg) (K := K) he
  simp only [nodeParts, if_pos hJi, hdJ] at hpa
  have hrm : rotMapDisc Cat R.program leg K (R.exprLegs K) (some dJ) i tR tL j k =
      some (rotDisc Cat R.program oR oL cJ.1 cJ.2 dJ) := by
    simp only [rotMapDisc, hR, hL', hJ', hcJ, hcR, hc_l, hcLt, hcRt, hall, if_true, hoR, hoL]
  rw [hrm] at hpa
  exact nodeDisc_of_eq_discParts hpa

end SymPlGH.Paper.Section14Composite
