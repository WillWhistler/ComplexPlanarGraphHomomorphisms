module

public import SymPlGH.Paper.Section14CompositeRotationDiscSeam
public import SymPlGH.Paper.Section14CompositeDiscsRotation
public import SymPlGH.Paper.Section14RecordPlusValueFold

/-!
# The parts of the nodes of the family with seams (Lemma 14.36)

The parts of the nodes of the expressions of a record with the seams at the maps of rotated forms
(`partsFrom'`, `Record.discAt'`), node by node:

* `Record.partsAt'`, `Record.envParts'`: the parts of the node `i`, and those of the earlier nodes as seen from `i`;
* `partsAt'_eq`: the parts of the node `i` from those of the earlier nodes (`nodePartsWith` with `rotMapDisc'`);
* `rotMap_cut_nodes'`: the letters that a rotation moves are those of nodes of the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter)

/-- The parts of the node `i` of the expressions of a record, with the seams at the maps of rotated forms. -/
noncomputable def Record.partsAt' (K : RecordKit) (r : Record) (i : ℕ) : NodeParts P :=
  (partsFrom' Cat r.program leg cands K (r.exprLegs K) (Record.gapPlan Cat K r) 0 [] r.exprs).getD i ⟨none, none, none⟩

theorem Record.discAt'_eq (K : RecordKit) (r : Record) (i : ℕ) :
    Record.discAt' Cat leg cands K r i = (Record.partsAt' Cat leg cands K r i).disc := rfl

/-- The parts of the earlier nodes with the seams, as the node `i` reads them. -/
def Record.envParts' (K : RecordKit) (r : Record) (i j : ℕ) : NodeParts P :=
  if j < i then Record.partsAt' Cat leg cands K r j else ⟨none, none, none⟩

theorem partsFromWith_eq' (ws : WordProgram) (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
    (G : List ℕ) (rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P))) :
    ∀ (acc : List (NodeParts P)) (es : List ENode),
      Section14Composite.partsFromWith Cat ws leg K legs G rmd acc.length acc es =
        foldApp (fun acc e => nodePartsWith Cat ws leg K legs G rmd (fun j => acc.getD j ⟨none, none, none⟩)
          acc.length e) acc es
  | _, [] => rfl
  | acc, e :: rest => by
      rw [Section14Composite.partsFromWith]
      have := partsFromWith_eq' ws K legs G rmd
        (acc ++ [nodePartsWith Cat ws leg K legs G rmd (fun j => acc.getD j ⟨none, none, none⟩) acc.length e]) rest
      simp only [List.length_append, List.length_singleton] at this
      rw [this]
      rfl

theorem partsAt'_eq (K : RecordKit) (r : Record) (i : ℕ) (hi : i < r.exprs.length) :
    Record.partsAt' Cat leg cands K r i = nodePartsWith Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r)
      (rotMapDisc' Cat r.program leg cands K (r.exprLegs K))
      (fun j => if j < i then Record.partsAt' Cat leg cands K r j else ⟨none, none, none⟩) i r.exprs[i] := by
  unfold Record.partsAt'
  have := partsFromWith_eq' Cat leg r.program K (r.exprLegs K) (Record.gapPlan Cat K r)
    (rotMapDisc' Cat r.program leg cands K (r.exprLegs K)) [] r.exprs
  simp only [List.length_nil] at this
  rw [partsFrom', this, foldApp_getD _ _ _ hi, List.length_take, Nat.min_eq_left (by rw [length_foldApp]; omega)]
  congr 1
  funext j
  rw [getD_take]

theorem partsAt'_eq_env (K : RecordKit) (r : Record) (i : ℕ) (hi : i < r.exprs.length) :
    Record.partsAt' Cat leg cands K r i = nodePartsWith Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r)
      (rotMapDisc' Cat r.program leg cands K (r.exprLegs K)) (Record.envParts' Cat leg cands K r i) i r.exprs[i] :=
  partsAt'_eq Cat leg cands K r i hi

theorem partsAt'_of_ge (K : RecordKit) (r : Record) {i : ℕ} (hi : r.exprs.length ≤ i) :
    Record.partsAt' Cat leg cands K r i = ⟨none, none, none⟩ := by
  unfold Record.partsAt'
  have := partsFromWith_eq' Cat leg r.program K (r.exprLegs K) (Record.gapPlan Cat K r)
    (rotMapDisc' Cat r.program leg cands K (r.exprLegs K)) [] r.exprs
  simp only [List.length_nil] at this
  rw [partsFrom', this, List.getD_eq_default _ _ (by rw [length_foldApp]; exact hi)]

theorem Record.lt_of_partsAt'_disc (K : RecordKit) (r : Record) {j : ℕ} {Δ : Disc Letter (Piece P)}
    (h : (Record.partsAt' Cat leg cands K r j).disc = some Δ) : j < r.exprs.length := by
  by_contra hj
  rw [partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hj)] at h
  cases h

theorem envParts'_disc (K : RecordKit) (r : Record) {i a : ℕ} {Δ : Disc Letter (Piece P)}
    (h : (Record.envParts' Cat leg cands K r i a).disc = some Δ) :
    a < i ∧ (Record.partsAt' Cat leg cands K r a).disc = some Δ := by
  unfold Record.envParts' at h
  by_cases ha : a < i
  · simp only [ha, ↓reduceIte] at h; exact ⟨ha, h⟩
  · simp [ha] at h

theorem partsAt'_at (K : RecordKit) {R : Record} {j : ℕ} {e : ENode} (he : R.exprs[j]? = some e) :
    Record.partsAt' Cat leg cands K R j = nodePartsWith Cat R.program leg K (R.exprLegs K) (Record.gapPlan Cat K R)
      (rotMapDisc' Cat R.program leg cands K (R.exprLegs K))
      (fun i => if i < j then Record.partsAt' Cat leg cands K R i else ⟨none, none, none⟩) j e := by
  rw [partsAt'_eq Cat leg cands K R j (lt_of_getElem?_some he), getElem_of_getElem?_some he]

variable {Cat leg cands}

/-- **The letters that a rotation moves are those of nodes of the program**, for the family with seams: the map of the
form has a disc and so is no transport. -/
theorem rotMap_cut_nodes' {K : RecordKit} {R : Record} (hT : R.WellTyped K) (hlin : R.ExprsLinear)
    (hs : ExprsTgtShape R.exprs) {j : ℕ} {Δ : Disc Letter (Piece P)}
    (hΔ : (Record.partsAt' Cat leg cands K R j).disc = some Δ)
    {lJ : List Item × List Item} (hl : R.exprLegs K j = some lJ) {k : ℕ} {cJ : List Item × List Item}
    (hc : splitItems R.program k lJ.2 = some cJ) : cJ.1.all (itemIsNode R.program) = true := by
  have hj := Record.lt_of_partsAt'_disc Cat leg cands K R hΔ
  have hnt : ∀ e, R.exprs[j]? = some e → e.isTransport = false := by
    intro e he
    cases e with
    | transport p w inv =>
        have hpa := partsAt'_at Cat leg cands K he
        rw [hpa] at hΔ; simp [nodePartsWith, nodeParts] at hΔ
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

end SymPlGH.Paper.Section14Composite
