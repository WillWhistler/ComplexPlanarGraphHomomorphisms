module

public import SymPlGH.Even.Direct.Route.RouteLiftTables
public import SymPlGH.Even.Direct.Route.RouteIslandRepL
public import SymPlGH.Even.Direct.Route.RouteIslandLeafWords
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkRoute
public import SymPlGH.Even.Direct.TD.TDWalkLeaves

/-!
# Two expansions with tables agreeing on a node read it alike

Lemmas 14.34 and 14.37: two expansions over the datum with unread rail caps that differ only in
their tables, the tables agreeing at the words of the table nodes of an expression, give the expression the same turn
coordinates at its nodes (`turnCoords_congr_tables`), the same coordinates of the labels fixed at the word nodes
(`wordCoords_congr_tables`), the same fitting oracles (`oracleFits_congr_tables`) and the same facts of an island core
(`coreFactsL_congr_tables`). A property of the table nodes of an expression holds at the table nodes of every node
the walk reaches from it (`tablesAll_of_routeWalkNode`). A block read by the programs of the readers is no word node
(`not_isWordNode_of_readerBlock`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Reach

variable {n : ℕ} {S : CouponSignature n} {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **A property of the table nodes of an expression holds at the table nodes of every node the walk reaches.** -/
theorem tablesAll_of_routeWalkNode {P : ℕ → ℕ × Bool → ℕ × Bool → Prop} {c g : CExpr S}
    (hg : RouteWalkNode carries island c g) (hc : c.TablesAll P) : g.TablesAll P := by
  induction hg with
  | root => exact hc
  | compL _ _ ih => exact ih.1
  | compR _ _ ih => exact ih.2
  | tensorL _ ih => exact ih.1
  | tensorR _ ih => exact ih.2

/-- **A block read by the programs of the readers is no word node.** -/
theorem not_isWordNode_of_readerBlock {c : CExpr S} (hb : IsReaderBlock carries island c) : ¬ IsWordNode c := by
  intro hw
  cases c <;> first | exact hw | exact hb

end Reach

section Congr

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
  (hd : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail : Letter → Bool)
  (table table' : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)])

/-- **The turn coordinates of a node agree** over two expansions whose tables agree at the words of its table nodes. -/
theorem turnCoords_congr_tables :
    ∀ c : CExpr R.signature,
      c.TablesAll (fun l s t => table' l (portWordAt ws s) (portWordAt ws t) =
        table l (portWordAt ws s) (portWordAt ws t)) →
      turnCoords (datumExpansionAt lo hd rail table') letterCup ws c =
        turnCoords (datumExpansionAt lo hd rail table) letterCup ws c
  | .table l s t, h => by
      have h' : table' l (portWordAt ws s) (portWordAt ws t) = table l (portWordAt ws s) (portWordAt ws t) := h
      simp only [turnCoords]
      dsimp only [datumExpansionAt]
      rw [h']
      cases table l (portWordAt ws s) (portWordAt ws t) <;> rfl
  | .cap _, _ => by simp only [turnCoords, datumExpansionAt]
  | .comp _ _, _ => rfl
  | .tensor _ _, _ => rfl
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .select _, _ => rfl

/-- **The coordinates of the labels fixed at the word nodes agree** over two expansions whose tables agree at the words
of the table nodes. -/
theorem wordCoords_congr_tables :
    ∀ c : CExpr R.signature,
      c.TablesAll (fun l s t => table' l (portWordAt ws s) (portWordAt ws t) =
        table l (portWordAt ws s) (portWordAt ws t)) →
      wordCoords ws (datumExpansionAt lo hd rail table') (turnCoords (datumExpansionAt lo hd rail table') letterCup ws)
          c =
        wordCoords ws (datumExpansionAt lo hd rail table)
          (turnCoords (datumExpansionAt lo hd rail table) letterCup ws) c
  | .table l s t, h => turnCoords_congr_tables lo hd rail table table' ws letterCup (.table l s t) h
  | .comp f g, h => by
      simp only [wordCoords, arityC, wordCoords_congr_tables f h.1, wordCoords_congr_tables g h.2,
        expandVars_congr_tables lo hd rail table table' ws f h.1]
  | .tensor f g, h => by
      simp only [wordCoords, arityC, wordCoords_congr_tables f h.1, wordCoords_congr_tables g h.2,
        expandVars_congr_tables lo hd rail table table' ws f h.1]
  | .identity q, h => turnCoords_congr_tables lo hd rail table table' ws letterCup (.identity q) h
  | .cup q, h => turnCoords_congr_tables lo hd rail table table' ws letterCup (.cup q) h
  | .cap q, h => turnCoords_congr_tables lo hd rail table table' ws letterCup (.cap q) h
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl

/-- **An oracle fitting a node over one expansion fits it over the other** when the tables agree at the words of its
table nodes. -/
theorem oracleFits_congr_tables {R' : RecordDatum L} (A : SelAlg R') (O : ℕ → A.Sel)
    (Q : CExpr R.signature → A.Sel → Prop) :
    ∀ (c : CExpr R.signature) (off : ℕ),
      c.TablesAll (fun l s t => table' l (portWordAt ws s) (portWordAt ws t) =
        table l (portWordAt ws s) (portWordAt ws t)) →
      (OracleFits (turnCoords (datumExpansionAt lo hd rail table') letterCup ws) A O Q c off ↔
        OracleFits (turnCoords (datumExpansionAt lo hd rail table) letterCup ws) A O Q c off)
  | .table l s t, off, h => by
      simp only [OracleFits, turnCoords_congr_tables lo hd rail table table' ws letterCup (.table l s t) h]
  | .comp f g, off, h => and_congr (oracleFits_congr_tables A O Q f off h.1) (oracleFits_congr_tables A O Q g _ h.2)
  | .tensor f g, off, h => and_congr (oracleFits_congr_tables A O Q f off h.1) (oracleFits_congr_tables A O Q g _ h.2)
  | .identity q, off, h => by
      simp only [OracleFits, turnCoords_congr_tables lo hd rail table table' ws letterCup (.identity q) h]
  | .cup q, off, h => by
      simp only [OracleFits, turnCoords_congr_tables lo hd rail table table' ws letterCup (.cup q) h]
  | .cap q, off, h => by
      simp only [OracleFits, turnCoords_congr_tables lo hd rail table table' ws letterCup (.cap q) h]
  | .occ _, _, _ => Iff.rfl
  | .read _, _, _ => Iff.rfl
  | .select _, _, _ => Iff.rfl

/-- **The facts of an island core pass to an expansion with tables agreeing at the words of its table nodes.** -/
theorem coreFactsL_congr_tables (isIslandC : CExpr R.signature → Bool) (closeL localL stripL leafL : ℕ → Bool)
    (c : CExpr R.signature)
    (h : c.TablesAll (fun l s t => table' l (portWordAt ws s) (portWordAt ws t) =
      table l (portWordAt ws s) (portWordAt ws t)))
    (hcf : CoreFactsL (datumExpansionAt lo hd rail table) ws isIslandC closeL localL stripL leafL c) :
    CoreFactsL (datumExpansionAt lo hd rail table') ws isIslandC closeL localL stripL leafL c := by
  intro hi
  obtain ⟨h₁, h₂, h₃⟩ := hcf hi
  refine ⟨fun {E ps} hE => h₁ (E := E) (ps := ps) ?_, h₂, h₃⟩
  rwa [expandVars_congr_tables lo hd rail table table' ws c h] at hE

end Congr

end SymPlGH.Record.Direct
