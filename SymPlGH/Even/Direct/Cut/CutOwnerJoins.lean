module

public import SymPlGH.Even.Direct.Cut.CutPiecesB1
public import SymPlGH.Even.Direct.Cut.CutFactorWords
public import SymPlGH.Even.Direct.Cut.CutCoordsC
public import SymPlGH.Even.Direct.RetainedAtProgram

/-!
# The codes of the pieces of the joins of an owner from numbers

Lemma 14.23 (the positions are never expanded). The code of a piece of the joins of an owner is read
off the numbers of the piece: the ends at its first number and at the image of that number are the letters off the
rails with those numbers in the context of the recipe (`endAtC`, `endAtC_eq`), the code toggles when their end bits
differ and multiplies by the factor between their two words at the variables of the owner (`ownerCodeC`). So the pieces
of the joins of an owner are their local pieces placed at the block of the owner with these codes (`ownerJoinC`,
`ownerJoinAt_eq`), the numbers of variables and the top labels of the leaves read off a table agreeing with the
expressions of the leaves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.JoinProg (retainedAtC retainedAtC_eq)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-- **The end at a number of the context of a recipe**: the letter off the rails with that number, of kind `true` in
the second half. -/
def endAtC (c : JCtx) (y : ℕ) : (ℕ × ℕ) × Bool :=
  if y < c.nret then (retainedAtC c y, false) else (retainedAtC c (y - c.nret), true)

/-- The end at a coordinate of the owner context is the end at that coordinate of the recipe. -/
theorem endAtC_eq {ws : WordProgram} {rail : Letter → Bool} (hrail : ∀ a, rail (dualLetter a) = rail a) (r : Recipe)
    {y : ℕ} (hy : y < 2 * (Expr.retained ws rail r).length) : endAtC (ctxOf rail ws r) y = Expr.endAt ws rail r y := by
  unfold endAtC Expr.endAt
  rw [ctx_nret (r0 := r) hrail, retainedAtC_eq hrail, retainedAtC_eq hrail]
  unfold Expr.retainedAt
  by_cases h : y < (Expr.retained ws rail r).length
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega)]

/-- The image of the first number of a piece. -/
def firstImg (q : Piece) : ℕ := q.2.1 + if q.2.2.2 then q.2.2.1 - 1 else 0

/-- A piece of positive length starts with its first image. -/
theorem pieceAt_first {q : Piece} (h : 0 < q.2.2.1) : pieceAt q.1 q = some (firstImg q) := by
  unfold pieceAt firstImg
  rw [ite_eq_left ⟨le_rfl, by omega⟩, Nat.sub_self]
  cases q.2.2.2 <;> rfl

/-- **The code of a piece of the joins of an owner from its numbers**: toggled when the end bits of its first end and
of the partner differ, the factor between their words at the variables of the owner. -/
def ownerCodeC (lt : List (ℕ × (ℕ × AccTerm))) (vo : ℕ) (c : JCtx) (r : Recipe) (q : Piece) : CutCode :=
  .act ((endAtC c q.1).2 == (endAtC c (firstImg q)).2)
    (AccTerm.shift vo (joinFactorW (nVL (leafL lt)) (rtL (leafL lt)) r (endAtC c q.1).1.1
      (endAtC c (firstImg q)).1.1))

/-- **The pieces of the joins of an owner from numbers**: the local pieces at the block of the owner. -/
def ownerJoinC (lt : List (ℕ × (ℕ × AccTerm))) (vo off N : ℕ) (c : JCtx) (r : Recipe) (ps : List (CPiece Unit)) :
    List (CPiece CutCode) :=
  ps.map fun q => ((off + q.1.1, N + off + q.1.2.1, q.1.2.2.1, q.1.2.2.2), ownerCodeC lt vo c r q.1)

section State

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {T : ReplayTable K} {Dd : ReplayDeco}
  {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState} {TP : TablePieces listOne tsrc}

/-- **The pieces of the joins of an owner are its local pieces at its block with the codes from the numbers**, the
data of the leaves read off a table agreeing with their expressions. -/
theorem ownerJoinAt_eq (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) (hT : r.TablesOnce p.1.1 listOne tsrc)
    (hrp : Expr.RailPres p.1.1 listOne tsrc rail r)
    (hseg : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    {lt : List (ℕ × (ℕ × AccTerm))}
    (hleaf : ∀ e ∈ leavesOf r, leafL lt e =
      (nVC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) e, rtC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) e)) :
    ownerJoinAt X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP v r =
      ownerJoinC lt (varOffset X NT T Dd hpos transportLabel coreOf rail p v) (voffC rail p v) (totalC rail p)
        (ctxOf rail p.1.1 r) r (ownerJoinLocal rail listOne tsrc p TP r) := by
  have hrn := nodup_addresses hnd hv hr
  set n := (Expr.retained p.1.1 rail r).length with hn
  have h0 := pieceSet_joinPieces (ws := p.1.1) (rail := rail) TP hrn hT hrp
  obtain ⟨h1, -⟩ := pieceSet_refineAll (Expr.endBounds p.1.1 rail r) h0
  unfold ownerJoinAt ownerJoinC
  refine List.map_congr_left fun q hq => ?_
  rw [vertexOff_eq hrail hpr hv.le, endTotal_eq hrail hpr]
  congr 1
  -- the first number of the piece and its image
  have hq0 : 0 < q.1.2.2.1 := h1.pos q hq
  have hx0 : InIv q.1.1 (cdom q) := by simp only [InIv]; omega
  obtain ⟨hc, hsome⟩ := (h1.cover q.1.1).mp ⟨q, hq, hx0⟩
  have hag := h1.agree q hq q.1.1 hx0
  rw [pieceAt_first hq0] at hag
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hsome
  rw [hc', Option.getD_some, Option.some.injEq] at hag
  unfold Expr.partnerOnCoords at hc'
  rw [ite_eq_left hc] at hc'
  obtain ⟨e', he', hce⟩ := Option.map_eq_some_iff.mp hc'
  have hm := (Expr.endAt_spec (ws := p.1.1) (rail := rail) hrn hc).1
  have hpos' := (Expr.joinPartner_mem p.1.1 listOne tsrc r he').2
  have hm' : e'.1 ∈ Expr.retained p.1.1 rail r :=
    Expr.mem_retained.mpr ⟨hpos', by rw [← hrp _ _ he']; exact (Expr.mem_retained.mp hm).2⟩
  have hc'lt : c' < 2 * n := by rw [← hce]; exact Expr.endCoord_lt hm'
  have hea : Expr.endAt p.1.1 rail r c' = e' := by rw [← hce]; exact Expr.endAt_endCoord hm'
  have hy : (Expr.endAt p.1.1 rail r q.1.1).1.1 ∈ r.addresses := addr_of_retained hm
  have hseg' : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length := hseg
  -- the code
  unfold ownerCodeC
  rw [hag, endAtC_eq hrail r hc, endAtC_eq hrail r hc'lt, hea]
  unfold joinCodeAt
  rw [show CEnd.own (Expr.endAt p.1.1 rail r q.1.1).1 (Expr.endAt p.1.1 rail r q.1.1).2 =
      CEnd.own (Expr.endAt p.1.1 rail r q.1.1).1 (Expr.endAt p.1.1 rail r q.1.1).2 from rfl,
    bPartner_own_join hnd hv hr hy he', joinWeight_own_join hnd hv hr hy he',
    joinFactor_eq_W r hrn hseg' he', ← joinFactorW_leaves (leafL lt) NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r hleaf]
  rfl

end State

end CutGraph

end SymPlGH.Record.Direct
