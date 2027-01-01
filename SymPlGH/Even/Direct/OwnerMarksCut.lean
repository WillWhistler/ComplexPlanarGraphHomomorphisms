module

public import SymPlGH.Even.Direct.NodeMarks
public import SymPlGH.Even.Direct.Route.RouteDeco

/-!
# The starts of the owners with cut circles

Lemma 14.34 (every strand of the expansion has a chosen start, at an end or at a cut of a circle, with a variable
x_tau; a transport
`β_(X,M) : XM → NX` has a separate position at each of `M, N`. The two strands terminate there), Lemmas 14.34 and 14.36.

A strand starts at the end its segments leave: the direction bit of a segment is `true` when the strands of its letters
travel in the reading direction of the word holding it, so an output segment of a coupon leaves the coupon when its bit
is `true`, and an input segment when its bit is `false`. The start variables of an owner recipe whose circles are cut
(`recipeStartF`) are the readers placed at those ends: at an occurrence the reader of an output letter whose segment
leaves it (at a decoder, but the leg); at a table the reader of an input segment its node tables read (the current of a
transport) leaving it (`inStartAt`) and the reader of a fresh output segment leaving it (`freshStartAt`); at a cap the
readers of its cuts, one per cut. The starts of an owner with cuts (`ownerMarksF`) are its carried positions but the
returns whose variables are start variables, with the labels of their decorated letters, then its reads; the starts of
the nodes of a state (`nodeMarksOfF`) are those of `nodeMarksOf` at the coupon nodes and these at the owners. Every
start of a node is a variable (`nodeMarksOfF_turns`).

The labels read at the nodes of a state are covered by starts (`LabelsCovered`) when the label of the decorated letter
of every carried position of every node is the label of a start of some node: the formal statement of the chosen starts
of Lemma 14.34. At the route it is `LabelsCoveredRoute`, at the decorated replay of the respelled terminal state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Starts

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **The direction bit of the segment holding a letter** of a list of segments, their letters those of the words of the
program at their addresses. -/
def segDirAt (l : List (ℕ × Bool × Bool × ℕ)) (k : ℕ) : Bool :=
  (l.flatMap fun σ => List.replicate (ws.word σ.1).length σ.2.2.1).getD k false

/-- **The read input segment `i` of a table leaves it** (Lemma 14.34: the current of a transport has its own position):
the `i`-th input segment of the table `l` between the words at `s` and `t` read by the node tables has the direction
bit `false`. -/
def inStartAt (l s t i : ℕ) : Bool :=
  match ((List.range (segs s).length).filter (segInFresh NT segs l s t))[i]? with
  | some j => !((segs s).getD j (0, false, false, 0)).2.2.1
  | none => false

/-- **The fresh output segment `i` of a table leaves it** (for Lemma 14.24): the `i`-th output segment of the table `l`
between the words at `s` and `t` read by the node tables at its start has the direction bit `true`. -/
def freshStartAt (l s t i : ℕ) : Bool :=
  match ((List.range (segs t).length).filter (segFresh NT segs l s t))[i]? with
  | some j => ((segs t).getD j (0, false, false, 0)).2.2.1
  | none => false

/-- **The start variables of a recipe with cut circles** (for Lemma 14.24) at the variable offset `offV`: at an
occurrence the reader of an output letter whose segment leaves it (at a decoder, but the leg); at a table the reader of
a read input segment leaving it, then the reader of a fresh output segment leaving it; at a cap the readers of its
cuts. -/
def recipeStartF : SymPlGH.Record.Direct.Expr → ℕ → ℕ → Bool
  | .coupon l s t, offV, v =>
      if NT.listOne l then
        (decide (offV ≤ v ∧ v < offV + inVars NT ws l (ra s) (ra t)) &&
            inStartAt NT segs l (ra s) (ra t) (v - offV)) ||
          (decide (offV + inVars NT ws l (ra s) (ra t) ≤ v ∧ v < offV + nVars (couponExpr NT ws l (ra s) (ra t))) &&
            freshStartAt NT segs l (ra s) (ra t) (v - (offV + inVars NT ws l (ra s) (ra t))))
      else match NT.occOf l (ws.word (ra s)) (ws.word (ra t)) with
        | some k => decide (offV + (R.signature.input k).length + 1 ≤ v ∧
            v < offV + nVars (couponExpr NT ws l (ra s) (ra t))) &&
            segDirAt ws (segs (ra t)) (v - (offV + (R.signature.input k).length + 1))
        | none => false
  | .identity _, _, _ => false
  | .cup _, _, _ => false
  | .cap w, offV, v => decide (offV ≤ v ∧ v < offV + (cutsAt w).length)
  | .comp f g, offV, v => recipeStartF f offV v || recipeStartF g (offV + nVars (recipeC NT ws ra cutsAt f)) v
  | .tensor f g, offV, v => recipeStartF f offV v || recipeStartF g (offV + nVars (recipeC NT ws ra cutsAt f)) v

end Starts

section Marks

variable {K : Type} [Field K] [StarRing K]
  (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm)

/-- **The starts of an owner with cut circles** (Lemma 14.34): its carried positions but the returns whose
variables are start variables of its recipe with the cuts, with the labels of their decorated letters, then the read
variables of its strand starts. -/
def ownerMarksF (p : MacroState) (v : MacroVertex) (recipe : SymPlGH.Record.Direct.Expr) : StartMarks :=
  (startMarks (compressDeco progOf addrOf p)
    (passCarriedR NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p)
      (cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v)
      (cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v)
      (compressDeco progOf addrOf p) recipe 0 0 [])
    (recipeStartF NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p) recipe 0) ++
    readsMarks (compressDeco progOf addrOf p) (readEnd (compressDeco progOf addrOf p)) v.2
      (nVars (recipeC NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) recipe))
      (startPieces progOf addrOf p), [])

/-- **The starts of the nodes of a state with cut circles**: those of `nodeMarksOf` at a coupon node, those of
`ownerMarksF` at an owner. -/
def nodeMarksOfF (p : MacroState) (v : MacroVertex) : StartMarks :=
  match v.1 with
  | .inl _ => nodeMarksOf NT T progOf addrOf raOf segsAt memOf p v
  | .inr recipe => ownerMarksF NT progOf addrOf raOf cutsAtOf segsAt memOf p v recipe

/-- **No node starts a strand at a turn slot** (Lemma 14.34): every start of a node is a variable. -/
theorem nodeMarksOfF_turns (p : MacroState) (v : MacroVertex) :
    (nodeMarksOfF NT T progOf addrOf raOf cutsAtOf segsAt memOf p v).2 = [] := by
  unfold nodeMarksOfF
  split
  · unfold nodeMarksOf
    split
    · split_ifs <;> rfl
    · rfl
  · rfl

end Marks

/-- **The labels read at the nodes of a state are covered by starts** (Lemma 14.34: every strand has a chosen start with
a variable): the label of the decorated letter of every carried position of every node is the label of a start of some
node. -/
def LabelsCovered (P : DecoProgram) (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    (nodeMarks : MacroState → MacroVertex → StartMarks) (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ e ∈ nodeCarried p v, ∀ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
    ∃ v' ∈ p.1.2.2, ∃ s ∈ (nodeMarks p v').1, s.1 = t'.2.1

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The labels read at the respelled terminal states of the route are covered by starts** (Lemma 14.34): at every
terminal state of the route, typed, its probes within its program, with its owner labels and label components, the
nodes of the respelled state, with the members and the carried positions of the decorated replay of the route, have
every label they read covered by the starts of `nodeMarksOfF`. -/
def LabelsCoveredRoute : Prop :=
  ∀ p : MacroState, TerminalState (routeTable X (routeTyping X)) p →
    (∀ q ∈ p.probes, q.Within p.1.1.length) →
    p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X) →
    OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p →
    LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p →
    LabelsCovered ((routeDeco X p).prog (respellState p))
      (nodeCarriedOf ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        ((routeDeco X p).resetFlags (routeTableSide X).NT))
      (nodeMarksOfF (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (routeDeco X p).memOf)
      (respellState p)

end Route

end SymPlGH.Record.Direct
