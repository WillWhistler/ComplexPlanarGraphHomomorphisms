module

public import SymPlGH.Even.Direct.OwnerStartLive

/-!
# The facts of a route owner its starts use

See Section 14.

The facts of an owner recipe of the route the strands of its carried variables and of its leaving output letters use
(`OwnerStartFacts`): its letters one per segment, its tables of the route, the directions of its segments those of its
labelling, its labelling starting its strands at their chosen ends, its free output ends off the rails read, its tables
realizing their joins, its coupons giving their output letters their origins, its cuts the cuts of its circles, and its
inputs anchored. Every carried variable then reaches an output letter or a start variable (`OwnerStartFacts.vars`),
and every leaving output letter off the rails an entering output letter or a start variable
(`OwnerStartFacts.leaving`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Facts

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (P : DecoProgram)
  (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (ws0 : WordProgram) (listOne : ℕ → Bool) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
  (chartL : ℕ → Bool) (lab : ℕ → List LabelSeg)

/-- **The facts of an owner recipe of the route its starts use** (for Lemma 14.24): the
recipe reads each address once and its occurrences the empty word, it is typed by segments with its atoms holding and
the empty source; its readers have the facts of the route; its node tables flag the fresh outputs and the read inputs
of the route and agree with `listOne`; its coupons have as many output origins as output letters; the direction of
the segment of every letter is that of its labelling `lab`; a free output of a table of list `1` is the new current of
a transport or lies on the rails; its transports are of list `1`; its labelling starts its strands at their chosen
ends and types it from the empty source, its tables continuing every letter once and continuing their letters; the
rails are closed under the dual; its tables realize their joins of the letters off the rails, its coupons give the
output letters off the rails their origins, its cuts are the cuts of its circles at caps reading two slots per letter,
its output letters are those of its target, and its inputs are anchored. -/
structure OwnerStartFacts (r : Recipe) : Prop where
  nodup : r.addresses.Nodup
  occEmpty : OccInputsEmpty NT ws ra r
  words : WordsOK NT ws ra cutsAt segs P X carries r
  atoms : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r 0 0 []
  src : r.segSrc segs ra = []
  readers : ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL r
  fresh : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL
  inFlags : NT.inFlags = routeInFlags transportLabel
  listOneEq : ∀ c ∈ recipeTriples r, listOne c.1 = NT.listOne c.1
  outLen : ∀ c ∈ recipeTriples r, ∀ vb tb, (outOrigins X ws letterCup tabOrig
    (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length
  dir : ∀ a ∈ r.addresses, ∀ i < (ws0.word a).length,
    ((segs (ra a)).getD i (0, false, false, 0)).2.2.1 = (Expr.labOf lab (a, i)).2.2
  freeOut : ∀ c ∈ recipeTriples r, listOne c.1 = true → ∀ j < (ws0.word c.2.2).length,
    Expr.joinPartner ws0 listOne (letterSrcAt transportLabel coreOf) (.coupon c.1 c.2.1 c.2.2) ((c.2.2, j), false) =
      none → (c.1 = transportLabel ∧ j = 0) ∨ rail (Expr.letterOf ws0 (c.2.2, j)) = true
  tlOne : ∀ c ∈ recipeTriples r, c.1 = transportLabel → listOne c.1 = true
  starts : Expr.OutStarts ws0 listOne (letterSrcAt transportLabel coreOf) lab r
  srcEnds : Expr.srcEnds ws0 r = []
  once : r.TablesOnce ws0 listOne (letterSrcAt transportLabel coreOf)
  cont : Expr.TablesContinue ws0 listOne (letterSrcAt transportLabel coreOf) r
  typed : r.Typed ws0
  labTyped : r.LabelTyped lab ws0 listOne (letterSrcAt transportLabel coreOf)
  railDual : ∀ a, rail (dualLetter a) = rail a
  joins : ∀ free, TablesJoin NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne
    (letterSrcAt transportLabel coreOf) (fun y => rail (Expr.letterOf ws0 y) = false) r
  outs : ∀ c ∈ recipeTriples r, ∀ x : ℕ × ℕ, x.1 = c.2.2 → x.2 < (ws0.word x.1).length →
    rail (Expr.letterOf ws0 x) = false → ∀ k < letLen ws ra segs x, ∀ vb tb,
      CouponOutOK NT ws ra segs X letterCup tabOrig ws0 listOne (letterSrcAt transportLabel coreOf) c x k vb tb
  cuts : ∀ w ∈ Expr.capAddrs r, ∀ c ∈ cutsAt w,
    (w, c.1) ∈ Expr.circleCutsOf ws0 listOne (letterSrcAt transportLabel coreOf) rail r
  capTurns : ∀ x ∈ Expr.capLetters ws0 rail r,
    nTurns X ws letterCup (.cap (ra x.1, false)) = (ws.word (ra x.1)).length + (ws.word (ra x.1)).length
  outLetters : (outLettersC X ws (recipeC NT ws ra cutsAt r)).length = (Expr.tgtPos ws0 r).length
  anchored : Expr.InputsAnchored ws0 listOne (letterSrcAt transportLabel coreOf) rail transportLabel lab r

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws in
/-- **Every carried variable of a route owner reaches an output letter or a start variable** (Lemma 14.34), from the
facts of the owner. -/
theorem OwnerStartFacts.vars {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0 listOne
      transportLabel coreOf chartL lab r) :
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P r 0 0 [], ∃ a,
      ((∃ K, K < (Expr.tgtPos ws0 r).length ∧ a = .inr K) ∨
        ∃ e' ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [],
          recipeStartF NT ws ra cutsAt segs r 0 e'.2.2 = true ∧ a = .inl (.var e'.2.2)) ∧
      Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps
        ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) (recipeC NT ws ra cutsAt r))
        (.inl (.var e.2.2)) a :=
  carried_conn NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0 listOne
    transportLabel coreOf chartL lab hws F.nodup F.occEmpty F.words F.atoms F.src F.readers F.fresh F.inFlags
    F.listOneEq F.outLen F.dir
    (fun _ he hpos hoff hout => Expr.outEnd_reader F.nodup F.freeOut he hpos hoff hout)
    (fun e he => (Expr.argEnd_iff_transportArg F.tlOne e).mpr he)
    (fun e he => (Expr.argEnd_iff_transportArg F.tlOne e).mp he)
    F.starts F.srcEnds F.once F.cont F.typed F.labTyped F.railDual F.joins F.outs F.cuts F.capTurns F.outLetters

include hws in
/-- **Every leaving output letter of a route owner off the rails reaches an entering output letter or a start
variable** (for Lemma 14.24), from the facts of the owner. -/
theorem OwnerStartFacts.leaving {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0 listOne
      transportLabel coreOf chartL lab r)
    {K : ℕ} {x : ℕ × ℕ} {b : Bool} (hK : (Expr.tgtPos ws0 r)[K]? = some (x, b))
    (hoff : rail (Expr.letterOf ws0 x) = false) (hleave : Expr.endOut lab (x, !b) = true) :
    ∃ a, ((∃ K' x' b', (Expr.tgtPos ws0 r)[K']? = some (x', b') ∧ Expr.endOut lab (x', !b') = false ∧
        a = .inr K') ∨
        ∃ e' ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [],
          recipeStartF NT ws ra cutsAt segs r 0 e'.2.2 = true ∧ a = .inl (.var e'.2.2)) ∧
      Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps
        ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) (recipeC NT ws ra cutsAt r))
        (.inr K) a :=
  leaving_conn NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0 listOne
    transportLabel coreOf chartL lab hws F.nodup F.occEmpty F.words F.atoms F.src F.readers F.fresh F.inFlags
    F.listOneEq F.outLen F.dir F.anchored F.once F.cont F.typed F.labTyped F.railDual F.joins F.outs F.cuts F.capTurns
    F.outLetters hK hoff hleave

/-- The facts of an owner give it one read of each address and the empty source. -/
example {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0 listOne
      transportLabel coreOf chartL lab r) : r.addresses.Nodup ∧ r.segSrc segs ra = [] := ⟨F.nodup, F.src⟩

end Facts

end SymPlGH.Record.Direct
