module

public import SymPlGH.Even.Direct.OwnerStartFacts
public import SymPlGH.Even.Direct.Route.RouteTablesFlow
public import SymPlGH.Even.Direct.Replay.ReplayOracleStripBase
public import SymPlGH.Even.Direct.Replay.ReplayLiveLayout
public import SymPlGH.Even.Direct.Replay.ReplaySegments
public import SymPlGH.Even.Direct.NodeMarks
/-!
# The facts of a live owner of a decorated replay

Section 14 (every strand of the expansion has a chosen start, at an end or at a cut of a circle, with a variable
`x_tau`), Lemma 14.37.

The creators of an owner are read off the decorations of their target segments (`creatorsAt_decoOf`). The facts of an
owner of a decorated replay that its liveness uses (`OwnerLiveFacts`): the facts of its starts, its port segments of
one letter, the segments of its letters with the directions of its labelling, its places off the rails, the unit at the
leaving fresh output segments and the read input segments of its tables, no cut on a rail word nor at a rail letter, and
the variable of every cut linked to the slot of the return of its circle.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The creators of an owner -/

section Owner

variable (NT : NodeTables R.signature) (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm)

/-- **The creators of an owner are read off the decorations of their target segments.** -/
theorem creatorsAt_decoOf (p : MacroState) (v : MacroVertex) (recipe : Recipe) (hrec : v.1 = .inr recipe) :
    CreatorsAt NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p) (memOf p v)
      (cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v)
      (cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v) recipe 0 0 := by
  have hcw : cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v =
      cwAt NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p) (memOf p v) recipe 0 := by
    simp [cwDecoOf, hrec]
  have hcv : cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v =
      cvAt NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p) (memOf p v) recipe 0 := by
    simp [cvDecoOf, hrec]
  rw [hcw, hcv]
  exact creatorsAt_self _ _ _ _ _ _ recipe

end Owner

/-! ## The facts of a live owner -/

section Facts

variable (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (Dd : ReplayDeco) (rail : Letter → Bool)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (ws0 : WordProgram) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (lab : ℕ → List LabelSeg) (σ : ℕ × ℕ → ℕ × Bool × Bool × ℕ)

/-- **The facts of an owner of a decorated replay its liveness uses** (Lemma 14.24): the facts of its starts
(`OwnerStartFacts`) at the labelling `lab`; its port segments of one letter; the segments `σ` of its letters, with the
directions of `lab`; its places off the rails; the leaving fresh output segments of its tables and the read input
segments carrying the unit; no cut on a rail word nor at a rail letter; and the variable of every cut linked off the
cut pairs to the slot of the return of its circle. -/
structure OwnerLiveFacts (p : MacroState) (v : MacroVertex) (recipe : Recipe) : Prop where
  start : OwnerStartFacts NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
    (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
    (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) (Dd.prog p) X letterCup carries
    tabOrig tabSteps tabV rail (fun _ _ _ _ _ _ => True) ws0 NT.listOne transportLabel coreOf chartL lab recipe
  portOne : ∀ s ∈ v.2.flatMap (Dd.portSegs p), (Dd.prog p).len s.1 = 1
  segs : ∀ a ∈ recipe.addresses, Dd.segsAt p (Dd.raOf p a) = (Expr.posWord ws0 a).map σ
  segDir : ∀ x, (σ x).2.2.1 = (Expr.labOf lab x).2.2
  railTgt : ∀ (k : ℕ) (x : ℕ × ℕ) (b : Bool), (Expr.tgtPos ws0 recipe)[k]? = some (x, b) →
    rail (Expr.letterOf ws0 x) = false
  tableUnit : ∀ c ∈ recipeTriples recipe, NT.listOne c.1 = true → ∀ j s,
    (Dd.segsAt p (Dd.raOf p c.2.2))[j]? = some s →
    segFresh NT (Dd.segsAt p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) j = true → s.2.2.1 = true →
      ∀ leaf fr : ℕ → R.Perms, (Dd.memOf p v s).eval leaf fr = 1
  inputUnit : ∀ c ∈ recipeTriples recipe, NT.listOne c.1 = true → ∀ j s,
    (Dd.segsAt p (Dd.raOf p c.2.1))[j]? = some s →
    segInFresh NT (Dd.segsAt p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) j = true → s.2.2.1 = false →
      ∀ leaf fr : ℕ → R.Perms, (Dd.memOf p v s).eval leaf fr = 1
  cutRail : ∀ w, Dd.cutsAt p w ≠ [] → railWord rail (portWordAt (Dd.words p) (Dd.raOf p w, false)) = false
  cutPort : ∀ w ∈ recipe.addresses, ∀ c ∈ Dd.cutsAt p w,
    ∀ x ∈ portWordAt (Dd.words p) (((Dd.segsAt p (Dd.raOf p w)).getD c.1 (0, false, false, 0)).1,
      !((Dd.segsAt p (Dd.raOf p w)).getD c.1 (0, false, false, 0)).2.1), rail x = false
  links : ∀ q ∈ passCuts NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) X letterCup recipe 0 0 0 [],
    Relation.EqvGen (StrandLinkF X (Dd.words p) letterCup carries tabOrig tabSteps
      ((passCuts NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) X letterCup recipe 0 0 0 []).map
        Prod.snd)
      (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) recipe)) (.inl (.var q.1.2.2)) (.inl (.turn q.2))

/-- The facts of a live owner contain the facts of its starts: one read of each address. -/
example {p : MacroState} {v : MacroVertex} {recipe : Recipe}
    (F : OwnerLiveFacts X NT Dd rail letterCup carries tabOrig tabSteps ws0 transportLabel coreOf chartL tabV lab σ p v
      recipe) : recipe.addresses.Nodup := F.start.nodup

end Facts

end SymPlGH.Record.Direct
