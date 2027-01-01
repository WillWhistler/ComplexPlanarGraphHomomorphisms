module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyBody
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyInputs
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeySimple
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyRotMap
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyFold

/-! The non-key inputs to all the rules of the key printer, on one common input. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram_run inProgram_run)

open SymPlGH.Record.Direct.CompileProg (PB TB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit}
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (W : Program I WordProgram eI programBits) (lens gapP : Program I (List ℕ) eI LNB)
  (legsP : Program I (List (Option (List Item × List Item))) eI LAccB)
  (tabP : Program I (List (TokParts P)) eI (LTB P))


def keyBodyAtP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB :=
  keyBodyP (getDP ((projectSecond NB NB).comp (projectSecond eI _))
    (tabP.comp (projectFirst eI (prodBitEncoding NB NB))) tokNone)

theorem keyBodyAtP_run (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (x : I) (i : ℕ) {E : ENode} (hr : KeyRefs Cat K (recP.run x) leg (tabP.run x) i E)
    (a : ℕ) (ha : a ∈ E.refs) :
    ((keyBodyAtP tabP).run (x,i,a)).length =
      ((Record.envParts Cat K (recP.run x) leg i a).body.map fun bd => bd.items.length).getD 0 := by
  obtain ⟨sa, hs, hsa⟩ := hr a ha
  unfold keyBodyAtP
  refine keyBodyP_run _ _ Cat _ sa _ ?_ hsa
  rw [getDP_run]
  exact hs

variable (KP : K.PlusPrograms) (isWire : Program Letter Bool PB BB)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)

open Classical in
/-- Five steps suffice for every relative offset used in a rule. -/
theorem keyData_of_refs (hW : ∀ a, isWire.run a = decide (∃ w, a = K.wire w))
    (x : I) (i : ℕ) {e : ENode} (he : (recP.run x).exprs[i]? = some e)
    (hi : RunInv K (recP.run x)) (hs : ExprsTgtShape (recP.run x).exprs)
    (hw : W.run x = Cat.plusProgram (recP.run x).program)
    (hl : lens.run x = wordLens (Cat.plusProgram (recP.run x).program))
    (hg : gapP.run x = Record.gapPlan Cat K (recP.run x))
    (hL : ∀ a, (legsP.run x).getD a none = (recP.run x).exprLegs K a)
    (hr : KeyRefs Cat K (recP.run x) (legOf (recP.run x)) (tabP.run x) i e)
    (ho : ∀ p : List Step, p.length ≤ 5 → KOffOK Cat K offP (recP.run x) x i p) :
    KData Cat K (legOf (recP.run x)) recP offP
      (keyBodyAtP tabP) (keyTracesAtP CP recP W lens gapP legsP tabP) (keyRotItemsP recP legsP)
      (keyChoiceAtP CP recP W lens legsP tabP) (keyDetSrcP CP KP recP)
      (keyRotMapP CP isWire legP legOf hleg recP legsP) i x e := by
  cases e with
  | juxt a b | mtensor a b =>
    exact ⟨keyBodyAtP_run recP tabP _ x i hr a (by simp [ENode.refs]), ho _ (by decide), ho _ (by decide)⟩
  | placeCup p a n =>
    exact ⟨keyTracesAtP_run CP recP W lens gapP legsP tabP _ x i hw hl hL he hg hr, ho _ (by decide), ho _ (by decide)⟩
  | rotate a k =>
    exact ⟨keyRotItemsP_run recP legsP x i he (hL _), ho _ (by decide)⟩
  | detached t w => exact keyDetSrcP_run CP KP recP x i he
  | mcomp a b =>
    exact ⟨keyChoiceAtP_run CP recP W lens legsP tabP _ x i hw hl hL he hr, ho _ (by decide), ho _ (by decide)⟩
  | rotMap tR tL j k =>
    exact ⟨keyRotMapP_run CP isWire legP legOf hleg recP legsP hW x i he hL hi.typed hi.exprLinear hs,
      ho _ (by decide)⟩
  | close => exact ho [Step.compL] (by decide)
  | apply => exact ho [Step.compR] (by decide)
  | scalar => exact ho [] (by decide)
  | bend => exact ho [Step.compR, Step.tens_r] (by decide)
  | _ => trivial



end SymPlGH.Paper.Section14Composite
