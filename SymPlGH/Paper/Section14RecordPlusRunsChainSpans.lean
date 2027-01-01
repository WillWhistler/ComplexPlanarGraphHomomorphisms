module

public import SymPlGH.Paper.Section14RecordPlusRunsChain

/-!
# The boundaries of the composites as spans of ports (Lemma 14.40, (R3))

The letters at the boundaries of the composites of an expression (`runSrc`, `runTgt`, `compPairs`) are listed span by
span: a span is a run of consecutive letters of one leaf, read forwards or backwards (`Span`, `spanSrc`, `spanTgt`,
`compPairsS`). The places of a letter in a list of spans are read off without listing the letters (`posIn`). A step
of a chain between two blocks is found by testing a few letters (`bandAt`, `crossAt`, `stepData`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **A span**: the leaf, its first letter, its length, and `true` when read backwards. -/
abbrev Span := ℕ × ℕ × ℕ × Bool

/-- The letters of a span, in order. -/
def Span.letters (sp : Span) : List (ℕ × ℕ) :=
  (List.range sp.2.2.1).map fun i => (sp.1, if sp.2.2.2 then sp.2.1 + sp.2.2.1 - 1 - i else sp.2.1 + i)

/-- The letters of a list of spans. -/
def spansLetters (l : List Span) : List (ℕ × ℕ) := l.flatMap Span.letters

section Spans

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The spans of the source of an expression** whose first leaf is `o` (as `runSrc`). -/
def spanSrc : CExpr S → ℕ → List Span
  | .occ k, o => [(o, 0, (S.input k).length, false)]
  | .read _, o => [(o, 0, 1, false)]
  | .select ls, o => [(o, 0, ls.length, false)]
  | .table _ s _, o => [(o, 0, (portWordAt ws s).length, false)]
  | .identity w, o => [(o, 0, (portWordAt ws w).length, false)]
  | .cup _, _ => []
  | .cap w, o => [(o, 0, (portWordAt ws w).length, true), (o, 0, (portWordAt ws w).length, false)]
  | .comp f _, o => spanSrc f o
  | .tensor f g, o => spanSrc f o ++ spanSrc g (o + leafCount f)

/-- **The spans of the target of an expression** whose first leaf is `o` (as `runTgt`). -/
def spanTgt : CExpr S → ℕ → List Span
  | .occ k, o => [(o, (S.input k).length, (S.output k).length, false)]
  | .read _, o => [(o, 1, 1, false)]
  | .select ls, o => [(o, ls.length, ls.length, false)]
  | .table _ s t, o => [(o, (portWordAt ws s).length, (portWordAt ws t).length, false)]
  | .identity w, o => [(o, 0, (portWordAt ws w).length, false)]
  | .cup w, o => [(o, 0, (portWordAt ws w).length, false), (o, 0, (portWordAt ws w).length, true)]
  | .cap _, _ => []
  | .comp f g, o => spanTgt g (o + leafCount f)
  | .tensor f g, o => spanTgt f o ++ spanTgt g (o + leafCount f)

/-- **The composites of an expression with their boundaries as spans** (as `compPairs`). -/
def compPairsS : CExpr S → ℕ → List (List Span × List Span)
  | .comp f g, o => (spanTgt ws f o, spanSrc ws g (o + leafCount f)) ::
      (compPairsS f o ++ compPairsS g (o + leafCount f))
  | .tensor f g, o => compPairsS f o ++ compPairsS g (o + leafCount f)
  | _, _ => []

end Spans

/-! ## The places of a letter -/

/-- **The places of the letter `x` in a list of spans.** -/
def posIn : List Span → ℕ × ℕ → List ℕ
  | [], _ => []
  | sp :: l, x =>
      (if sp.1 = x.1 ∧ sp.2.1 ≤ x.2 ∧ x.2 < sp.2.1 + sp.2.2.1 then
        [if sp.2.2.2 then sp.2.1 + sp.2.2.1 - 1 - x.2 else x.2 - sp.2.1] else []) ++
      (posIn l x).map (· + sp.2.2.1)

/-! ## The steps of a chain, by a few letters -/

/-- **A band at one composite** between the boundaries `Ts` (target of the first arm) and `Ss` (source of the second):
the letters `x p` and `y p` stand at one place for `p < min 5 L`; the place of the letter `0`. -/
def bandAt (Ts Ss : List Span) (L : ℕ) (x y : ℕ → ℕ × ℕ) : Option ℕ :=
  if (List.range (min 5 L)).all fun p => (posIn Ts (x p)).any fun k => decide (k ∈ posIn Ss (y p)) then
    (posIn Ts (x 0)).find? fun k => decide (k ∈ posIn Ss (y 0))
  else none

/-- **The continuation test of a crossing** at the leaf `o`, of source port `s` and target port `t`: the target letter
`x p` continues the source letter `y p`, for `p < min 2 L`. -/
def crossAt (ws : WordProgram) (o : ℕ) (s t : ℕ × Bool) (L : ℕ) (x y : ℕ → ℕ × ℕ) : Bool :=
  (List.range (min 2 L)).all fun p =>
    decide ((x p).1 = o ∧ (portWordAt ws s).length ≤ (x p).2 ∧
      (x p).2 - (portWordAt ws s).length < (portWordAt ws t).length ∧
      y p = (o, tableCont ws s (portWordAt ws s).length ((x p).2 - (portWordAt ws s).length)))

/-- **The witness of a step of a chain**: a band at the composite `i` (in the order of `compPairs`) where the letter
`0` stands at the place `k`, or the two sides of the crossing at the leaf `leaf`; `fwd` when the step goes from the
first block to the second. -/
inductive StepData
  | band (i k : ℕ) (fwd : Bool)
  | cross (leaf : ℕ) (fwd : Bool)
  deriving DecidableEq

/-- **A step between the blocks `B` and `B'` of the node `Q`**, in one direction or the other, found by testing a few
letters: first the crossing at their common leaf, then the bands at the composites. -/
def stepData {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (c : CExpr S) (Q : ℕ) (B B' : OccBlock) :
    Option StepData :=
  let L := (ws.word Q).length
  let cross : Option StepData :=
    if B.leaf = B'.leaf then
      match ((leavesFrom c 0).find? fun e => e.1 == B.leaf).map Prod.snd with
      | some (.table _ s t) =>
          if B.port = 0 ∧ B'.port = (portWordAt ws s).length ∧
              crossAt ws B.leaf s t L (blockLetter ws Q B') (blockLetter ws Q B) then some (.cross B.leaf true)
          else if B'.port = 0 ∧ B.port = (portWordAt ws s).length ∧
              crossAt ws B.leaf s t L (blockLetter ws Q B) (blockLetter ws Q B') then some (.cross B.leaf false)
          else none
      | _ => none
    else none
  let bands : List StepData := ((compPairsS ws c 0).zipIdx).filterMap fun pr =>
    match bandAt pr.1.1 pr.1.2 L (blockLetter ws Q B) (blockLetter ws Q B') with
    | some k => some (.band pr.2 k true)
    | none => (bandAt pr.1.1 pr.1.2 L (blockLetter ws Q B') (blockLetter ws Q B)).map fun k => .band pr.2 k false
  match cross with
  | some d => some d
  | none => bands.head?

end SymPlGH.Paper.Section14Record
