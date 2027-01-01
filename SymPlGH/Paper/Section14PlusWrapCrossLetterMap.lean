module

public import SymPlGH.Paper.Section14PlusKeyGateDecode
public import SymPlGH.Paper.Section14PlusKeyGateBuild
public import SymPlGH.Paper.Section14PlusKeyGatePinv
public import SymPlGH.Paper.Section14PlusKeyGateDual
public import SymPlGH.Paper.Section14PlusWrapCrossChoose
public import SymPlGH.Paper.Section14PlusWrapRawEffect
public import SymPlGH.Paper.Section14WrapCrossReadNest
public import SymPlGH.Paper.Section14RecordPlusRunsChainColourBit
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesPlus
public import SymPlGH.Paper.Section14PlusWrapCrossDropKind
public import SymPlGH.Paper.Section14WrapCrossLayerReads

/-!
# Lemma 14.36 at the table of `D⁺`: the map of one letter of a crossing wrap

In the proof of Lemma 14.51 a string wrapping a disc with a port crossed by the string is taken letter by letter from
the outside in; the map `Ω` of a letter is the map of the wrap by that letter alone: the cup of the letter, then each
colour wire of the port passing the letter (Lemma 14.s.crossing), the readers of the letter at the number of its right
end and those of the colour wires replaced. It is a function of finitely many data: the crossings read off the port
(`PlusCrossShp`), the letter, the number of its right end, the lift of the inside, the top label of the wrapped disc and
the state of the fold. The data of a letter read off a tuple and the moves of the state are those of the bands
(`PlusWrapRawR`, `plusWrapReadB`, `plusWrapOuter`, `plusWrapSel`, `plusWrapLetterNextR`).

* `plusKeyGD`: the data of the values of the gates at the lifts of `D⁺`;
* `plusNumJ`, `plusEvalJ`, `plusCrossRC1`: the value of an expression with every reader at one number, the read cup
  of a letter;
* `plusEvalL`: the value of an expression at the labels with the readers read at given numbers;
* `plusCrossRCW`, `plusCrossRKW`, `plusCrossEW`, `plusCrossCupA`, `plusCrossCapA`: the values of the constituents of
  the crossings of a word;
* `plusCrossXRW`, `plusCrossXDW`, `plusCrossSideW`, `plusCrossChiW`, `plusCrossChi1`: the colour and the dual colour
  passing a word, and the crossings of a word, or of one letter, with the colour wires of a port;
* `plusCrossPort`, `plusCrossGate1`: the port of the crossings and the gate of one letter;
* `plusCrossLetterMapTR`: **the map of one letter of a crossing wrap**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Paper.StepsDiscs.GateValue

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦" => routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐒" => (𝐔).withMirrors.signature

/-- **The data of the values of the gates at the lifts of `D⁺`**: the laws, the matrices of the coupons with mirrors,
the twists and their action, the readers of the letters. -/
def plusKeyGD : GateData (𝐓𝐋𝐔) (𝐒) :=
  ⟨plusTD_laws X (routeTyping X) (concExtra X), 𝐦, 𝐀, 𝐚𝐜𝐭, 𝐫𝐝, 𝐡𝐫,
    plusTwist_lawsAct X (routeTyping X) (concExtra X), plus_twistsLettersU X (routeTyping X) (concExtra X)⟩

local notation "𝐂" => plusKeyGD X

/-- The number `j` as a reader of every letter, `0` where it is none. -/
def plusNumJ (j : ℕ) : ℕ → ∀ b, Fin ((𝐂).readers b) := fun _ b =>
  if h : j < (𝐫𝐝) b then ⟨j, h⟩ else ⟨0, plusRD_readerCount_pos X (routeTyping X) (concExtra X) b⟩

/-- **The value of an expression at the lifts with every reader at the number `j`**, when its two words have one
permutation. -/
def plusEvalJ {u v : List (Fin (𝐔).letters)} (e : Expr (𝐒) u v) (j : ℕ) : Option (GateValue (𝐂)) :=
  if hp : wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v then
    some (eval (𝐂) e (labF (𝐂) (plusNumJ X j) e) (labOne_labF (𝐂) _ e) hp)
  else none

/-- **The value of an expression at the lifts at labels with the list `1` at every node and the readers read at
`f`** (the `m`-th reader slot at `f m`), when such labels exist and the two words have one permutation. -/
def plusEvalL {u v : List (Fin (𝐔).letters)} (e : Expr (𝐒) u v) (f : ℕ → ℕ) : Option (GateValue (𝐂)) :=
  if h : (∃ ℓ : Expr.Labels 𝐏 (𝐫𝐝) e, LabOne e ℓ ∧ LayerReads f e ℓ) ∧
      wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v then
    some (eval (𝐂) e h.1.choose h.1.choose_spec.1 h.2)
  else none

/-- The readers of the colour letters. -/
abbrev plusColP : Fin (𝐔).letters → Bool := colF (concreteCat X)

/-- An expression of `D⁺` read with mirrors, the readers of the colour letters replaced. -/
abbrev plusMirDrop {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).signature u v) : Expr (𝐒) u v :=
  (𝐔).toMirrors (readDropK (plusColP X) e)

local notation "𝐂𝐨" s:max => colourAt X (routeTyping X) s false
local notation "𝐂𝐝" s:max => colourAt X (routeTyping X) s true

/-- The read cup of a letter at the number `j`. -/
def plusCrossRC1 (x : Letter) (j : ℕ) : Option (GateValue (𝐂)) :=
  plusEvalJ X (plusMirDrop X (plusRC X (routeTyping X) (concExtra X) x)) j

/-- The cup of the letters of the datum. -/
abbrev plusLCup : ∀ a : Letter, OExpr (𝐔).signature [] [𝐥𝐨 a, 𝐥𝐨 (dualLetter a)] :=
  letterCupOf (𝐥𝐨) ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))

/-- The cap of the letters of the datum. -/
abbrev plusLCap : ∀ a : Letter, OExpr (𝐔).signature [𝐥𝐨 (dualLetter a), 𝐥𝐨 a] [] :=
  letterCapOf (𝐥𝐨) ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))

/-- The numbers of the readers of the read cup of a word `Y ++ Yᵛ`: the letter `k` and its dual at `ns k`. -/
def cupNums (len : ℕ) (ns : ℕ → ℕ) (m : ℕ) : ℕ := ns (if m < len then m else 2 * len - 1 - m)

/-- The numbers of the readers of the read cap of a word `Yᵛ ++ Y`: the dual of the letter `k` and the letter at
`ns k`. -/
def capNums (len : ℕ) (ns : ℕ → ℕ) (m : ℕ) : ℕ := ns (if m < len then len - 1 - m else m - len)

/-- **The read cup of a word**, its readers at the numbers `ns` of its letters. -/
def plusCrossRCW (Y : Word) (ns : ℕ → ℕ) : Option (GateValue (𝐂)) :=
  plusEvalL X (plusMirDrop X (readCup (𝐥𝐨) (plusLCup X) Y)) (cupNums Y.length ns)

/-- **The read cap of a word**, its readers at the numbers `ns` of its letters. -/
def plusCrossRKW (Y : Word) (ns : ℕ → ℕ) : Option (GateValue (𝐂)) :=
  plusEvalL X (plusMirDrop X (readCap (𝐥𝐨) (plusLCap X) Y)) (capNums Y.length ns)

/-- **The crossing of the colour of the side `s` with a word from its right**: the entry of the table, its colour
reader replaced. -/
def plusCrossEW (s : Bool) (Y : Word) : Option (GateValue (𝐂)) :=
  ((plusX X (routeTyping X) (concExtra X)).table (plusCrossLabel X (routeTyping X)) (Y ++ [𝐂𝐨 s])
    (𝐂𝐨 s :: Y)).bind fun E => plusEvalL X (plusMirDrop X E) (fun _ => 0)

/-- The cup of the colour of the side `s`, its readers replaced. -/
def plusCrossCupA (s : Bool) : Option (GateValue (𝐂)) :=
  plusEvalL X (plusMirDrop X (readCup (𝐥𝐨) (plusLCup X) [𝐂𝐨 s])) (fun _ => 0)

/-- The cap of the colour of the side `s`, its readers replaced. -/
def plusCrossCapA (s : Bool) : Option (GateValue (𝐂)) :=
  plusEvalL X (plusMirDrop X (readCap (𝐥𝐨) (plusLCap X) [𝐂𝐨 s])) (fun _ => 0)

/-- **The colour of the side `s` passing a word from its left**: the bent crossing of the read cup of the word, the
crossing of the colour with its dual and its read cap, its readers at the numbers `ns`. -/
def plusCrossXRW (s : Bool) (Y : Word) (ns : ℕ → ℕ) : Option (GateValue (𝐂)) :=
  (plusCrossRCW X Y ns).bind fun rc => (plusCrossEW X s (WordNode.dualWord Y)).bind fun E =>
    (plusCrossRKW X Y ns).map fun rk => pinv (Y.map (𝐥𝐨)) (𝐥𝐨 (𝐂𝐨 s)) (𝐥𝐨 (𝐂𝐨 s)) rc E rk

/-- **The dual colour of the side `s` passing a word from its left**: the colour passing it from its right, bent
along the cup and the cap of the colour. -/
def plusCrossXDW (s : Bool) (Y : Word) : Option (GateValue (𝐂)) :=
  (plusCrossCupA X s).bind fun η => (plusCrossEW X s Y).bind fun E => (plusCrossCapA X s).map fun ε =>
    dualCross (Y.map (𝐥𝐨)) [𝐥𝐨 (𝐂𝐝 s)] [𝐥𝐨 (𝐂𝐝 s)] η E ε

/-- The colour wires of one side passing a word: the colour, then the dual colour. -/
def plusCrossSideW (s : Bool) (Y : Word) (ns : ℕ → ℕ) : Option (GateValue (𝐂)) :=
  (plusCrossXRW X s Y ns).bind fun R => (plusCrossXDW X s Y).map fun Dd =>
    stackSteps Dd R [𝐥𝐨 (𝐂𝐝 s)] [𝐥𝐨 (𝐂𝐨 s)]

/-- **The crossings of a word with the colour wires of the port**, its readers at the numbers `ns` of its letters:
for a detached branch of the side `s` the loop, the branch and the dual colour; for a rotation the colour wires of one
or two sides. -/
def plusCrossChiW : PlusCrossShp → Word → (ℕ → ℕ) → Option (GateValue (𝐂))
  | .det s, Y, ns => (plusCrossXRW X s Y ns).bind fun R => (plusCrossXDW X s Y).map fun Dd =>
      stackSteps Dd (stackSteps R R [𝐥𝐨 (𝐂𝐨 s)] [𝐥𝐨 (𝐂𝐨 s)]) [𝐥𝐨 (𝐂𝐝 s)] ([𝐥𝐨 (𝐂𝐨 s)] ++ [𝐥𝐨 (𝐂𝐨 s)])
  | .one s, Y, ns => plusCrossSideW X s Y ns
  | .two sR sL, Y, ns => (plusCrossSideW X sR Y ns).bind fun SR => (plusCrossSideW X sL Y ns).map fun SL =>
      stackSteps SR SL [𝐥𝐨 (𝐂𝐝 sR), 𝐥𝐨 (𝐂𝐨 sR)] [𝐥𝐨 (𝐂𝐝 sL), 𝐥𝐨 (𝐂𝐨 sL)]

/-- **The crossings of one letter with the colour wires of the port**, its readers at the number `j`. -/
abbrev plusCrossChi1 (shp : PlusCrossShp) (x : Letter) (j : ℕ) : Option (GateValue (𝐂)) :=
  plusCrossChiW X shp [x] (fun _ => j)

/-- **The port of the crossings**: the dual colour, the branch and the loop of a side, or the colour wires of one or
two sides. -/
def plusCrossPort : PlusCrossShp → List (Fin (𝐔).letters)
  | .det s => [𝐥𝐨 (𝐂𝐝 s), 𝐥𝐨 (𝐂𝐨 s), 𝐥𝐨 (𝐂𝐨 s)]
  | .one s => [𝐥𝐨 (𝐂𝐝 s), 𝐥𝐨 (𝐂𝐨 s)]
  | .two sR sL => [𝐥𝐨 (𝐂𝐝 sR), 𝐥𝐨 (𝐂𝐨 sR)] ++ [𝐥𝐨 (𝐂𝐝 sL), 𝐥𝐨 (𝐂𝐨 sL)]

/-- **The gate of one letter of a crossing wrap**: the identity of the port beside the read cup of the letter at the
number `j`, then the crossings of the letter with the colour wires beside the identity of its dual. -/
def plusCrossGate1 (shp : PlusCrossShp) (x : Letter) (j : ℕ) : Option (GateValue (𝐂)) :=
  (plusCrossRC1 X x j).bind fun η => (plusCrossChi1 X shp x j).map fun χ =>
    wrapGate (ids (𝐂) (plusCrossPort X shp)) η χ [𝐥𝐨 (dualLetter x)]

/-- **The map of one letter of a crossing wrap** read off the data `r` of the letter at the state `st` and the top
part `g`: the map of the wrap by the letter alone with the gate `plusCrossGate1` at the number of its right end, the
left end decoded from the right end at the lift of the state and the top label `tops g`; zero off the gates of the
right shape. -/
def plusCrossLetterMapTR {nP : ℕ} (tops : Fin nP → 𝐏) (shp : PlusCrossShp) (r : PlusWrapRawR X) (st : 𝐎)
    (g : Fin nP) : (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow :=
  match plusCrossGate1 X shp r.1.letter r.2.2.1.2.val with
  | none => 0
  | some G =>
      if h : G.src = plusCrossPort X shp ∧
          G.tgt = [𝐥𝐨 r.1.letter] ++ (plusCrossPort X shp ++ [𝐥𝐨 (dualLetter r.1.letter)]) then
        if hj : r.2.2.1.1 = 𝐥𝐨 (dualLetter r.1.letter) then
          Rep.letterMap (𝐌𝐋) (G.present h.1 h.2) (hj ▸ r.2.2.1.2) r.2.2.2 (tops g) st
        else 0
      else 0

end SymPlGH.Paper.Section14Record
