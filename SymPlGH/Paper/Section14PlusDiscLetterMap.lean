module

public import SymPlGH.Paper.Section14PlusDiscGeomSeamNodes
public import SymPlGH.Paper.Section14RecordPlusEntryFlowChain
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapBand
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupIndex
public import SymPlGH.Paper.Section14PlusDiscLetterMove

/-!
# The letters of the disc with seams of the root at the letters of `D⁺` (Section 14.10, Lemma 14.47)

The expansion `D⁺` and the disc with seams of the root are written out of the same parts, node by node. For a node whose
expansion stands at the leaf `o` of `D⁺` we list **letter entries**: a position of a disc in the family with seams, a
path inside the term of that disc, the leaf of `D⁺` at which the corresponding part of the expansion stands, and the
kind of the part (`Record.letterEs'`, in parallel with `Record.wrapEs'`):

* a local tensor of a fixed node: the same compressed expression in both, its leaves in order (`LetterPart.loc`);
* the cup of a node, a block of a cup placed in a front: the letters of the cup of `D⁺`, each with the cup of its letter
  in the disc (`LetterPart.cup`); the nested cups of the dual ports of a bend, their identities with the cups they join
  (`LetterPart.cups`);
* identities of ports: each letter with the identity of its letter (`LetterPart.idents`), or with the letter of the
  target of the disc at its place (`LetterPart.front`, the identities beside a placed cup);
* parts of the maps of rotated forms, rotations, closings and detached trees: `LetterPart.ext`, read by a given map.

The map `Record.letterMapD'` takes a letter of `D⁺` to the letter of the written-out term `c` of the disc of the root at
the place the entries give, the leaf of a position being read by `compressedBase`; a letter no entry covers is kept.

`NodeSim` is the interface of a node for the matching of the steps, in the texts of the root: the boundary letters
correspond through the letter map up to chains of move `1`, the moves of the source places on their way down and the top
labels agree, and the bands and leaf steps inside the node are matched.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- **The kind of a part of an expansion with letters at the disc**: a local tensor with `n` leaves, the same in both;
`len` letters of a cup from the letter `st` on, each at the cup of its letter; the nested cups of ports of the letter
counts `ls` with their identities, each letter at the cup of its letter; identities of ports of the letter counts `ls`,
each letter with its letter number `g` in the window `[lo, hi)` at the identity of the letter `g - lo`, or at the letter
`off + g` of the target of the part of the disc (`front`), or each letter at the letter `st + g` of the source of the part
(`back`); a part read by a given map. -/
inductive LetterPart where
  | loc (n : ℕ)
  | cup (len st : ℕ)
  | cups (ls : List ℕ)
  | idents (ls : List ℕ) (lo : ℕ) (hi : Option ℕ)
  | front (ls : List ℕ) (off lo : ℕ) (hi : Option ℕ)
  | back (ls : List ℕ) (st : ℕ)
  | ext (tag : ℕ) (args : List ℕ)
  deriving DecidableEq, Inhabited

/-- **A letter entry**: the position of a disc, a string (unused), and the path inside the term of the disc with the
leaf of `D⁺` of the part and its kind. -/
abbrev LetterEntry := List Step × Word × (List Step × ℕ × LetterPart)

/-- Entries moved under a prefix of steps of the position of the disc. -/
def prefL (pre : List Step) (es : List LetterEntry) : List LetterEntry := es.map fun e => (pre ++ e.1, e.2)

/-- Entries moved under a prefix of steps of the path inside the term. -/
def innerL (pre : List Step) (es : List LetterEntry) : List LetterEntry :=
  es.map fun e => (e.1, e.2.1, (pre ++ e.2.2.1, e.2.2.2))

/-- The letter counts of a list of ports. -/
def portLens (ws : WordProgram) (ps : List (ℕ × Bool)) : List ℕ := ps.map fun q => (portWordAt ws q).length

/-- **The letter number of the letter `t` at the leaf `rel`** of the identities of ports of the letter counts `ls`, one
leaf per port (`PlusCatalogue.idPorts`). -/
def identsLetter (ls : List ℕ) (rel t : ℕ) : Option ℕ :=
  if rel < ls.length ∧ t < ls.getD rel 0 then some ((ls.take rel).sum + t) else none

/-- **A letter number in the window `[lo, hi)`**, `hi = none` leaving the window open above. -/
def winOK (lo : ℕ) (hi : Option ℕ) (g : ℕ) : Bool := decide (lo ≤ g) && hi.all fun h => decide (g < h)

/-- **The parts read as a whole disc**: the letters of the target of the disc (`LetterPart.front`). -/
def isDiscL : LetterPart → Bool
  | .front _ _ _ _ => true
  | _ => false

/-- **The split of identities of ports at a cut `k` of their string**: the letters before the cut stay, the letters from
the cut on move to the identity of the rest of the string (a leg split by a placed cup). -/
def splitAtL (k : ℕ) : LetterPart → Option (LetterPart × LetterPart)
  | .idents ls lo hi =>
      some (.idents ls lo (some ((hi.map fun h => min h (lo + k)).getD (lo + k))), .idents ls (lo + k) hi)
  | _ => none

/-- **The cut of the letters of the target of a disc at the place `k` of its front** where a cup of `m` letters is
placed: the letters before the cut stay, those after move by the `2 m` letters of the cup. -/
def cutAtL (k m : ℕ) : LetterPart → Option (LetterPart × LetterPart)
  | .front ls off lo hi =>
      some (.front ls off lo (some ((hi.map fun h => min h (k - off)).getD (k - off))),
        .front ls (off + 2 * m) (max lo (k - off)) hi)
  | _ => none

/-- One entry of a part at the path `q` of the term of the disc at the position `[]`. -/
def partL (q : List Step) (o : ℕ) (k : LetterPart) : LetterEntry := ([], [], (q, o, k))

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The entries of the parts of a node that the map of letters reads at its own**, for the nodes of the maps of
rotated forms, rotations, closings and detached trees: its disc entries and its body entries, given the node, the leaf
of its expansion and the entries (disc, body, port) of the children at the paths of their expansions. -/
abbrev ExtLetterEs := ℕ → ℕ → (ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry) →
  List LetterEntry × List LetterEntry

open Classical in
/-- **The letter entries of the node `i` whose expansion stands at the leaf `o` of `D⁺`, in the family with seams**:
those of its disc, of its construction (C1) and of its local tensor in its port. The entries of the children follow
`Record.wrapEs'`; the nodes of the maps of rotated forms, rotations, closings and detached trees take the entries of
`ext`. -/
def Record.letterEs' (ext : ExtLetterEs) (i o : ℕ) : List LetterEntry × List LetterEntry × List LetterEntry :=
  if hi : i < r.exprs.length then
    let sub : (a : ℕ) → List Step → List LetterEntry × List LetterEntry × List LetterEntry := fun a p =>
      if h : a < i then Record.letterEs' ext a (Record.childOff Cat K r i p o) else ([], [], [])
    let disc : List LetterEntry → List LetterEntry × List LetterEntry × List LetterEntry :=
      fun E => (E, prefL [Step.tens_l] E, [])
    let own : List LetterEntry × List LetterEntry → List LetterEntry × List LetterEntry × List LetterEntry :=
      fun E => (E.1, E.2, [])
    match r.exprs[i] with
    | .fixed _ _ _ =>
        ([partL [Step.compL] o (.loc (leafCount (Record.xAt Cat K r i)))],
          [partL [Step.tens_l, Step.compL] o (.loc (leafCount (Record.xAt Cat K r i)))],
          [partL [] o (.loc (leafCount (Record.xAt Cat K r i)))])
    | .fixedMap _ _ _ =>
        ([partL [Step.compL] o (.loc (leafCount (Record.xAt Cat K r i)))],
          [partL [Step.tens_l, Step.compL] o (.loc (leafCount (Record.xAt Cat K r i)))],
          [partL [] o (.loc (leafCount (Record.xAt Cat K r i)))])
    | .cup p =>
        ([partL [] o (.cup (Cat.flatW (r.program.word p)).length 0)],
          [partL [Step.tens_l] o (.cup (Cat.flatW (r.program.word p)).length 0)],
          [partL [] o (.cup (Cat.flatW (r.program.word p)).length 0)])
    | .ident p =>
        ([], [partL [Step.tens_l] o (.idents [(Cat.flatW (r.program.word p)).length] 0 none)],
          [partL [] o (.idents [(Cat.flatW (r.program.word p)).length] 0 none)])
    | .juxt a b =>
        (prefL [Step.tens_l] (sub a [Step.tens_l]).1 ++ prefL [Step.tens_r, Step.tens_l] (sub b [Step.tens_r]).1,
          (sub a [Step.tens_l]).2.1 ++
            prefL (tensRs (((Record.envParts' Cat leg cands K r i a).body.map fun bd => bd.items.length).getD 0))
              (sub b [Step.tens_r]).2.1, [])
    | .mtensor a b =>
        (prefL [Step.tens_l] (sub a [Step.tens_l]).1 ++ prefL [Step.tens_r, Step.tens_l] (sub b [Step.tens_r]).1,
          (sub a [Step.tens_l]).2.1 ++
            prefL (tensRs (((Record.envParts' Cat leg cands K r i a).body.map fun bd => bd.items.length).getD 0))
              (sub b [Step.tens_r]).2.1,
          innerL [Step.tens_l] (sub a [Step.tens_l]).2.2 ++ innerL [Step.tens_r] (sub b [Step.tens_r]).2.2)
    | .placeCup p a n =>
        let discE : List LetterEntry :=
          match (r.exprLegs K a).bind fun la => splitItems r.program n la.2,
              (Record.envParts' Cat leg cands K r i a).disc with
          | some c, some da =>
              partL [] (Record.childOff Cat K r i [Step.compR, Step.tens_l] o)
                  (.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.1)) 0 0 none) ::
                partL [] (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o)
                  (.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.2))
                    ((discLetters Cat r.program c.1).length + 2 * (Cat.flatW (r.program.word p)).length) 0 none) ::
                insCupsEL (plusKinds Cat r.program) isDiscL splitAtL cutAtL da (discLetters Cat r.program c.1).length
                  (cupBlocks Cat r.program p (Record.gapPlan Cat K r))
                  (fun j => ([], Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o,
                    .cup ((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).getD j []).length
                      (((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).take j).map List.length).sum))
                  (sub a [Step.compL]).1
          | _, _ => []
        let portE : List LetterEntry :=
          match (r.exprLegs K a).bind fun la => splitItems r.program n la.2,
              (Record.envParts' Cat leg cands K r i a).port with
          | some c, some (.ident w) =>
              [partL [Step.tens_l] (Record.childOff Cat K r i [Step.compL] o)
                  (.idents [w.length] 0 (some (discLetters Cat r.program c.1).length)),
                partL [Step.tens_r, Step.tens_r] (Record.childOff Cat K r i [Step.compL] o)
                  (.idents [w.length] (discLetters Cat r.program c.1).length none),
                partL [Step.tens_l] (Record.childOff Cat K r i [Step.compR, Step.tens_l] o)
                  (.idents (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.1)) 0 none),
                partL [Step.tens_r, Step.tens_l] (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o)
                  (.cup (Cat.flatW (r.program.word p)).length 0),
                partL [Step.tens_r, Step.tens_r] (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o)
                  (.idents (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.2)) 0 none)]
          | _, _ => []
        (discE, prefL [Step.tens_l] discE, portE)
    | .bend a _ =>
        match (Record.xAt Cat K r i) with
        | .comp (.tensor cps ids) (.tensor ids' _) =>
            disc (partL [Step.compL, Step.tens_l] (Record.childOff Cat K r i [Step.compL, Step.tens_l] o)
                (.cups ((leavesFrom cps 0).filterMap fun e => match e.2 with
                  | .cup q => some (portWordAt (Cat.plusProgram r.program) q).length
                  | _ => none)) ::
              partL [Step.compL, Step.tens_r] (Record.childOff Cat K r i [Step.compL, Step.tens_r] o)
                (.idents ((leavesFrom ids 0).filterMap fun e => match e.2 with
                  | .identity q => some (portWordAt (Cat.plusProgram r.program) q).length
                  | _ => none) 0 none) ::
              partL [Step.compR, Step.tens_l] (Record.childOff Cat K r i [Step.compR, Step.tens_l] o)
                (.idents ((leavesFrom ids' 0).filterMap fun e => match e.2 with
                  | .identity q => some (portWordAt (Cat.plusProgram r.program) q).length
                  | _ => none) 0 none) ::
              prefL [Step.compR, Step.tens_r, Step.tens_l] (sub a [Step.compR, Step.tens_r]).1)
        | _ => disc (prefL [Step.compR, Step.tens_r, Step.tens_l] (sub a [Step.compR, Step.tens_r]).1)
    | .apply m a =>
        disc (innerL [Step.compL] (sub a [Step.compL]).2.2 ++ prefL [Step.compR] (sub m [Step.compR]).2.1)
    | .mcomp a b =>
        disc (match (Record.envParts' Cat leg cands K r i a).disc, (Record.envParts' Cat leg cands K r i b).port,
            (r.exprLegs K b).map Prod.snd with
          | some Δ, some t, some T =>
              if t.atoms = 0 ∧ GapsOK Cat r.program Δ T then
                partL [] (Record.childOff Cat K r i [Step.compR] o)
                  (.front ((leavesFrom (Record.xAt Cat K r b) 0).filterMap fun e => match e.2 with
                    | .identity q => some (portWordAt (Cat.plusProgram r.program) q).length
                    | _ => none) 0 0 none) :: (sub a [Step.compL]).1
              else innerL [Step.compL] (sub a [Step.compL]).2.2 ++ prefL [Step.compR] (sub b [Step.compR]).2.1
          | _, _, _ => innerL [Step.compL] (sub a [Step.compL]).2.2 ++ prefL [Step.compR] (sub b [Step.compR]).2.1)
    | .scalar _ a => sub a []
    | .rotate _ _ => own (ext i o sub)
    | .close _ _ _ => own (ext i o sub)
    | .detached _ _ => own (ext i o sub)
    | .rotMap _ _ _ _ => own (ext i o sub)
    | _ => ([], [], [])
  else ([], [], [])
termination_by i
decreasing_by assumption

/-- **The letter of the written-out term `c` at a letter `x` of `D⁺` for one entry**, where the entry covers `x`: the
leaf of `c` at the position of the entry is read by `compressedBase`, the target of the part there by `runTgt` in the
word program `ws`. The parts `LetterPart.ext` are read by `extMap` (the leaf of the part in `c`, its leaf in `D⁺`, its
tag and arguments, the letter). -/
def letterAtEntry (ws : WordProgram) (c : CExpr P.R.signature)
    (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)) (e : LetterEntry) (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let base := compressedBase c (e.1 ++ e.2.2.1) 0
  let oT := e.2.2.2.1
  match e.2.2.2.2 with
  | .loc n => if oT ≤ x.1 ∧ x.1 < oT + n then some (base + (x.1 - oT), x.2) else none
  | .cup len st => if x.1 = oT ∧ st ≤ x.2 ∧ x.2 < st + len then some (base + 2 * (x.2 - st), 0) else none
  | .cups ls => (cupGroupIndex ls oT x).map fun g => (base + 2 * g, 0)
  | .idents ls lo hi =>
      if oT ≤ x.1 then (identsLetter ls (x.1 - oT) x.2).bind fun g =>
        if winOK lo hi g then some (base + (g - lo), 0) else none
      else none
  | .front ls off lo hi =>
      if oT ≤ x.1 then (identsLetter ls (x.1 - oT) x.2).bind fun g =>
        if winOK lo hi g then
          ((compressedSub c (e.1 ++ e.2.2.1)).bind fun u => (runTgt ws u base)[off + g]?).map Prod.fst
        else none
      else none
  | .back ls st =>
      if oT ≤ x.1 then (identsLetter ls (x.1 - oT) x.2).bind fun g =>
        ((compressedSub c (e.1 ++ e.2.2.1)).bind fun u => (runSrc ws u base)[st + g]?).map Prod.fst
      else none
  | .ext tag args => extMap base oT tag args x

/-- **The letter map of `D⁺` to the written-out term `c` of the disc with seams of the root**: the letter at the first
entry of the root covering the letter, the letter itself where no entry covers it. -/
def Record.letterMapD' (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (c : CExpr P.R.signature) (x : ℕ × ℕ) : ℕ × ℕ :=
  ((Record.letterEs' Cat K r leg cands ext r.rootNode 0).1.findSome? fun e =>
    letterAtEntry (Cat.plusProgram r.program) c extMap e x).getD x

end SymPlGH.Paper.Section14Composite

/-! ## The interface of a node: its boundary and its top label -/

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section NodeSim

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A part of the text `cT` matched with a part of the text `cD` through a map of letters** (the interface of a node
for the matching of the steps): `tT` stands in `cT` at the leaf `oT` with its variables from `vbT` and the right lift
`lT`, `tD` in `cD` at `oD`, `vbD`, `lD`; the chains are those of the whole text `cD` at the right lift `1` and the tuple
`yD`.
* `src`: at every place of the source whose letter of `tT` lies in `U`, the letter of `tD` at that place is joined to
  the image of the letter by a chain of move `1`, and the moves of the place on its way down agree;
* `tgt`: at every place of the target whose letter lies in `U`, the image is joined to the letter of `tD` at that place
  by a chain of move `1`;
* `top`: the top labels agree;
* `bands`: every band of a composite of `tT` between letters of `U` is matched by a chain between their images whose
  move is the move of the band;
* `leaves`: every crossing and reader step at a leaf of `tT` between letters of `U` is matched by a chain between their
  images of move `1`. -/
structure NodeSim (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (lm : ℕ × ℕ → ℕ × ℕ) (U : ℕ × ℕ → Prop)
    (cT cD : CExpr R₀.signature) (yT yD : List (Fin d)) (tT tD : CExpr R₀.signature) (oT oD vbT vbD : ℕ)
    (lT lD : H) : Prop where
  src : ∀ (j : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc ws tT oT)[j]? = some x → U x.1 →
    ∃ z, ((runSrc ws tD oD)[j]?).map Prod.fst = some z ∧
      WireMove T code act inProgram outP X ws passes 1 cD yD z (lm x.1) 1 ∧
      movesPerm (srcMoves T code act inProgram outP X ws lT tT vbT yT j) =
        movesPerm (srcMoves T code act inProgram outP X ws lD tD vbD yD j)
  tgt : ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt ws tT oT)[k]? = some x → U x.1 →
    ∃ z, ((runTgt ws tD oD)[k]?).map Prod.fst = some z ∧
      WireMove T code act inProgram outP X ws passes 1 cD yD (lm x.1) z 1
  top : topCL code act inProgram outP tT ((yT.drop vbT).take (CExpr.varKinds tT).length) lT =
    topCL code act inProgram outP tD ((yD.drop vbD).take (CExpr.varKinds tD).length) lD
  bands : ∀ (i : ℕ) (A B : List (ℕ × ℕ)) (k : ℕ) (a b : ℕ × ℕ), (compPairs ws tT oT)[i]? = some (A, B) →
    A[k]? = some a → B[k]? = some b → U a → U b →
    WireMove T code act inProgram outP X ws passes 1 cD yD (lm a) (lm b)
      (movesPerm (((compMoves T code act inProgram outP X ws lT tT vbT yT).getD i fun _ => []) k))
  leaves : ∀ (st : FlowStep) (x z : ℕ × ℕ), StepJoins ws passes cT st x z →
    (∀ i k, st ≠ .band i k) → oT ≤ x.1 → x.1 < oT + leafCount tT → U x → U z →
    WireMove T code act inProgram outP X ws passes 1 cD yD (lm x) (lm z) 1

end NodeSim

end SymPlGH.Paper.Section14Record
