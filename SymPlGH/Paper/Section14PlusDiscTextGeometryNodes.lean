module

public import SymPlGH.Paper.Section14PlusDiscTextGeometry
public import SymPlGH.Paper.Section14PlusWrapCup
public import SymPlGH.Paper.Section14PlusWrapCut

/-!
# The occurrences of the strings of the wraps and bends of the discs of `D⁺`, node by node (Lemma 14.36)

Rule 2 of the proof of Lemma 14.36 reads, for a wrap (C2), the bijection `a_o` at the occurrence `o` at the right end
of the string that wraps, an occurrence of a node of the program in `D⁺`. The family of discs keeps the strings only;
the occurrences are read off the expansion `D⁺` along the nodes of the expressions, in parallel with the
construction of the discs (`partsFrom`) and of the expansion (`plusFrom`). For a node whose expansion stands at the
leaf `o` of `D⁺` we list **entries**: a position in the family of its disc (or of its construction (C1)), the string of
the wrap or the bend there, and the key `(Y, s, o')` of its occurrence (`Record.wrapEs`):

* the cup of a node: its bend, with its own occurrence at the leaf of its cup;
* a rotation: the wraps by the duals of the first items, the wrap at the depth `j` with the own occurrence of the cup
  of the port `j` of the dual ports (`rotateE`);
* a placing of a cup: the cups of the blocks of the string pushed into the disc (`insCupsE`), the block number `j` with
  the occurrence of its node inside the occurrence of the cup (`wrapBlockKey`, from `wrapRefs`);
* a detached tree: the wraps by the blocks of the strings that cross the branch, each with the occurrence of its node
  inside the occurrence of the cup of the crossing (`Record.detTreeE`);
* the map of a rotated form: the wraps by the ports of `Y^∨` (`rotMapE`);
* the other nodes: the entries of their children at the positions of their discs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- A key of an occurrence: the node `Y`, the slots `s` and the code `o` of the occurrence `(s, o)`. -/
abbrev OccKey := ℕ × List (ℕ × ℕ) × ℕ

/-- An entry: a position, the string of the disc there, the key of its occurrence. -/
abbrev GeomEntry := List Step × Word × OccKey

/-- **The key of the own occurrence** of the node of the port `q` at a cup or cap at the leaf `o`. -/
def ownKey (q : ℕ × Bool) (o : ℕ) : OccKey := (q.1, [], encB ⟨o, 0, 0, q.2⟩)

/-- Entries moved under a prefix of steps. -/
def prefE (pre : List Step) (es : List GeomEntry) : List GeomEntry := es.map fun e => (pre ++ e.1, e.2)

/-- The steps past `n` items of a construction (C1). -/
def tensRs : ℕ → List Step
  | 0 => []
  | n + 1 => Step.tens_r :: tensRs n

/-- The steps into the disc of a construction (C1) with one local tensor applied first (an inclusion, an adjoint). -/
def inclPre {α : Type} : Option α → List Step
  | none => []
  | some _ => [Step.compR, Step.tens_l]

variable {P : PlusData} (Cat : PlusCatalogue P)

/-! ## The entries of the wraps of a rotation and of the map of a rotated form -/

/-- **The wraps of a rotation** of the node with the expansion at the leaf `o`: the wrap at the depth `j` (from the
outside) by the dual of the item `j` from the end of `c₁`, with the own occurrence of the cup of the port `j` of the
dual ports, at the leaf `o + 2 j`. -/
def rotateE (ws : WordProgram) (c₁ : List Item) (o : ℕ) : List GeomEntry :=
  (List.range c₁.length).map fun j =>
    ([Step.compL] ++ p36WrapSteps j,
      WordNode.dualWord (discLetters Cat ws [c₁.reverse.getD j (.node 0 false)]),
      ownKey ((dualPorts (Cat.ports ws c₁)).getD j (0, false)) (o + 2 * j))

/-- **The wraps of the map of a rotated form** (`rotDisc`): the wrap number `t` by the port `t` of `rotPorts`, with the
own occurrence of its cup at the leaf `base + 2 t`, and the entries of the disc of the map of the form inside. -/
def rotMapE (ws : WordProgram) {α β : Type} (oR : Option α) (oL : Option β) (c₁ : List Item) (base : ℕ)
    (inner : List GeomEntry) : List GeomEntry :=
  ((List.range (rotPorts Cat ws c₁).length).map fun t =>
    ([Step.compL] ++ inclPre oR ++ inclPre oL ++ p36WrapSteps t,
      Cat.pws ws [(rotPorts Cat ws c₁).getD t (0, false)],
      ownKey ((rotPorts Cat ws c₁).getD t (0, false)) (base + 2 * t))) ++
  prefE ([Step.compL] ++ inclPre oR ++ inclPre oL ++ p36WrapSteps (rotPorts Cat ws c₁).length ++ inclPre oL ++
    inclPre oR) inner

/-! ## The blocks of a cut string -/

/-- **The key of the block number `j`** of the cut `cuts` of the node `i` read as `b`, at a cup at the leaf `o`: the node
of the block in the flattened program and its occurrence inside the own occurrence of the cup (`wrapRefs`). -/
def wrapBlockKey (r : Record) (o i : ℕ) (b : Bool) (cuts : List ℕ) (j : ℕ) : OccKey :=
  let z := (wrapRefs Cat r o i b cuts).getD j ((0, false), ([], 0))
  (Cat.flatAddr r.program z.1.1, z.2)

/-- **The wraps by the blocks of a cut string** (`crossWraps`), the first block outermost: the wrap number `t` by the
block `t`, with the key of the block. -/
def crossWrapsE (r : Record) (o i : ℕ) (b : Bool) (cuts : List ℕ) : List GeomEntry :=
  (List.range (refsCut Cat r.program (i + 1) i b cuts).length).map fun t =>
    (p36WrapSteps t,
      Cat.pws r.program [(Cat.flatAddr r.program ((refsCut Cat r.program (i + 1) i b cuts).getD t (0, false)).1,
        ((refsCut Cat r.program (i + 1) i b cuts).getD t (0, false)).2)],
      wrapBlockKey Cat r o i b cuts t)

/-! ## The entries of the nodes -/

variable (K : RecordKit) (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- The expansion of the node `i` in `D⁺`. -/
def Record.xAt (i : ℕ) : CExpr P.R.signature :=
  (r.plusAt Cat (rleg) K i).getD (.identity (Cat.emptyAddr r.program, false))

/-- The leaf of the child at the path `p` of the expansion of the node `i` standing at the leaf `o`. -/
def Record.childOff (i : ℕ) (p : List Step) (o : ℕ) : ℕ := compressedBase (Record.xAt Cat K r i) p o

/-- The parts of the earlier nodes, as `partsAt` reads them. -/
def Record.envParts (i j : ℕ) : NodeParts P :=
  if j < i then Record.partsAt Cat leg K r j else ⟨none, none, none⟩

mutual
/-- **The entries of the disc of a subtree** of a detached tree of the side `s` (`detTree`), its expansion (`treeMap`)
standing at the leaf `o` with the counter `j`, a cup to be placed at each of the positions `G` of its front. -/
def Record.detTreeE (i : ℕ) (s : Bool) : RTree → ℕ → ℕ → List ℕ → List GeomEntry
  | .equality cs, j, o, G => Record.detForestE i s cs j o G
  | .crossing _ p inv c, j, o, G =>
      crossWrapsE Cat r (o + 1) p (!inv) (wrapCuts (oflat Cat r.program p (!inv)).length
        (dualItemsLen Cat r.program c.items) G) ++
      prefE (p36WrapSteps (refsCut Cat r.program (p + 1) p (!inv) (wrapCuts (oflat Cat r.program p (!inv)).length
          (dualItemsLen Cat r.program c.items) G)).length)
        (Record.detTreeE i s c j (o + 16) (innerGaps (oflat Cat r.program p (!inv)).length G))
  | .readout _ k p d, _, o, G => Record.detReadE k d p o G
  | .corner _, _, _, _ => []

/-- The entries of the disc of the further subtrees at an equality tensor (`detForest`): the disc of the further
subtrees first, then that of the first subtree, in the construction (C1) of the equality tensor. -/
def Record.detForestE (i : ℕ) (s : Bool) : RForest → ℕ → ℕ → List ℕ → List GeomEntry
  | .nil, _, _, _ => []
  | .cons t .nil, j, o, G => Record.detTreeE i s t j o G
  | .cons t rest, j, o, G =>
      prefE [Step.compR, Step.tens_l]
          (Record.detForestE i s rest (((Cat.treeMap r.program (rleg) i s t (j + 1)).map Prod.snd).getD 0) (o + 6) G) ++
        prefE [Step.compR, Step.tens_r, Step.tens_l]
          (Record.detTreeE i s t (j + 1)
            (o + 6 + ((Cat.forestMap r.program (rleg) i s rest
              (((Cat.treeMap r.program (rleg) i s t (j + 1)).map Prod.snd).getD 0)).map fun x => leafCount x.1).getD 0)
            (innerGaps (dualItemsLen Cat r.program rest.items) G))

/-- The entries of a listed readout with `d` absorbed crossings (`detRead`): the wraps by the blocks of the dual of the
string of the last crossing, with the keys at its cup, round the readout with `d - 1`. -/
def Record.detReadE (k : ℕ) : ℕ → ℕ → ℕ → List ℕ → List GeomEntry
  | 0, _, _, _ => []
  | d + 1, p, o, G =>
      match readoutSplit r.program p with
      | some xz =>
          crossWrapsE Cat r (o + 1) xz.1 true (wrapCuts (oflat Cat r.program xz.1 true).length
            (oflat Cat r.program xz.2 true).length G) ++
          prefE (p36WrapSteps (refsCut Cat r.program (xz.1 + 1) xz.1 true (wrapCuts (oflat Cat r.program xz.1 true).length
              (oflat Cat r.program xz.2 true).length G)).length)
            (Record.detReadE k d xz.2 (o + 16) (innerGaps (oflat Cat r.program xz.1 true).length G))
      | none => []
end

open Classical in
/-- **The entries of the node `i` whose expansion stands at the leaf `o` of `D⁺`**: those of its disc and those of its
construction (C1). -/
def Record.wrapEs (i o : ℕ) : List GeomEntry × List GeomEntry :=
  if hi : i < r.exprs.length then
    let sub : (a : ℕ) → List Step → List GeomEntry × List GeomEntry := fun a p =>
      if h : a < i then Record.wrapEs a (Record.childOff Cat K r i p o) else ([], [])
    let disc : List GeomEntry → List GeomEntry × List GeomEntry := fun E => (E, prefE [Step.tens_l] E)
    match r.exprs[i] with
    | .cup p =>
        disc [([], Cat.flatW (r.program.word p), ownKey (Cat.flatAddr r.program p, false) o)]
    | .juxt a b =>
        ((prefE [Step.tens_l] (sub a [Step.tens_l]).1 ++ prefE [Step.tens_r, Step.tens_l] (sub b [Step.tens_r]).1),
          (sub a [Step.tens_l]).2 ++
            prefE (tensRs (((Record.envParts Cat K r leg i a).body.map fun bd => bd.items.length).getD 0))
              (sub b [Step.tens_r]).2)
    | .mtensor a b =>
        ((prefE [Step.tens_l] (sub a [Step.tens_l]).1 ++ prefE [Step.tens_r, Step.tens_l] (sub b [Step.tens_r]).1),
          (sub a [Step.tens_l]).2 ++
            prefE (tensRs (((Record.envParts Cat K r leg i a).body.map fun bd => bd.items.length).getD 0))
              (sub b [Step.tens_r]).2)
    | .placeCup p a n =>
        match (r.exprLegs K a).bind fun la => splitItems r.program n la.2, (Record.envParts Cat K r leg i a).disc with
        | some c, some da =>
            disc (insCupsE (plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
              (cupBlocks Cat r.program p (Record.gapPlan Cat K r))
              (wrapBlockKey Cat r (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o) p false
                (wrapCuts (Cat.flatW (r.program.word p)).length 0
                  (Record.gapPlan Cat K r ++ (Record.gapPlan Cat K r).map ((Cat.flatW (r.program.word p)).length + ·))))
              (sub a [Step.compL]).1)
        | _, _ => ([], [])
    | .rotate a k =>
        match (r.exprLegs K a).bind fun la => splitItems r.program k la.2 with
        | some c =>
            disc (prefE ([Step.compL] ++ p36WrapSteps c.1.length) (sub a [Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1 ++
              rotateE Cat r.program c.1 o)
        | none => ([], [])
    | .close a _ _ => disc (prefE [Step.compL] (sub a [Step.compL]).1)
    | .apply m _ => disc (prefE [Step.compR] (sub m [Step.compR]).2)
    | .mcomp a b =>
        disc (match (Record.envParts Cat K r leg i a).disc, (Record.envParts Cat K r leg i b).port,
            (r.exprLegs K b).map Prod.snd with
          | some Δ, some t, some T =>
              if t.atoms = 0 ∧ GapsOK Cat r.program Δ T then (sub a [Step.compL]).1
              else prefE [Step.compR] (sub b [Step.compR]).2
          | _, _, _ => prefE [Step.compR] (sub b [Step.compR]).2)
    | .scalar _ a => sub a []
    | .detached t w =>
        match (K.detached t r.program w).src with
        | [m] => disc (prefE [Step.compR, Step.tens_l] (Record.detTreeE Cat K r i (Cat.side m) t 2
            (o + (Cat.wl m).length + 10) (Record.gapPlan Cat K r)))
        | _ => ([], [])
    | .bend a _ => disc (prefE [Step.compR, Step.tens_r, Step.tens_l] (sub a [Step.compR, Step.tens_r]).1)
    | .rotMap tR tL j k =>
        match r.exprLegs K tR, r.exprLegs K tL, r.exprLegs K j with
        | some lR, some lL, some lJ =>
            match splitItems r.program k lJ.2, splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1,
                splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1, splitItems r.program k lL.2,
                splitItems r.program k lR.2 with
            | some cJ, some cR, some cL, some cLt, some cRt =>
                match rotSidePieces Cat r.program leg K i 0 3
                    (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
                    (itemsWord r.program cR.1) (itemsWord r.program cRt.2),
                  rotSidePieces Cat r.program leg K i 1 2
                    (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
                    (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with
                | some oR, some oL =>
                    disc (rotMapE Cat r.program oR oL cJ.1 (o + max 1 (Cat.ports r.program (cR.1 ++ cL.1)).length)
                      (sub j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1)
                | _, _ => ([], [])
            | _, _, _, _, _ => ([], [])
        | _, _, _ => ([], [])
    | _ => ([], [])
  else ([], [])
termination_by i
decreasing_by assumption

end SymPlGH.Paper.Section14Composite
