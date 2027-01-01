module

public import SymPlGH.Even.Direct.RecordInterface
public import SymPlGH.Even.Direct.RecordDecoReplay
public import SymPlGH.Even.Direct.CornerLaws
public import SymPlGH.Even.Direct.Skeleton
public import SymPlGH.Problem.Fielded.FieldedCheckerboardForests
public import SymPlGH.Problem.BlackFace.BlackFaceCheckerboardCorrect
public import SymPlGH.Even.Direct.FreshBase
public import SymPlGH.Even.Direct.StartsLabels

/-!
# The live map, the physical skeleton and the state predicates of (Section 14)

Lemmas 14.22 and 14.23.

* `LiveMap`: the core of a state, read from the numeric tables of the schedule (rotation and
  pairing successor tables and the original dart names), with the face colour and the shore
  of every dart read on its original dart (`LiveMap.ofSchedule`, `liveMapAt`).
* Ribbon names come from original dart names (Section 14): the leg of the black corner after a
  dart with original name `o` is the ribbon `legName o = 3 o`, the host ribbon leaving that
  corner is `hostName o = 3 o + 1`; names `≡ 2 (mod 3)` are free for the old part.
* `LiveMap.corners`, `LiveMap.copies`: the physical skeleton (Section 14): one corner node per
  black dart (`P` on the shore L, `Q` on the shore R) and one COPY node per vertex.
* `Shape`: a replay state writes the live map: a well-formed drawing whose nodes are the
  skeleton corners and COPY nodes, the COPY nodes of detached vertices, the physical
  material (fringe trees, strips, junctions on physical edges) and old nodes of the replay
  table (owners, vacua, junctions, cups), natural for both passages; the leg and host ribbons have their one-letter
  words; every ribbon with a physical letter has a port at a skeleton, detached or physical
  node; the wiring record is well formed and the strand starts are those of the entrance (Lemmas 14.23 and 14.34).
* `StateDenotes`, `StateWithDetached`: `Shape` with no detached vertex, and with physical
  material only while a live vertex remains (the retirement invariant, Lemmas 14.22 and 14.23);
  `StateWithDetached` allows detached vertices.
* `terminalState_of_denotes`: at the end of the schedule (no dart left) a written state is a
  `TerminalState`, the input of the record block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record

/-- The core of a state: darts `0, …, count-1`, rotation and pairing, original names, face
colour (`true` black) and shore (`false` the shore L) of every dart. -/
structure LiveMap where
  count : ℕ
  rot : ℕ → ℕ
  pair : ℕ → ℕ
  name : ℕ → ℕ
  black : ℕ → Bool
  shore : ℕ → Bool

/-- Read the live map from a schedule state; face colour and shore are read on the
original dart. -/
def LiveMap.ofSchedule (s : NumericCheckerboardScheduleState) (faceBit shoreBit : ℕ → Bool) : LiveMap where
  count := s.1.2.1.1.length
  rot i := s.1.2.1.1.getD i 0
  pair i := s.1.2.1.2.getD i 0
  name i := s.1.1.getD i 0
  black i := faceBit (s.1.1.getD i 0)
  shore i := shoreBit (s.1.1.getD i 0)

/-- The leg ribbon of the black corner after an original dart. -/
def legName (o : ℕ) : ℕ := 3 * o

/-- The host ribbon leaving the black corner after an original dart. -/
def hostName (o : ℕ) : ℕ := 3 * o + 1

namespace LiveMap

variable (M : LiveMap) (L : PhysicalLabels)

/-- The face successor `rot ∘ pair`. -/
def face (i : ℕ) : ℕ := M.rot (M.pair i)

/-- The representative of the vertex of a dart: the least dart of its rotation orbit. -/
def vertex (i : ℕ) : ℕ := ((List.range (M.count + 1)).map fun k => M.rot^[k] i).foldl min i

/-- The darts of the live map, in order. -/
def darts : List ℕ := List.range M.count

/-- The black darts of the live map. -/
def blackDarts : List ℕ := M.darts.filter fun i => M.black i

/-- The vertex representatives: the darts that are least in their rotation orbit. -/
def vertexReps : List ℕ := M.darts.filter fun i => decide (M.vertex i = i)

/-- The corner label of a dart: the corner `Q` on the right shore and `P` on the left. -/
def cornerLabel (i : ℕ) : ℕ := if M.shore i then L.cornerQ else L.cornerP

/-- The strand letter of a dart: the right strand on the right shore and the left strand on the
left. -/
def letter (i : ℕ) : ℕ := if M.shore i then L.strandR else L.strandL

/-- The corner nodes: one per black dart, with its leg, the host ribbon it reads and the host
ribbon it writes. -/
def corners (hostIn : ℕ → ℕ) : List MacroVertex :=
  M.blackDarts.map fun i => cornerNode (M.cornerLabel L i) (legName (M.name i)) (hostIn i) (hostName (M.name i))

/-- The COPY nodes: one per vertex, with its legs. -/
def copies (legs : ℕ → List ℕ) : List MacroVertex := M.vertexReps.map fun v => copyNode L (legs v)

end LiveMap

/-- A physical letter. -/
def PhysicalLabels.IsPhysicalLetter (L : PhysicalLabels) (a : Letter) : Prop :=
  a.1 = L.strandL ∨ a.1 = L.strandR ∨ a.1 = L.host


/-! ## The physical material of a state (Section 14)

The physical material is of three kinds: **strips** (the passage of an old word through a
root edge, Lemma 14.23, `stripNode`) in chains on the stem of every corner and on the leg of every
fringe leaf; **fringe leaves** (a corner coupon on a host path whose leg runs, through its chain
of strips, to a decoder, Lemmas 14.11, 14.13, 14.20 and 14.23); and the decoders. Host ribbons are
otherwise bare: the host path after the corner of a black dart `i` passes the fringe leaves of
`i` in order and ends at the corner of the next dart `face i` of the face. -/

/-- One strip of a chain: the two `Y` ribbons, the next leg ribbon, and whether the strip reads
its leg in on the previous leg ribbon (`true`, the root side) or on the next one. -/
abbrev StripLink := ℕ × ℕ × ℕ × Bool

/-- The strips of a chain starting at the leg ribbon `prev`. -/
def linkNodes (label : ℕ) : ℕ → List StripLink → List MacroVertex
  | _, [] => []
  | prev, (y₁,y₂,next,fromRoot) :: rest =>
      (if fromRoot then stripNode label prev y₁ y₂ next else stripNode label next y₁ y₂ prev) ::
        linkNodes label next rest

/-- The leg ribbon at the end of a chain. -/
def linkEnd : ℕ → List StripLink → ℕ
  | prev, [] => prev
  | _, (_,_,next,_) :: rest => linkEnd next rest

/-- The leg ribbons of a chain, the first included. -/
def linkLegs : ℕ → List StripLink → List ℕ
  | prev, [] => [prev]
  | prev, (_,_,next,_) :: rest => prev :: linkLegs next rest

/-- A fringe leaf (Section 14): a decoder of the shore `shore` (`decoder`, its old `input` ribbon and
its `leg`), the chain of strips on the leg, and the corner coupon (`P` on the shore L, `Q` on
the shore R) on the host path from `hostIn` to `hostOut`. -/
structure FringeLeaf where
  shore : Bool
  decoder : ℕ
  input : ℕ
  leg : ℕ
  links : List StripLink
  hostIn : ℕ
  hostOut : ℕ

/-- The corner label of a shore. -/
def PhysicalLabels.corner (L : PhysicalLabels) (s : Bool) : ℕ := if s then L.cornerQ else L.cornerP

/-- The nodes of a fringe leaf. -/
def FringeLeaf.nodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (f : FringeLeaf) : List MacroVertex :=
  decoderNode f.decoder f.input f.leg :: (linkNodes (T.strip f.shore) f.leg f.links ++
    [cornerNode (T.L.corner f.shore) (linkEnd f.leg f.links) f.hostIn f.hostOut])

/-- A host path from the ribbon `start` to the ribbon `finish` through the listed fringe leaves. -/
def HostPath : ℕ → List FringeLeaf → ℕ → Prop
  | start, [], finish => finish = start
  | start, f :: fs, finish => f.hostIn = start ∧ HostPath f.hostOut fs finish

/-- A host passage (Section 14) of an old word on the host edge above a segment of a host cycle: the host
ribbon `hostIn` into the segment, the first ribbon `segIn` and the last ribbon `segOut` inside it, the ribbon
`hostOut` after it, and the two `Y` ribbons of the word. -/
structure HostPassage where
  hostIn : ℕ
  segIn : ℕ
  segOut : ℕ
  hostOut : ℕ
  yIn : ℕ
  yOut : ℕ

/-- The node of a host passage: ports `[hostIn, hostOut, yOut, segOut, segIn, yIn]` in the rotation of the drawing,
the port `yOut` read flagged. Between the two ends of the host path the `Y` ribbons lie in the two white faces at the
ends of the segment: `yIn` next to `hostIn` and `segIn`, `yOut` next to `segOut` and `hostOut`; the inside of the
segment lies between `segOut` and `segIn`. This is the order of a strip on a corner stem turned into the passage on the
segment of that corner (the two replacements keep the drawing plane). -/
def hostPassNode (label : ℕ) (g : HostPassage) : MacroVertex :=
  (.inl label,[(g.hostIn,false),(g.hostOut,false),(g.yOut,true),(g.segOut,false),(g.segIn,false),(g.yIn,false)])

/-- An item on a host path: a fringe leaf, or the opening or the closing of the segment of a host passage. -/
inductive HostItem where
  | leaf (f : FringeLeaf)
  | opens (g : HostPassage)
  | closes (g : HostPassage)

/-- The fringe leaf of an item. -/
def HostItem.leaf? : HostItem → Option FringeLeaf
  | .leaf f => some f
  | _ => none

/-- The host passage opened by an item. -/
def HostItem.opens? : HostItem → Option HostPassage
  | .opens g => some g
  | _ => none

/-- The host passage closed by an item. -/
def HostItem.closes? : HostItem → Option HostPassage
  | .closes g => some g
  | _ => none

/-- A host path from the ribbon `start` to the ribbon `finish` through the listed items: a fringe leaf reads the
ribbon and writes its `hostOut`; the opening of a passage reads `hostIn` and continues on `segIn`; the closing
reads `segOut` and continues on `hostOut`. -/
def HostPathI : ℕ → List HostItem → ℕ → Prop
  | start, [], finish => finish = start
  | start, .leaf f :: fs, finish => f.hostIn = start ∧ HostPathI f.hostOut fs finish
  | start, .opens g :: fs, finish => g.hostIn = start ∧ HostPathI g.segIn fs finish
  | start, .closes g :: fs, finish => g.segOut = start ∧ HostPathI g.hostOut fs finish

/-- **A host path without host passages** is a host path through its fringe leaves. -/
theorem hostPathI_map_leaf : ∀ (start : ℕ) (fs : List FringeLeaf) (finish : ℕ),
    HostPathI start (fs.map HostItem.leaf) finish ↔ HostPath start fs finish
  | _, [], _ => Iff.rfl
  | start, f :: fs, finish => by
      simp only [List.map_cons,HostPathI,HostPath]
      exact and_congr_right fun _ => hostPathI_map_leaf _ fs finish

/-- Items with no host passage are their fringe leaves. -/
theorem items_eq_map_leaf : ∀ (items : List HostItem), (∀ it ∈ items, it.opens? = none ∧ it.closes? = none) →
    items = (items.filterMap HostItem.leaf?).map HostItem.leaf
  | [], _ => rfl
  | it :: rest, h => by
      have ih := items_eq_map_leaf rest fun it' hit' => h it' (List.mem_cons_of_mem _ hit')
      obtain ⟨ho,hc⟩ := h it List.mem_cons_self
      cases it with
      | leaf f => simp only [List.filterMap_cons,HostItem.leaf?,List.map_cons]; rw [← ih]
      | opens g => simp [HostItem.opens?] at ho
      | closes g => simp [HostItem.closes?] at hc

/-- The words of a chain of strips of the strand letter `x`: one-letter leg ribbons, and two `Y`
ribbons of one word of old letters for each strip, based at the source one (Section 14). -/
def ChainWords (word : ℕ → Word) (oldLetters : List ℕ) (letterPath : ℕ → ℕ × ℕ) (x : ℕ) (prev : ℕ)
    (links : List StripLink) : Prop :=
  (∀ e ∈ linkLegs prev links, word e = [(x,false)]) ∧
    ∀ link ∈ links, word link.2.1 = word link.1 ∧ (∀ a ∈ word link.1, a.1 ∈ oldLetters) ∧
      PathChain letterPath 1 (word link.1)

/-- A decoder grafted at a detached root tree (Lemma 14.9): the chain of strips from the leg
`root` of the COPY node to the leg of the decoder of the shore `shore` with its old input. -/
structure GraftedDecoder where
  shore : Bool
  root : ℕ
  links : List StripLink
  decoder : ℕ
  input : ℕ

/-- The nodes of a grafted decoder. -/
def GraftedDecoder.nodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (g : GraftedDecoder) :
    List MacroVertex :=
  linkNodes (T.strip g.shore) g.root g.links ++ [decoderNode g.decoder g.input (linkEnd g.root g.links)]

/-- The old ribbons of a grafted decoder: its input and the two `Y` ribbons of every strip of its chain. -/
def GraftedDecoder.oldRibbons (g : GraftedDecoder) : List ℕ := g.input :: g.links.flatMap fun l => [l.1,l.2.1]

/-- Two darts lie on one face of the live map (one orbit of the face successor). -/
def LiveMap.SameFace (M : LiveMap) (d e : ℕ) : Prop := ∃ n, M.face^[n] d = e

/-- **The oriented face clause of a strip puts each of its `Y` ribbons on one of the two faces of the stem**, read
from the ribbons. -/
theorem LiveMap.sameFace_stem_or {M : LiveMap} {ribbonFace : ℕ → ℕ} {i w : ℕ} {link : StripLink}
    (outer : M.SameFace (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) (M.pair i))
    (inner : M.SameFace (ribbonFace (if link.2.2.2 then link.1 else link.2.1)) w) :
    (M.SameFace (ribbonFace link.1) (M.pair i) ∧ M.SameFace (ribbonFace link.2.1) w) ∨
      (M.SameFace (ribbonFace link.1) w ∧ M.SameFace (ribbonFace link.2.1) (M.pair i)) := by
  cases h : link.2.2.2
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at outer inner
    exact Or.inl ⟨outer, inner⟩
  · simp only [h, ↓reduceIte] at outer inner
    exact Or.inr ⟨inner, outer⟩

/-- **The physical material of a state** (Section 14), for given witnesses: the stem `stem i` from the COPY leg `root i`
of the corner of every black dart `i`, the fringe leaves `fringe i` and the items `items i` of its host path, the
grafted decoders `grafts` of the detached components, and the face `ribbonFace e` of every ribbon of old letters. -/
structure PhysicalData {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : MacroState)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (detached : List (List ℕ)) (physical old : List MacroVertex)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (items : ℕ → List HostItem)
    (grafts : List GraftedDecoder) (ribbonFace : ℕ → ℕ) : Prop where
  /-- The stem of the corner of every black dart `i` is a chain of strips from the leg `root i` of the COPY node of
  its vertex to the corner leg. -/
  ends : ∀ i ∈ M.blackDarts, linkEnd (root i) (stem i) = legName (M.name i)
  /-- The legs of the COPY node of a vertex are the roots of the corners at the vertex. -/
  copyLegs : ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root)
  /-- The legs of the COPY node of a vertex follow the rotation (Section 14): they are the roots of a list of the black
  darts at the vertex in which the dart after `i` is `rot (rot i)`, the next black dart around the vertex. -/
  copy_rot : ∀ v ∈ M.vertexReps, ∃ bs : List ℕ, bs.Perm (M.blackDarts.filter fun i => M.vertex i = v) ∧
    legs v = bs.map root ∧ ∀ i ∈ bs, bs.formPerm i = M.rot (M.rot i)
  /-- The fringe leaves of `i` are the leaves among its items, in order. -/
  leafItems : ∀ i ∈ M.blackDarts, (items i).filterMap HostItem.leaf? = fringe i
  /-- After the corner of `i` the host path passes the items of `i` (its fringe leaves and the openings and closings
  of host passages, Lemma 14.23) and reaches the corner of `face i`. -/
  paths : ∀ i ∈ M.blackDarts, HostPathI (hostName (M.name i)) (items i) (hostIn (M.face i))
  /-- Every host passage opened is closed once. -/
  passClosed : (M.blackDarts.flatMap fun i => (items i).filterMap HostItem.opens?).Perm
    (M.blackDarts.flatMap fun i => (items i).filterMap HostItem.closes?)
  /-- A host passage is opened and closed in one black face. -/
  passFaces : ∀ i ∈ M.blackDarts, ∀ j ∈ M.blackDarts, ∀ g, g ∈ (items i).filterMap HostItem.opens? →
    g ∈ (items j).filterMap HostItem.closes? → M.SameFace i j
  /-- The two `Y` ribbons of a host passage carry one word of old letters based at the source one, its segment
  ribbons and the host ribbon after it the host letter. -/
  passWords : ∀ i ∈ M.blackDarts, ∀ g ∈ (items i).filterMap HostItem.opens?,
    macroWord m.1 g.yOut = macroWord m.1 g.yIn ∧ g.yIn ≠ g.yOut ∧ (∀ a ∈ macroWord m.1 g.yIn, a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m.1 g.yIn) ∧ macroWord m.1 g.segIn = [(T.L.host,false)] ∧
    macroWord m.1 g.hostOut = [(T.L.host,false)]
  /-- The detached components are single-shore root trees (Section 42): the legs of the detached COPY nodes are the
  roots of the grafted decoders (Lemma 14.9). -/
  roots : detached.flatten.Perm (grafts.map GraftedDecoder.root)
  /-- The physical nodes are exactly the strips of the stems, the fringe leaves, the grafts and the nodes of the host
  passages. -/
  phys : physical.Perm ((M.blackDarts.flatMap fun i =>
    linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
      grafts.flatMap (GraftedDecoder.nodes T) ++
      (M.blackDarts.flatMap fun i => (items i).filterMap HostItem.opens?).map (hostPassNode T.hostPass))
  /-- A grafted decoder is a decoder of its shore, its chain carries its strand letter and old words based at the
  source one, and its input word is old and based at the source one. -/
  graftWords : ∀ g ∈ grafts, g.decoder ∈ T.decoders g.shore ∧
    ChainWords (macroWord m.1) T.oldLetters T.letterPath (T.L.strand g.shore) g.root g.links ∧
    (∀ a ∈ macroWord m.1 g.input, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m.1 g.input)
  /-- The grafts at one detached COPY node have one shore. -/
  graftShores : ∀ legs ∈ detached, ∀ g ∈ grafts, ∀ g' ∈ grafts, g.root ∈ legs → g'.root ∈ legs → g.shore = g'.shore
  /-- The legs of all grafts are distinct. -/
  graftLegs : (grafts.flatMap fun g => linkLegs g.root g.links).Nodup
  /-- Every stem carries its strand letter and old words based at the source one. -/
  chains : ∀ i ∈ M.blackDarts,
    ChainWords (macroWord m.1) T.oldLetters T.letterPath (T.L.strand (M.shore i)) (root i) (stem i)
  /-- A fringe leaf: a decoder of its shore, its strips read their leg in on the side of the decoder, its chain
  carries its strand letter and old words based at the source one, and its input word is old and based at the source
  one. -/
  leaves : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, f.decoder ∈ T.decoders f.shore ∧ (∀ l ∈ f.links, l.2.2.2 = true) ∧
    ChainWords (macroWord m.1) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links ∧
    (∀ a ∈ macroWord m.1 f.input, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m.1 f.input)
  /-- The `Y` ribbons of the stems are not old ribbons of fringe leaves (they run between the junctions of the
  stems). -/
  stemOld : ∀ i ∈ M.blackDarts, ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ y ∈ (stem i).flatMap (fun l => [l.1,l.2.1]),
    y ∉ f.input :: f.links.flatMap fun l => [l.1,l.2.1]
  /-- The `Y` ribbons of one stem are distinct. -/
  stemYs : ∀ i ∈ M.blackDarts, ((stem i).flatMap fun l => [l.1,l.2.1]).Nodup
  /-- Stems at different vertices share no `Y` ribbon. -/
  stemsApart : ∀ i ∈ M.blackDarts, ∀ j ∈ M.blackDarts, M.vertex i ≠ M.vertex j →
    ∀ y ∈ (stem i).flatMap (fun l => [l.1,l.2.1]), y ∉ (stem j).flatMap fun l => [l.1,l.2.1]
  /-- The old ribbons of all fringe leaves are distinct. -/
  leafOlds : (M.blackDarts.flatMap fun i => (fringe i).flatMap fun f => f.input :: f.links.flatMap fun l => [l.1,l.2.1]).Nodup
  /-- The host ribbon leaving every fringe leaf carries the host letter. -/
  hostOutWord : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, macroWord m.1 f.hostOut = [(T.L.host,false)]
  /-- Every ribbon of old letters lies in a white face of the live map (Lemma 14.23, physical graph). -/
  faceDarts : M.count ≠ 0 → ∀ e ∈ m.1.ribbonNames, (∃ a ∈ macroWord m.1 e, a.1 ∈ T.oldLetters) →
    ribbonFace e ∈ M.darts ∧ M.black (ribbonFace e) = false
  /-- The ports of an old node lie in one face. -/
  faceOld : ∀ v ∈ old, ∀ p ∈ v.2, ∀ p' ∈ v.2, M.SameFace (ribbonFace p.1) (ribbonFace p'.1)
  /-- The decoder and the strips of a fringe leaf after the corner of `i` lie in the white face `pair i` across the
  host path (read from `pair i`, so the faces of its ribbons are darts of the map). -/
  faceLeaves : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, M.SameFace (M.pair i) (ribbonFace f.input) ∧
    ∀ link ∈ f.links, M.SameFace (M.pair i) (ribbonFace link.1) ∧ M.SameFace (M.pair i) (ribbonFace link.2.1)
  /-- The two `Y` ribbons of a strip on the stem of `i` lie in the two white faces on either side of the stem: the
  outer ribbon (the second `Y` ribbon of a strip that reads its leg from the root, the first of one that reads it from
  the corner) in the face after `i`, that of `pair i`, and the inner ribbon in the face before `i`, that of the dart `w`
  with `rot w = i` (Theorem 14.10 and Lemma 14.23: only the inner side of a strip on a deleted stem is a lead of the
  disk); each is read from that dart, so the faces of the ribbons are darts of the map. -/
  faceStems : ∀ i ∈ M.blackDarts, ∀ link ∈ stem i, ∃ w ∈ M.darts, M.rot w = i ∧
    M.SameFace (M.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
    M.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1))
  /-- The old ribbons of the grafts at one detached COPY node lie in one face. -/
  faceGrafts : ∀ legs ∈ detached, ∀ g ∈ grafts, ∀ g' ∈ grafts, g.root ∈ legs → g'.root ∈ legs →
    ∀ e ∈ g.oldRibbons, ∀ e' ∈ g'.oldRibbons, M.SameFace (ribbonFace e) (ribbonFace e')

/-- **The state writes the live map** (Section 14), over the replay table `T`.
`hostIn i` is the host ribbon read by the corner of `i` (the host ribbon of the previous
corner of the face when the host path is bare); `legs v` are the legs of the COPY node of
`v`; `detached` lists the legs of the COPY nodes of vertices without live incidence;
`physical` the fringe trees, strips and physical junctions; `old` the owners, vacua, old
junctions and cups: old nodes of the table, each coupon node natural for every passage or a vacuum
standing alone (Theorem 14.10; no bounded local map of the record occurs in a replay state: the old part
of the state of Lemma 14.23 consists of packet words, owners and current vacua), owners in the owner form of
Lemma 14.20. Every letter is old or physical, and the island probes
are recipes on old material and the two rails (Lemmas 14.36 and 14.37). The drawing is plane, with its
nesting record (Lemma 14.23). -/
structure Shape {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (entrance : MacroState) (M : LiveMap) (m : MacroState)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (detached : List (List ℕ)) (physical old : List MacroVertex) : Prop where
  wellFormed : m.1.WellFormed
  plane : m.1.IsPlaneDrawing m.nesting
  nodes : m.1.2.2.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ detached.map (copyNode T.L) ++ physical ++ old)
  legWord : ∀ i ∈ M.blackDarts, macroWord m.1 (legName (M.name i)) = [(M.letter T.L i,false)]
  hostWord : ∀ i ∈ M.blackDarts, macroWord m.1 (hostName (M.name i)) = [(T.L.host,false)]
  oldNodes : ∀ v ∈ old, T.RecordNode m.1 v
  oldNatural : ∀ v ∈ old, (∃ l, v.1 = .inl l) → T.NaturalNode m.1 v ∨ T.VacuumNode v
  normalForm : ∀ v ∈ old, ∀ recipe, v.1 = .inr recipe → T.OwnerForm m.1.1 recipe
  letters : ∀ e ∈ m.1.ribbonNames, ∀ a ∈ macroWord m.1 e, a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a
  /-- The old nodes touch only ribbons of old letters (so every ribbon carrying a physical letter touches a
  corner, a COPY node or a physical node, `Shape.physicalLetters_of_oldPorts`). -/
  oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m.1 p.1, a.1 ∈ T.oldLetters
  /-- Every ribbon of old letters carries a word based at the source one (Lemma 14.20: every exposed old strand is
  an H-packet word; the moves write whole based words between junctions, Lemma 14.23). -/
  oldBased : ∀ e ∈ m.1.ribbonNames, (∀ a ∈ macroWord m.1 e, a.1 ∈ T.oldLetters) →
    PathChain T.letterPath 1 (macroWord m.1 e)
  /-- The ribbons of the entrance are named by the wiring record (so new names, above the base of the state,
  carry the empty labelled word, `replay_fresh_empty`). -/
  entranceNames : ∀ e ∈ entrance.1.2.1.map Prod.fst, e ∈ recordNames m.wiring
  probes : ∀ p ∈ m.probes, T.IslandRecipe m.1.1 p
  /-- The island probes read addresses of the word program (Lemma 14.23: the word program is
  persistent, and the moves only
  append word nodes). -/
  probesWithin : ∀ p ∈ m.probes, p.Within m.1.1.length
  wiring : WiringWellFormed m.wiring
  /-- The strand starts lie on ribbons named by the wiring record (Lemma 14.34: the entrance ribbons, listed by their
  continuations, and the wires born later, each listed by a continuation onto itself). -/
  strands : ∀ st ∈ m.strands, st.1 ∈ recordNames m.wiring
  /-- Every ribbon of old letters has ends with opposite flags (`Macro.OppositeEnds` on the old
  wires; the physical ribbons of one letter read alike at both ends, their values do not depend on
  the flag). -/
  opposite : ∀ e ∈ m.1.ribbonNames, (∀ a ∈ macroWord m.1 e, a.1 ∈ T.oldLetters) →
    (e,false) ∈ m.1.2.2.flatMap Prod.snd ∧ (e,true) ∈ m.1.2.2.flatMap Prod.snd
  /-- The replay of the wiring record from labelled words that agree with those of the entrance state on its
  ribbons, and whose positions are the strand starts, reproduces every ribbon word of old letters
  (Lemmas 14.23 and 14.34; the physical strands are erased from the record; a wire born by an ungluing, Theorem 14.10,
  has a new name, reads its current letter and starts a new strand). -/
  history : ∃ W : ℕ → Word, (∀ e ∈ entrance.1.2.1.map Prod.fst, W e = entranceWords entrance e) ∧ m.StartsOf W ∧
    m.ReplaysOld T.oldLetters (replayRecord (entranceLabel W) m.wiring)
  /-- The physical material (Section 14): the stems, host paths, fringe leaves, host passages, grafted decoders and the
  face assignment of `PhysicalData`, for some witnesses. -/
  physicalClause : ∃ (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (items : ℕ → List HostItem) (grafts : List GraftedDecoder) (ribbonFace : ℕ → ℕ),
    PhysicalData T M m hostIn legs detached physical old root stem fringe items grafts ribbonFace

variable {K : Type} [Field K] [StarRing K]

/-- A letter of a port word is a letter of the ribbon, up to orientation. -/
theorem mem_portWord_fst (word : ℕ → Word) (p : ℕ × Bool) {a : Letter} (h : a ∈ portWord word p) :
    ∃ b ∈ word p.1, b.1 = a.1 := by
  unfold portWord at h
  split_ifs at h
  · simp only [SymPlGH.NativeOwner.WordNode.dualWord,List.mem_map,List.mem_reverse] at h
    obtain ⟨⟨n,f⟩,hb,rfl⟩ := h
    exact ⟨(n,f),hb,rfl⟩
  · exact ⟨a,h,rfl⟩

/-- **A node with the same port words touches ribbons of the same letters**: the clause `oldPorts` survives a
renaming of the ports along ribbons with equal words. -/
theorem oldPorts_of_portWords (letters : List ℕ) (v v' : MacroVertex) (word word' : ℕ → Word)
    (same : v'.2.flatMap (portWord word') = v.2.flatMap (portWord word))
    (h : ∀ p ∈ v.2, ∀ a ∈ word p.1, a.1 ∈ letters) : ∀ p ∈ v'.2, ∀ a ∈ word' p.1, a.1 ∈ letters := by
  intro p hp a ha
  obtain ⟨x,hx,hxa⟩ : ∃ x ∈ portWord word' p, x.1 = a.1 := by
    unfold portWord
    split_ifs
    · exact ⟨(a.1,!a.2),List.mem_map.mpr ⟨a,List.mem_reverse.mpr ha,rfl⟩,rfl⟩
    · exact ⟨a,ha,rfl⟩
  have : x ∈ v.2.flatMap (portWord word) := by rw [← same]; exact List.mem_flatMap.mpr ⟨p,hp,hx⟩
  obtain ⟨q,hq,hxq⟩ := List.mem_flatMap.mp this
  obtain ⟨b,hb,hbx⟩ := mem_portWord_fst word q hxq
  rw [← hxa,← hbx]
  exact h q hq b hb

/-- **The ribbons of physical letters touch corners, COPY nodes or physical nodes** (for
Lemma 14.34): an old node touches
only ribbons of old letters, and the physical letters are not old. -/
theorem Shape.physicalLetters_of_oldPorts {T : ReplayTable K} {entrance : MacroState} {M : LiveMap}
    {m : MacroState} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M m hostIn legs detached physical old) :
    ∀ e ∈ m.1.ribbonNames, (∃ a ∈ macroWord m.1 e, T.L.IsPhysicalLetter a) →
      ∃ v ∈ M.corners T.L hostIn ++ M.copies T.L legs ++ detached.map (copyNode T.L) ++ physical,
        e ∈ v.2.map Prod.fst := by
  intro e he ⟨a,ha,hphys⟩
  have two := shape.wellFormed.twice e he
  obtain ⟨v,hv,hev⟩ : ∃ v ∈ m.1.2.2, e ∈ v.2.map Prod.fst := by
    have : e ∈ m.1.2.2.flatMap fun v => v.2.map Prod.fst := List.count_pos_iff.mp (by omega)
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp this
    exact ⟨v,hv,h⟩
  have hv' := shape.nodes.subset hv
  rcases List.mem_append.mp hv' with h | h
  · exact ⟨v,h,hev⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hev
    have := shape.oldPorts v h p hp a ha
    obtain ⟨n₁,n₂,n₃⟩ := T.physicalLetters
    rcases hphys with e' | e' | e' <;> rw [e'] at this
    · exact absurd this n₁
    · exact absurd this n₂
    · exact absurd this n₃

/-- A list of empty lists flattens to the empty list. -/
@[simp] theorem flatMap_fun_nil {α β : Type} (l : List α) : (l.flatMap fun _ => ([] : List β)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

/-- The fringe leaves as items open no host passage. -/
@[simp] theorem filterMap_opens_map_leaf (fs : List FringeLeaf) : (fs.map HostItem.leaf).filterMap HostItem.opens? = [] := by
  simp [List.filterMap_map,Function.comp_def,HostItem.opens?]

/-- The fringe leaves as items close no host passage. -/
@[simp] theorem filterMap_closes_map_leaf (fs : List FringeLeaf) :
    (fs.map HostItem.leaf).filterMap HostItem.closes? = [] := by
  simp [List.filterMap_map,Function.comp_def,HostItem.closes?]

/-- The fringe leaves of the fringe leaves as items. -/
@[simp] theorem filterMap_leaf_map_leaf (fs : List FringeLeaf) : (fs.map HostItem.leaf).filterMap HostItem.leaf? = fs := by
  simp [List.filterMap_map,Function.comp_def,HostItem.leaf?]

/-- **The physical clause of a state with no host passage** (for Lemma 14.13): when no physical node
is a host passage, the
host path after the corner of every black dart passes its fringe leaves alone, and the physical nodes are the strips,
fringe leaves and grafts; the other fields are those of `PhysicalData`. -/
theorem Shape.plainClause {T : ReplayTable K} {entrance : MacroState} {M : LiveMap} {m : MacroState}
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M m hostIn legs detached physical old)
    (noPass : ∀ v ∈ physical, v.1 ≠ .inl T.hostPass) :
    ∃ (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (items : ℕ → List HostItem)
      (grafts : List GraftedDecoder) (ribbonFace : ℕ → ℕ),
      PhysicalData T M m hostIn legs detached physical old root stem fringe items grafts ribbonFace ∧
      (∀ i ∈ M.blackDarts, HostPath (hostName (M.name i)) (fringe i) (hostIn (M.face i))) ∧
      physical.Perm ((M.blackDarts.flatMap fun i =>
        linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
          grafts.flatMap (GraftedDecoder.nodes T)) := by
  obtain ⟨root,stem,fringe,items,grafts,rf,D⟩ := shape.physicalClause
  have hphys := D.phys
  -- no host passage is opened or closed
  have noOpen : (M.blackDarts.flatMap fun i => (items i).filterMap HostItem.opens?) = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun g hg => noPass (hostPassNode T.hostPass g) ?_ rfl
    exact hphys.symm.subset (List.mem_append_right _ (List.mem_map_of_mem hg))
  have noClose : (M.blackDarts.flatMap fun i => (items i).filterMap HostItem.closes?) = [] := by
    have pairing := D.passClosed
    rw [noOpen] at pairing; exact (List.Perm.nil_eq pairing).symm
  rw [noOpen,List.map_nil,List.append_nil] at hphys
  have hPath : ∀ i ∈ M.blackDarts, HostPath (hostName (M.name i)) (fringe i) (hostIn (M.face i)) := by
    intro i hi
    have hf := D.leafItems i hi
    have hp := D.paths i hi
    have plain : items i = (fringe i).map HostItem.leaf := by
      rw [← hf]
      refine items_eq_map_leaf _ fun it hit => ⟨?_,?_⟩
      · cases h : it.opens? with
        | none => rfl
        | some g =>
            have : g ∈ M.blackDarts.flatMap fun i => (items i).filterMap HostItem.opens? :=
              List.mem_flatMap.mpr ⟨i,hi,List.mem_filterMap.mpr ⟨it,hit,h⟩⟩
            rw [noOpen] at this; exact absurd this List.not_mem_nil
      · cases h : it.closes? with
        | none => rfl
        | some g =>
            have : g ∈ M.blackDarts.flatMap fun i => (items i).filterMap HostItem.closes? :=
              List.mem_flatMap.mpr ⟨i,hi,List.mem_filterMap.mpr ⟨it,hit,h⟩⟩
            rw [noClose] at this; exact absurd this List.not_mem_nil
    rw [plain] at hp
    exact (hostPathI_map_leaf _ _ _).mp hp
  exact ⟨root,stem,fringe,items,grafts,rf,D,hPath,hphys⟩

/-- `Denotes` of Lemma 14.23: the state writes the live map, no vertex is detached, and physical
material survives only while a live vertex remains (retirement invariant, Lemma 14.22). -/
def StateDenotes (T : ReplayTable K) (entrance : MacroState) (M : LiveMap) (m : MacroState) : Prop :=
  ∃ hostIn legs physical old, Shape T entrance M m hostIn legs [] physical old ∧ (M.count = 0 → physical = [])

/-- The state of Lemma 14.23 before the completion of newly detached trees (for Lemma 14.22). -/
def StateWithDetached (T : ReplayTable K) (entrance : MacroState) (M : LiveMap) (m : MacroState) : Prop :=
  ∃ hostIn legs detached physical old, Shape T entrance M m hostIn legs detached physical old

/-- The history field gives the history from the words of the starts, once every letter is old. -/
theorem Shape.starts_history {T : ReplayTable K} {entrance : MacroState} {M : LiveMap} {m : MacroState}
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M m hostIn legs detached physical old)
    (oldLetters : ∀ e ∈ m.1.ribbonNames, ∀ a ∈ macroWord m.1 e, a.1 ∈ T.oldLetters) : m.StartsHistory :=
  let ⟨W,_,hs,h⟩ := shape.history
  ⟨W,hs,h.replays_to oldLetters⟩

/-- A written state replays from labelled words that agree with those of its entrance on the ribbons of the
entrance and whose positions are its strand starts. -/
theorem StateDenotes.replays {T : ReplayTable K} {entrance : MacroState} {M : LiveMap} {m : MacroState}
    (h : StateDenotes T entrance M m) :
    ∃ W : ℕ → Word, (∀ e ∈ entrance.1.2.1.map Prod.fst, W e = entranceWords entrance e) ∧ m.StartsOf W ∧
      m.ReplaysOld T.oldLetters (replayRecord (entranceLabel W) m.wiring) := by
  obtain ⟨_,_,_,_,shape,_⟩ := h
  exact shape.history

/-- **The final state is terminal**: with no dart left, a written state is a well-formed
drawing of old material only (the input of the record block, `RecordObligations`). -/
theorem terminalState_of_denotes {T : ReplayTable K} {entrance : MacroState} {M : LiveMap} {m : MacroState}
    (empty : M.count = 0) (h : StateDenotes T entrance M m) : TerminalState T m := by
  obtain ⟨hostIn,legs,physical,old,shape,retired⟩ := h
  have none : M.darts = [] := by simp [LiveMap.darts,empty]
  have noCorners : M.corners T.L hostIn = [] := by simp [LiveMap.corners,LiveMap.blackDarts,none]
  have noCopies : M.copies T.L legs = [] := by simp [LiveMap.copies,LiveMap.vertexReps,none]
  have noPhysical := retired empty
  have onlyOld : ∀ v ∈ m.1.2.2, v ∈ old := by
    intro v hv
    have := shape.nodes.subset hv
    simpa [noCorners,noCopies,noPhysical] using this
  have oldLetters : ∀ e ∈ m.1.ribbonNames, ∀ a ∈ macroWord m.1 e, a.1 ∈ T.oldLetters := by
    intro e he a ha
    rcases shape.letters e he a ha with h | h
    · exact h
    · obtain ⟨v,hv,_⟩ := shape.physicalLetters_of_oldPorts e he ⟨a,ha,h⟩
      simp [noCorners,noCopies,noPhysical] at hv
  exact ⟨shape.wellFormed,shape.plane,oldLetters,fun v hv => shape.oldNodes v (onlyOld v hv),
    fun v hv hl => (shape.oldNatural v (onlyOld v hv) hl).elim Or.inl fun h => Or.inr (Or.inr h),
    fun v hv => shape.normalForm v (onlyOld v hv),shape.probes,
    shape.wiring,fun e he => shape.opposite e he (oldLetters e he),
    shape.starts_history oldLetters⟩

/-- **The island probes of a written state read addresses of its word program.** -/
theorem probesWithin_of_denotes {T : ReplayTable K} {entrance : MacroState} {M : LiveMap} {m : MacroState}
    (h : StateDenotes T entrance M m) : ∀ p ∈ m.probes, p.Within m.1.1.length := by
  obtain ⟨_,_,_,_,shape,_⟩ := h
  exact shape.probesWithin

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- The face colours of the original map of an input (the computed checkerboard). -/
def originalFaceBit (x : Input D) (o : ℕ) : Bool := (List.ofFn (computedCheckerboardBit (board D x))).getD o false

/-- The live map at row `clock` of the schedule of an input, with a shore reading `shoreBit`
of its original darts. -/
def liveMapAt (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ) : LiveMap :=
  LiveMap.ofSchedule (fieldedEvenCheckerboardSchedulePrefix D.residuePalette x.val.val (List.replicate clock ()))
    (originalFaceBit x) (shoreBit x)

end SymPlGH.Record.Direct
