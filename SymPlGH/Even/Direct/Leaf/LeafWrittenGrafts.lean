module

public import SymPlGH.Even.Direct.Leaf.LeafPetalWriter
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextAData
public import SymPlGH.Even.Direct.Degree.DegreeTwoWritten

/-!
# The data written with detached COPY nodes after a black leaf petal

See Section 14. After a black leaf petal the COPY node
of the leaf has no live incidence; when leaves of the other shore than the hub were grafted onto it, it stays as a
detached COPY node whose legs are the roots of the grafted decoders. When the hub has degree two as well, the COPY node
of the hub is detached too, with the leaves of its shore grafted onto it. `WrittenGrafts` is `WrittenData` with these
detached COPY nodes among the nodes and their grafted decoders among the physical nodes (the clauses `roots`,
`graftWords`, `graftShores` and `graftLegs` of `PhysicalData`).

* `WrittenGrafts`, `WrittenData.to_grafts`.
* `clearGraft`: a grafted decoder after the clearing of its COPY node.
* `sweepGraftsV`, `sweepGraftsU`: the decoders grafted by the sweep onto the COPY node of the leaf, and of the hub of a
  digon.
* `graftsPetal`, `detachedPetal`: the grafts and the detached COPY node after a black leaf petal whose hub has degree at
  least three; `digonStepU`, `graftsDigon`, `detachedDigon`: the same when the hub has degree two.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The data of a state that writes the live map with detached COPY nodes** (for Lemma 14.13): the data
of `WrittenData`, with the COPY nodes on the lists `detached` among the nodes and the grafted decoders `grafts` among
the physical nodes; the legs of the detached COPY nodes are the roots of the grafted decoders, a grafted decoder is a
decoder of its shore whose chain carries its strand letter and old words based at the source one and whose input word
is old and based at the source one, the grafts at one detached COPY node have one shore, and the legs of all grafts are
distinct. -/
structure WrittenGrafts {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (detached : List (List ℕ)) (grafts : List GraftedDecoder)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) :
    Prop where
  wf : m.WellFormed
  coloured : M.Coloured
  shored : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i
  nodes : m.2.2.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ detached.map (copyNode T.L) ++ physical ++ old)
  phys : physical.Perm ((M.blackDarts.flatMap fun i =>
    linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
      grafts.flatMap (GraftedDecoder.nodes T))
  ends : ∀ i ∈ M.blackDarts, linkEnd (root i) (stem i) = legName (M.name i)
  copyLegs : ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root)
  copy_rot : ∀ v ∈ M.vertexReps, ∃ bs : List ℕ, bs.Perm (M.blackDarts.filter fun i => M.vertex i = v) ∧
    legs v = bs.map root ∧ ∀ i ∈ bs, bs.formPerm i = M.rot (M.rot i)
  paths : ∀ i ∈ M.blackDarts, HostPath (hostName (M.name i)) (fringe i) (hostIn (M.face i))
  chains : ∀ i ∈ M.blackDarts,
    ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (M.shore i)) (root i) (stem i)
  leaves : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, f.decoder ∈ T.decoders f.shore ∧ (∀ l ∈ f.links, l.2.2.2 = true) ∧
    ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links ∧
    (∀ a ∈ macroWord m f.input, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m f.input)
  hostWord : ∀ i ∈ M.blackDarts, macroWord m (hostName (M.name i)) = [(T.L.host,false)]
  hostOutWord : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, macroWord m f.hostOut = [(T.L.host,false)]
  stemOld : ∀ i ∈ M.blackDarts, ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ y ∈ (stem i).flatMap (fun l => [l.1,l.2.1]),
    y ∉ f.input :: f.links.flatMap fun l => [l.1,l.2.1]
  stemYs : ∀ i ∈ M.blackDarts, ((stem i).flatMap fun l => [l.1,l.2.1]).Nodup
  stemsApart : ∀ i ∈ M.blackDarts, ∀ j ∈ M.blackDarts, M.vertex i ≠ M.vertex j →
    ∀ y ∈ (stem i).flatMap (fun l => [l.1,l.2.1]), y ∉ (stem j).flatMap fun l => [l.1,l.2.1]
  leafOlds : (M.blackDarts.flatMap fun i =>
    (fringe i).flatMap fun f => f.input :: f.links.flatMap fun l => [l.1,l.2.1]).Nodup
  roots : detached.flatten.Perm (grafts.map GraftedDecoder.root)
  graftWords : ∀ g ∈ grafts, g.decoder ∈ T.decoders g.shore ∧
    ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand g.shore) g.root g.links ∧
    (∀ a ∈ macroWord m g.input, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m g.input)
  graftShores : ∀ legs ∈ detached, ∀ g ∈ grafts, ∀ g' ∈ grafts, g.root ∈ legs → g'.root ∈ legs → g.shore = g'.shore
  graftLegs : (grafts.flatMap fun g => linkLegs g.root g.links).Nodup

/-- **A state that writes the live map writes it without detached COPY nodes.** -/
theorem WrittenData.to_grafts {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro}
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) :
    WrittenGrafts T M m hostIn legs [] [] physical old root stem fringe where
  wf := W.wf
  coloured := W.coloured
  shored := W.shored
  nodes := W.nodes
  phys := by simpa using W.phys
  ends := W.ends
  copyLegs := W.copyLegs
  copy_rot := W.copy_rot
  paths := W.paths
  chains := W.chains
  leaves := W.leaves
  hostWord := W.hostWord
  hostOutWord := W.hostOutWord
  stemOld := W.stemOld
  stemYs := W.stemYs
  stemsApart := W.stemsApart
  leafOlds := W.leafOlds
  roots := List.Perm.refl _
  graftWords := fun _ h => absurd h List.not_mem_nil
  graftShores := fun _ h => absurd h List.not_mem_nil
  graftLegs := List.nodup_nil

/-- **A grafted decoder after the clearing `ts` of its COPY node** (for Lemma 14.13), the chain `ts` in the order of the
crossing (`revChain` of the chain of `clearOpt`), entered on the wire `B`: rooted at the new leg of its old leg, its
chain led by the strip moved onto the old leg. -/
def clearGraft (B : ℕ) (ts : List (ℕ × ℕ × ℕ)) (g : GraftedDecoder) : GraftedDecoder :=
  { g with root := clearLeg ts g.root, links := ((clearLinks B ts).lookup g.root).toList ++ g.links }

/-- **The decoders grafted onto the COPY node of the leaf by the sweep of a black leaf petal**
(Lemma 14.9), in the order
of their legs: a leaf of the shore other than `s` passes the rest of the interval and is grafted just before the corner
of the face at the leaf, its chain extended by the strip from the piece `sweepName base (k+1) 0` cut from the wire `y₂`
to the new leg `sweepName base (k+1) 1`. -/
def sweepGraftsV (s : Bool) (base : ℕ) : ℕ → ℕ → List FringeLeaf → ℕ → ℕ → List GraftedDecoder
  | 0, _, _, _, _ => []
  | _ + 1, _, [], _, _ => []
  | n + 1, k, f :: rest, y₂, vIn =>
    if f.shore = s then sweepGraftsV s base n (k+1) rest y₂ vIn
    else
      graftOf (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn)
          (sweepName base (k+1) 0) y₂ (sweepName base (k+1) 1) ::
        sweepGraftsV s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
          (sweepName base (k+1) 0)
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn

/-- **The decoders grafted onto the COPY node of the hub by the sweep of a digon** (Lemmas 14.9 and 14.11), in the order
of their legs (the last graft first): a leaf of the shore `s` is grafted just after the corner of the face at the hub,
its chain extended by the strip from the wire `y₁` to the piece `sweepName base k 0` cut from it, on the new leg
`sweepName base k 1`. -/
def sweepGraftsU (s : Bool) (base : ℕ) : ℕ → ℕ → List FringeLeaf → ℕ → List GraftedDecoder
  | 0, _, _, _ => []
  | _ + 1, _, [], _ => []
  | n + 1, k, f :: rest, y₁ =>
    if f.shore = s then
      sweepGraftsU s base n (k+1) rest (sweepName base k 0) ++ [graftOf f y₁ (sweepName base k 0) (sweepName base k 1)]
    else
      sweepGraftsU s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) y₁

section Petal

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ)

/-- The legs of the COPY node of the leaf at the end of the sweep of a black leaf petal whose hub has degree at least
three: those of the grafted decoders. -/
def petalLegsV : List ℕ :=
  (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
    (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1.others

/-- **The grafted decoders after a black leaf petal whose hub has degree at least three** (Lemma 14.9): the decoders
grafted onto the COPY node of the leaf by the sweep, after the clearing of the stem of the leaf at the step `8 + 2n`
(none when every leaf of the interval has the shore of the hub). -/
def graftsPetal : List GraftedDecoder :=
  (sweepGraftsV (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
    (sweepName b 1 2) (passIn (fringe d) (hostIn d) (hostName (M.name d)))).map
    (clearGraft (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
      (revChain (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
        (petalLegsV M hostIn legs root stem fringe d b) 0)))

/-- **The detached COPY node after a black leaf petal whose hub has degree at least three** (for Lemma 14.13):
that of the leaf on the new legs of the clearing of its stem, when a leaf of the other shore than the hub was grafted
onto it; none otherwise. -/
def detachedPetal : List (List ℕ) :=
  if ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d) then []
  else [(clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
    (petalLegsV M hostIn legs root stem fringe d b) 0).map (·.2.1)]

end Petal

section Digon

variable (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
  (d b : ℕ)

/-- The two endpoints of a digon at the end of its sweep (Lemmas 14.9 and 14.11): the hub, the leaf and the host ribbon
read by the corner of the leaf. -/
def digonEnd : GraftSide × GraftSide × ℕ :=
  sweepEndT (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
    (leafSide (root (M.face d)) (stem (M.face d)) b 4)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))

/-- The step of the clearing of the stem of the hub at the closing of a digon: `8 + 2n`, after the clearing of the stem
of the leaf at that step when the leaf received grafts. -/
def digonStepU : ℕ :=
  if (digonEnd M hostIn root stem fringe d b).2.1.others = [] then 8 + 2 * (tag1Interval M hostIn fringe d b).length
  else 8 + 2 * (tag1Interval M hostIn fringe d b).length + 1

/-- **The grafted decoders after a black leaf petal whose hub has degree two** (Lemmas 14.9 and 14.11): those of the
leaf, after the clearing of its stem at the step `8 + 2n`, then those of the hub, after the clearing of its stem at the
step `digonStepU`. -/
def graftsDigon : List GraftedDecoder :=
  (sweepGraftsV (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
    (sweepName b 1 2) (passIn (fringe d) (hostIn d) (hostName (M.name d)))).map
    (clearGraft (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
      (revChain (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
        (digonEnd M hostIn root stem fringe d b).2.1.others 0))) ++
  (sweepGraftsU (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
    (sweepName b 4 1)).map
    (clearGraft (sweepName b (digonStepU M hostIn root stem fringe d b) 0)
      (revChain (clearChain b (digonStepU M hostIn root stem fringe d b)
        (digonEnd M hostIn root stem fringe d b).1.others 0)))

/-- **The detached COPY nodes after a black leaf petal whose hub has degree two** (for Lemma 14.13):
that of the leaf and that of the hub, each on the new legs of the clearing of its stem, when it received grafts. -/
def detachedDigon : List (List ℕ) :=
  (if (digonEnd M hostIn root stem fringe d b).2.1.others = [] then []
    else [(clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
      (digonEnd M hostIn root stem fringe d b).2.1.others 0).map (·.2.1)]) ++
  (if (digonEnd M hostIn root stem fringe d b).1.others = [] then []
    else [(clearChain b (digonStepU M hostIn root stem fringe d b)
      (digonEnd M hostIn root stem fringe d b).1.others 0).map (·.2.1)])

end Digon

end SymPlGH.Record.Direct
