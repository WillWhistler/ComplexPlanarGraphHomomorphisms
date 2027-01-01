module

public import SymPlGH.Even.Direct.Leaf.LeafWrittenGrafts
public import SymPlGH.Even.Direct.Bigon.BigonNextData
public import SymPlGH.Even.Direct.BlackLeafCut

/-!
# The data written after the black leaf petal at a hub of degree at least three

See Section 14. After the black leaf
petal at `d` (the leaf `v` of `d` of degree two, both its edges to the hub, `e = face d` the corner at the hub,
`ay = rot (rot e)` the bare corner after `e`), the live map after the vertex cut is written as follows. The leaf has no
dart left; its COPY node is the detached COPY node of `detachedPetal`, with the grafts of `graftsPetal`. A dart at the
hub other than `ay` has received the strips moved through the COPY node of the hub by the three clearings there: the
clearing of the preparation of the corner of the face (step 5), that of the bare corner (step 6) and the clearing that
closes the face (`tag2StepY`: step `8 + 2n + 1` after the clearing of the stem of the leaf onto its grafts at step
`8 + 2n`, step `8 + 2n` when the leaf receives no graft); its root is the new leg of the last one and its stem begins
with the three moved strips. The bare corner `ay` receives the one strip of the closing clearing. The leaves slid to
the hub lie at the end of the host path of `pair (rot e)`, the black dart before `ay` in its face, in the order of the
sweep (`sweepSlidU2`); every other dart keeps its stem and its fringe leaves. The bare corner `ay` reads the fresh host
ribbon of step 0 when a leaf was slid to it; every other corner reads its host ribbon.

* `sweepSlidU2`, `tag2Track`, `tag2Merge`, `tag2SlidU`, `tag2StepY`, `tag2ChainCY`.
* `tag2HostIn`, `tag2Root`, `tag2Stem`, `tag2Fringe`: the data at a dart before the cut; `hostInPetal`, `rootPetal`,
  `stemPetal`, `fringePetal`: the same read through `srcA` at a dart after the cut; `legsPetal`, `physicalPetal`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The leaves slid to the bare corner of the hub by the sweep of the black leaf petal**, in the order of the sweep,
each renamed by the slides after it: they lie on the host path into the bare corner of the hub, the last one next to
it. A leaf of the other shore is grafted and slides nowhere. -/
def sweepSlidU2 (s : Bool) (base : ℕ) : ℕ → ℕ → List FringeLeaf → SlideSide → GraftSide → List FringeLeaf
  | 0, _, _, _, _ => []
  | _ + 1, _, [], _, _ => []
  | n + 1, k, f :: rest, U, V =>
    if f.shore = s then
      (slideLeafBefore f U.y₁ (sweepName base k 3) (sweepName base k 2) (sweepName base k 1) U.bin).renameAll
          (sweepTrackName2 s base n (k+1) rest { U with y₁ := sweepName base k 0 } V) ::
        sweepSlidU2 s base n (k+1) rest { U with y₁ := sweepName base k 0 } V
    else
      sweepSlidU2 s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
        { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] }

section Data

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ)

/-- The renaming of the sweep of the black leaf petal. -/
def tag2Track : ℕ → ℕ :=
  sweepTrackName2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
    (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)

/-- The renaming of the merge that ends the black leaf petal: the host ribbon after the two-leg COPY node of `ay`, as
renamed by the sweep, is merged into the host ribbon before it. -/
def tag2Merge : ℕ → ℕ :=
  mergeRename [(tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))),
    tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4))]

/-- The leaves slid to the bare corner `ay` by the sweep of the black leaf petal, in the order of the sweep. -/
def tag2SlidU : List FringeLeaf :=
  sweepSlidU2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
    (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)

/-- The step of the clearing that closes the face at the hub: `8 + 2n` when every leaf of the interval has the shore of
the hub (the leaf receives no graft), `8 + 2n + 1` otherwise (after the clearing of the stem of the leaf onto its
grafts at the step `8 + 2n`). -/
def tag2StepY : ℕ :=
  if ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d) then
    8 + 2 * (tag1Interval M hostIn fringe d b).length
  else 8 + 2 * (tag1Interval M hostIn fringe d b).length + 1

/-- The chain of the clearing at the hub that closes the face, in the order of the crossing. -/
def tag2ChainCY : List (ℕ × ℕ × ℕ) :=
  revChain (clearChain b (tag2StepY M hostIn fringe d b)
    ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0)

/-- The host ribbon read after the black leaf petal by the corner of the dart `o` before the cut: the fresh ribbon of
step 0 at `ay` when a leaf was slid to it, the host ribbon of `o` otherwise. -/
def tag2HostIn (o : ℕ) : ℕ :=
  if o = M.rot (M.rot (M.face d)) ∧ tag2SlidU M hostIn legs root stem fringe d b ≠ [] then sweepName b 0 4
  else hostIn o

/-- The root of the stem of the dart `o` before the cut, after the black leaf petal. -/
def tag2Root (o : ℕ) : ℕ :=
  if o = M.rot (M.rot (M.face d)) then
    clearLeg (tag2ChainCY M hostIn legs root stem fringe d b)
      (linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))))
  else if M.vertex o = M.vertex (M.face d) then
    clearLeg (tag2ChainCY M hostIn legs root stem fringe d b) (clearLeg (tag1ChainBY M legs root stem d b)
      (clearLeg (tag1ChainAY M legs root d b) (root o)))
  else root o

/-- The stem of the dart `o` before the cut, after the black leaf petal. -/
def tag2Stem (o : ℕ) : List StripLink :=
  if o = M.rot (M.rot (M.face d)) then
    ((clearLinks (sweepName b (tag2StepY M hostIn fringe d b) 0)
      (tag2ChainCY M hostIn legs root stem fringe d b)).lookup
      (linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))))).toList
  else if M.vertex o = M.vertex (M.face d) then
    ((clearLinks (sweepName b (tag2StepY M hostIn fringe d b) 0)
      (tag2ChainCY M hostIn legs root stem fringe d b)).lookup
      (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o)))).toList ++
    ((clearLinks (sweepName b 6 0) (tag1ChainBY M legs root stem d b)).lookup
      (clearLeg (tag1ChainAY M legs root d b) (root o))).toList ++
    ((clearLinks (sweepName b 5 0) (tag1ChainAY M legs root d b)).lookup (root o)).toList ++ stem o
  else stem o

/-- The fringe leaves of the dart `o` before the cut, after the black leaf petal: its leaves, and the leaves slid to the
hub at the end of the host path into `ay`. -/
def tag2Fringe (o : ℕ) : List FringeLeaf :=
  fringe o ++ (if o = M.pair (M.rot (M.face d)) then
    (tag2SlidU M hostIn legs root stem fringe d b).map
      (FringeLeaf.renameAll (tag2Merge M hostIn legs root stem fringe d b))
    else [])

/-- The host ribbon read by the corner of a dart after the black leaf petal. -/
def hostInPetal (k : ℕ) : ℕ := tag2HostIn M hostIn legs root stem fringe d b (srcA M d k)

/-- The root of the stem of a dart after the black leaf petal. -/
def rootPetal (k : ℕ) : ℕ := tag2Root M hostIn legs root stem fringe d b (srcA M d k)

/-- The stem of a dart after the black leaf petal. -/
def stemPetal (k : ℕ) : List StripLink := tag2Stem M hostIn legs root stem fringe d b (srcA M d k)

/-- The fringe leaves of a dart after the black leaf petal. -/
def fringePetal (k : ℕ) : List FringeLeaf := tag2Fringe M hostIn legs root stem fringe d b (srcA M d k)

/-- The legs of the COPY nodes after the black leaf petal: at the hub the new legs of the clearing that closes the face,
elsewhere the old legs. -/
def legsPetal (v : ℕ) : List ℕ :=
  if M.vertex (srcA M d v) = M.vertex (M.face d) then
    (clearChain b (tag2StepY M hostIn fringe d b)
      ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1)
  else legs (M.vertex (srcA M d v))

end Data

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The physical material after the black leaf petal: the stems and fringe leaves of the darts of the live map after
the cut, and the decoders grafted onto the detached COPY node of the leaf. -/
def physicalPetal (M M' : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) : List MacroVertex :=
  (M'.blackDarts.flatMap fun k => linkNodes (T.strip (M'.shore k)) (rootPetal M hostIn legs root stem fringe d b k)
    (stemPetal M hostIn legs root stem fringe d b k) ++
      (fringePetal M hostIn legs root stem fringe d b k).flatMap (FringeLeaf.nodes T)) ++
  (graftsPetal M hostIn legs root stem fringe d b).flatMap (GraftedDecoder.nodes T)

end ReplayTable

end SymPlGH.Record.Direct
