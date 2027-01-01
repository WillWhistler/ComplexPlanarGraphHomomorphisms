module

public import SymPlGH.Even.Direct.Bigon.BigonNextClose
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextADrawing
public import SymPlGH.Even.Direct.BlackBigonCut

/-!
# The data written after the black bigon move

See Lemma 14.9. After the black bigon move the live map after the cut is written as
follows. A dart at `x` (resp. `y`) other than its bare corner `bx` (resp. `ay`) has received the strips moved through
its COPY node by the three clearings there: the clearing of the preparation of the corner of the face, that of the
bare corner, and the clearing that closes the face; its root is the new leg of the last one and its stem begins with
the three moved strips (`clearLinks`). The bare corners have been cleared by the preparation and receive the one strip
of the closing clearing. The leaves slid to `V` lie just after the bare corner `bx`, the last one first; those slid to
`U` lie at the end of the host path of `pair (rot e)`, the black dart before `ay` in its face, in the order of the sweep.
The host ribbons are renamed by the sweep (`tag1Track`) and by the two merges of the two-leg COPY nodes
(`tag1Merge`); the bare corner `ay` reads the fresh ribbon of step 0 when a leaf was slid to `U`.

* `sweepEnd_fixed`: the sweep changes only the wires of the two strips.
* `srcBigon`, `tag1Track`, `tag1Merge`, `tag1ChainAX`, `tag1ChainBX`, `tag1ChainCX`, `tag1ChainAY`, `tag1ChainBY`,
  `tag1ChainCY`, `tag1SlidU`, `tag1SlidV`.
* `tag1HostIn`, `tag1Root`, `tag1Stem`, `tag1Fringe`: the data at a dart before the cut; `hostInBigon`, `rootBigon`,
  `stemBigon`, `fringeBigon`: the same read through `srcBigon` at a dart after the cut; `legsBigon`, `physicalBigon`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The sweep changes only the wires of the strips of the two endpoints**: their COPY legs, the legs of the corners of
the face and the host ribbons of the bare corners stay (the legs `r` and the other legs: `sweepEnd_sides`). -/
theorem sweepEnd_fixed (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide) (uOut vIn : ℕ),
    (sweepEnd s base n k fs U V uOut vIn).1.n = U.n ∧ (sweepEnd s base n k fs U V uOut vIn).1.ℓ = U.ℓ ∧
      (sweepEnd s base n k fs U V uOut vIn).1.y₂ = U.y₂ ∧ (sweepEnd s base n k fs U V uOut vIn).1.bin = U.bin ∧
      (sweepEnd s base n k fs U V uOut vIn).1.bout = U.bout ∧
      (sweepEnd s base n k fs U V uOut vIn).2.1.n = V.n ∧ (sweepEnd s base n k fs U V uOut vIn).2.1.ℓ = V.ℓ ∧
      (sweepEnd s base n k fs U V uOut vIn).2.1.y₁ = V.y₁ ∧ (sweepEnd s base n k fs U V uOut vIn).2.1.bin = V.bin ∧
      (sweepEnd s base n k fs U V uOut vIn).2.1.bout = V.bout
  | 0, _, _, _, _, _, _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | _ + 1, _, [], _, _, _, _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | n + 1, k, f :: rest, U, V, uOut, vIn => by
      simp only [sweepEnd]
      split_ifs
      · exact sweepEnd_fixed s base n (k+1) rest _ V _ vIn
      · exact sweepEnd_fixed s base n (k+2) _ U _ uOut _

section Data

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ)

/-- The dart before the cut of the dart `k` after the cut of the black bigon at `d`. -/
def srcBigon (k : ℕ) : ℕ := (dartCrosswalk M.count (M.bigonErased d)).getD k 0

/-- The renaming of the sweep of the black bigon move. -/
def tag1Track : ℕ → ℕ :=
  sweepTrackName (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
    (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)

/-- The renaming of the two merges that end the black bigon move: the fresh host ribbon of the bare corner `bx` and the
host ribbon after the two-leg COPY node of `ay`, as renamed by the sweep, are merged into the host ribbons before the
two-leg COPY nodes. -/
def tag1Merge : ℕ → ℕ :=
  mergeRename [(tag1Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))),
      tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4))] ∘
    mergeRename [(tag1Track M hostIn legs root stem fringe d b (hostIn (M.rotBefore (M.pair (M.face d)))),
      sweepName b 0 3)]

/-- The chain of the first clearing at `x` (the preparation of the corner of `d`), in the order of the crossing. -/
def tag1ChainAX : List (ℕ × ℕ × ℕ) :=
  revChain (clearChainRev b 2 (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))

/-- The chain of the second clearing at `x` (the bare corner `bx`), in the order of the crossing. -/
def tag1ChainBX : List (ℕ × ℕ × ℕ) :=
  revChain (clearChainRev b 3 (linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
    (sweepName b 0 2)) :: tag1RestX M legs root d b))

/-- The chain of the clearing at `x` that closes the face, in the order of the crossing. -/
def tag1ChainCX : List (ℕ × ℕ × ℕ) :=
  revChain (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
    ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0)

/-- The chain of the first clearing at `y` (the preparation of the corner of `e`), in the order of the crossing. -/
def tag1ChainAY : List (ℕ × ℕ × ℕ) :=
  revChain (clearChainRev b 5 (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d))

/-- The chain of the second clearing at `y` (the bare corner `ay`), in the order of the crossing. -/
def tag1ChainBY : List (ℕ × ℕ × ℕ) :=
  revChain (clearChainRev b 6 (tag1RestY M legs root d b ++ [linkEnd (root (M.face d)) (stem (M.face d))]))

/-- The chain of the clearing at `y` that closes the face, in the order of the crossing. -/
def tag1ChainCY : List (ℕ × ℕ × ℕ) :=
  revChain (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
    ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0)

/-- The leaves slid to the bare corner `ay` by the sweep of the black bigon move, in the order of the sweep. -/
def tag1SlidU : List FringeLeaf :=
  sweepSlidU (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
    (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)

/-- The leaves slid to the bare corner `bx` by the sweep of the black bigon move, the last one first. -/
def tag1SlidV : List FringeLeaf :=
  sweepSlidV (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
    (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))

/-- The host ribbon read after the black bigon move by the corner of the dart `o` before the cut: the fresh ribbon of
step 0 at `ay` when a leaf was slid to `U`, the renamed host ribbon otherwise. -/
def tag1HostIn (o : ℕ) : ℕ :=
  if o = M.rot (M.rot (M.face d)) ∧ tag1SlidU M hostIn legs root stem fringe d b ≠ [] then sweepName b 0 4
  else tag1Merge M hostIn legs root stem fringe d b (tag1Track M hostIn legs root stem fringe d b (hostIn o))

/-- The root of the stem of the dart `o` before the cut, after the black bigon move. -/
def tag1Root (o : ℕ) : ℕ :=
  if o = M.rotBefore (M.pair (M.face d)) then
    clearLeg (tag1ChainCX M hostIn legs root stem fringe d b)
      (linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))))
  else if o = M.rot (M.rot (M.face d)) then
    clearLeg (tag1ChainCY M hostIn legs root stem fringe d b)
      (linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))))
  else if M.vertex o = M.vertex d then
    clearLeg (tag1ChainCX M hostIn legs root stem fringe d b) (clearLeg (tag1ChainBX M legs root stem fringe d b)
      (clearLeg (tag1ChainAX M legs root d b) (root o)))
  else if M.vertex o = M.vertex (M.face d) then
    clearLeg (tag1ChainCY M hostIn legs root stem fringe d b) (clearLeg (tag1ChainBY M legs root stem d b)
      (clearLeg (tag1ChainAY M legs root d b) (root o)))
  else root o

/-- The stem of the dart `o` before the cut, after the black bigon move. -/
def tag1Stem (o : ℕ) : List StripLink :=
  if o = M.rotBefore (M.pair (M.face d)) then
    ((clearLinks (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
      (tag1ChainCX M hostIn legs root stem fringe d b)).lookup
        (linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))))).toList
  else if o = M.rot (M.rot (M.face d)) then
    ((clearLinks (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
      (tag1ChainCY M hostIn legs root stem fringe d b)).lookup
        (linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))))).toList
  else if M.vertex o = M.vertex d then
    ((clearLinks (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
      (tag1ChainCX M hostIn legs root stem fringe d b)).lookup (clearLeg (tag1ChainBX M legs root stem fringe d b)
        (clearLeg (tag1ChainAX M legs root d b) (root o)))).toList ++
    ((clearLinks (sweepName b 3 0) (tag1ChainBX M legs root stem fringe d b)).lookup
      (clearLeg (tag1ChainAX M legs root d b) (root o))).toList ++
    ((clearLinks (sweepName b 2 0) (tag1ChainAX M legs root d b)).lookup (root o)).toList ++ stem o
  else if M.vertex o = M.vertex (M.face d) then
    ((clearLinks (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
      (tag1ChainCY M hostIn legs root stem fringe d b)).lookup (clearLeg (tag1ChainBY M legs root stem d b)
        (clearLeg (tag1ChainAY M legs root d b) (root o)))).toList ++
    ((clearLinks (sweepName b 6 0) (tag1ChainBY M legs root stem d b)).lookup
      (clearLeg (tag1ChainAY M legs root d b) (root o))).toList ++
    ((clearLinks (sweepName b 5 0) (tag1ChainAY M legs root d b)).lookup (root o)).toList ++ stem o
  else stem o

/-- The fringe leaves of the dart `o` before the cut, after the black bigon move: the leaves slid to `V` just after the
bare corner `bx`, the renamed leaves, and the leaves slid to `U` at the end of the host path into `ay`. -/
def tag1Fringe (o : ℕ) : List FringeLeaf :=
  (if o = M.rotBefore (M.pair (M.face d)) then
    (tag1SlidV M hostIn legs root stem fringe d b).map (FringeLeaf.renameAll (tag1Merge M hostIn legs root stem fringe d b))
    else []) ++
  (fringe o).map (FringeLeaf.renameAll
    (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)) ++
  (if o = M.pair (M.rot (M.face d)) then
    (tag1SlidU M hostIn legs root stem fringe d b).map (FringeLeaf.renameAll (tag1Merge M hostIn legs root stem fringe d b))
    else [])

/-- The host ribbon read by the corner of a dart after the black bigon move. -/
def hostInBigon (k : ℕ) : ℕ := tag1HostIn M hostIn legs root stem fringe d b (srcBigon M d k)

/-- The root of the stem of a dart after the black bigon move. -/
def rootBigon (k : ℕ) : ℕ := tag1Root M hostIn legs root stem fringe d b (srcBigon M d k)

/-- The stem of a dart after the black bigon move. -/
def stemBigon (k : ℕ) : List StripLink := tag1Stem M hostIn legs root stem fringe d b (srcBigon M d k)

/-- The fringe leaves of a dart after the black bigon move. -/
def fringeBigon (k : ℕ) : List FringeLeaf := tag1Fringe M hostIn legs root stem fringe d b (srcBigon M d k)

/-- The legs of the COPY nodes after the black bigon move: at `x` and `y` the new legs of the clearings that close the
face. -/
def legsBigon (v : ℕ) : List ℕ :=
  if M.vertex (srcBigon M d v) = M.vertex d then
    (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
      ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0).map (·.2.1)
  else if M.vertex (srcBigon M d v) = M.vertex (M.face d) then
    (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
      ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1)
  else legs (M.vertex (srcBigon M d v))

end Data

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The physical material after the black bigon move: the stems and fringe leaves of the darts of the live map after
the cut. -/
def physicalBigon (M M' : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) : List MacroVertex :=
  M'.blackDarts.flatMap fun k => linkNodes (T.strip (M'.shore k)) (rootBigon M hostIn legs root stem fringe d b k)
    (stemBigon M hostIn legs root stem fringe d b k) ++
      (fringeBigon M hostIn legs root stem fringe d b k).flatMap (FringeLeaf.nodes T)

end ReplayTable

end SymPlGH.Record.Direct
