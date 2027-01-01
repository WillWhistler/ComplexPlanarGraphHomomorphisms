module

public import SymPlGH.Even.Direct.Leaf.LeafPetalDesign
public import SymPlGH.Even.Direct.SlidePlane
public import SymPlGH.Even.Direct.Leaf.LeafChainDrop

/-!
# The writer of the black leaf petal

Lemma 14.9, the black leaf petal: the black face of `d` is the bigon
`{d, e = face d}` and the vertex `v` of `d` has degree two (`rot d = pair e`). The writer follows the black bigon writer
at the hub and grafts the leaves of the shore of `v` onto the root tree of `v`:

* step 0: the bare corner `ay = rot (rot e)` just after `e` at the hub reads a fresh host ribbon through a two-leg COPY
  node, the COPY node of the hub is read from the corner of the face (`rotateAt`, its bare corner second), and the
  corner of `d` passes the fringe leaves of `d`;
* step 1: the chain on the stem of `d` contracts at the one-leg COPY node of `v` (a passage through a one-leg COPY node
  reads the identity, `dropChain`) and one strip on the empty word is inserted there (`leafPrepare`);
* steps 4 to 6: the preparation of the hub, as at the endpoint `y` of the black bigon;
* from step 8: the sweep of the interval between the corner of `e` and the corner of `d` (`sweep2`): a leaf of the shore
  of the hub slides from just after the corner of `e` to just before the bare corner `ay`, and the junction after its
  visit follows (`slideAfterJ`); a leaf of the shore of `v` passes the rest of the interval and is grafted onto the COPY
  node of `v` just before the corner of `d` (`graftBefore`);
* the closing (`close2`): the two stems are cleared and the face, bounded by the two corners alone, is deleted; the COPY
  node of `v` keeps exactly the legs of the grafted decoders: a detached COPY node of the shape;
* the two-leg COPY node of `ay` is merged away, with the names given by the renaming of the sweep.

When the hub has degree two as well (the core component is the bigon itself, `tag2WriteT`), both endpoints are prepared
as `v` and both kinds of leaves are grafted: those of the shore of the hub just after the corner of `e`
(`graftAfter`), the others just before the corner of `d`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- An endpoint of degree two during the move: its COPY node on `n :: others` (the legs of the grafted decoders after
`n`) and the one strip `(ℓ; y₁ → y₂; n)` on the stem of the corner of the face. -/
structure GraftSide where
  n : ℕ
  ℓ : ℕ
  y₁ : ℕ
  y₂ : ℕ
  others : List ℕ

/-- The endpoint of degree two after its preparation at the step `K`: the chain `La` on the stem of the leg `r`
contracts and one strip on the empty word is inserted on the new COPY leg (the slot 0 of the step; the slots 1 and 2
name the wires of the strip). -/
def leafSide (r : ℕ) (La : List StripLink) (base K : ℕ) : GraftSide :=
  ⟨sweepName base K 0,linkEnd r La,sweepName base K 1,sweepName base K 2,[]⟩

/-- The sides after a step of the sweep of the black leaf petal, by the recursion of the sweep. -/
def sweepEnd2 (s : Bool) (base : ℕ) : ℕ → ℕ → List FringeLeaf → SlideSide → GraftSide → ℕ →
    SlideSide × GraftSide × ℕ
  | 0, _, _, U, V, vIn => (U,V,vIn)
  | _ + 1, _, [], U, V, vIn => (U,V,vIn)
  | n + 1, k, f :: rest, U, V, vIn =>
    if f.shore = s then sweepEnd2 s base n (k+1) rest { U with y₁ := sweepName base k 0 } V vIn
    else sweepEnd2 s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
      U { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] }
      (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn

/-- The renaming of names along the sweep of the black leaf petal: every slide exchanges its fresh name with the host
ribbon read by the bare corner of the hub; the grafts rename nothing. -/
def sweepTrackName2 (s : Bool) (base : ℕ) : ℕ → ℕ → List FringeLeaf → SlideSide → GraftSide → ℕ → ℕ
  | 0, _, _, _, _, x => x
  | _ + 1, _, [], _, _, x => x
  | n + 1, k, f :: rest, U, V, x =>
    if f.shore = s then
      sweepTrackName2 s base n (k+1) rest { U with y₁ := sweepName base k 0 } V (Equiv.swap (sweepName base k 1) U.bin x)
    else sweepTrackName2 s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k
      rest)))) U { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } x

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The nodes of the endpoint of degree two during the sweep: its COPY node, the one strip on the stem of the corner of
the face, and the corner of the face from `cin` to `cout`; the grafted decoders lie among the other nodes. -/
def graftSideNodes (s : Bool) (V : GraftSide) (cin cout : ℕ) : List MacroVertex :=
  [copyNode T.L (V.n :: V.others),stripNode (T.strip s) V.ℓ V.y₁ V.y₂ V.n,cornerNode (T.L.corner s) V.ℓ cin cout]

/-- The strand data of the endpoint of degree two: the legs carry the strand of its shore, the wire of its strip one old
word based at the source one. -/
def GraftSideWords (word : ℕ → Word) (s : Bool) (V : GraftSide) : Prop :=
  word V.ℓ = [(T.L.strand s,false)] ∧ word V.n = [(T.L.strand s,false)] ∧ word V.y₂ = word V.y₁ ∧
    (∀ a ∈ word V.y₁, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (word V.y₁)

/-- **The preparation of an endpoint of degree two** (for Lemma 14.13): the chain `La` on the stem of the one leg
`r` of its COPY node contracts (a passage through a COPY node of one leg reads the identity, `dropChain`), then one
strip on the empty word is inserted on the stem. -/
def leafPrepare (m : Macro) (s : Bool) (r : ℕ) (La : List StripLink) (base K e₀ : ℕ) : Macro :=
  T.insertStrip (T.dropChain m s r La) s (linkEnd r La) (sweepName base K 0) (sweepName base K 1) (sweepName base K 2)
    e₀ []

/-- The drawing before the sweep of the black leaf petal: the two-leg COPY node of the bare corner `ay` of the hub, the
COPY node of the hub read from the corner of the face, the pass of the corner of `d`, the preparation of the leaf and of
the hub. -/
def tag2Prepare (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : Macro :=
  let e := M.face d
  let ay := M.rot (M.rot e)
  let sd := M.shore d
  let se := M.shore e
  let osy := tag1OthersY M legs root d
  let e₀ := m.1.length
  let m₂ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner se) (legName (M.name ay)) (hostIn ay)
    (hostName (M.name ay)) (sweepName b 0 4)
  let m₃ := T.permCopy m₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
  let m₄ := T.passOpt m₃ sd (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (linkEnd (root d) (stem d)) (hostIn d)
    (hostIn e) (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀
  let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
  let m₅ := T.leafPrepare m₄ sd (root d) La b 1 e₀
  let m₇ := T.sideA m₅ se (root e) (root ay :: osy) (stem e) b 4 e₀
  T.sideBY m₇ se (linkEnd (root e) (stem e)) (sweepName b 5 (2 * osy.length + 1))
    (((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse)
    ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay) b 6 e₀

/-- **The sweep of the black leaf petal** (Lemma 14.9): a leaf of the shore `s` of the hub slides from just after the
corner of the face at the hub to just before its bare corner, followed by the junction after its visit; a leaf of the
other shore passes the rest of the interval and is grafted onto the COPY node of the leaf just before the corner of the
face there. -/
def sweep2 (s : Bool) (base e₀ : ℕ) : ℕ → ℕ → List FringeLeaf → Macro → SlideSide → GraftSide → ℕ → ℕ → Macro
  | 0, _, _, m, _, _, _, _ => m
  | _ + 1, _, [], m, _, _, _, _ => m
  | n + 1, k, f :: rest, m, U, V, uIn, vIn =>
    if f.shore = s then
      sweep2 s base e₀ n (k+1) rest (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V uIn vIn
    else
      let σ := sweepPassName base k rest
      let m₁ := T.passOpt m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
        (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
      let f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn
      sweep2 s base e₀ n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ)))
        (T.graftBefore m₁ (!s) f' V.ℓ V.n V.y₁ V.y₂ (sweepName base (k+1) 0) f'.hostIn vIn uIn
          (sweepName base (k+1) 1) V.others)
        U { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uIn f'.hostIn

/-- **The black face closed after the sweep of the black leaf petal** (Lemma 14.9): the stem of the
corner at the leaf is
cleared onto the legs of the grafted decoders, the stem of the corner at the hub onto the other legs there, and the face,
bounded by the two corners alone, is deleted. -/
def close2 (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base k e₀ : ℕ) : Macro :=
  T.deleteFace (T.clearOpt (T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀)
    s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀)
    (!s) V.ℓ U.ℓ uIn w ((clearChain base k V.others 0).map (·.2.1))
    ((clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1))

/-- **The writer of the black leaf petal** (tag 2, Lemma 14.9), the hub of degree at least three, on the physical data
of a written state, naming its new ribbons from the base `b`. -/
def tag2Write (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : Macro :=
  let e := M.face d
  let ay := M.rot (M.rot e)
  let se := M.shore e
  let e₀ := m.1.length
  let U := tag1SideY M legs root stem d b
  let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
  let V := leafSide (root d) La b 1
  let fs := tag1Interval M hostIn fringe d b
  let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
  let n := fs.length
  let m₈ := T.tag2Prepare M hostIn legs root stem fringe d b m
  let E := sweepEnd2 se b n 8 fs U V vIn
  let m₁₀ := T.close2 (T.sweep2 se b e₀ n 8 fs m₈ U V (hostIn e) vIn) se E.1 E.2.1 (hostIn e) E.2.2 b (8 + 2 * n) e₀
  let hy := sweepTrackName2 se b n 8 fs U V (hostIn ay)
  let hy' := sweepTrackName2 se b n 8 fs U V U.bin
  m₁₀.mergeRegion [copyNode T.L [hy,hy']] [] [(hy,hy')]

/-- The sweep of the black leaf petal when the hub has degree two as well: a leaf of the shore `s` of the hub is grafted
onto the COPY node of the hub just after the corner of the face there; a leaf of the other shore passes the rest of the
interval and is grafted onto the COPY node of the leaf just before the corner of the face there. -/
def sweepT (s : Bool) (base e₀ : ℕ) : ℕ → ℕ → List FringeLeaf → Macro → GraftSide → GraftSide → ℕ → ℕ → Macro
  | 0, _, _, m, _, _, _, _ => m
  | _ + 1, _, [], m, _, _, _, _ => m
  | n + 1, k, f :: rest, m, U, V, uIn, vIn =>
    if f.shore = s then
      sweepT s base e₀ n (k+1) rest
        (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut (sweepName base k 1) U.others)
        { U with y₁ := sweepName base k 0, others := sweepName base k 1 :: U.others } V uIn vIn
    else
      let σ := sweepPassName base k rest
      let m₁ := T.passOpt m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
        (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
      let f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn
      sweepT s base e₀ n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ)))
        (T.graftBefore m₁ (!s) f' V.ℓ V.n V.y₁ V.y₂ (sweepName base (k+1) 0) f'.hostIn vIn uIn
          (sweepName base (k+1) 1) V.others)
        U { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uIn f'.hostIn

/-- The sides after the sweep of the black leaf petal when the hub has degree two as well. -/
def sweepEndT (s : Bool) (base : ℕ) : ℕ → ℕ → List FringeLeaf → GraftSide → GraftSide → ℕ → ℕ →
    GraftSide × GraftSide × ℕ
  | 0, _, _, U, V, _, vIn => (U,V,vIn)
  | _ + 1, _, [], U, V, _, vIn => (U,V,vIn)
  | n + 1, k, f :: rest, U, V, uOut, vIn =>
    if f.shore = s then
      sweepEndT s base n (k+1) rest { U with y₁ := sweepName base k 0, others := sweepName base k 1 :: U.others } V
        f.hostOut vIn
    else sweepEndT s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
      U { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uOut
      (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn

end ReplayTable

end SymPlGH.Record.Direct
