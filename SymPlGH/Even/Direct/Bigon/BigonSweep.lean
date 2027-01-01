module

public import SymPlGH.Even.Direct.SlidePlane
public import SymPlGH.Even.Direct.Connect
public import SymPlGH.Even.Direct.SlideJunction

/-!
# Emptying one host interval of a black bigon

See Lemma 14.9: the leaves are taken from the front; a leaf of the near shore is already adjacent to
its corner, a leaf of the far shore is first passed across the whole remaining suffix in one operation, and in
either case the adjacent leaf then slides to the bare surviving corner of its shore. The host interval from the
corner `U` (shore `s`) to the corner `V` (shore `!s`) of the black face is emptied leaf by leaf from its front. A
leaf of the shore `s` is next to `U` and slides to just before the bare corner of the vertex of `U`, whose leg
follows that of `U` in the COPY node (`slideAfterPlane`). A leaf of the shore `!s` first passes the rest of the
interval by the corner law of its own corner (Section 14, the pass of Lemma 14.9 across all the following leaves at
once: one bundled strip on its own leg), so that it lies just before `V`, and then slides to just after the bare
corner of the vertex of `V`, whose leg precedes that of `V` in the COPY node (`slideBeforePlane`). Every slide is a
visit of the wire of the strip of its endpoint on the slid leaf; after the visit a grouping junction passes the word
on (Section 14), so that two leaves slid to one endpoint share no ribbon (`slideAfterJ`, `slideBeforeJ`). The names
written by the `k`-th step are taken above a base `base` as `base + 3 · pair(k, j)`; a pass renames the old ribbons
it passes by their index in the list of passed old ribbons (`passName`), never by their names, so that the slots of a
move are bounded by its size.

* `SlideSide`: the data of one endpoint (the COPY legs `n`, `r`, the leg `ℓ` of the corner of the face,
  the wire `y₁ → y₂` of its one strip, the host ribbons of the bare corner and the other COPY legs).
* `sweepName`, `passName`, `sweepPassName`, `ReplayTable.slideAfterJ`, `ReplayTable.slideBeforeJ`,
  `ReplayTable.sweep`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The data of one endpoint of the black face during the sweep. -/
structure SlideSide where
  n : ℕ
  r : ℕ
  ℓ : ℕ
  y₁ : ℕ
  y₂ : ℕ
  bin : ℕ
  bout : ℕ
  others : List ℕ

/-- The `j`-th name written by the `k`-th step of a sweep. -/
def sweepName (base k j : ℕ) : ℕ := base + 3 * Nat.pair k j

/-- Sweep names determine their step and their index. -/
theorem sweepName_injective (base : ℕ) {k j k' j' : ℕ} (h : sweepName base k j = sweepName base k' j') :
    k = k' ∧ j = j' := by
  unfold sweepName at h
  have : Nat.pair k j = Nat.pair k' j' := by omega
  have := Nat.pair_eq_pair.mp this
  exact this

/-- The renaming of the old ribbons `olds` passed at the step `k` of a move, from the slot `j₀`: the old ribbon at the
index `i` of `olds` takes the slot `j₀ + i` of the step, so that every name written by a move is the base plus a
quantity bounded by the size of the move. -/
def passName (base k j₀ : ℕ) (olds : List ℕ) (e : ℕ) : ℕ := sweepName base k (j₀ + olds.idxOf e)

/-- Pass names are injective on the old ribbons. -/
theorem passName_injOn (base k j₀ : ℕ) (olds : List ℕ) {e e' : ℕ} (he : e ∈ olds)
    (h : passName base k j₀ olds e = passName base k j₀ olds e') : e = e' :=
  (List.idxOf_inj he).mp (by have := (sweepName_injective base h).2; omega)

/-- The renaming of the old ribbons of the rest of the interval passed at the step `k` of a sweep, from the slot `6`. -/
abbrev sweepPassName (base k : ℕ) (rest : List FringeLeaf) : ℕ → ℕ :=
  passName base k 6 (rest.flatMap ReplayTable.leafOld)

/-- A leaf whose corner has passed the host path `rest`: one more strip `(B, B', g)` on its leg when `rest`
is not empty, reading the host ribbon it wrote before and writing `b`. -/
def passedLeaf (rest : List FringeLeaf) (f : FringeLeaf) (g B B' b : ℕ) : FringeLeaf where
  shore := f.shore
  decoder := f.decoder
  input := f.input
  leg := f.leg
  links := ReplayTable.passLinks rest f.links g B B'
  hostIn := ReplayTable.passIn rest f.hostIn f.hostOut
  hostOut := b

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The slide of a leaf after the corner of `U`, with its junction** (for Lemma 14.13): the plane slide, then the
strip of the visit on the leaf writes the fresh ribbon `sweepName base k 3` and a grouping junction passes the word on
to the cut wire `sweepName base k 0` (`Macro.junctionAfter`). -/
def slideAfterJ (m : Macro) (s : Bool) (f : FringeLeaf) (U : SlideSide) (uIn base k e₀ : ℕ) : Macro :=
  (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
    (sweepName base k 1) (sweepName base k 2) U.others).junctionAfter (T.strip f.shore) (linkEnd f.leg f.links) U.y₁
    (sweepName base k 0) (sweepName base k 2) (sweepName base k 3) e₀

/-- **The slide of a passed leaf before the corner of `V`, with its junction** (for Lemma 14.13): the plane slide at
the step `k + 1`, then the strip of the visit on the leaf writes the fresh ribbon `sweepName base k 0` and a grouping
junction passes the word on to the old wire `V.y₂`. -/
def slideBeforeJ (m : Macro) (s : Bool) (f' : FringeLeaf) (V : SlideSide) (uIn vIn base k e₀ : ℕ) : Macro :=
  (T.slideBeforePlane m (!s) f' V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f'.hostIn vIn uIn V.bin V.bout
    (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others).junctionAfter (T.strip f'.shore)
    (linkEnd f'.leg f'.links) (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 2) (sweepName base k 0) e₀

/-- **The sweep of one host interval** (Lemma 14.9): the leaves of the interval from the corner of `U`
(reading `uIn`) to the corner of `V` (reading `vIn`, writing `uIn`), from the front; every slide is followed by the
grouping junction after its visit. -/
def sweep (s : Bool) (base e₀ : ℕ) : ℕ → ℕ → List FringeLeaf → Macro → SlideSide → SlideSide → ℕ → ℕ → Macro
  | 0, _, _, m, _, _, _, _ => m
  | _ + 1, _, [], m, _, _, _, _ => m
  | n + 1, k, f :: rest, m, U, V, uIn, vIn =>
    if f.shore = s then
      sweep s base e₀ n (k+1) rest (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V uIn vIn
    else
      let σ := sweepPassName base k rest
      let m₁ := T.passOpt m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
        (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
      let f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn
      sweep s base e₀ n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ)))
        (T.slideBeforeJ m₁ s f' V uIn vIn base k e₀) U { V with y₂ := sweepName base (k+1) 0 } uIn f'.hostIn

/-- The sweep from a leaf of the shore of `U`: its slide with its junction, then the sweep of the rest of the
interval. -/
theorem sweep_after (s : Bool) (base e₀ n k : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (m : Macro)
    (U V : SlideSide) (uIn vIn : ℕ) (hf : f.shore = s) :
    T.sweep s base e₀ (n+1) k (f :: rest) m U V uIn vIn = T.sweep s base e₀ n (k+1) rest
      (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V uIn vIn := by
  simp only [sweep,hf,↓reduceIte]

/-- The sweep from a leaf of the shore of `V`: its pass over the rest of the interval, the slide of the passed leaf
with its junction, then the sweep of the renamed rest. -/
theorem sweep_pass (s : Bool) (base e₀ n k : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (m : Macro)
    (U V : SlideSide) (uIn vIn : ℕ) (hf : ¬ f.shore = s) :
    T.sweep s base e₀ (n+1) k (f :: rest) m U V uIn vIn =
      T.sweep s base e₀ n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
        (T.slideBeforeJ (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
          f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) s
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) V uIn vIn base k
          e₀) U { V with y₂ := sweepName base (k+1) 0 } uIn
        (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn := by
  simp only [sweep,hf,↓reduceIte]

/-- The nodes of the endpoint `U` during the sweep: the COPY node, its bare corner just after the corner of the
face, the one strip on the stem of the corner of the face, the bare corner, and the corner of the face from `cin` to
`cout`. -/
def sideNodes (s : Bool) (U : SlideSide) (cin cout : ℕ) : List MacroVertex :=
  [copyNode T.L (U.n :: U.r :: U.others),stripNode (T.strip s) U.ℓ U.y₁ U.y₂ U.n,
    cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner s) U.ℓ cin cout]

/-- The nodes of the endpoint `V` during the sweep: as `sideNodes`, its bare corner just before the corner of the
face in the COPY node. -/
def sideNodesV (s : Bool) (V : SlideSide) (cin cout : ℕ) : List MacroVertex :=
  [copyNode T.L (V.n :: (V.others ++ [V.r])),stripNode (T.strip s) V.ℓ V.y₁ V.y₂ V.n,
    cornerNode (T.L.corner s) V.r V.bin V.bout,cornerNode (T.L.corner s) V.ℓ cin cout]

/-- The named ribbons of the two endpoints. -/
def sideNames (U V : SlideSide) (uIn : ℕ) : List ℕ :=
  [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,V.n,V.r,V.ℓ,V.y₁,V.y₂,V.bin,V.bout,uIn]

/-- The strand data of one endpoint: the legs carry the strand of its shore, the wire of its strip one
old word based at the source one. -/
def SideWords (word : ℕ → Word) (s : Bool) (U : SlideSide) : Prop :=
  word U.ℓ = [(T.L.strand s,false)] ∧ word U.n = [(T.L.strand s,false)] ∧ word U.r = [(T.L.strand s,false)] ∧
    word U.y₂ = word U.y₁ ∧ (∀ a ∈ word U.y₁, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (word U.y₁) ∧
    word U.bin = [(T.L.host,false)] ∧ word U.bout = [(T.L.host,false)]

/-- **The state of a sweep** (Lemma 14.9): the drawing holds the two endpoints, the host interval `fs`
from the corner of `U` (`uIn → uOut`) to the corner of `V` (`vIn → uIn`); the host ribbon `uIn` closes the face and
other nodes `X`; the named ribbons are distinct, the other legs of the COPY nodes are apart from them, every name is
below the base or was written by an earlier step, and `e₀` is an empty word. -/
structure SweepState (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (base e₀ k : ℕ) (X : List MacroVertex) : Prop where
  wf : m.WellFormed
  nodes : m.2.2.Perm (T.sideNodes s U uIn uOut ++ T.sideNodesV (!s) V vIn uIn ++ fs.flatMap (FringeLeaf.nodes T) ++ X)
  path : HostPath uOut fs vIn
  wordsU : T.SideWords (macroWord m) s U
  wordsV : T.SideWords (macroWord m) (!s) V
  hosts : ∀ e ∈ [uIn,uOut,vIn], macroWord m e = [(T.L.host,false)]
  leafHosts : ∀ f ∈ fs, macroWord m f.hostOut = [(T.L.host,false)]
  leaves : ∀ f ∈ fs, T.LeafShape (macroWord m) f ∧ PathChain T.letterPath 1 (macroWord m f.input)
  nd : (sideNames U V uIn ++ (uOut :: fs.flatMap leafRibbons)).Nodup
  others : ∀ o ∈ U.others ++ V.others, o ∉ sideNames U V uIn ++ (uOut :: fs.flatMap leafRibbons)
  fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j
  empty : m.1.word e₀ = [] ∧ e₀ < m.1.length

end ReplayTable

end SymPlGH.Record.Direct
