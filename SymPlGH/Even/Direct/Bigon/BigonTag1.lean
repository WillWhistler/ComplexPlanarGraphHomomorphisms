module

public import SymPlGH.Even.Direct.Bigon.BigonSweepEnd
public import SymPlGH.Even.Direct.Bigon.BigonSides
public import SymPlGH.Even.Direct.RotateAt
public import SymPlGH.Even.Direct.Bigon.BigonClose
public import SymPlGH.Even.Direct.Bigon.BigonHostCopy
public import SymPlGH.Even.Direct.Bigon.BigonSeparation
public import SymPlGH.Even.Direct.Bigon.BigonEventsWF
public import SymPlGH.Even.Direct.MoveCreated

/-!
# The writer of the black bigon move

See Lemma 14.9. The writer of tag 1 on the physical data of a written state, its
new ribbons named `sweepName b k j` above the base `b`:

* step 0, slots 3 and 4: the bare corners read fresh host ribbons through two-leg COPY nodes; the bare corners are the
  black corners next to the corners of the face across the edge of `e` along which the leaves are swept: `bx`, just
  before `d` at `x`, and `rot (rot e)`, just after `e` at `y`;
* step 0: the COPY nodes of `x` and `y` are read from the corners of the face (`rotateAt`, a rotation of their legs);
* step 0: the corner of `d` passes the fringe leaves of `d` (slots 0, 1, 2, and `5 + i` for the old ribbon at the index
  `i` of the passed old ribbons, `passName`; the auxiliary ribbons of its events at step 1, slots from 3 on);
* steps 1, 2 and 3: the preparation of the endpoint of `d` at `x` (empty strip, first and second clearing);
* steps 4, 5 and 6: the preparation of the endpoint of `e = face d` at `y`;
* steps from 8: the sweep of the interval `fringe e ++` the passed leaves of `d`;
* steps `8 + 2n` and `9 + 2n`: the closing of the face;
* the two COPY nodes of the bare corners are merged away, with the names given by `sweepTrack`.

* `ReplayTable.tag1Write`.
* `ReplayTable.sweepEvents`, `ReplayTable.tag1Events`: its wiring events (`clearStepEventsRev` for the clearings of
  the preparation, along the chains named in the order of the crossing; `clearStepEventsRev_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The other legs of the COPY node of `x` between the corner of `d` and its bare corner `bx`, in the rotation. -/
def tag1OthersX (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (d : ℕ) : List ℕ :=
  (rotateAt (root d) (legs (M.vertex d))).tail.dropLast

/-- The other legs of the COPY node of `y` after the corner of `e = face d` and its bare corner, in the rotation. -/
def tag1OthersY (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (d : ℕ) : List ℕ :=
  (rotateAt (root (M.face d)) (legs (M.vertex (M.face d)))).drop 2

/-- The endpoint of the corner of `d` at `x` after its preparation: its strip is the last of the second clearing. -/
def tag1SideX (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) : SlideSide :=
  let e := M.face d
  let bx := M.rotBefore (M.pair e)
  let osx := tag1OthersX M legs root d
  let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
  let restx := ((clearChain b 2 osx.reverse 2).map (·.2.1)).reverse
  ⟨sweepName b 3 (2 * restx.length + 1),linkEnd (root bx) (stem bx),linkEnd (root d) La,
    sweepName b 3 (2 * restx.length),sweepName b 3 (2 * restx.length + 2),sweepName b 0 3,
    hostName (M.name bx),((clearChain b 3 restx.reverse 0).map (·.2.1)).reverse⟩

/-- The endpoint of the corner of `e = face d` at `y` after its preparation, its bare corner `rot (rot e)`: its strip is
the first of the second clearing. -/
def tag1SideY (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (d b : ℕ) : SlideSide :=
  let e := M.face d
  let ay := M.rot (M.rot e)
  let osy := tag1OthersY M legs root d
  let resty := ((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse
  ⟨sweepName b 6 1,linkEnd (root ay) (stem ay),linkEnd (root e) (stem e),sweepName b 6 0,sweepName b 6 2,
    sweepName b 0 4,hostName (M.name ay),((clearChain b 6 resty.reverse 2).map (·.2.1)).reverse⟩

/-- The interval of the sweep: the fringe leaves of `e`, then the leaves of `d` passed by the corner of `d`. -/
def tag1Interval (M : LiveMap) (hostIn : ℕ → ℕ) (fringe : ℕ → List FringeLeaf) (d b : ℕ) : List FringeLeaf :=
  fringe (M.face d) ++ shiftPath (hostIn d) (hostName (M.name d))
      ((fringe d).map (renameLeaf (passName b 0 5 ((fringe d).flatMap leafOld))))

/-- The drawing before the sweep: the two COPY nodes of the bare corners, the reordered COPY nodes, the pass of the
corner of `d`, and the preparation of both endpoints. -/
def tag1Prepare (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : Macro :=
  let e := M.face d
  let bx := M.rotBefore (M.pair e)
  let ay := M.rot (M.rot e)
  let sd := M.shore d
  let se := M.shore e
  let osx := tag1OthersX M legs root d
  let osy := tag1OthersY M legs root d
  let e₀ := m.1.length
  let m₁ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner sd) (legName (M.name bx)) (hostIn bx)
    (hostName (M.name bx)) (sweepName b 0 3)
  let m₂ := T.insertHostCopy m₁ (T.L.corner se) (legName (M.name ay)) (hostIn ay) (hostName (M.name ay))
    (sweepName b 0 4)
  let m₃ := T.permCopy (T.permCopy m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))))
    (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
  let m₄ := T.passOpt m₃ sd (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d)
      (linkEnd (root d) (stem d)) (hostIn d)
    (hostIn e) (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀
  let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
  let m₅ := T.sideA m₄ sd (root d) (osx ++ [root bx]) La b 1 e₀
  let m₆ := T.sideBX m₅ sd (linkEnd (root d) La) (sweepName b 2 1)
      (((clearChain b 2 osx.reverse 2).map (·.2.1)).reverse)
    ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx) b 3 e₀
  let m₇ := T.sideA m₆ se (root e) (root ay :: osy) (stem e) b 4 e₀
  T.sideBY m₇ se (linkEnd (root e) (stem e)) (sweepName b 5 (2 * osy.length + 1))
    (((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse)
    ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay) b 6 e₀

/-- **The writer of the black bigon move** (tag 1, Lemma 14.9) on the physical data of a written state, naming its new
ribbons from the base `b`. -/
def tag1Write (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : Macro :=
  let e := M.face d
  let bx := M.rotBefore (M.pair e)
  let ay := M.rot (M.rot e)
  let se := M.shore e
  let e₀ := m.1.length
  let U := tag1SideY M legs root stem d b
  let V := tag1SideX M legs root stem fringe d b
  let fs := tag1Interval M hostIn fringe d b
  let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
  let n := fs.length
  let m₈ := T.tag1Prepare M hostIn legs root stem fringe d b m
  let E := sweepEnd se b n 8 fs U V (hostName (M.name e)) vIn
  let m₁₀ := T.closeFace (T.sweep se b e₀ n 8 fs m₈ U V (hostIn e) vIn) se E.1 E.2.1 (hostIn e) E.2.2 b
    (8 + 2 * n) e₀
  let hx := ((sweepTrack se b n 8 fs U V (copyNode T.L [hostIn bx,sweepName b 0 3])).2.headD (0,false)).1
  let cy := sweepTrack se b n 8 fs U V (copyNode T.L [hostIn ay,sweepName b 0 4])
  let hy := (cy.2.headD (0,false)).1
  let hy' := ((cy.2.drop 1).headD (0,false)).1
  (m₁₀.mergeRegion [copyNode T.L [hx,sweepName b 0 3]] [] [(hx,sweepName b 0 3)]).mergeRegion
    [copyNode T.L [hy,hy']] [] [(hy,hy')]


/-- The events of the sweep, by the recursion of the sweep: a continuation for the new wire of every slide and one for
the fresh ribbon of the junction after its visit, and the events of every pass of a fringe leaf over the rest of the
interval (its auxiliary names at the next step, slots from 3 on). -/
def sweepEvents (s : Bool) (base e₀ : ℕ) : ℕ → ℕ → List FringeLeaf → Macro → SlideSide → SlideSide → ℕ → ℕ →
    List WiringEvent
  | 0, _, _, _, _, _, _, _ => []
  | _ + 1, _, [], _, _, _, _, _ => []
  | n + 1, k, f :: rest, m, U, V, uIn, vIn =>
    if f.shore = s then
      let m' := T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
        (sweepName base k 1) (sweepName base k 2) U.others
      slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0) ++
      slideEvents (fun e => (macroWord m' e).length) (sweepName base k 0) (sweepName base k 3) ++
      sweepEvents s base e₀ n (k+1) rest (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V
        uIn vIn
    else
      let σ := sweepPassName base k rest
      let m₁ := T.passOpt m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
        (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
      let f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn
      let m₂ := T.slideBeforePlane m₁ (!s) f' V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f'.hostIn vIn uIn V.bin
        V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others
      (if rest = [] then [] else passEvents (fun e => (macroWord m e).length) (fun j => sweepName base (k+1) (3 + j))
        σ rest (sweepName base k 4) (sweepName base k 5)) ++
      slideEvents (fun e => (macroWord m₁ e).length) V.y₂ (sweepName base (k+1) 0) ++
      slideEvents (fun e => (macroWord m₂ e).length) V.y₂ (sweepName base k 0) ++
      sweepEvents s base e₀ n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ)))
        (T.slideBeforeJ m₁ s f' V uIn vIn base k e₀) U { V with y₂ := sweepName base (k+1) 0 } uIn f'.hostIn

/-- The events of the sweep from a leaf of the shore of `U`. -/
theorem sweepEvents_after (s : Bool) (base e₀ n k : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (m : Macro)
    (U V : SlideSide) (uIn vIn : ℕ) (hf : f.shore = s) :
    T.sweepEvents s base e₀ (n+1) k (f :: rest) m U V uIn vIn =
      (slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0) ++
        slideEvents (fun e => (macroWord (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
          f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) e).length)
          (sweepName base k 0) (sweepName base k 3)) ++
      T.sweepEvents s base e₀ n (k+1) rest (T.slideAfterJ m s f U uIn base k e₀)
        { U with y₁ := sweepName base k 0 } V uIn vIn := by
  simp only [sweepEvents,hf,↓reduceIte,List.append_assoc]

/-- The events of the sweep from a leaf of the shore of `V`. -/
theorem sweepEvents_pass (s : Bool) (base e₀ n k : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (m : Macro)
    (U V : SlideSide) (uIn vIn : ℕ) (hf : ¬ f.shore = s) :
    T.sweepEvents s base e₀ (n+1) k (f :: rest) m U V uIn vIn =
      (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
        (sweepName base k 5)) ++
      (slideEvents (fun e => (macroWord (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links)
          f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) e).length)
          V.y₂ (sweepName base (k+1) 0) ++
        slideEvents (fun e => (macroWord (T.slideBeforePlane (T.passOpt m (!s) (sweepPassName base k rest) rest
          (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4)
          (sweepName base k 5) e₀) (!s)
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) V.ℓ V.n V.r
          V.y₁ V.y₂ (sweepName base (k+1) 0)
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn vIn uIn
          V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others) e).length) V.y₂
          (sweepName base k 0)) ++
      T.sweepEvents s base e₀ n (k+2)
        (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
        (T.slideBeforeJ (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
          f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) s
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) V uIn vIn base k
          e₀) U { V with y₂ := sweepName base (k+1) 0 } uIn
        (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn := by
  simp only [sweepEvents,hf,↓reduceIte,List.append_assoc]

/-- The events of the clearing of the chain `links` from `root` through the legs `os` at the step `k`, on `m`, along the
chain named in the order of the crossing (`clearChainRev`). -/
def clearStepEventsRev (m : Macro) (base k : ℕ) (os : List ℕ) (links : List StripLink) : List WiringEvent :=
  if links = [] then [] else
    clearEvents (fun e => (macroWord m e).length) (clearAux base k os) links (clearChainRev base k os)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChainRev base k os))

/-- The events of a clearing along the chain named in the order of the crossing are those of the clearing through the
reversed legs: the events read only the wires of the chain. -/
theorem clearStepEventsRev_eq (m : Macro) (base k : ℕ) (os : List ℕ) (links : List StripLink) :
    clearStepEventsRev m base k os links = clearStepEvents m base k os.reverse links := by
  unfold clearStepEventsRev clearStepEvents clearEvents
  have ha : clearAux base k os = clearAux base k os.reverse := by
    funext j; simp [clearAux]
  have hm : chainMiddles (clearChainRev base k os) = chainMiddles (clearChain base k os.reverse 0) :=
    chainMiddles_of_outs _ _ (clearChainRev_out base k os)
  have ho : chainOut (sweepName base k 0) (clearChainRev base k os) =
      chainOut (sweepName base k 0) (clearChain base k os.reverse 0) :=
    chainOut_of_outs _ _ _ (clearChainRev_out base k os)
  rw [ha,hm,ho]

/-- **The events of the black bigon move** (tag 1, Section 14), in the order of its steps. -/
def tag1Events (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : List WiringEvent :=
  let e := M.face d
  let bx := M.rotBefore (M.pair e)
  let ay := M.rot (M.rot e)
  let sd := M.shore d
  let se := M.shore e
  let osx := tag1OthersX M legs root d
  let osy := tag1OthersY M legs root d
  let e₀ := m.1.length
  let m₁ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner sd) (legName (M.name bx)) (hostIn bx)
    (hostName (M.name bx)) (sweepName b 0 3)
  let m₂ := T.insertHostCopy m₁ (T.L.corner se) (legName (M.name ay)) (hostIn ay) (hostName (M.name ay))
    (sweepName b 0 4)
  let m₃ := T.permCopy (T.permCopy m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))))
    (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
  let σ := passName b 0 5 ((fringe d).flatMap leafOld)
  let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d)
    (hostIn e) (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀
  let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
  let m₄' := T.insertStrip m₄ sd (root d) (sweepName b 1 0) (sweepName b 1 1) (sweepName b 1 2) e₀
    (osx ++ [root bx])
  let m₅ := T.sideA m₄ sd (root d) (osx ++ [root bx]) La b 1 e₀
  let restx := ((clearChain b 2 osx.reverse 2).map (·.2.1)).reverse
  let LBx := (sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx
  let m₆ := T.sideBX m₅ sd (linkEnd (root d) La) (sweepName b 2 1) restx LBx b 3 e₀
  let m₆' := T.insertStrip m₆ se (root e) (sweepName b 4 0) (sweepName b 4 1) (sweepName b 4 2) e₀
    (root ay :: osy)
  let m₇ := T.sideA m₆ se (root e) (root ay :: osy) (stem e) b 4 e₀
  let resty := ((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse
  let LBy := (sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay
  let m₈ := T.tag1Prepare M hostIn legs root stem fringe d b m
  let U := tag1SideY M legs root stem d b
  let V := tag1SideX M legs root stem fringe d b
  let fs := tag1Interval M hostIn fringe d b
  let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
  let n := fs.length
  let m₉ := T.sweep se b e₀ n 8 fs m₈ U V (hostIn e) vIn
  let E := sweepEnd se b n 8 fs U V (hostName (M.name e)) vIn
  let kc := 8 + 2 * n
  let m₉' := T.clearOpt m₉ (!se) E.2.1.n [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)]
    (clearChain b kc (E.2.1.others ++ [E.2.1.r]) 0) (sweepName b kc 0)
    (chainOut (sweepName b kc 0) (clearChain b kc (E.2.1.others ++ [E.2.1.r]) 0)) e₀
  (if fringe d = [] then [] else passEvents (fun x => (macroWord m₃ x).length) (fun j => sweepName b 1 (3 + j)) σ
      (fringe d) (sweepName b 0 1) (sweepName b 0 2)) ++
    clearStepEventsRev m₄' b 2 (osx ++ [root bx]) ((sweepName b 1 1,sweepName b 1 2,root d,false) :: La) ++
    clearStepEventsRev m₅ b 3 (linkEnd (root d) La :: restx) LBx ++
    clearStepEventsRev m₆' b 5 (root ay :: osy) ((sweepName b 4 1,sweepName b 4 2,root e,false) :: stem e) ++
    clearStepEventsRev m₇ b 6 (resty ++ [linkEnd (root e) (stem e)]) LBy ++
    T.sweepEvents se b e₀ n 8 fs m₈ U V (hostIn e) vIn ++
    clearStepEvents m₉ b kc (E.2.1.others ++ [E.2.1.r]) [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)] ++
    clearStepEvents m₉' b (kc + 1) (E.1.r :: E.1.others) [(E.1.y₁,E.1.y₂,E.1.ℓ,false)]


/-- Sweep names are at least the base. -/
theorem sweepName_ge (base k j : ℕ) : base ≤ sweepName base k j := by unfold sweepName; omega

/-- The outputs of the events of the sweep are named above the base. -/
theorem sweepEvents_above (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide)
    (uIn vIn : ℕ), ∀ ev ∈ T.sweepEvents s base e₀ n k fs m U V uIn vIn, ∀ out ∈ ev.outputs,
      ∃ k' j, out.1 = sweepName base k' j := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn ev hev; simp [sweepEvents] at hev
  | succ n ih =>
      intro k fs m U V uIn vIn ev hev out hout
      rcases fs with _ | ⟨f,rest⟩
      · simp [sweepEvents] at hev
      have slideOut : ∀ (len : ℕ → ℕ) (y k' j' : ℕ), ev ∈ slideEvents len y (sweepName base k' j') →
          ∃ k'' j, out.1 = sweepName base k'' j := fun len y k' j' h => by
        simp [slideEvents] at h; subst h
        simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
        subst hout; exact ⟨k',j',rfl⟩
      by_cases hf : f.shore = s
      · rw [T.sweepEvents_after s base e₀ n k f rest m U V uIn vIn hf] at hev
        simp only [List.mem_append] at hev
        rcases hev with (h | h) | h
        · exact slideOut _ _ _ _ h
        · exact slideOut _ _ _ _ h
        · exact ih _ _ _ _ _ _ _ ev h out hout
      · rw [T.sweepEvents_pass s base e₀ n k f rest m U V uIn vIn hf] at hev
        simp only [List.mem_append] at hev
        rcases hev with (h | h | h) | h
        · by_cases hr : rest = []
          · simp [hr] at h
          · simp only [hr,↓reduceIte] at h
            rcases passEvents_outputs _ _ _ _ _ _ ev h out hout with h' | h' | h' | ⟨j,h'⟩
            · exact ⟨k,4,h'⟩
            · exact ⟨k,5,h'⟩
            · obtain ⟨x,-,h''⟩ := List.mem_map.mp h'; exact ⟨k,6 + (rest.flatMap leafOld).idxOf x,h''.symm⟩
            · exact ⟨k+1,3 + j,h'⟩
        · exact slideOut _ _ _ _ h
        · exact slideOut _ _ _ _ h
        · exact ih _ _ _ _ _ _ _ ev h out hout

/-- **The outputs of the events of the black bigon move are named above the base** (Section 14): the form used by
`wiringWellFormed_append_of_base`. -/
theorem tag1Events_above (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ∀ ev ∈ T.tag1Events M hostIn legs root stem fringe d b m, ∀ out ∈ ev.outputs, b ≤ out.1 := by
  intro ev hev out hout
  suffices h : ∃ k j, out.1 = sweepName b k j by obtain ⟨k,j,h⟩ := h; rw [h]; exact sweepName_ge b k j
  simp only [tag1Events,List.mem_append] at hev
  rcases hev with ((((((h | h) | h) | h) | h) | h) | h) | h
  · split_ifs at h
    · exact absurd h List.not_mem_nil
    · rcases passEvents_outputs _ _ _ _ _ _ ev h out hout with h' | h' | h' | ⟨j,h'⟩
      · exact ⟨0,1,h'⟩
      · exact ⟨0,2,h'⟩
      · obtain ⟨x,-,h''⟩ := List.mem_map.mp h'; exact ⟨0,5 + ((fringe d).flatMap leafOld).idxOf x,h''.symm⟩
      · exact ⟨1,3 + j,h'⟩
  · rw [clearStepEventsRev_eq] at h; exact clearStepEvents_above _ _ _ _ _ ev h out hout
  · rw [clearStepEventsRev_eq] at h; exact clearStepEvents_above _ _ _ _ _ ev h out hout
  · rw [clearStepEventsRev_eq] at h; exact clearStepEvents_above _ _ _ _ _ ev h out hout
  · rw [clearStepEventsRev_eq] at h; exact clearStepEvents_above _ _ _ _ _ ev h out hout
  · exact T.sweepEvents_above _ _ _ _ _ _ _ _ _ _ _ ev h out hout
  · exact clearStepEvents_above _ _ _ _ _ ev h out hout
  · exact clearStepEvents_above _ _ _ _ _ ev h out hout


/-- The event of a slide at the step `k`: a well-formed record naming the copied wire and the new wire. -/
theorem slideEvents_step (len : ℕ → ℕ) (base k y₂ : ℕ) (hy : y₂ < base ∨ ∃ k' j, k' < k ∧ y₂ = sweepName base k' j) :
    WiringWellFormed (slideEvents len y₂ (sweepName base k 0)) ∧
      NamesBefore base (k+1) (slideEvents len y₂ (sweepName base k 0)) ∧
      OutputsFrom base k (slideEvents len y₂ (sweepName base k 0)) := by
  refine ⟨wiringWellFormed_slideEvents _ _ _ (ne_sweepName_of_before hy 0),fun ev hev iv hiv => ?_,
    fun ev hev out hout => ?_⟩
  · simp only [slideEvents,List.mem_singleton] at hev; subst hev
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
    rcases hiv with rfl | rfl
    · exact hy.imp_right fun ⟨k',j,hk,e⟩ => ⟨k',j,by omega,e⟩
    · exact Or.inr ⟨k,0,by omega,rfl⟩
  · simp only [slideEvents,List.mem_singleton] at hev; subst hev
    simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
    subst hout; exact ⟨k,0,le_rfl,rfl⟩

/-- The event of the junction after a visit at the step `k`, writing the slot `j` of the step: a well-formed record
naming the wire it passes the word on to and the fresh ribbon. -/
theorem slideEvents_slot (len : ℕ → ℕ) (base k j y : ℕ)
    (hy : y < base ∨ ∃ k' j', k' < k + 1 ∧ y = sweepName base k' j') (ne : y ≠ sweepName base k j) :
    WiringWellFormed (slideEvents len y (sweepName base k j)) ∧
      NamesBefore base (k+1) (slideEvents len y (sweepName base k j)) ∧
      OutputsFrom base k (slideEvents len y (sweepName base k j)) := by
  refine ⟨wiringWellFormed_slideEvents _ _ _ ne,fun ev hev iv hiv => ?_,fun ev hev out hout => ?_⟩
  · simp only [slideEvents,List.mem_singleton] at hev; subst hev
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
    rcases hiv with rfl | rfl
    · exact hy
    · exact Or.inr ⟨k,j,by omega,rfl⟩
  · simp only [slideEvents,List.mem_singleton] at hev; subst hev
    simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
    subst hout; exact ⟨k,j,le_rfl,rfl⟩

/-- The names of a state of the sweep: the old ribbons of the leaves of the interval and the wires of the two strips
are ribbons of the drawing. -/
theorem SweepState.olds {m : Macro} {s : Bool} {U V : SlideSide} {uIn uOut vIn : ℕ} {fs : List FringeLeaf}
    {base e₀ k : ℕ} {X : List MacroVertex} (St : T.SweepState m s U V uIn uOut vIn fs base e₀ k X) :
    (∀ e ∈ fs.flatMap leafOld, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j) ∧
    (U.y₁ < base ∨ ∃ k' j, k' < k ∧ U.y₁ = sweepName base k' j) ∧
    (V.y₂ < base ∨ ∃ k' j, k' < k ∧ V.y₂ = sweepName base k' j) ∧ (fs.flatMap leafOld).Nodup := by
  have names := St.namesIn T
  refine ⟨fun e he => St.fresh e (names e ?_),St.fresh _ (names _ (by simp [sideNames])),
    St.fresh _ (names _ (by simp [sideNames])),?_⟩
  · obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he⟩))
  · have nd := St.nd
    have sub : (fs.flatMap leafOld).Sublist (sideNames U V uIn ++ (uOut :: fs.flatMap leafRibbons)) := by
      refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      refine List.Sublist.trans ?_ (List.sublist_cons_self _ _)
      exact List.Sublist.flatMap_right _ fun f _ => by
        simp only [leafOld,leafRibbons]
        exact ((List.sublist_append_right _ _).cons_cons _).cons _
    exact nd.sublist sub


/-- The events of a corner pass at the step `k` name no ribbon of the slot 0 of the step `k+1`. -/
theorem passEvents_step_avoid (len : ℕ → ℕ) (base k jB jB' o : ℕ) (fs : List FringeLeaf)
    (old : ∀ e ∈ fs.flatMap leafOld, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j) :
    ∀ ev ∈ passEvents len (fun j => sweepName base (k+1) (3 + j)) (passName base k o (fs.flatMap leafOld)) fs
      (sweepName base k jB) (sweepName base k jB'), ∀ iv ∈ ev.2, iv.1 ≠ sweepName base (k+1) 0 := by
  have crossMem : ∀ p ∈ pathCrossings fs, p.1 ∈ fs.flatMap leafOld := fun p hp =>
    (pathCrossings_perm fs).subset (List.mem_map_of_mem hp)
  have oldK : ∀ e ∈ fs.flatMap leafOld, e ≠ sweepName base (k+1) 0 := fun e he =>
    ne_sweepName_of_before ((old e he).imp_right fun ⟨k',j',hk,e'⟩ => ⟨k',j',by omega,e'⟩) 0
  have kne : ∀ j, sweepName base k j ≠ sweepName base (k+1) 0 := fun j h => by
    have := (sweepName_injective base h).1; omega
  intro ev hev iv hiv
  simp only [passEvents,List.mem_append] at hev
  rcases hev with (h | h) | h
  · rcases bundleEvents_names _ _ _ _ ev h iv hiv with h' | ⟨p,hp,h'⟩ | ⟨j,h'⟩ <;> rw [h']
    · exact kne jB
    · exact oldK _ (crossMem p hp)
    · intro h''; have := (sweepName_injective base h'').2; omega
  · simp [contEvents] at h; subst h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
    rcases hiv with rfl | rfl
    · exact kne jB
    · exact kne jB'
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
    rcases hiv with rfl | rfl
    · exact oldK e he
    · exact kne _

/-- The events of a corner pass at the step `k` name no ribbon of a slot `j₀` of the step `k` below the slots of the
renamed old ribbons, other than the bundled wire and its output. -/
theorem passEvents_step_avoid_slot (len : ℕ → ℕ) (base k jB jB' o j₀ : ℕ) (fs : List FringeLeaf)
    (old : ∀ e ∈ fs.flatMap leafOld, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j)
    (hB : j₀ ≠ jB) (hB' : j₀ ≠ jB') (ho : j₀ < o) :
    ∀ ev ∈ passEvents len (fun j => sweepName base (k+1) (3 + j)) (passName base k o (fs.flatMap leafOld)) fs
      (sweepName base k jB) (sweepName base k jB'), ∀ iv ∈ ev.2, iv.1 ≠ sweepName base k j₀ := by
  have crossMem : ∀ p ∈ pathCrossings fs, p.1 ∈ fs.flatMap leafOld := fun p hp =>
    (pathCrossings_perm fs).subset (List.mem_map_of_mem hp)
  have oldK : ∀ e ∈ fs.flatMap leafOld, e ≠ sweepName base k j₀ := fun e he => ne_sweepName_of_before (old e he) j₀
  have kne : ∀ j, j ≠ j₀ → sweepName base k j ≠ sweepName base k j₀ := fun j hj h => hj (sweepName_injective base h).2
  intro ev hev iv hiv
  simp only [passEvents,List.mem_append] at hev
  rcases hev with (h | h) | h
  · rcases bundleEvents_names _ _ _ _ ev h iv hiv with h' | ⟨p,hp,h'⟩ | ⟨j,h'⟩ <;> rw [h']
    · exact kne jB (Ne.symm hB)
    · exact oldK _ (crossMem p hp)
    · intro h''; have := (sweepName_injective base h'').1; omega
  · simp [contEvents] at h; subst h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
    rcases hiv with rfl | rfl
    · exact kne jB (Ne.symm hB)
    · exact kne jB' (Ne.symm hB')
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
    rcases hiv with rfl | rfl
    · exact oldK e he
    · exact kne _ (by omega)

/-- The sweep over no leaves has no events. -/
theorem sweepEvents_nil (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (m : Macro) (U V : SlideSide) (uIn vIn : ℕ),
    T.sweepEvents s base e₀ n k [] m U V uIn vIn = []
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _ => rfl

/-- **The events of the sweep are a well-formed record** (Section 14), named below the step `k + 2n`, written from the
step `k` on. -/
theorem sweepEvents_wf (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState m s U V uIn uOut vIn fs base e₀ k X →
      WiringWellFormed (T.sweepEvents s base e₀ n k fs m U V uIn vIn) ∧
        NamesBefore base (k + 2 * n) (T.sweepEvents s base e₀ n k fs m U V uIn vIn) ∧
        OutputsFrom base k (T.sweepEvents s base e₀ n k fs m U V uIn vIn) := by
  have triv : ∀ κ κ', WiringWellFormed ([] : List WiringEvent) ∧ NamesBefore base κ [] ∧ OutputsFrom base κ' [] :=
    fun _ _ => ⟨wiringWellFormed_nil,fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil⟩
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _; exact triv _ _
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St
      rcases fs with _ | ⟨f,rest⟩
      · exact triv _ _
      have lenRest : rest.length ≤ n := by simpa using len
      obtain ⟨olds,uy,vy,ndOld⟩ := St.olds T
      by_cases hf : f.shore = s
      · rw [T.sweepEvents_after s base e₀ n k f rest m U V uIn vIn hf]
        have St' := T.sweepState_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        obtain ⟨w₂,n₂,o₂⟩ := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St'
        obtain ⟨w₁,n₁,o₁⟩ := slideEvents_step (fun e => (macroWord m e).length) base k U.y₁ uy
        -- the junction after the visit
        have hJ : ∀ len : ℕ → ℕ, WiringWellFormed (slideEvents len (sweepName base k 0) (sweepName base k 3)) ∧
            NamesBefore base (k+1) (slideEvents len (sweepName base k 0) (sweepName base k 3)) ∧
            OutputsFrom base k (slideEvents len (sweepName base k 0) (sweepName base k 3)) := fun len =>
          slideEvents_slot len base k 3 (sweepName base k 0) (Or.inr ⟨k,0,Nat.lt_succ_self k,rfl⟩)
            (fun h => by have := (sweepName_injective base h).2; omega)
        have apart : ∀ len' : ℕ → ℕ, ∀ ev ∈ slideEvents len' (sweepName base k 0) (sweepName base k 3),
            ∀ out ∈ ev.outputs, ∀ ev' ∈ slideEvents (fun e => (macroWord m e).length) U.y₁ (sweepName base k 0),
              ∀ iv ∈ ev'.2, iv.1 ≠ out.1 := by
          intro len' ev hev out hout ev' hev' iv hiv e
          simp only [slideEvents,List.mem_singleton] at hev hev'; subst hev; subst hev'
          simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
          subst hout
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
          rcases hiv with rfl | rfl
          · exact ne_sweepName_of_before uy 3 e
          · have e' : sweepName base k 0 = sweepName base k 3 := e
            have := (sweepName_injective base e').2; omega
        exact ⟨wiringWellFormed_append_steps base (k+1) _ _ (wiringWellFormed_append_apart _ _ w₁ (hJ _).1 (apart _)) w₂
            (n₁.append (hJ _).2.1) o₂,
          ((n₁.append (hJ _).2.1).mono (by omega)).append (n₂.mono (by omega)),
          (o₁.append (hJ _).2.2).append (o₂.mono (by omega))⟩
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        rw [T.sweepEvents_pass s base e₀ n k f rest m U V uIn vIn hf, ← List.append_assoc]
        have vy' : V.y₂ < base ∨ ∃ k' j, k' < k + 1 ∧ V.y₂ = sweepName base k' j :=
          vy.imp_right fun ⟨k',j,hk,e⟩ => ⟨k',j,by omega,e⟩
        obtain ⟨wS,nS,oS⟩ := slideEvents_step (fun e => (macroWord (T.passOpt m (!s) (sweepPassName base k rest)
          rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4)
          (sweepName base k 5) e₀) e).length) base (k+1) V.y₂ vy'
        -- the junction after the visit
        have hJ : ∀ len : ℕ → ℕ, WiringWellFormed (slideEvents len V.y₂ (sweepName base k 0)) ∧
            NamesBefore base (k+1) (slideEvents len V.y₂ (sweepName base k 0)) ∧
            OutputsFrom base k (slideEvents len V.y₂ (sweepName base k 0)) := fun len =>
          slideEvents_slot len base k 0 V.y₂ vy' (ne_sweepName_of_before vy 0)
        have apartSJ : ∀ len len' : ℕ → ℕ, ∀ ev ∈ slideEvents len' V.y₂ (sweepName base k 0), ∀ out ∈ ev.outputs,
            ∀ ev' ∈ slideEvents len V.y₂ (sweepName base (k+1) 0), ∀ iv ∈ ev'.2, iv.1 ≠ out.1 := by
          intro len len' ev hev out hout ev' hev' iv hiv e
          simp only [slideEvents,List.mem_singleton] at hev hev'; subst hev; subst hev'
          simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
          subst hout
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
          rcases hiv with rfl | rfl
          · exact ne_sweepName_of_before vy 0 e
          · have e' : sweepName base (k+1) 0 = sweepName base k 0 := e
            have := (sweepName_injective base e').1; omega
        by_cases ne : rest = []
        · subst ne
          simp only [↓reduceIte,List.nil_append,List.map_nil,shiftPath,sweepEvents_nil,List.append_nil]
          exact ⟨wiringWellFormed_append_apart _ _ wS (hJ _).1 (apartSJ _ _),
            (nS.mono (by omega)).append ((hJ _).2.1.mono (by omega)),(oS.mono (by omega)).append (hJ _).2.2⟩
        · simp only [ne,↓reduceIte]
          have oldsR : ∀ e ∈ rest.flatMap leafOld, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j :=
            fun e he => olds e (by simp only [List.flatMap_cons]; exact List.mem_append_right _ he)
          have ndR : (rest.flatMap leafOld).Nodup := by
            simp only [List.flatMap_cons] at ndOld; exact (List.nodup_append.mp ndOld).2.1
          obtain ⟨wP,nP,oP⟩ := passEvents_step_wf_idx (fun e => (macroWord m e).length) base k 4 5 6 rest (by omega)
            (by omega) ndR oldsR
          have avoid := passEvents_step_avoid (fun e => (macroWord m e).length) base k 4 5 6 rest oldsR
          have avoid₀ := passEvents_step_avoid_slot (fun e => (macroWord m e).length) base k 4 5 6 0 rest oldsR
            (by omega) (by omega) (by omega)
          have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          have hu : f.hostIn = uOut := St.path.1
          have St₁ := T.sweepState_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have yoNew := T.sweepState_pass_yoNew m s U V uIn uOut vIn f rest base e₀ k X St
          rw [p0] at yoNew
          have St₂ := T.sweepState_beforeJ_next _ s U V uIn f.hostIn vIn _ _ base e₀ k _ St₁ hf' yoNew
          obtain ⟨wR,nR,oR⟩ := ih (k+2) _ _ U _ uIn f.hostIn _ _ (by
            rw [shiftPath_length,List.length_map]; exact lenRest) St₂
          rw [p0] at wS nS oS ⊢
          have wPS : WiringWellFormed (passEvents (fun e => (macroWord m e).length)
              (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
              (sweepName base k 5) ++ slideEvents (fun e => (macroWord (T.passStep m (!s)
                (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
                (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) e).length) V.y₂
              (sweepName base (k+1) 0)) := by
            refine wiringWellFormed_append_apart _ _ wP wS (fun ev hev out hout ev' hev' iv hiv e => ?_)
            simp only [slideEvents,List.mem_singleton] at hev; subst hev
            simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
            subst hout
            exact avoid ev' hev' iv hiv e
          refine ⟨wiringWellFormed_append_steps base (k+2) _ _ (wiringWellFormed_append_apart _ _ wPS (hJ _).1
              (fun ev hev out hout ev' hev' iv hiv e => ?_)) wR ((nP.append nS).append ((hJ _).2.1.mono (by omega))) oR,
            (((nP.mono (by omega)).append (nS.mono (by omega))).append ((hJ _).2.1.mono (by omega))).append
              (nR.mono (by omega)),
            ((oP.append (oS.mono (by omega))).append (hJ _).2.2).append (oR.mono (by omega))⟩
          rcases List.mem_append.mp hev' with h | h
          · simp only [slideEvents,List.mem_singleton] at hev; subst hev
            simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
            subst hout
            exact avoid₀ ev' h iv hiv e
          · exact apartSJ _ _ ev hev out hout ev' h iv hiv e


/-- The crossed ribbons of a chain are among its `Y` ribbons. -/
theorem chainCross_before {base k : ℕ} (links : List StripLink)
    (h : ∀ y ∈ chainYs links, y < base ∨ ∃ k' j, k' < k ∧ y = sweepName base k' j) :
    ∀ p ∈ chainCross links, p.1 < base ∨ ∃ k' j, k' < k ∧ p.1 = sweepName base k' j := by
  intro p hp
  simp only [chainCross,List.mem_map] at hp
  obtain ⟨l,hl,rfl⟩ := hp
  refine h _ (List.mem_flatMap.mpr ⟨l,hl,?_⟩)
  rcases linkOuter_mem l with e | e <;> rw [e] <;> simp

/-- The `y`-names of a chain headed by a link are its two `y`-names followed by the rest. -/
theorem chainYs_cons (y₁ y₂ n : ℕ) (f : Bool) (L : List StripLink) :
    chainYs ((y₁,y₂,n,f) :: L) = y₁ :: y₂ :: chainYs L := rfl

/-- Every `y`-name of passed links is one of the old links or one of the two bundle names. -/
theorem chainYs_passLinks (fs : List FringeLeaf) (L : List StripLink) (g B B' : ℕ) (y : ℕ)
    (hy : y ∈ chainYs (passLinks fs L g B B')) : y ∈ chainYs L ∨ y = B ∨ y = B' := by
  unfold passLinks at hy
  split_ifs at hy
  · exact Or.inl hy
  · simp only [chainYs,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
      List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- **The events of the black bigon move are a well-formed record** (Section 14): given the old `Y` ribbons of the four
stems and the distinct old ribbons of the fringe leaves of `d`, and the state of the sweep that the preparation
reaches. -/
theorem wiringWellFormed_tag1Events (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (oldStem : ∀ j ∈ [d,M.rotBefore (M.pair (M.face d)),M.face d,M.rot (M.rot (M.face d))], ∀ y ∈ chainYs (stem j),
      y < b)
    (oldLeaf : ∀ x ∈ (fringe d).flatMap leafOld, x < b) (ndLeaf : ((fringe d).flatMap leafOld).Nodup)
    (X : List MacroVertex)
    (St : T.SweepState (T.tag1Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
      (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    WiringWellFormed (T.tag1Events M hostIn legs root stem fringe d b m) := by
  set n := (tag1Interval M hostIn fringe d b).length with hn
  have bef : ∀ {y : ℕ} (k : ℕ), y < b → y < b ∨ ∃ k' j, k' < k ∧ y = sweepName b k' j := fun _ h => Or.inl h
  have sn : ∀ {k k' j : ℕ}, k' < k → sweepName b k' j < b ∨ ∃ k'' j', k'' < k ∧ sweepName b k' j = sweepName b k'' j' :=
    fun h => Or.inr ⟨_,_,h,rfl⟩
  -- the stems
  have stemB : ∀ j ∈ [d,M.rotBefore (M.pair (M.face d)),M.face d,M.rot (M.rot (M.face d))], ∀ k,
      ∀ y ∈ chainYs (stem j), y < b ∨ ∃ k' j', k' < k ∧ y = sweepName b k' j' := fun j hj k y hy =>
    Or.inl (oldStem j hj y hy)
  -- the final state of the sweep
  obtain ⟨X',Sf,-⟩ := T.sweep_end (M.shore (M.face d)) b m.1.length mates n 8 _ _ _ _ _ _ _ X le_rfl St
  have fin := Sf.namesIn T
  have yV : ∀ y ∈ [(sweepEnd (M.shore (M.face d)) b n 8 (tag1Interval M hostIn fringe d b)
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostName (M.name (M.face d)))
      (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1.y₁,
      (sweepEnd (M.shore (M.face d)) b n 8 (tag1Interval M hostIn fringe d b)
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostName (M.name (M.face d)))
      (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1.y₂],
      y < b ∨ ∃ k' j, k' < 8 + 2 * n ∧ y = sweepName b k' j := by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl <;> exact Sf.fresh _ (fin _ (by simp [sideNames]))
  have yU : ∀ y ∈ [(sweepEnd (M.shore (M.face d)) b n 8 (tag1Interval M hostIn fringe d b)
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostName (M.name (M.face d)))
      (passIn (fringe d) (hostIn d) (hostName (M.name d)))).1.y₁,
      (sweepEnd (M.shore (M.face d)) b n 8 (tag1Interval M hostIn fringe d b)
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostName (M.name (M.face d)))
      (passIn (fringe d) (hostIn d) (hostName (M.name d)))).1.y₂],
      y < b ∨ ∃ k' j, k' < 8 + 2 * n + 1 ∧ y = sweepName b k' j := by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl <;> exact (Sf.fresh _ (fin _ (by simp [sideNames]))).imp_right
      fun ⟨k',j,hk,e⟩ => ⟨k',j,by omega,e⟩
  obtain ⟨wS,nS,oS⟩ := T.sweepEvents_wf (M.shore (M.face d)) b m.1.length mates n 8 _ _ _ _ _ _ _ X le_rfl St
  have step : ∀ {κ₀ κ κ' : ℕ} {P Q : List WiringEvent}, κ₀ ≤ κ → κ ≤ κ' → WiringWellFormed P ∧ NamesBefore b κ₀ P →
      WiringWellFormed Q ∧ NamesBefore b κ' Q ∧ OutputsFrom b κ Q →
          WiringWellFormed (P ++ Q) ∧ NamesBefore b κ' (P ++ Q) :=
    fun {κ₀} {κ} {κ'} {P} {Q} le₀ le hP hQ => ⟨wiringWellFormed_append_steps b κ P Q hP.1 hQ.1 (hP.2.mono le₀) hQ.2.2,
      (hP.2.mono (le₀.trans le)).append hQ.2.1⟩
  have clearPart : ∀ (m' : Macro) (k : ℕ) (os : List ℕ) (links : List StripLink), os ≠ [] →
      (∀ y ∈ chainYs links, y < b ∨ ∃ k' j, k' < k ∧ y = sweepName b k' j) →
      WiringWellFormed (clearStepEvents m' b k os links) ∧ NamesBefore b (k+1) (clearStepEvents m' b k os links) ∧
        OutputsFrom b k (clearStepEvents m' b k os links) := fun m' k os links one h =>
    ⟨clearStepEvents_wf m' b k os links one (chainCross_before links h),
      clearStepEvents_names m' b k os links one (chainCross_before links h),clearStepEvents_outputs m' b k os links one⟩
  have clearPartRev : ∀ (m' : Macro) (k : ℕ) (os : List ℕ) (links : List StripLink), os ≠ [] →
      (∀ y ∈ chainYs links, y < b ∨ ∃ k' j, k' < k ∧ y = sweepName b k' j) →
      WiringWellFormed (clearStepEventsRev m' b k os links) ∧ NamesBefore b (k+1) (clearStepEventsRev m' b k os links) ∧
        OutputsFrom b k (clearStepEventsRev m' b k os links) := fun m' k os links one h => by
    rw [clearStepEventsRev_eq]
    exact clearPart m' k os.reverse links (by simpa using one) h
  have pd := stemB d (by simp)
  have pbx := stemB (M.rotBefore (M.pair (M.face d))) (by simp)
  have pe := stemB (M.face d) (by simp)
  have pby := stemB (M.rot (M.rot (M.face d))) (by simp)
  have yLA : ∀ y ∈ chainYs ((sweepName b 1 1,sweepName b 1 2,root d,false) ::
      passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)),
      y < b ∨ ∃ k' j, k' < 2 ∧ y = sweepName b k' j := by
    intro y hy
    rw [chainYs_cons] at hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · exact sn (by omega)
    · exact sn (by omega)
    · rcases chainYs_passLinks _ _ _ _ _ y hy with h | rfl | rfl
      · exact pd 2 y h
      · exact sn (by omega)
      · exact sn (by omega)
  have yCons : ∀ (y₁ y₂ r : ℕ) (L : List StripLink) (k : ℕ), (y₁ < b ∨ ∃ k' j, k' < k ∧ y₁ = sweepName b k' j) →
      (y₂ < b ∨ ∃ k' j, k' < k ∧ y₂ = sweepName b k' j) →
      (∀ y ∈ chainYs L, y < b ∨ ∃ k' j, k' < k ∧ y = sweepName b k' j) →
      ∀ y ∈ chainYs ((y₁,y₂,r,false) :: L), y < b ∨ ∃ k' j, k' < k ∧ y = sweepName b k' j := by
    intro y₁ y₂ r L k h₁ h₂ hL y hy
    rw [chainYs_cons] at hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · exact h₁
    · exact h₂
    · exact hL y hy
  have hA : ∀ (len : ℕ → ℕ), WiringWellFormed (if fringe d = [] then [] else passEvents len
      (fun j => sweepName b 1 (3 + j)) (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (sweepName b 0 1)
      (sweepName b 0 2)) ∧ NamesBefore b 2 (if fringe d = [] then [] else passEvents len
      (fun j => sweepName b 1 (3 + j)) (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (sweepName b 0 1)
      (sweepName b 0 2)) := fun len => by
    split_ifs
    · exact ⟨wiringWellFormed_nil,fun _ h => absurd h List.not_mem_nil⟩
    · obtain ⟨w,nm,-⟩ := passEvents_step_wf_idx len b 0 1 2 5 (fringe d) (by omega)
        (by omega) ndLeaf (fun x hx => Or.inl (oldLeaf x hx))
      exact ⟨w,nm⟩
  have nil' : ∀ k, ∀ y ∈ chainYs ([] : List StripLink), y < b ∨ ∃ k' j, k' < k ∧ y = sweepName b k' j :=
    fun _ y hy => absurd hy (by simp [chainYs])
  unfold tag1Events
  dsimp only
  refine (step (κ₀ := 8 + 2 * n + 1) (κ := 8 + 2 * n + 1) (κ' := 8 + 2 * n + 2) le_rfl (by omega) ?_
    (clearPart _ _ _ _ (List.cons_ne_nil _ _) (yCons _ _ _ [] _ (yU _ List.mem_cons_self)
        (yU _ (List.mem_cons_of_mem _ List.mem_cons_self)) (nil' _)))).1
  refine step (κ₀ := 8 + 2 * n) (κ := 8 + 2 * n) (κ' := 8 + 2 * n + 1) le_rfl (by omega) ?_
    (clearPart _ _ _ _ (by simp) (yCons _ _ _ [] _ (yV _ List.mem_cons_self)
      (yV _ (List.mem_cons_of_mem _ List.mem_cons_self)) (nil' _)))
  refine step (κ₀ := 7) (κ := 8) (κ' := 8 + 2 * n) (by omega) (by omega) ?_ ⟨wS,nS,oS⟩
  refine step (κ₀ := 6) (κ := 6) (κ' := 7) le_rfl (by omega) ?_
    (clearPartRev _ 6 _ _ (by simp) (yCons _ _ _ _ 6 (sn (by omega)) (sn (by omega)) (pby 6)))
  refine step (κ₀ := 4) (κ := 5) (κ' := 6) (by omega) (by omega) ?_
    (clearPartRev _ 5 _ _ (List.cons_ne_nil _ _) (yCons _ _ _ _ 5 (sn (by omega)) (sn (by omega)) (pe 5)))
  refine step (κ₀ := 3) (κ := 3) (κ' := 4) le_rfl (by omega) ?_
    (clearPartRev _ 3 _ _ (List.cons_ne_nil _ _) (yCons _ _ _ _ 3 (sn (by omega)) (sn (by omega)) (pbx 3)))
  exact step (κ₀ := 2) (κ := 2) (κ' := 3) le_rfl (by omega) (hA _)
    (clearPartRev _ 2 _ _ (by simp) yLA)


/-- **The replay state after the black bigon move** (tag 1, Section 14): the drawing of `tag1Write`, the
events of `tag1Events`, the starts of `MacroState.afterMove`, names above the fresh base of the state. -/
def tag1State (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState) : MacroState :=
  s.afterMove (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1)
    (T.tag1Events M hostIn legs root stem fringe d s.freshBase s.1)

/-- **The record clauses after the black bigon move** (Section 14): the record well formed and the entrance
names kept. -/
theorem tag1State_record (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState)
    (wiring : WiringWellFormed s.wiring)
    (newWF : WiringWellFormed (T.tag1Events M hostIn legs root stem fringe d s.freshBase s.1)) :
    WiringWellFormed (T.tag1State M hostIn legs root stem fringe d s).wiring ∧
      ∀ e ∈ recordNames s.wiring, e ∈ recordNames (T.tag1State M hostIn legs root stem fringe d s).wiring :=
  ⟨afterMove_wiring s _ _ wiring newWF fun ev hev out hout =>
      Or.inr (T.tag1Events_above M hostIn legs root stem fringe d s.freshBase s.1 ev hev out hout),
    fun e he => afterMove_recordNames s _ _ e he⟩


end ReplayTable

end SymPlGH.Record.Direct
