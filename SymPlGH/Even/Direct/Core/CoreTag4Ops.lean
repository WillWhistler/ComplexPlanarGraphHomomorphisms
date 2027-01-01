module

public import SymPlGH.Even.Direct.Core.CoreTag2Dart
public import SymPlGH.Even.Direct.Core.CoreGatherOwner
public import SymPlGH.Even.Direct.Core.CoreTag0AProg
public import SymPlGH.Even.Direct.Core.CoreTag4Scale

/-!
# The writers of the move of tag 4 as programs

Lemma 14.11. The writers the move of a white leaf
petal composes, as programs on any input: the index of a passed old ribbon (`oldIndexProgram`), nodes renamed by a renaming
program (`renNodeProgram`, `renNodesProgram`, with the renamings `foldRenProgram`, `loopRenProgram`), the pass of a corner with the old ribbons
renamed by a renaming program (`passStepRP`, `passOptRP`), the stem and the host ribbon after the pass (`passLinksProgram`,
`passInProgram`), the other legs after a clearing (`clearOthersProgram`), the two corners of the hub fused into a loop
(`loopFuseProgram`) or the bare loop (`bareLoopProgram`), the connection of the petal (`petalConnectProgram`), the leg and the chain of
the loop (`petalLoopLegProgram`, `petalLoopLinksProgram`), the loop leaving around a transparent interior (`petalClearProgram`), the fold
of the petal with a given decoder label (`ReplayTable.petalFoldD`, `petalFoldDP`), and the ungluing of a first factor
(`unglueFirstProgram`, `unglueWriteFirstProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The fold of the petal with a decoder label** (`ReplayTable.petalFold`): the decoder label `dl` in place of the
decoder of the vacuum. -/
def petalFoldD (m : Macro) (s : Bool) (dl ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h : ℕ) (X₁ X₂ IO : List ℕ)
    (O : List MacroVertex) : Macro :=
  (m.replaceRegion (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O)
    (O.map (renameNode (foldRename u vo r rs)) ++ [copyNode T.L (ℓ₂ :: (X₁ ++ X₂)), decoderNode dl rs ℓd,
      cornerNode (T.L.corner s) ℓd a h, cornerNode (T.L.corner s) ℓ₂ h b])
    ([ℓ₁, la, r] ++ ([u] ++ IO))
    ([(rs, m.address r)] ++ IO.map (fun e => (e, m.address e)) ++ [(ℓd, m.address ℓ₁), (h, m.address a)])).rename
    (Equiv.swap r rs)

end ReplayTable

namespace CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run MSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run
  subP subP_run getDP getDP_run notP notP_run)
open SymPlGH.Record.Direct.ReplayTable (oldIndex foldRename loopRename passLinks passIn clearOthers PetalBare
  petalLoopLeg petalLoopLinks)

section Writers

variable {I : Type} {eI : BitEncoding I}

/-- **The index of a passed old ribbon** (`oldIndex`): its index among the passed old ribbons, past their number for
any other ribbon. -/
def oldIndexProgram (olds : Program I (List ℕ) eI nsB) (x : Program I ℕ eI NB) : Program I ℕ eI NB :=
  ifProgram (memP x olds) (idxOfProgram x olds) (addP (lengthProgram olds) x)

/-- Running the program `oldIndexProgram olds x` on `i` returns `oldIndex (olds.run i) (x.run i)`. -/
@[simp] theorem oldIndexProgram_run (olds : Program I (List ℕ) eI nsB) (x : Program I ℕ eI NB) (i : I) :
    (oldIndexProgram olds x).run i = oldIndex (olds.run i) (x.run i) := by
  simp only [oldIndexProgram, ifProgram_run, memP_run, idxOfProgram_run, addP_run, lengthProgram_run, oldIndex]
  by_cases h : x.run i ∈ olds.run i <;> simp [h]

/-- A node renamed by a renaming program (`renameNode`). -/
def renNodeProgram (σ : RenProgram I eI) (v : Program I MacroVertex eI VB) : Program I MacroVertex eI VB :=
  ((projectFirst _ _).comp v).fanout (mapWithProgram ((projectSecond _ _).comp v) (renPortProgram σ))

/-- Running the program `renNodeProgram σ v` on `i` returns `renameNode (fun e => σ.run (e, i)) (v.run
i)`. -/
@[simp] theorem renNodeProgram_run (σ : RenProgram I eI) (v : Program I MacroVertex eI VB) (i : I) :
    (renNodeProgram σ v).run i = renameNode (fun e => σ.run (e, i)) (v.run i) := by
  simp [renNodeProgram, renameNode]

/-- Nodes renamed by a renaming program. -/
def renNodesProgram (σ : RenProgram I eI) (O : Program I (List MacroVertex) eI VsB) : Program I (List MacroVertex) eI VsB :=
  mapWithProgram O (renNodeProgram (liftRenP σ) (entProgram VB))

/-- Running the program `renNodesProgram σ O` on `i` returns `(O.run i).map (renameNode fun e => σ.run (e,
i))`. -/
@[simp] theorem renNodesProgram_run (σ : RenProgram I eI) (O : Program I (List MacroVertex) eI VsB) (i : I) :
    (renNodesProgram σ O).run i = (O.run i).map (renameNode fun e => σ.run (e, i)) := by
  simp [renNodesProgram]

/-- The renaming `foldRename u vo r rs`. -/
def foldRenProgram (u vo r rs : Program I ℕ eI NB) : RenProgram I eI :=
  ifProgram (eqP (entProgram NB) (inProgram u)) (inProgram vo) (ifProgram (eqP (entProgram NB) (inProgram r)) (inProgram rs) (entProgram NB))

/-- Running the program `foldRenProgram u vo r rs` on `(e, i)` returns `foldRename (u.run i) (vo.run i)
(r.run i) (rs.run i) e`. -/
@[simp] theorem foldRenProgram_run (u vo r rs : Program I ℕ eI NB) (e : ℕ) (i : I) :
    (foldRenProgram u vo r rs).run (e, i) = foldRename (u.run i) (vo.run i) (r.run i) (rs.run i) e := by
  simp only [foldRenProgram, ifProgram_run, eqP_run, entProgram_run, inProgram_run, foldRename]
  by_cases h₁ : e = u.run i <;> by_cases h₂ : e = r.run i <;> simp [h₁, h₂]

/-- The renaming `loopRename u vo`. -/
def loopRenProgram (u vo : Program I ℕ eI NB) : RenProgram I eI := ifProgram (eqP (entProgram NB) (inProgram u)) (inProgram vo) (entProgram NB)

/-- Running the program `loopRenProgram u vo` on `(e, i)` returns `loopRename (u.run i) (vo.run i) e`. -/
@[simp] theorem loopRenProgram_run (u vo : Program I ℕ eI NB) (e : ℕ) (i : I) :
    (loopRenProgram u vo).run (e, i) = loopRename (u.run i) (vo.run i) e := by
  simp only [loopRenProgram, ifProgram_run, eqP_run, entProgram_run, inProgram_run, loopRename]
  by_cases h : e = u.run i <;> simp [h]

/-- **The pass of a corner over a host path** (`ReplayTable.passStep`), the old ribbons of the passed leaves renamed by
a renaming program `σ` of the input (the renaming slots of the pass input are not read). -/
def passStepRP (C : CoreLabels) (x : Program I PassIn eI passInB) (σ : RenProgram I eI) : Program I Macro eI MB :=
  let m₁ : Program I Macro eI MB := withCrossProgram (psM x) (pathCrossingsProgram (psFs x))
  let w₀ : Program I ℕ eI NB := crossAtProgram (psM x) (pathCrossingsProgram (psFs x))
  let m : Program ((Macro × ℕ) × I) Macro (prodBitEncoding (prodBitEncoding MB NB) eI) MB :=
    (projectFirst MB NB).comp (projectFirst _ eI)
  let w : Program ((Macro × ℕ) × I) ℕ (prodBitEncoding (prodBitEncoding MB NB) eI) NB :=
    (projectSecond MB NB).comp (projectFirst _ eI)
  let y : Program ((Macro × ℕ) × I) PassIn (prodBitEncoding (prodBitEncoding MB NB) eI) passInB :=
    x.comp (projectSecond _ eI)
  let σ' : RenProgram ((Macro × ℕ) × I) (prodBitEncoding (prodBitEncoding MB NB) eI) := liftRenP σ
  let s := psS y
  let fs := psFs y
  let ξ := pathCrossingsProgram fs
  let Is := consP (psH y) (pathInternalProgram fs)
  let moved := shiftPathProgram (psA y) (psH y) (mapWithProgram fs (renameLeafProgram (liftRenP σ') (entProgram fLB)))
  let R' := appP (consP (bundleNodeProgram (psE y) w (psB2 y) ξ) (consP (stripAtProgram C s (psL y) (psB1 y) (psB2 y) (psG y))
    (singleProgram (unbundleNodeProgram (psE y) w (psB1 y) σ' ξ))))
    (appP (pathNodesProgram C moved) (singleProgram (cornerAtShoreProgram C s (psG y) (psH y) (psBb y))))
  let stage := replaceProgram m (consP (cornerAtShoreProgram C s (psL y) (psA y) (psH y)) (pathNodesProgram C fs)) R' Is
    (bundlePassFreshProgram m σ' (pathOldProgram fs) (psL y) (psG y) (psB1 y) (psB2 y) w Is)
  stage.comp ((m₁.fanout w₀).fanout (Program.identity eI))

/-- Running the program `passStepRP (ofTable T) x σ` on `i` returns the value of `T.passStep` given
in the statement. -/
theorem passStepRP_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (x : Program I PassIn eI passInB)
    (σ : RenProgram I eI) (i : I) :
    (passStepRP (ofTable T) x σ).run i =
      T.passStep (x.run i).1 (x.run i).2.1 (fun e => σ.run (e, i)) (x.run i).2.2.2.1 (x.run i).2.2.2.2.1
        (x.run i).2.2.2.2.2.1 (x.run i).2.2.2.2.2.2.1 (x.run i).2.2.2.2.2.2.2.1 (x.run i).2.2.2.2.2.2.2.2.1
        (x.run i).2.2.2.2.2.2.2.2.2.1 (x.run i).2.2.2.2.2.2.2.2.2.2.1 (x.run i).2.2.2.2.2.2.2.2.2.2.2 := by
  simp only [passStepRP, Program.comp_run, Program.fanout_run, Program.identity_run, projectFirst_run,
    projectSecond_run, replaceProgram_run, consP_run, singleProgram_run, appP_run, withCrossProgram_run, crossAtProgram_run,
    pathCrossingsProgram_run, psM_run, psS_run, psFs_run, psL_run, psA_run, psBb_run, psH_run, psG_run, psB1_run, psB2_run,
    psE_run, cornerAtShoreProgram_run, pathNodesProgram_run, bundleNodeProgram_run, stripAtProgram_run, unbundleNodeProgram_run,
    shiftPathProgram_run, mapWithProgram_run, renameLeafProgram_run, liftRenP_run, entProgram_run, pathInternalProgram_run, bundlePassFreshProgram_run,
    pathOldProgram_run, ReplayTable.passStep, bundlePassNodes]

/-- **The pass of a corner if the host path is not empty** (`ReplayTable.passOpt`), the old ribbons renamed by `σ`. -/
def passOptRP (C : CoreLabels) (x : Program I PassIn eI passInB) (σ : RenProgram I eI) : Program I Macro eI MB :=
  ifProgram (isNilProgram (psFs x)) (psM x) (passStepRP C x σ)

/-- Running the program `passOptRP (ofTable T) x σ` on `i` returns the value of `T.passOpt` given in
the statement. -/
theorem passOptRP_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (x : Program I PassIn eI passInB)
    (σ : RenProgram I eI) (i : I) :
    (passOptRP (ofTable T) x σ).run i =
      T.passOpt (x.run i).1 (x.run i).2.1 (fun e => σ.run (e, i)) (x.run i).2.2.2.1 (x.run i).2.2.2.2.1
        (x.run i).2.2.2.2.2.1 (x.run i).2.2.2.2.2.2.1 (x.run i).2.2.2.2.2.2.2.1 (x.run i).2.2.2.2.2.2.2.2.1
        (x.run i).2.2.2.2.2.2.2.2.2.1 (x.run i).2.2.2.2.2.2.2.2.2.2.1 (x.run i).2.2.2.2.2.2.2.2.2.2.2 := by
  by_cases h : (x.run i).2.2.2.1 = []
  · simp [passOptRP, ReplayTable.passOpt, h]
  · simp only [passOptRP, ifProgram_run, isNilProgram_run, psFs_run, h, decide_false, Bool.false_eq_true, ↓reduceIte,
      ReplayTable.passOpt]
    exact passStepRP_run T x σ i

/-- The pass input of a corner: the drawing, the shore, the host path, the corner leg, the host ribbon read by the
corner, the host ribbon after the path, the host ribbon written by the corner, the new leg, the two bundles and the
empty word (the renaming slots `0`). -/
def passInPC (m : Program I Macro eI MB) (s : Program I Bool eI BB) (fs : Program I (List FringeLeaf) eI fLsB)
    (ℓ a b h g B B' e₀ : Program I ℕ eI NB) : Program I PassIn eI passInB :=
  m.fanout (s.fanout (((natProgram 0).fanout (natProgram 0)).fanout (fs.fanout (ℓ.fanout (a.fanout (b.fanout (h.fanout
    (g.fanout (B.fanout (B'.fanout e₀))))))))))

/-- Running the pass input program returns the tuple of the inputs of the pass. -/
@[simp] theorem passInPC_run (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (fs : Program I (List FringeLeaf) eI fLsB) (ℓ a b h g B B' e₀ : Program I ℕ eI NB) (i : I) :
    (passInPC m s fs ℓ a b h g B B' e₀).run i = (m.run i, s.run i, (0, 0), fs.run i, ℓ.run i, a.run i, b.run i,
      h.run i, g.run i, B.run i, B'.run i, e₀.run i) := rfl

/-- The stem of the corner after the pass (`passLinks`). -/
def passLinksProgram (fs : Program I (List FringeLeaf) eI fLsB) (Lx : Program I (List StripLink) eI linksB)
    (g B B' : Program I ℕ eI NB) : Program I (List StripLink) eI linksB :=
  ifProgram (isNilProgram fs) Lx (appP Lx (singleProgram (B.fanout (B'.fanout (g.fanout (constant _ BB true))))))

/-- Running the program `passLinksProgram fs Lx g B B'` on `i` returns `passLinks (fs.run i) (Lx.run i)
(g.run i) (B.run i) (B'.run i)`. -/
@[simp] theorem passLinksProgram_run (fs : Program I (List FringeLeaf) eI fLsB) (Lx : Program I (List StripLink) eI linksB)
    (g B B' : Program I ℕ eI NB) (i : I) :
    (passLinksProgram fs Lx g B B').run i = passLinks (fs.run i) (Lx.run i) (g.run i) (B.run i) (B'.run i) := by
  by_cases h : fs.run i = [] <;> simp [passLinksProgram, passLinks, h]

/-- The host ribbon read by the corner after the pass (`passIn`). -/
def passInProgram (fs : Program I (List FringeLeaf) eI fLsB) (a h : Program I ℕ eI NB) : Program I ℕ eI NB :=
  ifProgram (isNilProgram fs) a h

/-- Running the program `passInProgram fs a h` on `i` returns `passIn (fs.run i) (a.run i) (h.run i)`. -/
@[simp] theorem passInProgram_run (fs : Program I (List FringeLeaf) eI fLsB) (a h : Program I ℕ eI NB) (i : I) :
    (passInProgram fs a h).run i = passIn (fs.run i) (a.run i) (h.run i) := by
  by_cases h' : fs.run i = [] <;> simp [passInProgram, passIn, h']

/-- The legs of the COPY node after the clearing besides the corner leg (`clearOthers`). -/
def clearOthersProgram (links : Program I (List StripLink) eI linksB) (others : Program I (List ℕ) eI nsB)
    (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) : Program I (List ℕ) eI nsB :=
  ifProgram (isNilProgram links) others (chainNewsProgram ts)

/-- Running the program `clearOthersProgram links others ts` on `i` returns `clearOthers (links.run i)
(others.run i) (ts.run i)`. -/
@[simp] theorem clearOthersProgram_run (links : Program I (List StripLink) eI linksB) (others : Program I (List ℕ) eI nsB)
    (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (i : I) :
    (clearOthersProgram links others ts).run i = clearOthers (links.run i) (others.run i) (ts.run i) := by
  by_cases h : links.run i = [] <;> simp [clearOthersProgram, clearOthers, h]

/-- **The two corners of the hub fused into a loop** (`ReplayTable.loopFuse`). -/
def loopFuseProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (ℓ₁ ℓ₂ h a b : Program I ℕ eI NB) (X : Program I (List ℕ) eI nsB) : Program I Macro eI MB :=
  replaceProgram m (consP (copyNodeProgram C (consP ℓ₂ X)) (consP (cornerAtShoreProgram C s ℓ₁ a h)
      (singleProgram (cornerAtShoreProgram C s ℓ₂ h b))))
    (consP (copyNodeProgram C (consP ℓ₁ (consP ℓ₂ X))) (singleProgram (cornerAtShoreProgram C s ℓ₂ a b))) (singleProgram h)
    (constant _ ribB [])

/-- Running the program `loopFuseProgram (ofTable T) m s ℓ₁ ℓ₂ h a b X` on `i` returns the value of
`T.loopFuse` given in the statement. -/
theorem loopFuseProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (ℓ₁ ℓ₂ h a b : Program I ℕ eI NB) (X : Program I (List ℕ) eI nsB) (i : I) :
    (loopFuseProgram (ofTable T) m s ℓ₁ ℓ₂ h a b X).run i =
      T.loopFuse (m.run i) (s.run i) (ℓ₁.run i) (ℓ₂.run i) (h.run i) (a.run i) (b.run i) (X.run i) := by
  simp only [loopFuseProgram, replaceProgram_run, consP_run, singleProgram_run, copyNodeProgram_run, cornerAtShoreProgram_run, constant_run,
    ReplayTable.loopFuse]

/-- **The corner of the hub on a bare leg leaving the root** (`ReplayTable.bareLoop`). -/
def bareLoopProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (ℓ₁ ℓ₂ h a b : Program I ℕ eI NB) (X₁ X₂ : Program I (List ℕ) eI nsB) : Program I Macro eI MB :=
  replaceProgram m (consP (copyNodeProgram C (consP ℓ₂ (appP X₁ (consP ℓ₁ X₂)))) (consP (cornerAtShoreProgram C s ℓ₁ a h)
      (singleProgram (cornerAtShoreProgram C s ℓ₂ h b))))
    (consP (copyNodeProgram C (consP ℓ₂ (appP X₁ X₂))) (singleProgram (cornerAtShoreProgram C s ℓ₂ a b))) (consP ℓ₁ (singleProgram h))
    (constant _ ribB [])

/-- Running the program `bareLoopProgram (ofTable T) m s ℓ₁ ℓ₂ h a b X₁ X₂` on `i` returns the value of
`T.bareLoop` given in the statement. -/
theorem bareLoopProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (ℓ₁ ℓ₂ h a b : Program I ℕ eI NB) (X₁ X₂ : Program I (List ℕ) eI nsB) (i : I) :
    (bareLoopProgram (ofTable T) m s ℓ₁ ℓ₂ h a b X₁ X₂).run i =
      T.bareLoop (m.run i) (s.run i) (ℓ₁.run i) (ℓ₂.run i) (h.run i) (a.run i) (b.run i) (X₁.run i) (X₂.run i) := by
  simp only [bareLoopProgram, replaceProgram_run, consP_run, singleProgram_run, appP_run, copyNodeProgram_run, cornerAtShoreProgram_run,
    constant_run, ReplayTable.bareLoop]

/-- **The connection of the petal** (`ReplayTable.petalConnect`): the bare loop when the host path and both stems are
empty; otherwise the pass of `P_i` (old ribbons renamed by `σ`), the clearing of the stem of `P_j` and the two corners
fused into a loop. -/
def petalConnectProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB) (rx : Program I ℕ eI NB)
    (Lx : Program I (List StripLink) eI linksB) (ax hx : Program I ℕ eI NB) (fs : Program I (List FringeLeaf) eI fLsB)
    (bx rb : Program I ℕ eI NB) (Ob : Program I (List ℕ) eI nsB) (Lb : Program I (List StripLink) eI linksB)
    (hb : Program I ℕ eI NB) (σ : RenProgram I eI) (g B B' : Program I ℕ eI NB)
    (tb : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (Bc Bc' e₀ : Program I ℕ eI NB) : Program I Macro eI MB :=
  let k := idxOfProgram rx Ob
  ifProgram (ifProgram (isNilProgram fs) (ifProgram (isNilProgram Lx) (isNilProgram Lb) (constant _ BB false)) (constant _ BB false))
    (bareLoopProgram C m s rx rb bx ax hb (takeP k Ob) (dropP (addP k (natProgram 1)) Ob))
    (loopFuseProgram C (clearOptPC C (passOptRP C (passInPC m s fs (linkEndProgram rx Lx) ax bx hx g B B' e₀) σ) s rb Lb tb Bc Bc'
        e₀) s
      (linkEndProgram rx (passLinksProgram fs Lx g B B')) (linkEndProgram rb Lb) bx (passInProgram fs ax hx) hb (clearOthersProgram Lb Ob tb))

/-- Running the petal connection program returns the petal connection of the table. -/
theorem petalConnectProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (rx : Program I ℕ eI NB) (Lx : Program I (List StripLink) eI linksB)
    (ax hx : Program I ℕ eI NB) (fs : Program I (List FringeLeaf) eI fLsB) (bx rb : Program I ℕ eI NB)
    (Ob : Program I (List ℕ) eI nsB) (Lb : Program I (List StripLink) eI linksB) (hb : Program I ℕ eI NB)
    (σ : RenProgram I eI) (g B B' : Program I ℕ eI NB) (tb : Program I (List (ℕ × ℕ × ℕ)) eI tripsB)
    (Bc Bc' e₀ : Program I ℕ eI NB) (i : I) :
    (petalConnectProgram (ofTable T) m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀).run i =
      T.petalConnect (m.run i) (s.run i) (rx.run i) (Lx.run i) (ax.run i) (hx.run i) (fs.run i) (bx.run i)
        (rb.run i) (Ob.run i) (Lb.run i) (hb.run i) (fun e => σ.run (e, i)) (g.run i) (B.run i) (B'.run i)
        (tb.run i) (Bc.run i) (Bc'.run i) (e₀.run i) := by
  unfold ReplayTable.petalConnect PetalBare
  by_cases h : fs.run i = [] ∧ Lx.run i = [] ∧ Lb.run i = []
  · obtain ⟨h₁, h₂, h₃⟩ := h
    simp only [petalConnectProgram, ifProgram_run, isNilProgram_run, h₁, h₂, h₃, decide_true, ↓reduceIte, bareLoopProgram_run, takeP_run,
      dropP_run, addP_run, natProgram_run, idxOfProgram_run, and_self]
  · have hb' : (if decide (fs.run i = []) then (if decide (Lx.run i = []) then decide (Lb.run i = []) else false)
        else false) = false := by
      by_cases h₁ : fs.run i = [] <;> by_cases h₂ : Lx.run i = [] <;> simp_all
    simp only [petalConnectProgram, ifProgram_run, isNilProgram_run, constant_run]
    rw [hb', ite_eq_right h]
    simp only [Bool.false_eq_true, ↓reduceIte, loopFuseProgram_run, clearOptPC_run, passOptRP_run, passInPC_run,
      linkEndProgram_run, passLinksProgram_run, passInProgram_run, clearOthersProgram_run]

/-- The leg of the hub COPY node from which the loop leaves (`petalLoopLeg`). -/
def petalLoopLegProgram (rx : Program I ℕ eI NB) (Lb : Program I (List StripLink) eI linksB)
    (tb : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) : Program I ℕ eI NB :=
  ifProgram (isNilProgram Lb) rx (ifProgram (isNilProgram tb) rx (getDP (natProgram 0) (revProgram (chainNewsProgram tb)) 0))

/-- The last entry with default is the first entry of the reverse. -/
theorem getLastD_eq_reverse_getD {α : Type} (l : List α) (d : α) (h : l ≠ []) (d' : α) :
    l.getLastD d = l.reverse.getD 0 d' := by
  rcases List.eq_nil_or_concat l with rfl | ⟨L, b, rfl⟩
  · exact absurd rfl h
  · simp

/-- Running the program `petalLoopLegProgram rx Lb tb` on `i` returns `petalLoopLeg (rx.run i) (Lb.run i)
(tb.run i)`. -/
@[simp] theorem petalLoopLegProgram_run (rx : Program I ℕ eI NB) (Lb : Program I (List StripLink) eI linksB)
    (tb : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (i : I) :
    (petalLoopLegProgram rx Lb tb).run i = petalLoopLeg (rx.run i) (Lb.run i) (tb.run i) := by
  unfold petalLoopLeg
  by_cases h : Lb.run i = []
  · simp [petalLoopLegProgram, h]
  · by_cases ht : tb.run i = []
    · simp [petalLoopLegProgram, h, ht]
    · simp only [petalLoopLegProgram, ifProgram_run, isNilProgram_run, h, ht, decide_false, Bool.false_eq_true, ↓reduceIte, getDP_run,
        natProgram_run, revProgram_run, chainNewsProgram_run]
      exact (getLastD_eq_reverse_getD _ _ (by simpa using ht) 0).symm

/-- The chain of strips of the loop from its leg at the hub (`petalLoopLinks`). -/
def petalLoopLinksProgram (rx : Program I ℕ eI NB) (Lx : Program I (List StripLink) eI linksB)
    (fs : Program I (List FringeLeaf) eI fLsB) (Lb : Program I (List StripLink) eI linksB)
    (tb : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (g B B' Bc : Program I ℕ eI NB) :
    Program I (List StripLink) eI linksB :=
  appP (ifProgram (isNilProgram Lb) (constant _ linksB [])
      (singleProgram (Bc.fanout ((ifProgram (isNilProgram tb) Bc (getDP (natProgram 0) (chainOutsProgram tb) 0)).fanout
        (rx.fanout (constant _ BB false))))))
    (passLinksProgram fs Lx g B B')

/-- Running the program `petalLoopLinksProgram rx Lx fs Lb tb g B B' Bc` on `i` returns the value of
`petalLoopLinks` given in the statement. -/
@[simp] theorem petalLoopLinksProgram_run (rx : Program I ℕ eI NB) (Lx : Program I (List StripLink) eI linksB)
    (fs : Program I (List FringeLeaf) eI fLsB) (Lb : Program I (List StripLink) eI linksB)
    (tb : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (g B B' Bc : Program I ℕ eI NB) (i : I) :
    (petalLoopLinksProgram rx Lx fs Lb tb g B B' Bc).run i = petalLoopLinks (rx.run i) (Lx.run i) (fs.run i) (Lb.run i)
      (tb.run i) (g.run i) (B.run i) (B'.run i) (Bc.run i) := by
  unfold petalLoopLinks
  by_cases h : Lb.run i = []
  · simp [petalLoopLinksProgram, h]
  · by_cases ht : tb.run i = []
    · simp [petalLoopLinksProgram, h, ht]
    · obtain ⟨t, ts, e⟩ := List.exists_cons_of_ne_nil ht
      simp [petalLoopLinksProgram, h, e]

/-- **The loop around a transparent interior leaving** (`ReplayTable.petalClear`). -/
def petalClearProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (ℓ₁ ℓ₂ la u vo : Program I ℕ eI NB) (X₁ X₂ IO : Program I (List ℕ) eI nsB)
    (O : Program I (List MacroVertex) eI VsB) : Program I Macro eI MB :=
  replaceProgram m (appP (singleProgram (copyNodeProgram C (consP ℓ₁ (consP ℓ₂ (appP X₁ (consP la X₂))))))
      (consP (stripAtProgram C s la vo u ℓ₁) O))
    (appP (renNodesProgram (loopRenProgram u vo) O) (singleProgram (copyNodeProgram C (consP ℓ₂ (appP X₁ X₂)))))
    (appP (consP ℓ₁ (singleProgram la)) (appP (singleProgram u) IO))
    (mapWithProgram IO ((entProgram NB).fanout (addressProgram (inProgram m) (entProgram NB))))

/-- Running the program `petalClearProgram (ofTable T) m s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O` on `i` returns the
value of `T.petalClear` given in the statement. -/
theorem petalClearProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (ℓ₁ ℓ₂ la u vo : Program I ℕ eI NB) (X₁ X₂ IO : Program I (List ℕ) eI nsB)
    (O : Program I (List MacroVertex) eI VsB) (i : I) :
    (petalClearProgram (ofTable T) m s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O).run i =
      T.petalClear (m.run i) (s.run i) (ℓ₁.run i) (ℓ₂.run i) (la.run i) (u.run i) (vo.run i) (X₁.run i) (X₂.run i)
        (IO.run i) (O.run i) := by
  simp only [petalClearProgram, replaceProgram_run, appP_run, singleProgram_run, consP_run, copyNodeProgram_run, stripAtProgram_run, renNodesProgram_run,
    loopRenProgram_run, mapWithProgram_run, Program.fanout_run, entProgram_run, addressProgram_run, inProgram_run, ReplayTable.petalClear,
    ReplayTable.clearRegion, ReplayTable.clearOut]

/-- **The fold of the petal with a decoder label** (`ReplayTable.petalFoldD`). -/
def petalFoldDP (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (dl ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h : Program I ℕ eI NB) (X₁ X₂ IO : Program I (List ℕ) eI nsB)
    (O : Program I (List MacroVertex) eI VsB) : Program I Macro eI MB :=
  let raw := replaceProgram m
    (appP (consP (copyNodeProgram C (consP ℓ₁ (consP ℓ₂ (appP X₁ (consP la X₂)))))
      (consP (labelNodeProgram ω (singleProgram (portP r false))) (singleProgram (cornerAtShoreProgram C s ℓ₂ a b))))
      (consP (stripAtProgram C s la vo u ℓ₁) O))
    (appP (renNodesProgram (foldRenProgram u vo r rs) O) (consP (copyNodeProgram C (consP ℓ₂ (appP X₁ X₂)))
      (consP (labelNodeProgram dl (consP (portP rs false) (singleProgram (portP ℓd false))))
        (consP (cornerAtShoreProgram C s ℓd a h) (singleProgram (cornerAtShoreProgram C s ℓ₂ h b))))))
    (appP (consP ℓ₁ (consP la (singleProgram r))) (appP (singleProgram u) IO))
    (appP (appP (singleProgram (rs.fanout (addressProgram m r))) (mapWithProgram IO ((entProgram NB).fanout (addressProgram (inProgram m) (entProgram NB)))))
      (consP (ℓd.fanout (addressProgram m ℓ₁)) (singleProgram (h.fanout (addressProgram m a)))))
  swapRenameProgram.comp (raw.fanout (r.fanout (rs.fanout (r.fanout r))))

/-- The double swap with repeated entries is the transposition of `r` and `rs`. -/
theorem swap2_self (r rs : ℕ) : ⇑(swap2 (r, rs, r, r)) = ⇑(Equiv.swap r rs) := by
  funext e
  simp [swap2]

/-- Running the petal fold program returns the petal fold of the table. -/
theorem petalFoldDP_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (dl ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h : Program I ℕ eI NB)
    (X₁ X₂ IO : Program I (List ℕ) eI nsB) (O : Program I (List MacroVertex) eI VsB) (i : I) :
    (petalFoldDP (ofTable T) m s dl ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O).run i =
      T.petalFoldD (m.run i) (s.run i) (dl.run i) (ω.run i) (ℓ₁.run i) (ℓ₂.run i) (la.run i) (u.run i) (vo.run i)
        (r.run i) (a.run i) (b.run i) (rs.run i) (ℓd.run i) (h.run i) (X₁.run i) (X₂.run i) (IO.run i)
        (O.run i) := by
  simp only [petalFoldDP, Program.comp_run, Program.fanout_run, swapRenameProgram_run, swap2_self, replaceProgram_run, appP_run,
    consP_run, singleProgram_run, copyNodeProgram_run, labelNodeProgram_run, portP_run, cornerAtShoreProgram_run, stripAtProgram_run,
    renNodesProgram_run, foldRenProgram_run, mapWithProgram_run, entProgram_run, addressProgram_run, inProgram_run, ReplayTable.petalFoldD,
    ReplayTable.foldRegion, vacuumNode, decoderNode]

/-- The recipe of an owner with its first factor unglued (`unglueFirst`). -/
def unglueFirstProgram (κ e₀ w : Program I ℕ eI NB) (va J : Program I Expr eI exprBits) (z : Program I ℕ eI NB) :
    Program I Expr eI exprBits :=
  exprCompProgram (exprTensorProgram (exprCupProgram z) va) (exprTensorProgram (cupSnakeProgram κ e₀ w z) J)

/-- Running the program `unglueFirstProgram κ e₀ w va J z` on `i` returns `unglueFirst (κ.run i) (e₀.run
i) (w.run i) (va.run i) (J.run i) (z.run i)`. -/
@[simp] theorem unglueFirstProgram_run (κ e₀ w : Program I ℕ eI NB) (va J : Program I Expr eI exprBits)
    (z : Program I ℕ eI NB) (i : I) :
    (unglueFirstProgram κ e₀ w va J z).run i =
      unglueFirst (κ.run i) (e₀.run i) (w.run i) (va.run i) (J.run i) (z.run i) := by
  simp [unglueFirstProgram, unglueFirst]

/-- **The ungluing writer, first factor** (`unglueWriteFirst`). -/
def unglueWriteFirstProgram (m : Program I Macro eI MB) (v : Program I MacroVertex eI VB)
    (va J : Program I Expr eI exprBits) (κ ω x y r : Program I ℕ eI NB) : Program I Macro eI MB :=
  let ext : Program I Macro eI MB :=
    (appP (wordsP m) (consP (dualNodeP y) (consP (catNodeP (lengthProgram (wordsP m)) y)
      (singleProgram (unglueLetterP (wordsP m) y))))).fanout ((projectSecond _ _).comp m)
  replaceProgram ext (singleProgram v)
    (consP (((sumInr NB exprBits).comp (unglueFirstProgram κ x (addP (lengthProgram (wordsP m)) (natProgram 1)) va J
        (lengthProgram (wordsP m)))).fanout (consP (portP r true) ((projectSecond _ _).comp v)))
      (singleProgram (labelNodeProgram ω (singleProgram (portP r false)))))
    (constant _ nsB []) (singleProgram (r.fanout (addP (lengthProgram (wordsP m)) (natProgram 2))))

/-- Running the program `unglueWriteFirstProgram m v va J κ ω x y r` on `i` returns the value of
`unglueWriteFirst` given in the statement. -/
@[simp] theorem unglueWriteFirstProgram_run (m : Program I Macro eI MB) (v : Program I MacroVertex eI VB)
    (va J : Program I Expr eI exprBits) (κ ω x y r : Program I ℕ eI NB) (i : I) :
    (unglueWriteFirstProgram m v va J κ ω x y r).run i =
      unglueWriteFirst (m.run i) (v.run i) (va.run i) (J.run i) (κ.run i) (ω.run i) (x.run i) (y.run i)
        (r.run i) := by
  simp [unglueWriteFirstProgram, unglueWriteFirst, Macro.extendWords, unglueWords]

end Writers

end CoreProg

end SymPlGH.Record.Direct
