module

public import SymPlGH.Even.Direct.Tag3.Tag3ProgClearRun
public import SymPlGH.Even.Direct.Core.CoreEventOps
public import SymPlGH.Even.Direct.Core.CoreSweepFold

/-!
# The events of the clearing of a white bigon, as a program

Theorem 14.10 and Lemma 14.23: the clearing of a white bigon appends the
events of its steps to the wiring record (`ReplayTable.tag3ClearEvents`): those of the passes of the corners of the
deleted darts (`passEventsD`), of the clearings of the stems of the surviving corners (`clearStepEvents`), of the
bundling of the stem of the deleted `P` (`ReplayTable.tag3BundleEventsP`) and of the bundling of the stem of the
deleted `Q` from its corner (`tag3BundleEventsQ`). Every one of them reads the data before its step, and only their
drawing data; the program reads them off the states of the program of the clearing (`clrS₁_sameCore`, ...,
`clrS₅_sameCore`), so it computes the events of the clearing (`tag3ClearEvProg_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  addP addP_run)
open SymPlGH.Record.Direct.ReplayTable (leafOld)

/-- The encoding of a list of events. -/
abbrev evsB : BitEncoding (List WiringEvent) := listBitEncoding wiringEventBits

/-! ## The data of the steps of the clearing -/

section Data

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
  (dsx dsy : List ℕ)

/-- The data after the pass of `P` (step `0`). -/
def clrD₁ : ClearData := T.clearPassD M D₀ (M.bigonP d) b 0 e₀

/-- The data after the pass of `Q` (step `1`). -/
def clrD₂ : ClearData := T.clearPassD M (clrD₁ T M D₀ d b e₀) (M.bigonQ d) b 1 e₀

/-- The data after the COPY node of the corner after `Q` is read from it. -/
def clrD₂r : ClearData :=
  T.rotateD (clrD₂ T M D₀ d b e₀) (M.vertex (M.face (M.bigonQ d)))
    ((M.face (M.bigonQ d) :: dsx).map (clrD₂ T M D₀ d b e₀).root)

/-- The data after the clearing of the corner after `Q` (step `2`). -/
def clrD₃ : ClearData := T.clearRootD M (clrD₂r T M D₀ d b e₀ dsx) (M.face (M.bigonQ d)) dsx b 2 e₀

/-- The data after the COPY node of the corner after `P` is read from it. -/
def clrD₃r : ClearData :=
  T.rotateD (clrD₃ T M D₀ d b e₀ dsx) (M.vertex (M.face (M.bigonP d)))
    ((M.face (M.bigonP d) :: dsy).map (clrD₃ T M D₀ d b e₀ dsx).root)

/-- The data after the clearing of the corner after `P` (step `3`). -/
def clrD₄ : ClearData := T.clearRootD M (clrD₃r T M D₀ d b e₀ dsx dsy) (M.face (M.bigonP d)) dsy b 3 e₀

/-- The clearing events of tag 3 are the events of its stages. -/
theorem tag3ClearEvents_eq_parts : T.tag3ClearEvents M D₀ d b e₀ dsx dsy =
    passEventsD D₀ (M.bigonP d) b 0 ++ passEventsD (clrD₁ T M D₀ d b e₀) (M.bigonQ d) b 1 ++
      clearStepEvents (clrD₂r T M D₀ d b e₀ dsx).m b 2 (dsx.map (clrD₂r T M D₀ d b e₀ dsx).root)
        ((clrD₂r T M D₀ d b e₀ dsx).stem (M.face (M.bigonQ d))) ++
      clearStepEvents (clrD₃r T M D₀ d b e₀ dsx dsy).m b 3 (dsy.map (clrD₃r T M D₀ d b e₀ dsx dsy).root)
        ((clrD₃r T M D₀ d b e₀ dsx dsy).stem (M.face (M.bigonP d))) ++
      T.tag3BundleEventsP M (clrD₄ T M D₀ d b e₀ dsx dsy) (M.bigonP d) b e₀ ++
    tag3BundleEventsQ (T.tag3ClearP M D₀ d b e₀ dsx dsy) (M.bigonQ d) b := rfl

end Data

/-! ## The states of the program of the clearing -/

section States

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro) (t : DataTab)
  (d b e₀ : ℕ) (dsx dsy : List ℕ)

set_option maxRecDepth 4000 in
/-- The first stage program has the core of the first stage. -/
theorem clrS₁_sameCore : (clrD₁ T M (toClear m t) d b e₀).SameCore
    (toClearS ((clrS₁ (ofTable T)).run ((m, t), clearCtx M d b e₀ dsx dsy))) :=
  passProgram_sameCore T M m t (M.bigonP d) b 0 e₀ []

set_option maxRecDepth 4000 in
/-- The second stage program has the core of the second stage. -/
theorem clrS₂_sameCore : (clrD₂ T M (toClear m t) d b e₀).SameCore
    (toClearS ((clrS₂ (ofTable T)).run ((m, t), clearCtx M d b e₀ dsx dsy))) :=
  (T.clearPassD_sameCore M (clrS₁_sameCore T M m t d b e₀ dsx dsy) (M.bigonQ d) b 1 e₀).trans
    (passProgram_sameCoreS T M ((clrS₁ (ofTable T)).run ((m, t), clearCtx M d b e₀ dsx dsy)) (M.bigonQ d) b 1 e₀ [])

set_option maxRecDepth 4000 in
/-- The second reversed stage program has the core of the second reversed stage. -/
theorem clrS₂r_sameCore : (clrD₂r T M (toClear m t) d b e₀ dsx).SameCore
    (toClearS ((clrS₂r (ofTable T)).run ((m, t), clearCtx M d b e₀ dsx dsy))) :=
  (T.rotateRoot_sameCore (clrS₂_sameCore T M m t d b e₀ dsx dsy) M (M.face (M.bigonQ d)) dsx).trans
    (rotRootProgram_sameCoreS T M ((clrS₂ (ofTable T)).run ((m, t), clearCtx M d b e₀ dsx dsy)) (M.face (M.bigonQ d))
      (b, (2, e₀)) dsx)

set_option maxRecDepth 4000 in
/-- The third stage program has the core of the third stage. -/
theorem clrS₃_sameCore : (clrD₃ T M (toClear m t) d b e₀ dsx).SameCore
    (toClearS ((clrS₃ (ofTable T)).run ((m, t), clearCtx M d b e₀ dsx dsy))) :=
  (T.clearRootD_sameCore M (clrS₂r_sameCore T M m t d b e₀ dsx dsy) (M.face (M.bigonQ d)) dsx b 2 e₀).trans
    (rootProgram_sameCoreS T M ((clrS₂r (ofTable T)).run ((m, t), clearCtx M d b e₀ dsx dsy)) (M.face (M.bigonQ d)) dsx
      b 2 e₀)

set_option maxRecDepth 4000 in
/-- The third reversed stage program has the core of the third reversed stage. -/
theorem clrS₃r_sameCore : (clrD₃r T M (toClear m t) d b e₀ dsx dsy).SameCore
    (toClearS ((clrS₃r (ofTable T)).run ((m, t), clearCtx M d b e₀ dsx dsy))) :=
  (T.rotateRoot_sameCore (clrS₃_sameCore T M m t d b e₀ dsx dsy) M (M.face (M.bigonP d)) dsy).trans
    (rotRootProgram_sameCoreS T M ((clrS₃ (ofTable T)).run ((m, t), clearCtx M d b e₀ dsx dsy)) (M.face (M.bigonP d))
      (b, (3, e₀)) dsy)

set_option maxRecDepth 4000 in
/-- The fourth stage program has the core of the fourth stage. -/
theorem clrS₄_sameCore : (clrD₄ T M (toClear m t) d b e₀ dsx dsy).SameCore
    (toClearS ((clrS₄ (ofTable T)).run ((m, t), clearCtx M d b e₀ dsx dsy))) :=
  (T.clearRootD_sameCore M (clrS₃r_sameCore T M m t d b e₀ dsx dsy) (M.face (M.bigonP d)) dsy b 3 e₀).trans
    (rootProgram_sameCoreS T M ((clrS₃r (ofTable T)).run ((m, t), clearCtx M d b e₀ dsx dsy)) (M.face (M.bigonP d)) dsy
      b 3 e₀)

set_option maxRecDepth 4000 in
/-- The fifth stage program has the core of the preparation of the clearing. -/
theorem clrS₅_sameCore : (T.tag3ClearP M (toClear m t) d b e₀ dsx dsy).SameCore
    (toClearS ((clrS₅ (ofTable T)).run ((m, t), clearCtx M d b e₀ dsx dsy))) :=
  (d5D_sameCore T M (clrS₄_sameCore T M m t d b e₀ dsx dsy) (M.bigonP d) b e₀).trans
    (d5Program_sameCoreS T M ((clrS₄ (ofTable T)).run ((m, t), clearCtx M d b e₀ dsx dsy)) (M.bigonP d) b 5 e₀ [])

end States

/-! ## The events of the steps -/

section Ctx

variable {I : Type} {eI : BitEncoding I}

/-- **The context of the events of a step on its drawing**, the auxiliary ribbons from the slot `c₀`: the context
of the events read off the drawing of the step (`evCtxProgram`). -/
def stepEvCtx (x : Program I ClrStepIn eI clrStepInB) (c₀ : Program I ℕ eI NB) : Program I EvCtx eI eCB :=
  evCtxProgram (sxM x) (sxB x) (sxK x) c₀

/-- Running the program `stepEvCtx x c₀` on `i` returns `evCtx (x.run i).1.1 (x.run i).2.2.1.1
(x.run i).2.2.1.2.1 (c₀.run i)`. -/
@[simp] theorem stepEvCtx_run (x : Program I ClrStepIn eI clrStepInB) (c₀ : Program I ℕ eI NB) (i : I) :
    (stepEvCtx x c₀).run i = evCtx (x.run i).1.1 (x.run i).2.2.1.1 (x.run i).2.2.1.2.1 (c₀.run i) :=
  evCtxProgram_run (sxM x) (sxB x) (sxK x) c₀ i

/-- **The events of the bundling of a chain on a drawing at the step `kk`** (`bundleEventsD`). -/
def bunEvProgram (x : Program I ClrStepIn eI clrStepInB) (m : Program I Macro eI MB)
    (links : Program I (List StripLink) eI linksB)
    (kk : ℕ) : Program I (List WiringEvent) eI evsB :=
  clearEventsProgram (((wordLensProgram.comp (wordsP m)).fanout (ribsProgram m)).fanout ((sxB x).fanout ((natProgram kk).fanout (natProgram 5))))
    links (constant _ _ []) (sweepNameProgram (sxB x) (natProgram kk) (natProgram 3)) (sweepNameProgram (sxB x) (natProgram kk) (natProgram 4))

/-- Running the program `bunEvProgram x m links kk` on `i` returns `bundleEventsD (m.run i) (links.run i)
(x.run i).2.2.1.1 kk`. -/
theorem bunEvProgram_run (x : Program I ClrStepIn eI clrStepInB) (m : Program I Macro eI MB)
    (links : Program I (List StripLink) eI linksB) (kk : ℕ) (i : I) :
    (bunEvProgram x m links kk).run i = bundleEventsD (m.run i) (links.run i) (x.run i).2.2.1.1 kk := by
  have h := evCtx_len (m.run i) (x.run i).2.2.1.1 kk 5
  simp only [bunEvProgram, clearEventsProgram_run, Program.fanout_run, Program.comp_run, wordLensProgram_run, wordsP_run, ribsProgram_run,
    sxB_run, natProgram_run, constant_run, sweepNameProgram_run, bundleEventsD]
  rw [← evCtx_tmp (m.run i) (x.run i).2.2.1.1 kk 5, ← h]
  rfl

end Ctx

/-- **The events of the pass of the corner of the dart** (`passEventsD`). -/
def passEvProgram : Program ClrStepIn (List WiringEvent) clrStepInB evsB :=
  let x := xS
  let fs := ddFringeProgram (tabAtProgram (sxT x) (sxI x))
  let olds := pathOldProgram fs
  ifProgram (isNilProgram fs) (constant _ _ [])
    (passEventsProgram (stepEvCtx x (addP (natProgram 3) (lengthProgram olds))) (passNameProgram (sxB x) (sxK x) (natProgram 3) olds) fs
      (sxSlot x 1) (sxSlot x 2))

/-- Running the program `passEvProgram` on `(s, (c, ((b, (kk, e₀)), ds)))` returns `passEventsD (toClearS
s) c.1 b kk`. -/
theorem passEvProgram_run (s : CS) (c : DartCtx) (b kk e₀ : ℕ) (ds : List ℕ) :
    passEvProgram.run (s, (c, ((b, (kk, e₀)), ds))) = passEventsD (toClearS s) c.1 b kk := by
  unfold passEventsD
  by_cases h : (tabAt s.2 c.1).2.2.2.2 = []
  · simp [passEvProgram, h, toClearS]
  · have e₁ := evCtx_len s.1 b kk (3 + ((tabAt s.2 c.1).2.2.2.2.flatMap leafOld).length)
    simp only [passEvProgram, ifProgram_run, isNilProgram_run, ddFringeProgram_run, tabAtProgram_run, sxT_run, sxI_run, Program.identity_run, h,
      decide_false, Bool.false_eq_true, ↓reduceIte, passEventsProgram_run, stepEvCtx_run, sxM_run, sxB_run, sxK_run,
      addP_run, natProgram_run, lengthProgram_run, pathOldProgram_run, passNameProgram_run, sxSlot_run, toClearS, toClear_fringe, toClear_m]
    rw [e₁, evCtx_tmp]

/-- **The events of the clearing of the stem of the dart through the darts `ds`** (`clearStepEvents`). -/
def clearStepEvProgram : Program ClrStepIn (List WiringEvent) clrStepInB evsB :=
  let x := xS
  let ri := tabAtProgram (sxT x) (sxI x)
  let os := mapWithProgram (sxDs x) (ddRootProgram (tabAtProgram (inProgram (sxT x)) (entProgram NB)))
  let ts := clearChainProgram (sxB x) (sxK x) os (natProgram 0)
  ifProgram (isNilProgram (ddStemProgram ri)) (constant _ _ [])
    (clearEventsProgram (stepEvCtx x (addP (natMulProgram (natProgram 2) (lengthProgram os)) (natProgram 1))) (ddStemProgram ri) ts (sxSlot x 0)
      (chainOutProgram (sxSlot x 0) ts))

/-- Running the program `clearStepEvProgram` on `(s, (c, ((b, (kk, e₀)), ds)))` returns the value of
`clearStepEvents` given in the statement. -/
theorem clearStepEvProgram_run (s : CS) (c : DartCtx) (b kk e₀ : ℕ) (ds : List ℕ) :
    clearStepEvProgram.run (s, (c, ((b, (kk, e₀)), ds))) =
      clearStepEvents (toClearS s).m b kk (ds.map (toClearS s).root) ((toClearS s).stem c.1) := by
  unfold clearStepEvents
  by_cases h : (tabAt s.2 c.1).2.2.2.1 = []
  · simp [clearStepEvProgram, h, toClearS]
  · have e₁ := evCtx_len s.1 b kk (2 * ds.length + 1)
    simp only [clearStepEvProgram, ifProgram_run, isNilProgram_run, ddStemProgram_run, tabAtProgram_run, sxT_run, sxI_run, Program.identity_run, h,
      decide_false, Bool.false_eq_true, ↓reduceIte, clearEventsProgram_run, stepEvCtx_run, sxM_run, sxB_run, sxK_run,
      addP_run, natMulProgram_run, natProgram_run, lengthProgram_run, mapWithProgram_run, sxDs_run, ddRootProgram_run, inProgram_run, entProgram_run,
      List.length_map, clearChainProgram_run, sxSlot_run, chainOutProgram_run, toClearS, toClear_stem, toClear_m, toClear_root,
      clearAux]
    have ea : clearAux b kk (ds.map (toClear s.1 s.2).root) = fun j => sweepName b kk (2 * ds.length + 1 + j) := by
      funext j
      simp [clearAux]
    rw [e₁, evCtx_tmp, ea]
    rfl

/-- **The events of the bundling of the stem of the dart from its root at the step `5`**, after a strip on the
empty word at the step `4` when the stem is bare (`ReplayTable.tag3BundleEventsP`). -/
def bunPEvProgram (C : CoreLabels) : Program ClrStepIn (List WiringEvent) clrStepInB evsB :=
  let x := xS
  let s' := (rotInsProgram C).comp (withK x 4 (sxSt x))
  ifProgram (isNilProgram (ddStemProgram (tabAtProgram (sxT x) (sxI x))))
    (bunEvProgram x ((projectFirst MB dTB).comp s') (ddStemProgram (tabAtProgram ((projectSecond MB dTB).comp s') (sxI x))) 5)
    (bunEvProgram x (sxM x) (ddStemProgram (tabAtProgram (sxT x) (sxI x))) 5)

/-- **The events of the bundling of the stem of the dart from its corner at the step `7`**, none when the stem is
bare (`tag3BundleEventsQ`). -/
def bunQEvProgram : Program ClrStepIn (List WiringEvent) clrStepInB evsB :=
  let x := xS
  let ri := tabAtProgram (sxT x) (sxI x)
  ifProgram (isNilProgram (ddStemProgram ri)) (constant _ _ []) (bunEvProgram x (sxM x) (revLinksProgram (ddRootProgram ri) (ddStemProgram ri)) 7)

section Writers

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The rotate and insert program has the core of the insertion, from any clearing state. -/
theorem rotInsProgram_sameCoreS (M : LiveMap) (s : CS) (i b kk e₀ : ℕ) (ds : List ℕ) :
    (T.insertRootD M (T.rotateD (toClearS s) (M.vertex i) (rotateAt ((toClearS s).root i)
      ((toClearS s).legs (M.vertex i)))) i (rotateAt ((toClearS s).root i) ((toClearS s).legs (M.vertex i))).tail
        b kk e₀).SameCore (toClearS ((rotInsProgram (ofTable T)).run (s, (dartCtx M i, ((b, (kk, e₀)), ds))))) := by
  obtain ⟨m, t⟩ := s
  exact rotInsProgram_sameCore T M m t i b kk e₀ ds

/-- The second bundle events depend only on the core. -/
theorem bundleEventsQ_sameCore {D D' : ClearData} (h : D.SameCore D') (i b : ℕ) :
    tag3BundleEventsQ D i b = tag3BundleEventsQ D' i b := by
  unfold tag3BundleEventsQ
  rw [h.stem, h.m, h.root]

/-- Running the program `bunPEvProgram (ofTable T)` on `(s, (dartCtx M i, ((b, (kk, e₀)), ds)))` returns
`T.tag3BundleEventsP M (toClearS s) i b e₀`. -/
theorem bunPEvProgram_run (M : LiveMap) (s : CS) (i b kk e₀ : ℕ) (ds : List ℕ) :
    (bunPEvProgram (ofTable T)).run (s, (dartCtx M i, ((b, (kk, e₀)), ds))) =
      T.tag3BundleEventsP M (toClearS s) i b e₀ := by
  unfold ReplayTable.tag3BundleEventsP
  by_cases h : (tabAt s.2 i).2.2.2.1 = []
  · have hs : (toClearS s).stem i = [] := h
    have hc := rotInsProgram_sameCoreS T M s i b 4 e₀ ds
    simp only [bunPEvProgram, ifProgram_run, isNilProgram_run, ddStemProgram_run, tabAtProgram_run, sxT_run, sxI_run, Program.identity_run,
      dartCtx, h, decide_true, ↓reduceIte, bunEvProgram_run, Program.comp_run, withK_run, sxSt_run, hs]
    rw [hc.m, hc.stem]
    rfl
  · have hs : ¬ (toClearS s).stem i = [] := h
    simp only [bunPEvProgram, ifProgram_run, isNilProgram_run, ddStemProgram_run, tabAtProgram_run, sxT_run, sxI_run, Program.identity_run,
      dartCtx, h, decide_false, Bool.false_eq_true, ↓reduceIte, bunEvProgram_run, sxM_run, hs]
    rfl

/-- Running the program `bunQEvProgram` on `(s, (c, ((b, (kk, e₀)), ds)))` returns `tag3BundleEventsQ
(toClearS s) c.1 b`. -/
theorem bunQEvProgram_run (s : CS) (c : DartCtx) (b kk e₀ : ℕ) (ds : List ℕ) :
    bunQEvProgram.run (s, (c, ((b, (kk, e₀)), ds))) = tag3BundleEventsQ (toClearS s) c.1 b := by
  unfold tag3BundleEventsQ
  by_cases h : (tabAt s.2 c.1).2.2.2.1 = []
  · simp [bunQEvProgram, h, toClearS]
  · have hs : ¬ (toClearS s).stem c.1 = [] := h
    simp only [bunQEvProgram, ifProgram_run, isNilProgram_run, ddStemProgram_run, tabAtProgram_run, sxT_run, sxI_run, Program.identity_run, h,
      decide_false, Bool.false_eq_true, ↓reduceIte, bunEvProgram_run, sxM_run, revLinksProgram_run, ddRootProgram_run, hs]
    rfl

end Writers

/-! ## The events of the clearing -/

/-- **The events of the clearing of a white bigon** (`ReplayTable.tag3ClearEvents`), read off the states of the
program of the clearing. -/
def tag3ClearEvProg (C : CoreLabels) : Program ClrPIn (List WiringEvent) clrPInB evsB :=
  appP (appP (appP (appP (appP (passEvProgram.comp (clrStepIn (projectFirst cSB CCB) ccProgram 0 ccNone))
    (passEvProgram.comp (clrStepIn (clrS₁ C) ccQ 1 ccNone)))
    (clearStepEvProgram.comp (clrStepIn (clrS₂r C) ccPS 2 ccX)))
    (clearStepEvProgram.comp (clrStepIn (clrS₃r C) ccQS 3 ccY)))
    ((bunPEvProgram C).comp (clrStepIn (clrS₄ C) ccProgram 5 ccNone)))
    (bunQEvProgram.comp (clrStepIn (clrS₅ C) ccQ 7 ccNone))

section Writers

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The program of the events of the clearing computes them** (for Lemma 14.13). -/
theorem tag3ClearEvProg_run (M : LiveMap) (m : Macro) (t : DataTab) (d b e₀ : ℕ) (dsx dsy : List ℕ) :
    (tag3ClearEvProg (ofTable T)).run ((m, t), clearCtx M d b e₀ dsx dsy) =
      T.tag3ClearEvents M (toClear m t) d b e₀ dsx dsy := by
  have h₁ := clrS₁_sameCore T M m t d b e₀ dsx dsy
  have h₂r := clrS₂r_sameCore T M m t d b e₀ dsx dsy
  have h₃r := clrS₃r_sameCore T M m t d b e₀ dsx dsy
  have h₄ := clrS₄_sameCore T M m t d b e₀ dsx dsy
  have h₅ := clrS₅_sameCore T M m t d b e₀ dsx dsy
  rw [tag3ClearEvents_eq_parts, ReplayTable.passEventsD_eq h₁, h₂r.m, h₂r.root, h₂r.stem, h₃r.m, h₃r.root, h₃r.stem,
    T.tag3BundleEventsP_eq M h₄, bundleEventsQ_sameCore h₅]
  have eP : ccProgram.run ((m, t), clearCtx M d b e₀ dsx dsy) = dartCtx M (M.bigonP d) := rfl
  have eQ : ccQ.run ((m, t), clearCtx M d b e₀ dsx dsy) = dartCtx M (M.bigonQ d) := rfl
  have ePS : ccPS.run ((m, t), clearCtx M d b e₀ dsx dsy) = dartCtx M (M.face (M.bigonQ d)) := rfl
  have eQS : ccQS.run ((m, t), clearCtx M d b e₀ dsx dsy) = dartCtx M (M.face (M.bigonP d)) := rfl
  have eX : ccX.run ((m, t), clearCtx M d b e₀ dsx dsy) = dsx := rfl
  have eY : ccY.run ((m, t), clearCtx M d b e₀ dsx dsy) = dsy := rfl
  have eN : ccNone.run ((m, t), clearCtx M d b e₀ dsx dsy) = [] := rfl
  have eb : (clearCtx M d b e₀ dsx dsy).2.1.1 = b := rfl
  have ee : (clearCtx M d b e₀ dsx dsy).2.1.2 = e₀ := rfl
  simp only [tag3ClearEvProg, appP_run, Program.comp_run, clrStepIn_run, eP, eQ, ePS, eQS, eX, eY, eN, eb, ee]
  rw [passEvProgram_run, passEvProgram_run, clearStepEvProgram_run, clearStepEvProgram_run, bunPEvProgram_run, bunQEvProgram_run]
  rfl

end Writers

end SymPlGH.Record.Direct.CoreProg
