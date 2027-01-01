module

public import SymPlGH.Even.Direct.Tag2SweepCap
public import SymPlGH.Even.Direct.Core.CoreTag2
public import SymPlGH.Even.Direct.Core.CoreGatherLink

/-!
# The move of tag 2 as one program

Lemmas 14.9, 14.11, 14.23 and 14.34. The
black leaf petal (`ReplayTable.tag2State`) reads the live map at the darts the move of tag 1 reads (`T1Ctx`): the dart
`d`, `e = face d` and the corner `ay = rot (rot e)` of the hub. On a state with a ledger, a table and these darts it is
one program (`tag2Program`): the preparation (`t2M₈P` at a hub of degree at least three, `t2M₈TP` at a hub of degree two), the
sweep as a bounded fold (`t2FoldProgram`), the closing (`t2WriteGP` with grafts at the leaf, `t2WriteBP` without, `t2WriteDP`
at the digon), the events of the move, and the ledger times `q` to the power of the exponent of the move, chosen by
whether the hub has degree two and by the shores of the leaves of the interval (`tag2Program_run`). Read off a state and a
row (`t1CtxProgram`, `readDataTabProgram`) it is the move of tag 2 at the state and the row (`tag2CP`, `tag2CP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run MSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run
  subP subP_run getDP getDP_run notP notP_run)

section Stages

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (C : CoreLabels)

/-! ## The preparation -/

/-- The drawing with the two-leg COPY node of the bare corner `ay` and the reordered COPY node of the hub. -/
def t2M₃P : Program (T1In G k) Macro (t1InB G k) MB :=
  permCopyPC C (insertHostCopyProgram C (extendEmptyProgram.comp t1M) (dcS t1E) (legNameProgram (dcN t1Ay)) (t1HostIn (dcI t1Ay))
      (hostNameProgram (dcN t1Ay)) (t1Sw 0 4))
    (t1Legs (dcV t1E)) (rotateAtProgram (t1Root (dcI t1E)) (t1Legs (dcV t1E)))

/-- The pass of the corner of `d` over its fringe leaves, on a drawing. -/
def t2PassProgram (m : Program (T1In G k) Macro (t1InB G k) MB) : Program (T1In G k) Macro (t1InB G k) MB :=
  (passOptJP C 5).comp (m.fanout ((dcS t1D).fanout ((t1B.fanout (natProgram 0)).fanout
    ((t1Fringe (dcI t1D)).fanout ((linkEndProgram (t1Root (dcI t1D)) (t1Stem (dcI t1D))).fanout
      ((t1HostIn (dcI t1D)).fanout ((t1HostIn (dcI t1E)).fanout ((hostNameProgram (dcN t1D)).fanout
        ((t1Sw 0 0).fanout ((t1Sw 0 1).fanout ((t1Sw 0 2).fanout t1E₀)))))))))))

/-- The drawing after the preparation of the leaf. -/
def t2M₅P : Program (T1In G k) Macro (t1InB G k) MB :=
  leafPrepareProgram C (t2PassProgram C (t2M₃P C)) (dcS t1D) (t1Root (dcI t1D)) t1LaProgram t1B (natProgram 1) t1E₀

/-- The drawing after the first half of the preparation of the hub. -/
def t2M₇P : Program (T1In G k) Macro (t1InB G k) MB :=
  sideAP C (t2M₅P C) (dcS t1E) (t1Root (dcI t1E)) (consP (t1Root (dcI t1Ay)) t1OsyProgram) (t1Stem (dcI t1E)) t1B (natProgram 4)
    t1E₀

/-- **The drawing before the sweep at a hub of degree at least three** (`ReplayTable.tag2Prepare`). -/
def t2M₈P : Program (T1In G k) Macro (t1InB G k) MB :=
  sideBYP C (t2M₇P C) (dcS t1E) (linkEndProgram (t1Root (dcI t1E)) (t1Stem (dcI t1E)))
    (sweepNameProgram t1B (natProgram 5) (addP (natMulProgram (natProgram 2) (lengthProgram t1OsyProgram)) (natProgram 1))) t1RestyProgram t1LByProgram t1B (natProgram 6) t1E₀

/-- **The drawing before the sweep at a hub of degree two** (`ReplayTable.tag2PrepareT`). -/
def t2M₈TP : Program (T1In G k) Macro (t1InB G k) MB :=
  leafPrepareProgram C (leafPrepareProgram C (t2PassProgram C (extendEmptyProgram.comp t1M)) (dcS t1D) (t1Root (dcI t1D)) t1LaProgram t1B (natProgram 1)
    t1E₀) (dcS t1E) (t1Root (dcI t1E)) (t1Stem (dcI t1E)) t1B (natProgram 4) t1E₀

/-! ## The sweep -/

/-- The endpoint of degree two at the leaf before the sweep (`leafSide`), kept as an endpoint of a slide. -/
def t2VP : Program (T1In G k) SlideSide (t1InB G k) SideB :=
  mkSideProgram (t1Sw 1 0) (natProgram 0) (linkEndProgram (t1Root (dcI t1D)) t1LaProgram) (t1Sw 1 1) (t1Sw 1 2) (natProgram 0) (natProgram 0)
    (constant _ _ [])

/-- The endpoint of degree two at the hub of a digon before the sweep (`leafSide`). -/
def t2UTP : Program (T1In G k) SlideSide (t1InB G k) SideB :=
  mkSideProgram (t1Sw 4 0) (natProgram 0) (linkEndProgram (t1Root (dcI t1E)) (t1Stem (dcI t1E))) (t1Sw 4 1) (t1Sw 4 2) (natProgram 0) (natProgram 0)
    (constant _ _ [])

/-- The two-leg COPY node of the bare corner `ay`, tracked through the sweep. -/
def t2TrackProgram : Program (T1In G k) MacroVertex (t1InB G k) VB :=
  copyNodeProgram C (consP (t1HostIn (dcI t1Ay)) (singleProgram (t1Sw 0 4)))

/-- The state of the sweep at its start: the prepared drawing, no events, the step `8`, the interval, the endpoints,
the host ribbon read by `V` and the tracked node. -/
def t2St₀P (digon : Bool) : Program (T1In G k) SweepSt (t1InB G k) sweepStB :=
  ((if digon then t2M₈TP C else t2M₈P C).fanout (constant _ _ ([], ([], ([], []))))).fanout ((natProgram 8).fanout
    (t1FsProgram.fanout ((if digon then t2UTP else t1UP).fanout (t2VP.fanout (t1VInProgram.fanout
      ((t2TrackProgram C).fanout (t2TrackProgram C)))))))

/-- The constants of the steps of the sweep, one per leaf of the interval. -/
def t2CtxsProgram (digon : Bool) : Program (T1In G k) (List LeafSweepCtx) (t1InB G k) (listBitEncoding leafSweepCtxB) :=
  mapWithProgram t1FsProgram (inProgram ((constant _ BB digon).fanout t1SwCtxProgram))

/-- **The sweep of the move of tag 2**, the bounded fold of its steps, one per leaf of the interval. -/
def t2FoldProgram (digon : Bool) : Program (T1In G k) SweepSt (t1InB G k) sweepStB :=
  (leafSweepFoldProgram C).comp ((t2St₀P C digon).fanout (t2CtxsProgram digon))

end Stages

section Runs

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (d : ℕ) (s : MacroState)
  (led : ScalarLedger G k) (t : DataTab)

/-- Running the program `t2M₈P (ofTable T)` on `((s, led), (t, t1Ctx M d))` returns the value of
`T.tag2Prepare` given in the statement. -/
theorem t2M₈P_run : (t2M₈P (G := G) (k := k) (ofTable T)).run ((s, led), (t, t1Ctx M d)) =
    T.tag2Prepare M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  have hy := t1OsyProgram_run M d s led t
  simp only [t2M₈P, t2M₇P, t2M₅P, t2PassProgram, t2M₃P, sideBYP_run, sideAP_run, leafPrepareProgram_run, Program.comp_run,
    Program.fanout_run, passOptJP_run, permCopyPC_run, insertHostCopyProgram_run, extendEmptyProgram_run, t1M_run, appP_run,
    singleProgram_run, consP_run, t1LaProgram, t1LByProgram, t1RestyProgram, ifProgram_run, isNilProgram_run, revProgram_run, chainNewsProgram_run, clearChainProgram_run,
    linkEndProgram_run, sweepNameProgram_run, natMulProgram_run, addP_run, lengthProgram_run, natProgram_run, constant_run, rotateAtProgram_run,
    legNameProgram_run, hostNameProgram_run, t1Sw_run, t1B_run, t1E₀_run, t1HostIn_run, t1Root_run, t1Stem_run, t1Fringe_run,
    t1Legs_run, dcI_run, dcS_run, dcN_run, dcV_run, t1D_run, t1E_run, t1Ay_run, hy, decide_eq_true_eq]
  unfold ReplayTable.tag2Prepare
  simp only [t1Ctx, dartCtx, ReplayTable.passLinks]
  rfl

/-- Running the program `t2M₈TP (ofTable T)` on `((s, led), (t, t1Ctx M d))` returns the value of
`T.tag2PrepareT` given in the statement. -/
theorem t2M₈TP_run : (t2M₈TP (G := G) (k := k) (ofTable T)).run ((s, led), (t, t1Ctx M d)) =
    T.tag2PrepareT M (tabHostIn t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  simp only [t2M₈TP, t2PassProgram, leafPrepareProgram_run, Program.comp_run, Program.fanout_run, passOptJP_run, extendEmptyProgram_run,
    t1M_run, appP_run, singleProgram_run, t1LaProgram, ifProgram_run, isNilProgram_run, linkEndProgram_run, natProgram_run, constant_run, hostNameProgram_run,
    t1Sw_run, t1B_run, t1E₀_run, t1HostIn_run, t1Root_run, t1Stem_run, t1Fringe_run, dcI_run, dcS_run, dcN_run,
    t1D_run, t1E_run, decide_eq_true_eq]
  unfold ReplayTable.tag2PrepareT
  simp only [t1Ctx, dartCtx, ReplayTable.passLinks]
  rfl

/-- Running the program returns the side of the leaf after the pass of the fringe. -/
theorem t2VP_run : t2VP.run ((s, led), (t, t1Ctx M d)) =
    (leafSide (tabRoot t d) (ReplayTable.passLinks (tabFringe t d) (tabStem t d) (sweepName s.freshBase 0 0)
      (sweepName s.freshBase 0 1) (sweepName s.freshBase 0 2)) s.freshBase 1).toSlide := by
  simp only [t2VP, mkSideProgram_run, t1LaProgram, ifProgram_run, isNilProgram_run, appP_run, singleProgram_run, Program.fanout_run, constant_run,
    linkEndProgram_run, t1Sw_run, natProgram_run, t1Root_run, t1Stem_run, t1Fringe_run, dcI_run, t1D_run, decide_eq_true_eq]
  simp only [t1Ctx, dartCtx, ReplayTable.passLinks, leafSide, GraftSide.toSlide]
  rfl

/-- Running the program `t2UTP` on `((s, led), (t, t1Ctx M d))` returns `(leafSide (tabRoot t
(M.face d)) (tabStem t (M.face d)) s.freshBase 4).toSlide`. -/
theorem t2UTP_run : t2UTP.run ((s, led), (t, t1Ctx M d)) =
    (leafSide (tabRoot t (M.face d)) (tabStem t (M.face d)) s.freshBase 4).toSlide := by
  simp only [t2UTP, mkSideProgram_run, constant_run, linkEndProgram_run, t1Sw_run, natProgram_run, t1Root_run, t1Stem_run, dcI_run,
    t1E_run]
  simp only [t1Ctx, dartCtx, leafSide, GraftSide.toSlide]

/-- Running the program `t2TrackProgram (ofTable T)` on `((s, led), (t, t1Ctx M d))` returns `copyNode T.L
[tabHostIn t (M.rot (M.rot (M.face d))), sweepName s.freshBase 0 4]`. -/
theorem t2TrackProgram_run : (t2TrackProgram (G := G) (k := k) (ofTable T)).run ((s, led), (t, t1Ctx M d)) =
    copyNode T.L [tabHostIn t (M.rot (M.rot (M.face d))), sweepName s.freshBase 0 4] := by
  simp only [t2TrackProgram, copyNodeProgram_run, consP_run, singleProgram_run, t1HostIn_run, t1Sw_run, dcI_run, t1Ay_run]
  simp only [t1Ctx, dartCtx]

/-- **The fold of the move of tag 2 at a hub of degree at least three computes the sweep**: its drawing, its events,
its endpoints and the tracked node renamed. -/
theorem t2FoldProgram_hub :
    let b := s.freshBase
    let e := M.face d
    let fs := ReplayTable.tag1Interval M (tabHostIn t) (tabFringe t) d b
    let U := ReplayTable.tag1SideY M (tabLegs t) (tabRoot t) (tabStem t) d b
    let V := leafSide (tabRoot t d) (ReplayTable.passLinks (tabFringe t d) (tabStem t d) (sweepName b 0 0)
      (sweepName b 0 1) (sweepName b 0 2)) b 1
    let vIn := ReplayTable.passIn (tabFringe t d) (tabHostIn t d) (hostName (M.name d))
    let m₈ := T.tag2Prepare M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d b s.1
    let st' := (t2FoldProgram (G := G) (k := k) (ofTable T) false).run ((s, led), (t, t1Ctx M d))
    st'.1.1 = T.sweep2 (M.shore e) b s.1.1.length fs.length 8 fs m₈ U V (tabHostIn t e) vIn ∧
      st'.1.2.1 = T.sweepEvents2 (M.shore e) b s.1.1.length fs.length 8 fs m₈ U V (tabHostIn t e) vIn ∧
      (st'.2.2.2.1, st'.2.2.2.2.1.toGraft, st'.2.2.2.2.2.1) = sweepEnd2 (M.shore e) b fs.length 8 fs U V vIn ∧
      st'.2.2.2.2.2.2.1 = renameNode (sweepTrackName2 (M.shore e) b fs.length 8 fs U V)
        (copyNode T.L [tabHostIn t (M.rot (M.rot e)), sweepName b 0 4]) := by
  intro b e fs U V vIn m₈ st'
  have hst : st' = (List.replicate fs.length (false, (M.shore e, (b, (s.1.1.length, tabHostIn t e))))).foldl
      (fun st c => T.leafSweepStep c st) ((m₈, ([], ([], ([], [])))), (8, (fs, (U, (V.toSlide, (vIn,
        (copyNode T.L [tabHostIn t (M.rot (M.rot e)), sweepName b 0 4],
          copyNode T.L [tabHostIn t (M.rot (M.rot e)), sweepName b 0 4]))))))) := by
    simp only [st', t2FoldProgram, Program.comp_run, Program.fanout_run, t2CtxsProgram, mapWithProgram_run, inProgram_run, List.map_const',
      t2St₀P, Bool.false_eq_true, ↓reduceIte, t1SwCtxProgram, constant_run, natProgram_run, t2TrackProgram_run, t1HostIn_run,
      t1B_run, t1E₀_run, dcI_run, dcS_run, t1E_run, t2M₈P_run, t1FsProgram_run, t1UP_run, t2VP_run, t1VInProgram_run,
      leafSweepFoldProgram_run]
    rfl
  rw [hst]
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := T.leafSweepStep_foldl_hub (M.shore e, (b, (s.1.1.length, tabHostIn t e))) fs.length
    m₈ [] ([], ([], [])) 8 fs U V vIn (copyNode T.L [tabHostIn t (M.rot (M.rot e)), sweepName b 0 4])
    (copyNode T.L [tabHostIn t (M.rot (M.rot e)), sweepName b 0 4])
  exact ⟨h₁, h₂.trans (List.nil_append _), h₃, h₄⟩

/-- **The fold of the move of tag 2 at a hub of degree two computes the sweep of the digon**: its drawing, its events
and its endpoints. -/
theorem t2FoldProgram_digon :
    let b := s.freshBase
    let e := M.face d
    let fs := ReplayTable.tag1Interval M (tabHostIn t) (tabFringe t) d b
    let U := leafSide (tabRoot t e) (tabStem t e) b 4
    let V := leafSide (tabRoot t d) (ReplayTable.passLinks (tabFringe t d) (tabStem t d) (sweepName b 0 0)
      (sweepName b 0 1) (sweepName b 0 2)) b 1
    let vIn := ReplayTable.passIn (tabFringe t d) (tabHostIn t d) (hostName (M.name d))
    let m₈ := T.tag2PrepareT M (tabHostIn t) (tabRoot t) (tabStem t) (tabFringe t) d b s.1
    let st' := (t2FoldProgram (G := G) (k := k) (ofTable T) true).run ((s, led), (t, t1Ctx M d))
    st'.1.1 = T.sweepT (M.shore e) b s.1.1.length fs.length 8 fs m₈ U V (tabHostIn t e) vIn ∧
      st'.1.2.1 = T.sweepEventsT (M.shore e) b s.1.1.length fs.length 8 fs m₈ U V (tabHostIn t e) vIn ∧
      (st'.2.2.2.1.toGraft, st'.2.2.2.2.1.toGraft, st'.2.2.2.2.2.1) =
        ReplayTable.sweepEndT (M.shore e) b fs.length 8 fs U V (hostName (M.name e)) vIn := by
  intro b e fs U V vIn m₈ st'
  have hst : st' = (List.replicate fs.length (true, (M.shore e, (b, (s.1.1.length, tabHostIn t e))))).foldl
      (fun st c => T.leafSweepStep c st) ((m₈, ([], ([], ([], [])))), (8, (fs, (U.toSlide, (V.toSlide, (vIn,
        (copyNode T.L [tabHostIn t (M.rot (M.rot e)), sweepName b 0 4],
          copyNode T.L [tabHostIn t (M.rot (M.rot e)), sweepName b 0 4]))))))) := by
    simp only [st', t2FoldProgram, Program.comp_run, Program.fanout_run, t2CtxsProgram, mapWithProgram_run, inProgram_run, List.map_const',
      t2St₀P, ↓reduceIte, t1SwCtxProgram, constant_run, natProgram_run, t2TrackProgram_run, t1HostIn_run, t1B_run, t1E₀_run, dcI_run,
      dcS_run, t1E_run, t2M₈TP_run, t1FsProgram_run, t2UTP_run, t2VP_run, t1VInProgram_run, leafSweepFoldProgram_run]
    rfl
  rw [hst]
  obtain ⟨h₁, h₂, h₃, -⟩ := T.leafSweepStep_foldl_digon (M.shore e, (b, (s.1.1.length, tabHostIn t e))) fs.length
    m₈ [] ([], ([], [])) 8 fs U V (hostName (M.name e)) vIn
    (copyNode T.L [tabHostIn t (M.rot (M.rot e)), sweepName b 0 4])
    (copyNode T.L [tabHostIn t (M.rot (M.rot e)), sweepName b 0 4])
  exact ⟨h₁, h₂.trans (List.nil_append _), h₃⟩

end Runs

/-! ## The closings, the events and the ledger -/

section Close

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (C : CoreLabels)

/-- The drawing after the sweep. -/
def t2M₉P (digon : Bool) : Program (T1In G k) Macro (t1InB G k) MB := ssM.comp (t2FoldProgram C digon)
/-- The endpoint `U` at the end of the sweep. -/
def t2U₉P (digon : Bool) : Program (T1In G k) SlideSide (t1InB G k) SideB := ssU.comp (t2FoldProgram C digon)
/-- The endpoint `V` at the end of the sweep. -/
def t2V₉P (digon : Bool) : Program (T1In G k) SlideSide (t1InB G k) SideB := ssV.comp (t2FoldProgram C digon)
/-- The host ribbon read by `V` at the end of the sweep. -/
def t2VIn₉P (digon : Bool) : Program (T1In G k) ℕ (t1InB G k) NB := ssVIn.comp (t2FoldProgram C digon)

/-- The ports of the tracked node at the end of the sweep at a hub of degree at least three. -/
def t2PortsProgram : Program (T1In G k) (List (ℕ × Bool)) (t1InB G k) (listBitEncoding PortB) :=
  (projectSecond (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB)).comp (ssVx.comp (t2FoldProgram C false))

/-- The host ribbon read by the COPY node of `ay` at the end of the sweep. -/
def t2HyProgram : Program (T1In G k) ℕ (t1InB G k) NB := (projectFirst NB BB).comp (getDP (natProgram 0) (t2PortsProgram C) (0, false))
/-- The second leg of the COPY node of `ay` at the end of the sweep. -/
def t2Hy'P : Program (T1In G k) ℕ (t1InB G k) NB := (projectFirst NB BB).comp (getDP (natProgram 1) (t2PortsProgram C) (0, false))

/-- The merge of the two-leg COPY node of the bare corner `ay` into the host identity. -/
def t2MergeProgram (m : Program (T1In G k) Macro (t1InB G k) MB) : Program (T1In G k) Macro (t1InB G k) MB :=
  mergeRegionProgram.comp (m.fanout ((singleProgram (copyNodeProgram C (consP (t2HyProgram C) (singleProgram (t2Hy'P C))))).fanout
    ((constant _ _ []).fanout (singleProgram ((t2HyProgram C).fanout (t2Hy'P C))))))

/-- **The drawing of the black leaf petal with grafts** (`ReplayTable.tag2Write`). -/
def t2WriteGP : Program (T1In G k) Macro (t1InB G k) MB :=
  t2MergeProgram C (close2Program C (t2M₉P C false) (dcS t1E) (t2U₉P C false) (t2V₉P C false) (t1HostIn (dcI t1E))
    (t2VIn₉P C false) t1B t1KcProgram t1E₀)

/-- **The drawing of the black leaf petal without grafts** (`ReplayTable.tag2WriteBare`). -/
def t2WriteBP : Program (T1In G k) Macro (t1InB G k) MB :=
  t2MergeProgram C (closeBareProgram C (t2M₉P C false) (dcS t1E) (t2U₉P C false) (t2V₉P C false) (t1HostIn (dcI t1E))
    (t2VIn₉P C false) t1B t1KcProgram t1E₀)

/-- **The drawing of the black leaf petal whose hub has degree two** (`ReplayTable.tag2WriteDigon`). -/
def t2WriteDP : Program (T1In G k) Macro (t1InB G k) MB :=
  closeDigonProgram C (t2M₉P C true) (dcS t1E) (t2U₉P C true) (t2V₉P C true) (t1HostIn (dcI t1E)) (t2VIn₉P C true) t1B
    t1KcProgram t1E₀

/-- The events of the pass of the corner of `d`, on a drawing. -/
def t2Ev₀P (m : Program (T1In G k) Macro (t1InB G k) MB) :
    Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  ifProgram (isNilProgram (t1Fringe (dcI t1D))) (constant _ _ [])
    (passEventsProgram (evCtxProgram m t1B (natProgram 1) (natProgram 3)) (passNameProgram t1B (natProgram 0) (natProgram 5)
      (pathOldProgram (t1Fringe (dcI t1D)))) (t1Fringe (dcI t1D)) (t1Sw 0 1) (t1Sw 0 2))

/-- The events of the first clearing at the hub. -/
def t2Ev₃P : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  let os := consP (t1Root (dcI t1Ay)) t1OsyProgram
  clearStepEventsRevProgram (insertStripPC C (t2M₅P C) (dcS t1E) (t1Root (dcI t1E)) (t1Sw 4 0) (t1Sw 4 1) (t1Sw 4 2) t1E₀
    os) t1B (natProgram 5) os (consP ((t1Sw 4 1).fanout ((t1Sw 4 2).fanout ((t1Root (dcI t1E)).fanout
      (constant _ BB false)))) (t1Stem (dcI t1E)))

/-- The events of the second clearing at the hub. -/
def t2Ev₄P : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  clearStepEventsRevProgram (t2M₇P C) t1B (natProgram 6) (appP t1RestyProgram (singleProgram (linkEndProgram (t1Root (dcI t1E))
    (t1Stem (dcI t1E))))) t1LByProgram

/-- The events of the preparation and of the sweep at a hub of degree at least three. -/
def t2SweptEvProgram : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  appP (appP (appP (t2Ev₀P (t2M₃P C)) (t2Ev₃P C)) (t2Ev₄P C)) (ssEv.comp (t2FoldProgram C false))

/-- The drawing after the clearing of the stem of `V` after the sweep. -/
def t2M₉'P : Program (T1In G k) Macro (t1InB G k) MB :=
  let ts := clearChainProgram t1B t1KcProgram (sdOthersProgram (t2V₉P C false)) (natProgram 0)
  clearOptPC C (t2M₉P C false) (notP (dcS t1E)) (sdNP (t2V₉P C false)) (sideLinkProgram (t2V₉P C false)) ts
    (sweepNameProgram t1B t1KcProgram (natProgram 0)) (chainOutProgram (sweepNameProgram t1B t1KcProgram (natProgram 0)) ts) t1E₀

/-- **The events of the black leaf petal with grafts** (`ReplayTable.tag2Events`). -/
def t2EventsGP : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  appP (appP (t2SweptEvProgram C) (clearStepEventsProgram (t2M₉P C false) t1B t1KcProgram (sdOthersProgram (t2V₉P C false))
      (sideLinkProgram (t2V₉P C false))))
    (clearStepEventsProgram (t2M₉'P C) t1B (addP t1KcProgram (natProgram 1)) (consP (sdRP (t2U₉P C false)) (sdOthersProgram (t2U₉P C false)))
      (sideLinkProgram (t2U₉P C false)))

/-- **The events of the black leaf petal without grafts** (`ReplayTable.tag2EventsBare`). -/
def t2EventsBP : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  appP (t2SweptEvProgram C) (clearStepEventsProgram (mergeStemProgram C (t2M₉P C false) (notP (dcS t1E)) (sdNP (t2V₉P C false))
      (t2VIn₉P C false) (t1HostIn (dcI t1E)) (sideLinkProgram (t2V₉P C false))) t1B t1KcProgram
    (consP (sdRP (t2U₉P C false)) (sdOthersProgram (t2U₉P C false))) (sideLinkProgram (t2U₉P C false)))

/-- **The events of the black leaf petal whose hub has degree two** (`ReplayTable.tag2EventsDigon`). -/
def t2EventsDP : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  appP (appP (t2Ev₀P (extendEmptyProgram.comp t1M)) (ssEv.comp (t2FoldProgram C true)))
    (closeDigonEventsProgram C (t2M₉P C true) (dcS t1E) (t2U₉P C true) (t2V₉P C true) (t1HostIn (dcI t1E))
      (t2VIn₉P C true) t1B t1KcProgram t1E₀)

end Close

/-- Whether the hub of the petal has degree two: `rot (rot e) = e`. -/
def t2DigonProgram {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} :
    Program (T1In G k) Bool (t1InB G k) BB :=
  eqP (dcI t1Ay) (dcI t1E)

/-- Whether a leaf of the interval has the shore of the hub. -/
def t2SameProgram {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} :
    Program (T1In G k) Bool (t1InB G k) BB :=
  notP (isNilProgram (filterWithProgram t1FsProgram (ifProgram (leafShoreProgram (entProgram fLB)) (inProgram (dcS t1E)) (notP (inProgram (dcS t1E))))))

/-- Whether a leaf of the interval has the other shore than the hub. -/
def t2OtherProgram {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} :
    Program (T1In G k) Bool (t1InB G k) BB :=
  notP (isNilProgram (filterWithProgram t1FsProgram (ifProgram (leafShoreProgram (entProgram fLB)) (notP (inProgram (dcS t1E))) (inProgram (dcS t1E)))))

/-- **The move of tag 2 on a black leaf petal as one program**: the state after the move and the ledger times `q` to
the power of the exponent of the move. -/
def tag2Program {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (C : CoreLabels) (lt : ScaleLedgers G k) :
    Program (T1In G k) (MacroState × ScalarLedger G k) (t1InB G k) (prodBitEncoding MSB (scalarLedgerBits G k)) :=
  let hub := afterMoveProgram t1S (ifProgram t2OtherProgram (t2WriteGP C) (t2WriteBP C)) (ifProgram t2OtherProgram (t2EventsGP C) (t2EventsBP C))
  let digon := afterMoveProgram t1S (t2WriteDP C) (t2EventsDP C)
  let ledInv := ledMulProgram t1Led (ledInvProgram (constant _ _ lt.q))
  let ledQ := ledMulProgram t1Led (constant _ _ lt.q)
  (ifProgram t2DigonProgram digon hub).fanout (ifProgram t2DigonProgram (ifProgram (ifProgram t2SameProgram t2OtherProgram (constant _ BB false)) ledInv
    (ifProgram (isNilProgram t1FsProgram) ledQ t1Led)) (ifProgram t2OtherProgram ledInv t1Led))

section Runs₂

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (d : ℕ) (s : MacroState)
  (led : ScalarLedger G k) (t : DataTab)

/-- Running the program `t2WriteGP (ofTable T)` on `((s, led), (t, t1Ctx M d))` returns the value of
`T.tag2Write` given in the statement. -/
theorem t2WriteGP_run : (t2WriteGP (G := G) (k := k) (ofTable T)).run ((s, led), (t, t1Ctx M d)) =
    T.tag2Write M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  obtain ⟨h₁, -, h₃, h₄⟩ := t2FoldProgram_hub T M d s led t
  have hU := congrArg Prod.fst h₃
  have hV := congrArg (fun p => p.2.1) h₃
  have hW := congrArg (fun p => p.2.2) h₃
  dsimp only at hU hV hW
  simp only [t2WriteGP, t2MergeProgram, Program.comp_run, Program.fanout_run, mergeRegionProgram_run, close2Program_run, t2M₉P,
    t2U₉P, t2V₉P, t2VIn₉P, ssM_run, ssU_run, ssV_run, ssVIn_run, t2HyProgram, t2Hy'P, t2PortsProgram, ssVx_run, projectFirst_run,
    projectSecond_run, getDP_run, natProgram_run, copyNodeProgram_run, consP_run, singleProgram_run, constant_run, dcS_run, t1E_run,
    t1HostIn_run, dcI_run, t1B_run, t1KcProgram, addP_run, natMulProgram_run, lengthProgram_run, t1FsProgram_run, t1E₀_run, h₁, h₄, hU, hV,
    hW]
  unfold ReplayTable.tag2Write
  simp only [t1Ctx, dartCtx, renameNode, copyNode, List.map_cons, List.map_nil]
  rfl

/-- Running the program `t2WriteBP (ofTable T)` on `((s, led), (t, t1Ctx M d))` returns the value of
`T.tag2WriteBare` given in the statement. -/
theorem t2WriteBP_run : (t2WriteBP (G := G) (k := k) (ofTable T)).run ((s, led), (t, t1Ctx M d)) =
    T.tag2WriteBare M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  obtain ⟨h₁, -, h₃, h₄⟩ := t2FoldProgram_hub T M d s led t
  have hU := congrArg Prod.fst h₃
  have hV := congrArg (fun p => p.2.1) h₃
  have hW := congrArg (fun p => p.2.2) h₃
  dsimp only at hU hV hW
  simp only [t2WriteBP, t2MergeProgram, Program.comp_run, Program.fanout_run, mergeRegionProgram_run, closeBareProgram_run, t2M₉P,
    t2U₉P, t2V₉P, t2VIn₉P, ssM_run, ssU_run, ssV_run, ssVIn_run, t2HyProgram, t2Hy'P, t2PortsProgram, ssVx_run, projectFirst_run,
    projectSecond_run, getDP_run, natProgram_run, copyNodeProgram_run, consP_run, singleProgram_run, constant_run, dcS_run, t1E_run,
    t1HostIn_run, dcI_run, t1B_run, t1KcProgram, addP_run, natMulProgram_run, lengthProgram_run, t1FsProgram_run, t1E₀_run, h₁, h₄, hU, hV,
    hW]
  unfold ReplayTable.tag2WriteBare
  simp only [t1Ctx, dartCtx, renameNode, copyNode, List.map_cons, List.map_nil]
  rfl

/-- Running the program `t2WriteDP (ofTable T)` on `((s, led), (t, t1Ctx M d))` returns the value of
`T.tag2WriteDigon` given in the statement. -/
theorem t2WriteDP_run : (t2WriteDP (G := G) (k := k) (ofTable T)).run ((s, led), (t, t1Ctx M d)) =
    T.tag2WriteDigon M (tabHostIn t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  obtain ⟨h₁, -, h₃⟩ := t2FoldProgram_digon T M d s led t
  have hU := congrArg Prod.fst h₃
  have hV := congrArg (fun p => p.2.1) h₃
  have hW := congrArg (fun p => p.2.2) h₃
  dsimp only at hU hV hW
  simp only [t2WriteDP, closeDigonProgram_run, t2M₉P, t2U₉P, t2V₉P, t2VIn₉P, Program.comp_run, ssM_run, ssU_run, ssV_run,
    ssVIn_run, dcS_run, t1E_run, t1HostIn_run, dcI_run, t1B_run, t1KcProgram, addP_run, natMulProgram_run, natProgram_run, lengthProgram_run,
    t1FsProgram_run, t1E₀_run, h₁, hU, hV, hW]
  unfold ReplayTable.tag2WriteDigon
  simp only [t1Ctx, dartCtx]

/-- Running the program `t2SweptEvProgram (ofTable T)` on `((s, led), (t, t1Ctx M d))` returns the value
of `T.tag2SweptEvents` given in the statement. -/
theorem t2SweptEvProgram_run : (t2SweptEvProgram (G := G) (k := k) (ofTable T)).run ((s, led), (t, t1Ctx M d)) =
    T.tag2SweptEvents M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  obtain ⟨-, h₂, -, -⟩ := t2FoldProgram_hub T M d s led t
  have hy := t1OsyProgram_run M d s led t
  simp only [t2SweptEvProgram, appP_run, Program.comp_run, ssEv_run, h₂, t2Ev₀P, t2Ev₃P, t2Ev₄P, t2M₇P, t2M₅P, t2PassProgram,
    t2M₃P, clearStepEventsRevProgram_run, insertStripPC_run, passEventsProgram_run, evCtxProgram_run, evCtx_len, evCtx_tmp, sideAP_run,
    leafPrepareProgram_run, passOptJP_run, permCopyPC_run, insertHostCopyProgram_run, extendEmptyProgram_run, t1M_run, singleProgram_run,
    consP_run, t1LaProgram, t1LByProgram, t1RestyProgram, ifProgram_run, isNilProgram_run, revProgram_run, chainNewsProgram_run, clearChainProgram_run, linkEndProgram_run,
    sweepNameProgram_run, natMulProgram_run, addP_run, lengthProgram_run, natProgram_run, constant_run, rotateAtProgram_run, legNameProgram_run,
    hostNameProgram_run, passNameProgram_run, pathOldProgram_run, t1Sw_run, t1B_run, t1E₀_run, t1HostIn_run, t1Root_run, t1Stem_run,
    t1Fringe_run, t1Legs_run, dcI_run, dcS_run, dcN_run, dcV_run, t1D_run, t1E_run, t1Ay_run, hy, decide_eq_true_eq,
    Program.fanout_run]
  unfold ReplayTable.tag2SweptEvents ReplayTable.tag2PrepEvents
  simp only [t1Ctx, dartCtx, ReplayTable.passLinks]
  rfl

/-- Running the program `t2EventsGP (ofTable T)` on `((s, led), (t, t1Ctx M d))` returns the value
of `T.tag2Events` given in the statement. -/
theorem t2EventsGP_run : (t2EventsGP (G := G) (k := k) (ofTable T)).run ((s, led), (t, t1Ctx M d)) =
    T.tag2Events M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  obtain ⟨h₁, -, h₃, -⟩ := t2FoldProgram_hub T M d s led t
  have hU := congrArg Prod.fst h₃
  have hV := congrArg (fun p => p.2.1) h₃
  dsimp only at hU hV
  have hVo := congrArg GraftSide.others hV
  have hVn := congrArg GraftSide.n hV
  have hVℓ := congrArg GraftSide.ℓ hV
  have hVy₁ := congrArg GraftSide.y₁ hV
  have hVy₂ := congrArg GraftSide.y₂ hV
  dsimp only [SlideSide.toGraft] at hVo hVn hVℓ hVy₁ hVy₂
  simp only [t2EventsGP, appP_run, t2SweptEvProgram_run, clearStepEventsProgram_run, t2M₉'P, t2M₉P, t2U₉P, t2V₉P,
    Program.comp_run, ssM_run, ssU_run, ssV_run, h₁, hU, clearOptPC_run, sideLinkProgram_run, sdNP_run, sdRP_run,
    sdOthersProgram_run, hVo, hVn, hVℓ, hVy₁, hVy₂, notP_run, dcS_run, t1E_run, t1B_run, t1KcProgram, addP_run, natMulProgram_run,
    natProgram_run, lengthProgram_run, t1FsProgram_run, t1E₀_run, consP_run, clearChainProgram_run, sweepNameProgram_run, chainOutProgram_run]
  unfold ReplayTable.tag2Events
  simp only [t1Ctx, dartCtx]

/-- Running the program `t2EventsBP (ofTable T)` on `((s, led), (t, t1Ctx M d))` returns the value
of `T.tag2EventsBare` given in the statement. -/
theorem t2EventsBP_run : (t2EventsBP (G := G) (k := k) (ofTable T)).run ((s, led), (t, t1Ctx M d)) =
    T.tag2EventsBare M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  obtain ⟨h₁, -, h₃, -⟩ := t2FoldProgram_hub T M d s led t
  have hU := congrArg Prod.fst h₃
  have hV := congrArg (fun p => p.2.1) h₃
  have hW := congrArg (fun p => p.2.2) h₃
  dsimp only at hU hV hW
  have hVn := congrArg GraftSide.n hV
  have hVℓ := congrArg GraftSide.ℓ hV
  have hVy₁ := congrArg GraftSide.y₁ hV
  have hVy₂ := congrArg GraftSide.y₂ hV
  dsimp only [SlideSide.toGraft] at hVn hVℓ hVy₁ hVy₂
  simp only [t2EventsBP, appP_run, t2SweptEvProgram_run, clearStepEventsProgram_run, mergeStemProgram_run, t2M₉P, t2U₉P, t2V₉P,
    t2VIn₉P, Program.comp_run, ssM_run, ssU_run, ssV_run, ssVIn_run, h₁, hU, hW, sideLinkProgram_run, sdNP_run, sdRP_run,
    sdOthersProgram_run, hVn, hVℓ, hVy₁, hVy₂, notP_run, dcS_run, t1E_run, t1HostIn_run, dcI_run, t1B_run, t1KcProgram, addP_run,
    natMulProgram_run, natProgram_run, lengthProgram_run, t1FsProgram_run, consP_run]
  unfold ReplayTable.tag2EventsBare
  simp only [t1Ctx, dartCtx]

/-- Running the program `t2EventsDP (ofTable T)` on `((s, led), (t, t1Ctx M d))` returns the value
of `T.tag2EventsDigon` given in the statement. -/
theorem t2EventsDP_run : (t2EventsDP (G := G) (k := k) (ofTable T)).run ((s, led), (t, t1Ctx M d)) =
    T.tag2EventsDigon M (tabHostIn t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  obtain ⟨h₁, h₂, h₃⟩ := t2FoldProgram_digon T M d s led t
  have hU := congrArg Prod.fst h₃
  have hV := congrArg (fun p => p.2.1) h₃
  have hW := congrArg (fun p => p.2.2) h₃
  dsimp only at hU hV hW
  simp only [t2EventsDP, appP_run, t2Ev₀P, closeDigonEventsProgram_run, t2M₉P, t2U₉P, t2V₉P, t2VIn₉P, Program.comp_run,
    ssM_run, ssEv_run, ssU_run, ssV_run, ssVIn_run, h₁, h₂, hU, hV, hW, ifProgram_run, isNilProgram_run, constant_run,
    passEventsProgram_run, evCtxProgram_run, evCtx_len, evCtx_tmp, extendEmptyProgram_run, t1M_run, passNameProgram_run, pathOldProgram_run,
    t1Fringe_run, t1Sw_run, t1B_run, natProgram_run, dcI_run, t1D_run, dcS_run, t1E_run, t1HostIn_run, t1KcProgram, addP_run,
    natMulProgram_run, lengthProgram_run, t1FsProgram_run, t1E₀_run, decide_eq_true_eq]
  unfold ReplayTable.tag2EventsDigon
  simp only [t1Ctx, dartCtx]
  rfl

/-- No leaf lies on the other shore exactly when all leaves lie on the shore `se`. -/
theorem filter_shore_other_nil (fs : List FringeLeaf) (se : Bool) :
    (fs.filter fun f => if f.shore = true then !se else se) = [] ↔ ∀ f ∈ fs, f.shore = se := by
  rw [List.filter_eq_nil_iff]
  refine forall₂_congr fun f _ => ?_
  cases f.shore <;> cases se <;> simp

/-- No leaf lies on the same shore exactly when no leaf lies on the shore `se`. -/
theorem filter_shore_same_nil (fs : List FringeLeaf) (se : Bool) :
    (fs.filter fun f => if f.shore = true then se else !se) = [] ↔ ∀ f ∈ fs, f.shore ≠ se := by
  rw [List.filter_eq_nil_iff]
  refine forall₂_congr fun f _ => ?_
  cases f.shore <;> cases se <;> simp

/-- Running the program `t2DigonProgram` on `((s, led), (t, t1Ctx M d))` returns `decide (M.rot (M.rot
(M.face d)) = M.face d)`. -/
theorem t2DigonProgram_run : (t2DigonProgram (G := G) (k := k)).run ((s, led), (t, t1Ctx M d)) =
    decide (M.rot (M.rot (M.face d)) = M.face d) := by
  simp only [t2DigonProgram, eqP_run, dcI_run, t1Ay_run, t1E_run]
  exact decide_eq_decide.mpr Iff.rfl

/-- Running the program tests whether some leaf of the interval is off the shore of the move. -/
theorem t2OtherProgram_run : (t2OtherProgram (G := G) (k := k)).run ((s, led), (t, t1Ctx M d)) =
    !decide (∀ f ∈ ReplayTable.tag1Interval M (tabHostIn t) (tabFringe t) d s.freshBase,
      f.shore = M.shore (M.face d)) := by
  simp only [t2OtherProgram, notP_run, isNilProgram_run, filterWithProgram_run, ifProgram_run, leafShoreProgram_run, entProgram_run, inProgram_run, dcS_run,
    t1E_run, t1FsProgram_run]
  exact congrArg (fun x => !x) (decide_eq_decide.mpr (filter_shore_other_nil _ _))

/-- Running the program tests whether some leaf of the interval is on the shore of the move. -/
theorem t2SameProgram_run : (t2SameProgram (G := G) (k := k)).run ((s, led), (t, t1Ctx M d)) =
    !decide (∀ f ∈ ReplayTable.tag1Interval M (tabHostIn t) (tabFringe t) d s.freshBase,
      f.shore ≠ M.shore (M.face d)) := by
  simp only [t2SameProgram, notP_run, isNilProgram_run, filterWithProgram_run, ifProgram_run, leafShoreProgram_run, entProgram_run, inProgram_run, dcS_run,
    t1E_run, t1FsProgram_run]
  exact congrArg (fun x => !x) (decide_eq_decide.mpr (filter_shore_same_nil _ _))

/-- **The program of the move of tag 2 computes it**: on a state with a ledger, a table and the darts of the black
leaf petal `d`, the state after the move with the drawing data of the table and the ledger times `q` to the power of
the exponent of the move. -/
theorem tag2Program_run (lt : ScaleLedgers G k) : (tag2Program (ofTable T) lt).run ((s, led), (t, t1Ctx M d)) =
    (T.tag2State M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s,
      led * lt.q ^ tag2Exp M (tabHostIn t) (tabFringe t) d s.freshBase) := by
  have hN : (isNilProgram (t1FsProgram (G := G) (k := k))).run ((s, led), (t, t1Ctx M d)) =
      decide (ReplayTable.tag1Interval M (tabHostIn t) (tabFringe t) d s.freshBase = []) := by
    simp only [isNilProgram_run, t1FsProgram_run]
  simp only [tag2Program, Program.fanout_run, ifProgram_run, t2DigonProgram_run, t2OtherProgram_run, t2SameProgram_run, hN, afterMoveProgram_run,
    ledMulProgram_run, ledInvProgram_run, constant_run, t1S_run, t1Led_run, t2WriteGP_run, t2WriteBP_run, t2WriteDP_run,
    t2EventsGP_run, t2EventsBP_run, t2EventsDP_run]
  unfold ReplayTable.tag2State tag2Exp tag2DigonExp ReplayTable.tag2StateDigon ReplayTable.tag2StateHub
    ReplayTable.tag2WriteHub ReplayTable.tag2EventsHub
  set fs := ReplayTable.tag1Interval M (tabHostIn t) (tabFringe t) d s.freshBase with hfs
  set se := M.shore (M.face d) with hse
  by_cases rr : M.rot (M.rot (M.face d)) = M.face d
  · rw [decide_eq_true rr, ite_eq_left rr, ite_eq_left rr]
    simp only [↓reduceIte]
    refine Prod.ext rfl ?_
    dsimp only
    by_cases hS : ∀ f ∈ fs, f.shore ≠ se
    · have hS' : ¬∃ f ∈ fs, f.shore = se := fun ⟨f, hf, e⟩ => hS f hf e
      rw [decide_eq_true hS]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (show ¬((∃ f ∈ fs, f.shore = se) ∧ ∃ f ∈ fs, f.shore ≠ se) from fun h => hS' h.1)]
      by_cases hE : fs = []
      · rw [decide_eq_true hE, ite_eq_left hE, zpow_one]
        simp only [↓reduceIte]
      · rw [decide_eq_false hE, ite_eq_right hE, zpow_zero, mul_one]
        simp only [Bool.false_eq_true, ↓reduceIte]
    · have hS' : ∃ f ∈ fs, f.shore = se := Classical.byContradiction fun hc => hS fun f hf e => hc ⟨f, hf, e⟩
      rw [decide_eq_false hS]
      simp only [Bool.not_false, ↓reduceIte]
      by_cases hO : ∀ f ∈ fs, f.shore = se
      · have hO' : ¬∃ f ∈ fs, f.shore ≠ se := fun ⟨f, hf, e⟩ => e (hO f hf)
        have hE : fs ≠ [] := by
          obtain ⟨f, hf, -⟩ := hS'
          exact List.ne_nil_of_mem hf
        rw [decide_eq_true hO, decide_eq_false hE]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_right (show ¬((∃ f ∈ fs, f.shore = se) ∧ ∃ f ∈ fs, f.shore ≠ se) from fun h => hO' h.2),
          ite_eq_right hE, zpow_zero, mul_one]
      · have hO' : ∃ f ∈ fs, f.shore ≠ se := Classical.byContradiction fun hc => hO fun f hf =>
          Classical.byContradiction fun e => hc ⟨f, hf, e⟩
        rw [decide_eq_false hO]
        simp only [Bool.not_false, ↓reduceIte]
        rw [ite_eq_left (show (∃ f ∈ fs, f.shore = se) ∧ ∃ f ∈ fs, f.shore ≠ se from ⟨hS', hO'⟩), zpow_neg_one]
  · rw [decide_eq_false rr, ite_eq_right rr, ite_eq_right rr]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hO : ∀ f ∈ fs, f.shore = se
    · rw [decide_eq_true hO, ite_eq_left hO, ite_eq_left hO, ite_eq_left hO, zpow_zero, mul_one]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · rw [decide_eq_false hO, ite_eq_right hO, ite_eq_right hO, ite_eq_right hO, zpow_neg_one]
      simp only [Bool.not_false, ↓reduceIte]

end Runs₂

/-! ## The move at a state and a row -/

section Core

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

variable {K : Type} [Field K] [StarRing K]

/-- **The move of tag 2 at a state and a row, as one program** (`tag2Core`): the program of the move on the state, the
table read off the drawing and the row, and the darts of the move read at the row. -/
def tag2CP (C : CoreLabels) (lt : ScaleLedgers G k) :
    Program (CoreI G k) (DirectState MacroState G k) (coreIB G k) (directStateBits macroStateBits G k) :=
  (tag2Program C lt).comp (cState.fanout ((readDataTabProgram C).fanout (t1CtxProgram C)))

/-- **The program of the move of tag 2 at a state and a row is the move** (`tag2Core`). -/
theorem tag2CP_run (T : ReplayTable K) (lt : ScaleLedgers G k) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) : (tag2CP (ofTable T) lt).run (s, step) = tag2Core T lt s step := by
  simp only [tag2CP, Program.comp_run, Program.fanout_run, readDataTabProgram_run, t1CtxProgram_run, cState, projectFirst_run]
  rw [tag2Program_run]
  rfl

end Core

end SymPlGH.Record.Direct.CoreProg
