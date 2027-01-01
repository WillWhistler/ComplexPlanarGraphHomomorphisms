module

public import SymPlGH.Even.Direct.Core.CoreTag2Ops

/-!
# One step of the sweeps of the black leaf petal as a program

Lemmas 14.9, 14.11 and 14.34. One step of the sweep of the
black leaf petal (`ReplayTable.leafSweepStep`) is a program on the state of the sweep and its constants
(`leafSweepStepProgram`): the slide after the corner of `U` of the sweep of tag 1 (`swSlideU`) at a hub of degree at least
three, the graft after the corner of `U` at a hub of degree two (`swGraftU`), and the pass over the rest of the interval
with the graft before the corner of `V` (`swGraftV`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run
  notP notP_run getDP getDP_run)

/-- The encoding of the constants of a sweep of the black leaf petal. -/
abbrev leafSweepCtxB : BitEncoding LeafSweepCtx := prodBitEncoding BB sweepCtxB

section Step

variable (C : CoreLabels)

/-- The state after a pass over the rest of the interval and a graft before the corner of `V`. -/
def swGraftV : Program (SweepSt × SweepCtx) SweepSt (prodBitEncoding sweepStB sweepCtxB) sweepStB :=
  let f := getDP (natProgram 0) swFs defaultLeaf
  let rest := dropP (natProgram 1) swFs
  let k₁ := addP swK (natProgram 1)
  let σ := passNameProgram swB swK (natProgram 6) (pathOldProgram rest)
  let m₁ := (passOptJP C 6).comp (swM.fanout ((notP swS).fanout ((swB.fanout swK).fanout (rest.fanout
    ((linkEndProgram (leafLegProgram f) (leafLinksProgram f)).fanout ((leafHostInProgram f).fanout (swVIn.fanout ((leafHostOutProgram f).fanout
      ((swSlot swK 3).fanout ((swSlot swK 4).fanout ((swSlot swK 5).fanout swE₀)))))))))))
  let f' := mkLeafProgram (leafShoreProgram f) (leafDecoderProgram f) (leafInputProgram f) (leafLegProgram f)
    (ifProgram (isNilProgram rest) (leafLinksProgram f) (appP (leafLinksProgram f)
      (singleProgram ((swSlot swK 4).fanout ((swSlot swK 5).fanout ((swSlot swK 3).fanout (constant _ BB true)))))))
    (ifProgram (isNilProgram rest) (leafHostInProgram f) (leafHostOutProgram f)) swVIn
  let evB := appP (ifProgram (isNilProgram rest) (constant _ _ [])
      (passEventsProgram (evCtxProgram swM swB k₁ (natProgram 3)) σ rest (swSlot swK 4) (swSlot swK 5)))
    (slideEventsProgram (evCtxProgram m₁ swB swK (natProgram 0)) (sdY2Program swV) (swSlot k₁ 0))
  ((graftBeforeProgram C m₁ (notP swS) f' (sdLP swV) (sdNP swV) (sdY1Program swV) (sdY2Program swV) (swSlot k₁ 0) (leafHostInProgram f')
      swVIn swUIn (swSlot k₁ 1) (sdOthersProgram swV)).fanout ((appP swEv evB).fanout swTl)).fanout
    ((addP swK (natProgram 2)).fanout ((shiftPathProgram (leafHostInProgram f) (leafHostOutProgram f)
      (mapWithProgram rest (renameLeafProgram (liftRenP σ) (entProgram fLB)))).fanout (swU.fanout
        ((mkSideProgram (sdNP swV) (natProgram 0) (sdLP swV) (sdY1Program swV) (swSlot k₁ 0) (natProgram 0) (natProgram 0)
          (appP (sdOthersProgram swV) (singleProgram (swSlot k₁ 1)))).fanout ((leafHostInProgram f').fanout (swVx.fanout swVy))))))

/-- The state after a graft after the corner of `U`. -/
def swGraftU : Program (SweepSt × SweepCtx) SweepSt (prodBitEncoding sweepStB sweepCtxB) sweepStB :=
  let f := getDP (natProgram 0) swFs defaultLeaf
  ((graftAfterProgram C swM swS f (sdLP swU) (sdNP swU) (sdY1Program swU) (sdY2Program swU) (swSlot swK 0) swUIn (leafHostInProgram f)
      (leafHostOutProgram f) (swSlot swK 1) (sdOthersProgram swU)).fanout
      ((appP swEv (slideEventsProgram (evCtxProgram swM swB swK (natProgram 0)) (sdY1Program swU) (swSlot swK 0))).fanout swTl)).fanout
    ((addP swK (natProgram 1)).fanout ((dropP (natProgram 1) swFs).fanout
      ((mkSideProgram (sdNP swU) (natProgram 0) (sdLP swU) (swSlot swK 0) (sdY2Program swU) (natProgram 0) (natProgram 0)
        (consP (swSlot swK 1) (sdOthersProgram swU))).fanout (swV.fanout (swVIn.fanout (swVx.fanout swVy))))))

/-- One step of the sweep at a hub of degree at least three. -/
def leaf2StepProgram : Program (SweepSt × SweepCtx) SweepSt (prodBitEncoding sweepStB sweepCtxB) sweepStB :=
  let f := getDP (natProgram 0) swFs defaultLeaf
  ifProgram (isNilProgram swFs) swSt (ifProgram (ifProgram (leafShoreProgram f) swS (notP swS)) (swSlideU C) (swGraftV C))

/-- One step of the sweep at a hub of degree two. -/
def leafTStepProgram : Program (SweepSt × SweepCtx) SweepSt (prodBitEncoding sweepStB sweepCtxB) sweepStB :=
  let f := getDP (natProgram 0) swFs defaultLeaf
  ifProgram (isNilProgram swFs) swSt (ifProgram (ifProgram (leafShoreProgram f) swS (notP swS)) (swGraftU C) (swGraftV C))

/-- **One step of the sweep of the black leaf petal, as a program** (`ReplayTable.leafSweepStep`). -/
def leafSweepStepProgram : Program (SweepSt × LeafSweepCtx) SweepSt (prodBitEncoding sweepStB leafSweepCtxB) sweepStB :=
  let drop : Program (SweepSt × LeafSweepCtx) (SweepSt × SweepCtx) (prodBitEncoding sweepStB leafSweepCtxB)
      (prodBitEncoding sweepStB sweepCtxB) :=
    (projectFirst sweepStB leafSweepCtxB).fanout ((projectSecond BB sweepCtxB).comp
      (projectSecond sweepStB leafSweepCtxB))
  ifProgram ((projectFirst BB sweepCtxB).comp (projectSecond sweepStB leafSweepCtxB)) ((leafTStepProgram C).comp drop)
    ((leaf2StepProgram C).comp drop)

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Under `hf`, running the program `swGraftV (ofTable T)` on `(((m, (ev, tl)), (k, (f :: rest, (U,
(V, (vIn, (vx, vy))))))), (s, (base, (e₀, uIn))))` returns the value of `T.leafSweepStep` given
in the statement. -/
theorem swGraftV_run (m : Macro) (ev : List WiringEvent) (tl : List StrandStart × (List Expr × List NestingEntry))
    (k : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (U V : SlideSide) (vIn : ℕ) (vx vy : MacroVertex)
    (s : Bool) (base e₀ uIn : ℕ) (b : Bool) (hf : ¬f.shore = s) :
    (swGraftV (ofTable T)).run (((m, (ev, tl)), (k, (f :: rest, (U, (V, (vIn, (vx, vy))))))), (s, (base, (e₀, uIn)))) =
      T.leafSweepStep (b, (s, (base, (e₀, uIn)))) ((m, (ev, tl)), (k, (f :: rest, (U, (V, (vIn, (vx, vy))))))) := by
  simp only [ReplayTable.leafSweepStep, hf, ↓reduceIte]
  simp only [swGraftV, Program.fanout_run, Program.comp_run, graftBeforeProgram_run, passOptJP_run, appP_run,
    slideEventsProgram_run, evCtxProgram_run, evCtx_len, evCtx_tmp, mkSideProgram_run, mkLeafProgram_run, addP_run, natProgram_run, dropP_run,
    getDP_run, swSlot_run, sdNP_run, sdLP_run, sdY1Program_run, sdY2Program_run, sdOthersProgram_run, leafHostInProgram_run, leafHostOutProgram_run,
    leafShoreProgram_run, leafDecoderProgram_run, leafInputProgram_run, leafLegProgram_run, leafLinksProgram_run, swM_run, swEv_run, swTl_run,
    swK_run, swFs_run, swU_run, swV_run, swVIn_run, swVx_run, swVy_run, swS_run, swB_run, swE₀_run, swUIn_run,
    ifProgram_run, isNilProgram_run, singleProgram_run, constant_run, passEventsProgram_run, passNameProgram_run, pathOldProgram_run, shiftPathProgram_run,
    mapWithProgram_run, renameLeafProgram_run, liftRenP_run, entProgram_run, linkEndProgram_run, notP_run, List.getD_cons_zero,
    List.drop_one, List.tail_cons, passedLeaf, ReplayTable.passLinks, ReplayTable.passIn, sweepPassName,
    decide_eq_true_eq, SlideSide.toGraft, GraftSide.toSlide]

/-- Under `hf`, running the program `swGraftU (ofTable T)` on `(((m, (ev, tl)), (k, (f :: rest, (U,
(V, (vIn, (vx, vy))))))), (s, (base, (e₀, uIn))))` returns the value of `T.leafSweepStep` given
in the statement. -/
theorem swGraftU_run (m : Macro) (ev : List WiringEvent) (tl : List StrandStart × (List Expr × List NestingEntry))
    (k : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (U V : SlideSide) (vIn : ℕ) (vx vy : MacroVertex)
    (s : Bool) (base e₀ uIn : ℕ) (hf : f.shore = s) :
    (swGraftU (ofTable T)).run (((m, (ev, tl)), (k, (f :: rest, (U, (V, (vIn, (vx, vy))))))), (s, (base, (e₀, uIn)))) =
      T.leafSweepStep (true, (s, (base, (e₀, uIn)))) ((m, (ev, tl)), (k, (f :: rest, (U, (V, (vIn, (vx, vy))))))) := by
  simp only [ReplayTable.leafSweepStep, hf, ↓reduceIte]
  simp only [swGraftU, Program.fanout_run, graftAfterProgram_run, appP_run, slideEventsProgram_run, evCtxProgram_run, evCtx_len,
    mkSideProgram_run, consP_run, addP_run, natProgram_run, dropP_run, getDP_run, swSlot_run, sdNP_run, sdLP_run, sdY1Program_run,
    sdY2Program_run, sdOthersProgram_run, leafHostInProgram_run, leafHostOutProgram_run, swM_run, swEv_run, swTl_run, swK_run, swFs_run,
    swU_run, swV_run, swVIn_run, swVx_run, swVy_run, swS_run, swB_run, swUIn_run, List.getD_cons_zero, List.drop_one,
    List.tail_cons, SlideSide.toGraft, GraftSide.toSlide]

/-- Running the program `leafSweepStepProgram (ofTable T)` on `(st, c)` returns `T.leafSweepStep c st`. -/
theorem leafSweepStepProgram_run (st : SweepSt) (c : LeafSweepCtx) :
    (leafSweepStepProgram (ofTable T)).run (st, c) = T.leafSweepStep c st := by
  obtain ⟨⟨m, ev, tl⟩, k, fs, U, V, vIn, vx, vy⟩ := st
  obtain ⟨b, s, base, e₀, uIn⟩ := c
  rcases fs with _ | ⟨f, rest⟩
  · cases b <;> simp [leafSweepStepProgram, leafTStepProgram, leaf2StepProgram, ReplayTable.leafSweepStep]
  · by_cases hf : f.shore = s
    · have hc : (if f.shore = true then s else !s) = true := by
        subst hf
        cases f.shore <;> rfl
      cases b
      · have h₁ : (leafSweepStepProgram (ofTable T)).run (((m, (ev, tl)), (k, (f :: rest, (U, (V, (vIn, (vx, vy))))))),
            (false, (s, (base, (e₀, uIn))))) = (sweepStepProgram (ofTable T)).run
              (((m, (ev, tl)), (k, (f :: rest, (U, (V, (vIn, (vx, vy))))))), (s, (base, (e₀, uIn)))) := by
          simp only [leafSweepStepProgram, leaf2StepProgram, sweepStepProgram, ifProgram_run, Program.comp_run, Program.fanout_run,
            projectFirst_run, projectSecond_run, isNilProgram_run, swFs_run, getDP_run, natProgram_run, leafShoreProgram_run, swS_run,
            notP_run, List.getD_cons_zero, hc, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [h₁, sweepStepProgram_run]
        simp only [ReplayTable.sweepStep, ReplayTable.leafSweepStep, hf, ↓reduceIte, Bool.false_eq_true]
      · simp only [leafSweepStepProgram, leafTStepProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
          projectSecond_run, isNilProgram_run, swFs_run, getDP_run, natProgram_run, leafShoreProgram_run, swS_run, notP_run,
          List.getD_cons_zero, hc, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact swGraftU_run T m ev tl k f rest U V vIn vx vy s base e₀ uIn hf
    · have hc : (if f.shore = true then s else !s) = false := by
        cases hs : f.shore <;> cases s <;> simp_all
      cases b <;>
      · simp only [leafSweepStepProgram, leafTStepProgram, leaf2StepProgram, ifProgram_run, Program.comp_run, Program.fanout_run,
          projectFirst_run, projectSecond_run, isNilProgram_run, swFs_run, getDP_run, natProgram_run, leafShoreProgram_run, swS_run,
          notP_run, List.getD_cons_zero, hc, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact swGraftV_run T m ev tl k f rest U V vIn vx vy s base e₀ uIn _ hf

end Step

end SymPlGH.Record.Direct.CoreProg
