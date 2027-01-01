module

public import SymPlGH.Even.Direct.Core.CoreSweepOps
public import SymPlGH.Even.Direct.Core.CoreEventOps

/-!
# The sweep as a fold

Lemmas 14.9 and 14.23: the sweep of a host interval, its events,
its endpoints and the renaming it makes of the nodes outside the interval are one fold, one step per leaf of the
interval (`ReplayTable.sweepStep`). Its state is the drawing with the events written so far, the step, the rest of the
interval, the two endpoints, the host ribbon read by the endpoint `V` and two tracked nodes (`SweepSt`); its constants
are the shore, the base, the empty word and the host ribbon read by `U` (`SweepCtx`). Folded over as many steps as the
interval has leaves, it computes `sweep`, `sweepEvents`, `sweepEnd` and `sweepTrack` (`sweepStep_foldl`). One step is a
program (`sweepStepProgram`, `sweepStepProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The state of the sweep as a fold: the drawing with the events written so far (a replay state), the step, the rest
of the interval, the two endpoints, the host ribbon read by `V` and two tracked nodes. -/
abbrev SweepSt := MacroState × (ℕ × (List FringeLeaf × (SlideSide × (SlideSide × (ℕ × (MacroVertex × MacroVertex))))))

/-- The constants of the sweep: the shore, the base, the empty word and the host ribbon read by `U`. -/
abbrev SweepCtx := Bool × (ℕ × (ℕ × ℕ))

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **One step of the sweep** on its state: a slide after the corner of `U`, or a pass over the rest of the interval
and a slide before the corner of `V`, with their events and the renamings of the tracked nodes. -/
def sweepStep (c : SweepCtx) (st : SweepSt) : SweepSt :=
  match st.2.2.1 with
  | [] => st
  | f :: rest =>
    let s := c.1
    let base := c.2.1
    let e₀ := c.2.2.1
    let uIn := c.2.2.2
    let m := st.1.1
    let k := st.2.1
    let U := st.2.2.2.1
    let V := st.2.2.2.2.1
    let vIn := st.2.2.2.2.2.1
    if f.shore = s then
      let m' := T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
        (sweepName base k 1) (sweepName base k 2) U.others
      ((T.slideAfterJ m s f U uIn base k e₀, (st.1.2.1 ++ (slideEvents (fun e => (macroWord m e).length) U.y₁
          (sweepName base k 0) ++ slideEvents (fun e => (macroWord m' e).length) (sweepName base k 0)
            (sweepName base k 3)), st.1.2.2)),
        (k + 1, (rest, ({ U with y₁ := sweepName base k 0 }, (V, (vIn,
          (renameNode (Equiv.swap (sweepName base k 1) U.bin) st.2.2.2.2.2.2.1,
            renameNode (Equiv.swap (sweepName base k 1) U.bin) st.2.2.2.2.2.2.2)))))))
    else
      let σ := sweepPassName base k rest
      let m₁ := T.passOpt m (!s) σ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
        (sweepName base k 4) (sweepName base k 5) e₀
      let f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn
      let m₂ := T.slideBeforePlane m₁ (!s) f' V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f'.hostIn vIn uIn V.bin
        V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others
      ((T.slideBeforeJ m₁ s f' V uIn vIn base k e₀, (st.1.2.1 ++ ((if rest = [] then [] else
          passEvents (fun e => (macroWord m e).length) (fun j => sweepName base (k+1) (3 + j)) σ rest
            (sweepName base k 4) (sweepName base k 5)) ++
          slideEvents (fun e => (macroWord m₁ e).length) V.y₂ (sweepName base (k+1) 0) ++
          slideEvents (fun e => (macroWord m₂ e).length) V.y₂ (sweepName base k 0)), st.1.2.2)),
        (k + 2, (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ)), (U, ({ V with y₂ := sweepName base (k+1) 0 },
          (f'.hostIn, (renameNode (Equiv.swap (sweepName base (k+1) 1) V.bout) st.2.2.2.2.2.2.1,
            renameNode (Equiv.swap (sweepName base (k+1) 1) V.bout) st.2.2.2.2.2.2.2)))))))

/-- The sweep over no leaves leaves the drawing unchanged. -/
theorem sweep_nil (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (m : Macro) (U V : SlideSide) (uIn vIn : ℕ),
    T.sweep s base e₀ n k [] m U V uIn vIn = m
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _ => rfl

end ReplayTable

/-- The end of the sweep over no leaves is the two sides and the input. -/
theorem sweepEnd_nil (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (U V : SlideSide) (uOut vIn : ℕ),
    sweepEnd s base n k [] U V uOut vIn = (U, V, vIn)
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _ => rfl

/-- The tracked node of the sweep over no leaves is unchanged. -/
theorem sweepTrack_nil (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (U V : SlideSide) (v : MacroVertex),
    sweepTrack s base n k [] U V v = v
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, _ => rfl

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The fold of the steps of the sweep** computes the sweep, its events, its endpoints and the renaming of the
tracked nodes. -/
theorem sweepStep_foldl (c : SweepCtx) : ∀ (n : ℕ) (m : Macro) (ev : List WiringEvent)
    (tail : List StrandStart × (List Expr × List NestingEntry)) (k : ℕ) (fs : List FringeLeaf) (U V : SlideSide)
    (uOut vIn : ℕ) (vx vy : MacroVertex),
    let st' := (List.replicate n c).foldl (fun st c => T.sweepStep c st)
      ((m, (ev, tail)), (k, (fs, (U, (V, (vIn, (vx, vy)))))))
    st'.1.1 = T.sweep c.1 c.2.1 c.2.2.1 n k fs m U V c.2.2.2 vIn ∧
      st'.1.2.1 = ev ++ T.sweepEvents c.1 c.2.1 c.2.2.1 n k fs m U V c.2.2.2 vIn ∧
      (st'.2.2.2.1, st'.2.2.2.2.1, st'.2.2.2.2.2.1) = sweepEnd c.1 c.2.1 n k fs U V uOut vIn ∧
      st'.2.2.2.2.2.2.1 = sweepTrack c.1 c.2.1 n k fs U V vx ∧
      st'.2.2.2.2.2.2.2 = sweepTrack c.1 c.2.1 n k fs U V vy := by
  intro n
  induction n with
  | zero =>
      intro m ev tail k fs U V uOut vIn vx vy
      simp [ReplayTable.sweep, ReplayTable.sweepEvents, sweepEnd, sweepTrack]
  | succ n ih =>
      intro m ev tail k fs U V uOut vIn vx vy
      rw [List.replicate_succ, List.foldl_cons]
      rcases fs with _ | ⟨f, rest⟩
      · have hst : T.sweepStep c ((m, (ev, tail)), (k, ([], (U, (V, (vIn, (vx, vy))))))) =
            ((m, (ev, tail)), (k, ([], (U, (V, (vIn, (vx, vy))))))) := rfl
        rw [hst]
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih m ev tail k [] U V uOut vIn vx vy
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [h₁, sweep_nil, sweep_nil]
        · rw [h₂, sweepEvents_nil, sweepEvents_nil]
        · rw [h₃, sweepEnd_nil, sweepEnd_nil]
        · rw [h₄, sweepTrack_nil, sweepTrack_nil]
        · rw [h₅, sweepTrack_nil, sweepTrack_nil]
      · by_cases hf : f.shore = c.1
        · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih _ _ tail (k + 1) rest { U with y₁ := sweepName c.2.1 k 0 } V f.hostOut
            vIn _ _
          simp only [sweepStep, hf, ↓reduceIte] at h₁ h₂ h₃ h₄ h₅ ⊢
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [h₁]
            simp only [ReplayTable.sweep, hf, ↓reduceIte]
          · rw [h₂]
            simp only [ReplayTable.sweepEvents, hf, ↓reduceIte, List.append_assoc]
          · rw [h₃]
            simp only [sweepEnd, hf, ↓reduceIte]
          · rw [h₄]
            simp only [sweepTrack, hf, ↓reduceIte]
          · rw [h₅]
            simp only [sweepTrack, hf, ↓reduceIte]
        · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih _ _ tail (k + 2)
            (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName c.2.1 k rest)))) U
            { V with y₂ := sweepName c.2.1 (k+1) 0 } uOut
            (passedLeaf rest f (sweepName c.2.1 k 3) (sweepName c.2.1 k 4) (sweepName c.2.1 k 5) vIn).hostIn _ _
          simp only [sweepStep, hf, ↓reduceIte] at h₁ h₂ h₃ h₄ h₅ ⊢
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [h₁]
            simp only [ReplayTable.sweep, hf, ↓reduceIte]
          · rw [h₂]
            simp only [ReplayTable.sweepEvents, hf, ↓reduceIte, List.append_assoc]
          · rw [h₃]
            simp only [sweepEnd, hf, ↓reduceIte]
          · rw [h₄]
            simp only [sweepTrack, hf, ↓reduceIte]
          · rw [h₅]
            simp only [sweepTrack, hf, ↓reduceIte]

end ReplayTable

namespace CoreProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run
  notP notP_run getDP getDP_run)

/-- The encoding of the state of the sweep. -/
abbrev sweepStB : BitEncoding SweepSt :=
  prodBitEncoding macroStateBits (prodBitEncoding NB (prodBitEncoding fLsB (prodBitEncoding SideB
    (prodBitEncoding SideB (prodBitEncoding NB (prodBitEncoding VB VB))))))

/-- The encoding of the constants of the sweep. -/
abbrev sweepCtxB : BitEncoding SweepCtx := prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding NB NB))

/-- The merge renaming of a swapped pair is the transposition. -/
theorem mergeRename_swap (a b : ℕ) : mergeRename [(a, b), (b, a)] = Equiv.swap a b := by
  funext e
  unfold mergeRename
  rw [Equiv.swap_apply_def]
  by_cases h₁ : b = e
  · subst h₁
    by_cases h : b = a <;> simp [h, eq_comm]
  · by_cases h₂ : a = e
    · subst h₂
      simp [h₁]
    · simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂]

section Ctx

variable {I : Type} {eI : BitEncoding I}

/-- The context of the events read off a drawing (`evCtx`). -/
def evCtxProgram (m : Program I Macro eI MB) (b kk c₀ : Program I ℕ eI NB) : Program I EvCtx eI eCB :=
  ((wordLensProgram.comp (wordsP m)).fanout (ribsProgram m)).fanout (b.fanout (kk.fanout c₀))

/-- Running the program `evCtxProgram m b kk c₀` on `i` returns `evCtx (m.run i) (b.run i) (kk.run i)
(c₀.run i)`. -/
@[simp] theorem evCtxProgram_run (m : Program I Macro eI MB) (b kk c₀ : Program I ℕ eI NB) (i : I) :
    (evCtxProgram m b kk c₀).run i = evCtx (m.run i) (b.run i) (kk.run i) (c₀.run i) := by
  simp [evCtxProgram, evCtx, wordLensProgram_run]

/-- The continuation of a wire onto a new one (`slideEvents`), its lengths read in a context. -/
def slideEventsProgram (ec : Program I EvCtx eI eCB) (y₂ ym : Program I ℕ eI NB) :
    Program I (List WiringEvent) eI (listBitEncoding wiringEventBits) :=
  singleProgram (evP WiringEvent.continuation (consP (ivProgram y₂ (lenP ec y₂)) (singleProgram (ivProgram ym (lenP ec y₂)))))

/-- Running the program `slideEventsProgram ec y₂ ym` on `i` returns `slideEvents (ec.run i).len (y₂.run
i) (ym.run i)`. -/
@[simp] theorem slideEventsProgram_run (ec : Program I EvCtx eI eCB) (y₂ ym : Program I ℕ eI NB) (i : I) :
    (slideEventsProgram ec y₂ ym).run i = slideEvents (ec.run i).len (y₂.run i) (ym.run i) := by
  simp [slideEventsProgram, slideEvents]

/-- The renaming of a node by one transposition. -/
def swapNodeProgram (v : Program I MacroVertex eI VB) (a b : Program I ℕ eI NB) : Program I MacroVertex eI VB :=
  renameNodeProgram.comp (v.fanout (consP (a.fanout b) (singleProgram (b.fanout a))))

/-- Running the program `swapNodeProgram v a b` on `i` returns `renameNode (Equiv.swap (a.run i) (b.run
i)) (v.run i)`. -/
@[simp] theorem swapNodeProgram_run (v : Program I MacroVertex eI VB) (a b : Program I ℕ eI NB) (i : I) :
    (swapNodeProgram v a b).run i = renameNode (Equiv.swap (a.run i) (b.run i)) (v.run i) := by
  simp [swapNodeProgram, mergeRename_swap]

end Ctx

/-- A fringe leaf read off an empty interval. -/
def defaultLeaf : FringeLeaf := ⟨false, 0, 0, 0, [], 0, 0⟩

section Step

variable (C : CoreLabels)

/-- The state of an input of a step of the sweep. -/
def swSt : Program (SweepSt × SweepCtx) SweepSt (prodBitEncoding sweepStB sweepCtxB) sweepStB :=
  projectFirst sweepStB sweepCtxB
/-- The constants of an input of a step of the sweep. -/
def swC : Program (SweepSt × SweepCtx) SweepCtx (prodBitEncoding sweepStB sweepCtxB) sweepCtxB :=
  projectSecond sweepStB sweepCtxB
/-- The replay state of the sweep. -/
def swMS := (projectFirst macroStateBits _).comp swSt
/-- The drawing of the sweep. -/
def swM : Program (SweepSt × SweepCtx) Macro (prodBitEncoding sweepStB sweepCtxB) MB := (projectFirst MB _).comp swMS
/-- The events written so far. -/
def swEv : Program (SweepSt × SweepCtx) (List WiringEvent) (prodBitEncoding sweepStB sweepCtxB)
    (listBitEncoding wiringEventBits) :=
  (projectFirst (listBitEncoding wiringEventBits) _).comp ((projectSecond MB _).comp swMS)
/-- The rest of the replay state after the events. -/
def swTl := (projectSecond (listBitEncoding wiringEventBits) _).comp ((projectSecond MB _).comp swMS)
/-- The tail of the state after the replay state. -/
def swP1 := (projectSecond macroStateBits _).comp swSt
/-- The step. -/
def swK : Program (SweepSt × SweepCtx) ℕ (prodBitEncoding sweepStB sweepCtxB) NB := (projectFirst NB _).comp swP1
/-- The tail after the step. -/
def swP2 := (projectSecond NB _).comp swP1
/-- The rest of the interval. -/
def swFs : Program (SweepSt × SweepCtx) (List FringeLeaf) (prodBitEncoding sweepStB sweepCtxB) fLsB :=
  (projectFirst fLsB _).comp swP2
/-- The tail after the interval. -/
def swP3 := (projectSecond fLsB _).comp swP2
/-- The endpoint `U`. -/
def swU : Program (SweepSt × SweepCtx) SlideSide (prodBitEncoding sweepStB sweepCtxB) SideB :=
  (projectFirst SideB _).comp swP3
/-- The tail after `U`. -/
def swP4 := (projectSecond SideB _).comp swP3
/-- The endpoint `V`. -/
def swV : Program (SweepSt × SweepCtx) SlideSide (prodBitEncoding sweepStB sweepCtxB) SideB :=
  (projectFirst SideB _).comp swP4
/-- The tail after `V`. -/
def swP5 := (projectSecond SideB _).comp swP4
/-- The host ribbon read by `V`. -/
def swVIn : Program (SweepSt × SweepCtx) ℕ (prodBitEncoding sweepStB sweepCtxB) NB := (projectFirst NB _).comp swP5
/-- The two tracked nodes. -/
def swP6 := (projectSecond NB _).comp swP5
/-- The first tracked node. -/
def swVx : Program (SweepSt × SweepCtx) MacroVertex (prodBitEncoding sweepStB sweepCtxB) VB :=
  (projectFirst VB VB).comp swP6
/-- The second tracked node. -/
def swVy : Program (SweepSt × SweepCtx) MacroVertex (prodBitEncoding sweepStB sweepCtxB) VB :=
  (projectSecond VB VB).comp swP6
/-- The shore. -/
def swS : Program (SweepSt × SweepCtx) Bool (prodBitEncoding sweepStB sweepCtxB) BB := (projectFirst BB _).comp swC
/-- The base. -/
def swB : Program (SweepSt × SweepCtx) ℕ (prodBitEncoding sweepStB sweepCtxB) NB :=
  (projectFirst NB _).comp ((projectSecond BB _).comp swC)
/-- The empty word. -/
def swE₀ : Program (SweepSt × SweepCtx) ℕ (prodBitEncoding sweepStB sweepCtxB) NB :=
  (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp swC))
/-- The host ribbon read by `U`. -/
def swUIn : Program (SweepSt × SweepCtx) ℕ (prodBitEncoding sweepStB sweepCtxB) NB :=
  (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp swC))

/-- Running the program `swSt` on `x` returns `x.1`. -/
@[simp] theorem swSt_run (x : SweepSt × SweepCtx) : swSt.run x = x.1 := rfl
/-- Running the program `swM` on `x` returns `x.1.1.1`. -/
@[simp] theorem swM_run (x : SweepSt × SweepCtx) : swM.run x = x.1.1.1 := rfl
/-- Running the program `swEv` on `x` returns `x.1.1.2.1`. -/
@[simp] theorem swEv_run (x : SweepSt × SweepCtx) : swEv.run x = x.1.1.2.1 := rfl
/-- Running the program `swTl` on `x` returns `x.1.1.2.2`. -/
@[simp] theorem swTl_run (x : SweepSt × SweepCtx) : swTl.run x = x.1.1.2.2 := rfl
/-- Running the program `swK` on `x` returns `x.1.2.1`. -/
@[simp] theorem swK_run (x : SweepSt × SweepCtx) : swK.run x = x.1.2.1 := rfl
/-- Running the program `swFs` on `x` returns `x.1.2.2.1`. -/
@[simp] theorem swFs_run (x : SweepSt × SweepCtx) : swFs.run x = x.1.2.2.1 := rfl
/-- Running the program `swU` on `x` returns `x.1.2.2.2.1`. -/
@[simp] theorem swU_run (x : SweepSt × SweepCtx) : swU.run x = x.1.2.2.2.1 := rfl
/-- Running the program `swV` on `x` returns `x.1.2.2.2.2.1`. -/
@[simp] theorem swV_run (x : SweepSt × SweepCtx) : swV.run x = x.1.2.2.2.2.1 := rfl
/-- Running the program `swVIn` on `x` returns `x.1.2.2.2.2.2.1`. -/
@[simp] theorem swVIn_run (x : SweepSt × SweepCtx) : swVIn.run x = x.1.2.2.2.2.2.1 := rfl
/-- Running the program `swVx` on `x` returns `x.1.2.2.2.2.2.2.1`. -/
@[simp] theorem swVx_run (x : SweepSt × SweepCtx) : swVx.run x = x.1.2.2.2.2.2.2.1 := rfl
/-- Running the program `swVy` on `x` returns `x.1.2.2.2.2.2.2.2`. -/
@[simp] theorem swVy_run (x : SweepSt × SweepCtx) : swVy.run x = x.1.2.2.2.2.2.2.2 := rfl
/-- Running the program `swS` on `x` returns `x.2.1`. -/
@[simp] theorem swS_run (x : SweepSt × SweepCtx) : swS.run x = x.2.1 := rfl
/-- Running the program `swB` on `x` returns `x.2.2.1`. -/
@[simp] theorem swB_run (x : SweepSt × SweepCtx) : swB.run x = x.2.2.1 := rfl
/-- Running the program `swE₀` on `x` returns `x.2.2.2.1`. -/
@[simp] theorem swE₀_run (x : SweepSt × SweepCtx) : swE₀.run x = x.2.2.2.1 := rfl
/-- Running the program `swUIn` on `x` returns `x.2.2.2.2`. -/
@[simp] theorem swUIn_run (x : SweepSt × SweepCtx) : swUIn.run x = x.2.2.2.2 := rfl

/-- The slot `j` of the step `k`. -/
def swSlot (k : Program (SweepSt × SweepCtx) ℕ (prodBitEncoding sweepStB sweepCtxB) NB) (j : ℕ) :
    Program (SweepSt × SweepCtx) ℕ (prodBitEncoding sweepStB sweepCtxB) NB :=
  sweepNameProgram swB k (natProgram j)

/-- Running the program `swSlot k j` on `x` returns `sweepName x.2.2.1 (k.run x) j`. -/
@[simp] theorem swSlot_run (k : Program (SweepSt × SweepCtx) ℕ (prodBitEncoding sweepStB sweepCtxB) NB) (j : ℕ)
    (x : SweepSt × SweepCtx) : (swSlot k j).run x = sweepName x.2.2.1 (k.run x) j := by
  simp [swSlot]

/-- The state after a slide after the corner of `U`. -/
def swSlideU : Program (SweepSt × SweepCtx) SweepSt (prodBitEncoding sweepStB sweepCtxB) sweepStB :=
  let f := getDP (natProgram 0) swFs defaultLeaf
  let mA := slideAfterPlaneProgram C swM swS f (sdLP swU) (sdNP swU) (sdRP swU) (sdY1Program swU) (sdY2Program swU) (swSlot swK 0)
    swUIn (leafHostInProgram f) (leafHostOutProgram f) (sdBinProgram swU) (sdBoutProgram swU) (swSlot swK 1) (swSlot swK 2) (sdOthersProgram swU)
  ((slideAfterJP C swM swS f swU swUIn swB swK swE₀).fanout
      ((appP swEv (appP (slideEventsProgram (evCtxProgram swM swB swK (natProgram 0)) (sdY1Program swU) (swSlot swK 0))
        (slideEventsProgram (evCtxProgram mA swB swK (natProgram 0)) (swSlot swK 0) (swSlot swK 3)))).fanout swTl)).fanout
    ((addP swK (natProgram 1)).fanout ((dropP (natProgram 1) swFs).fanout
      ((mkSideProgram (sdNP swU) (sdRP swU) (sdLP swU) (swSlot swK 0) (sdY2Program swU) (sdBinProgram swU) (sdBoutProgram swU)
        (sdOthersProgram swU)).fanout (swV.fanout (swVIn.fanout ((swapNodeProgram swVx (swSlot swK 1) (sdBinProgram swU)).fanout
          (swapNodeProgram swVy (swSlot swK 1) (sdBinProgram swU))))))))

/-- The state after a pass over the rest of the interval and a slide before the corner of `V`. -/
def swPassV : Program (SweepSt × SweepCtx) SweepSt (prodBitEncoding sweepStB sweepCtxB) sweepStB :=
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
  let m₂ := slideBeforePlaneProgram C m₁ (notP swS) f' (sdLP swV) (sdNP swV) (sdRP swV) (sdY1Program swV) (sdY2Program swV)
    (swSlot k₁ 0) (leafHostInProgram f') swVIn swUIn (sdBinProgram swV) (sdBoutProgram swV) (swSlot k₁ 1) (swSlot k₁ 2) (sdOthersProgram swV)
  let evB := appP (appP (ifProgram (isNilProgram rest) (constant _ _ [])
      (passEventsProgram (evCtxProgram swM swB k₁ (natProgram 3)) σ rest (swSlot swK 4) (swSlot swK 5)))
      (slideEventsProgram (evCtxProgram m₁ swB swK (natProgram 0)) (sdY2Program swV) (swSlot k₁ 0)))
    (slideEventsProgram (evCtxProgram m₂ swB swK (natProgram 0)) (sdY2Program swV) (swSlot swK 0))
  ((slideBeforeJP C m₁ swS f' swV swUIn swVIn swB swK swE₀).fanout ((appP swEv evB).fanout swTl)).fanout
    ((addP swK (natProgram 2)).fanout ((shiftPathProgram (leafHostInProgram f) (leafHostOutProgram f)
      (mapWithProgram rest (renameLeafProgram (liftRenP σ) (entProgram fLB)))).fanout (swU.fanout
        ((mkSideProgram (sdNP swV) (sdRP swV) (sdLP swV) (sdY1Program swV) (swSlot k₁ 0) (sdBinProgram swV) (sdBoutProgram swV)
          (sdOthersProgram swV)).fanout ((leafHostInProgram f').fanout ((swapNodeProgram swVx (swSlot k₁ 1) (sdBoutProgram swV)).fanout
            (swapNodeProgram swVy (swSlot k₁ 1) (sdBoutProgram swV))))))))

/-- **One step of the sweep, as a program** (`ReplayTable.sweepStep`). -/
def sweepStepProgram : Program (SweepSt × SweepCtx) SweepSt (prodBitEncoding sweepStB sweepCtxB) sweepStB :=
  let f := getDP (natProgram 0) swFs defaultLeaf
  ifProgram (isNilProgram swFs) swSt (ifProgram (ifProgram (leafShoreProgram f) swS (notP swS)) (swSlideU C) (swPassV C))

/-- Running the program `sweepStepProgram (ofTable T)` on `(st, c)` returns `T.sweepStep c st`. -/
theorem sweepStepProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (st : SweepSt) (c : SweepCtx) :
    (sweepStepProgram (ofTable T)).run (st, c) = T.sweepStep c st := by
  obtain ⟨⟨m, ev, tl⟩, k, fs, U, V, vIn, vx, vy⟩ := st
  obtain ⟨s, base, e₀, uIn⟩ := c
  rcases fs with _ | ⟨f, rest⟩
  · simp [sweepStepProgram, ReplayTable.sweepStep]
  · by_cases hf : f.shore = s
    · subst hf
      have hc : (if f.shore = true then f.shore else !f.shore) = true := by cases f.shore <;> rfl
      simp only [sweepStepProgram, ifProgram_run, isNilProgram_run, swFs_run, getDP_run, natProgram_run, leafShoreProgram_run, swS_run, notP_run,
        List.getD_cons_zero, hc, ↓reduceIte, ReplayTable.sweepStep]
      simp only [swSlideU, Program.fanout_run, slideAfterJP_run, appP_run, slideEventsProgram_run, evCtxProgram_run, evCtx_len,
        slideAfterPlaneProgram_run, mkSideProgram_run, swapNodeProgram_run, addP_run, natProgram_run, dropP_run, getDP_run, swSlot_run,
        sdNP_run, sdRP_run, sdLP_run, sdY1Program_run, sdY2Program_run, sdBinProgram_run, sdBoutProgram_run, sdOthersProgram_run, leafHostInProgram_run,
        leafHostOutProgram_run, swM_run, swEv_run, swTl_run, swK_run, swFs_run, swU_run, swV_run, swVIn_run, swVx_run,
        swVy_run, swS_run, swB_run, swE₀_run, swUIn_run, List.getD_cons_zero, List.drop_one, List.tail_cons]
      rfl
    · have hc : (if f.shore = true then s else !s) = false := by
        cases hs : f.shore <;> cases s <;> simp_all
      simp only [sweepStepProgram, ifProgram_run, isNilProgram_run, swFs_run, getDP_run, natProgram_run, leafShoreProgram_run, swS_run, notP_run,
        List.getD_cons_zero, hc, ↓reduceIte, Bool.false_eq_true, ReplayTable.sweepStep, hf]
      simp only [swPassV, Program.fanout_run, Program.comp_run, slideBeforeJP_run, passOptJP_run, appP_run,
        slideEventsProgram_run, evCtxProgram_run, evCtx_len, evCtx_tmp, slideBeforePlaneProgram_run, mkSideProgram_run, mkLeafProgram_run,
        swapNodeProgram_run, addP_run, natProgram_run, dropP_run, getDP_run, swSlot_run, sdNP_run, sdRP_run, sdLP_run, sdY1Program_run,
        sdY2Program_run, sdBinProgram_run, sdBoutProgram_run, sdOthersProgram_run, leafHostInProgram_run, leafHostOutProgram_run, leafShoreProgram_run,
        leafDecoderProgram_run, leafInputProgram_run, leafLegProgram_run, leafLinksProgram_run, swM_run, swEv_run, swTl_run, swK_run, swFs_run,
        swU_run, swV_run, swVIn_run, swVx_run, swVy_run, swS_run, swB_run, swE₀_run, swUIn_run, ifProgram_run, isNilProgram_run,
        singleProgram_run, constant_run, passEventsProgram_run, passNameProgram_run, pathOldProgram_run, shiftPathProgram_run, mapWithProgram_run,
        renameLeafProgram_run, liftRenP_run, entProgram_run, linkEndProgram_run, notP_run, List.getD_cons_zero, List.drop_one,
        List.tail_cons, passedLeaf, ReplayTable.passLinks, ReplayTable.passIn, sweepPassName, decide_eq_true_eq,
        reduceCtorEq, ↓reduceIte]

end Step

end CoreProg

end SymPlGH.Record.Direct
