module

public import SymPlGH.Even.Direct.Core.CoreChainOps

/-!
# The writers of the clearing on a drawing, as programs

Lemmas 14.7 and 14.8, Theorem 14.10 and Lemma 14.23: the steps of the clearing
of a white bigon rewrite the drawing by a few writers, each a program here on the tuple of its arguments: a COPY
node read from another leg (`permCopyProgram`, `ReplayTable.permCopy`), a strip on the empty word inserted at a leg
(`insertStripProgram`, `ReplayTable.insertStrip`), the bundling of a chain (`bundleChainStepProgram`,
`ReplayTable.bundleChainStep`), the clearing of a stem through a COPY node (`clearStepProgram`, `clearOptProgram`,
`ReplayTable.clearStep`, `ReplayTable.clearOpt`) and the pass of a corner over a host path with the renaming of its old
ribbons in the slots of a step from a given slot (`passStepJP`, `passOptJP`, `ReplayTable.passStep`,
`ReplayTable.passOpt`; from the slot `3`: `passStepP`, `passOptProgram`). Every program computes its writer on every input
(`*_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run tableAddr tableAddrProgram tableAddrProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run addP addP_run subP subP_run appP appP_run
  singleProgram singleProgram_run consP consP_run notP notP_run optCaseE optCaseE_run)
open SymPlGH.Record.Direct.ReplayTable (leafOld pathInternal leafCrossings pathCrossings revChain)

section Ctx

variable {I : Type} {eI : BitEncoding I}

/-- **The replacement of a region of a drawing** (`Macro.replaceRegion`). -/
def replaceProgram (m : Program I Macro eI MB) (R R' : Program I (List MacroVertex) eI VsB) (Is : Program I (List ℕ) eI nsB)
    (fresh : Program I (List (ℕ × ℕ)) eI ribB) : Program I Macro eI MB :=
  replaceRegionProgram.comp (m.fanout (R.fanout (R'.fanout (Is.fanout fresh))))

/-- Running the program `replaceProgram m R R' Is fresh` on `i` returns `(m.run i).replaceRegion (R.run i)
(R'.run i) (Is.run i) (fresh.run i)`. -/
@[simp] theorem replaceProgram_run (m : Program I Macro eI MB) (R R' : Program I (List MacroVertex) eI VsB)
    (Is : Program I (List ℕ) eI nsB) (fresh : Program I (List (ℕ × ℕ)) eI ribB) (i : I) :
    (replaceProgram m R R' Is fresh).run i = (m.run i).replaceRegion (R.run i) (R'.run i) (Is.run i) (fresh.run i) := by
  simp [replaceProgram]

/-- The test that a list is empty. -/
def isNilProgram {A : Type} {eA : BitEncoding A} (l : Program I (List A) eI (listBitEncoding eA)) : Program I Bool eI BB :=
  eqP (lengthProgram l) (natProgram 0)

/-- Running the program `isNilProgram l` on `i` returns `decide (l.run i = [])`. -/
@[simp] theorem isNilProgram_run {A : Type} {eA : BitEncoding A} (l : Program I (List A) eI (listBitEncoding eA)) (i : I) :
    (isNilProgram l).run i = decide (l.run i = []) := by
  simp [isNilProgram]

end Ctx

/-! ## A COPY node read from another leg -/

/-- The input of `permCopy`: the drawing and the old and new legs. -/
abbrev PermIn := Macro × (List ℕ × List ℕ)

/-- The encoding of the input of `permCopy`. -/
abbrev permInB : BitEncoding PermIn := prodBitEncoding MB (prodBitEncoding nsB nsB)

/-- **A COPY node read from another leg** (`ReplayTable.permCopy`). -/
def permCopyProgram (C : CoreLabels) : Program PermIn Macro permInB MB :=
  let m : Program PermIn Macro permInB MB := projectFirst MB _
  let l : Program PermIn (List ℕ) permInB nsB := (projectFirst nsB nsB).comp (projectSecond MB _)
  let l' : Program PermIn (List ℕ) permInB nsB := (projectSecond nsB nsB).comp (projectSecond MB _)
  replaceProgram m (singleProgram (copyNodeProgram C l)) (singleProgram (copyNodeProgram C l')) (constant _ _ []) (constant _ _ [])

/-- Running the program `permCopyProgram (ofTable T)` on `(m, (l, l'))` returns `T.permCopy m l l'`. -/
theorem permCopyProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (l l' : List ℕ) :
    (permCopyProgram (ofTable T)).run (m, (l, l')) = T.permCopy m l l' := by
  simp [permCopyProgram, copyNodeProgram_run, ReplayTable.permCopy]

/-! ## A strip on the empty word -/

/-- The input of `insertStrip`: the drawing, the shore, the old and new legs, the two wires, the empty word and the
other legs. -/
abbrev InsIn := Macro × (Bool × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × List ℕ))))))

/-- The encoding of the input of `insertStrip`. -/
abbrev insInB : BitEncoding InsIn :=
  prodBitEncoding MB (prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB
    (prodBitEncoding NB (prodBitEncoding NB nsB))))))

/-- **A strip on the empty word inserted at a leg of a COPY node** (`ReplayTable.insertStrip`). -/
def insertStripProgram (C : CoreLabels) : Program InsIn Macro insInB MB :=
  let m : Program InsIn Macro insInB MB := projectFirst MB _
  let p1 := projectSecond MB (prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB
    (prodBitEncoding NB (prodBitEncoding NB nsB))))))
  let s : Program InsIn Bool insInB BB := (projectFirst BB _).comp p1
  let p2 := (projectSecond BB _).comp p1
  let ra : Program InsIn ℕ insInB NB := (projectFirst NB _).comp p2
  let p3 := (projectSecond NB _).comp p2
  let ra' : Program InsIn ℕ insInB NB := (projectFirst NB _).comp p3
  let p4 := (projectSecond NB _).comp p3
  let y : Program InsIn ℕ insInB NB := (projectFirst NB _).comp p4
  let p5 := (projectSecond NB _).comp p4
  let y' : Program InsIn ℕ insInB NB := (projectFirst NB _).comp p5
  let p6 := (projectSecond NB _).comp p5
  let e₀ : Program InsIn ℕ insInB NB := (projectFirst NB nsB).comp p6
  let others : Program InsIn (List ℕ) insInB nsB := (projectSecond NB nsB).comp p6
  replaceProgram m (singleProgram (copyNodeProgram C (consP ra others)))
    (consP (copyNodeProgram C (consP ra' others)) (consP (bundleNodeProgram e₀ e₀ y' (constant _ _ []))
      (consP (stripAtProgram C s ra y y' ra') (singleProgram (unbundleNodeProgram e₀ e₀ y idRenP (constant _ _ []))))))
    (constant _ _ []) (consP (ra'.fanout (addressProgram m ra)) (consP (y.fanout e₀) (singleProgram (y'.fanout e₀))))

/-- Running the program `insertStripProgram (ofTable T)` on `(m, (s, (ra, (ra', (y, (y', (e₀,
others)))))))` returns `T.insertStrip m s ra ra' y y' e₀ others`. -/
theorem insertStripProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (s : Bool)
    (ra ra' y y' e₀ : ℕ) (others : List ℕ) :
    (insertStripProgram (ofTable T)).run (m, (s, (ra, (ra', (y, (y', (e₀, others))))))) =
      T.insertStrip m s ra ra' y y' e₀ others := by
  simp only [insertStripProgram, replaceProgram_run, singleProgram_run, consP_run, copyNodeProgram_run, bundleNodeProgram_run, stripAtProgram_run,
    unbundleNodeProgram_run, idRenP_run, addressProgram_run, constant_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run]
  rfl

/-! ## The bundling of a chain -/

/-- The input of `bundleChainStep`: the drawing, the shore, the root, the chain, the two bundles and the empty word. -/
abbrev BunIn := Macro × (Bool × (ℕ × (List StripLink × (ℕ × (ℕ × ℕ)))))

/-- The encoding of the input of `bundleChainStep`. -/
abbrev bunInB : BitEncoding BunIn :=
  prodBitEncoding MB (prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding linksB (prodBitEncoding NB
    (prodBitEncoding NB NB)))))

/-- **The bundling of a chain** (`ReplayTable.bundleChainStep`). -/
def bundleChainStepProgram (C : CoreLabels) : Program BunIn Macro bunInB MB :=
  let m : Program BunIn Macro bunInB MB := projectFirst MB _
  let p1 := projectSecond MB (prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding linksB (prodBitEncoding NB
    (prodBitEncoding NB NB)))))
  let s : Program BunIn Bool bunInB BB := (projectFirst BB _).comp p1
  let p2 := (projectSecond BB _).comp p1
  let root : Program BunIn ℕ bunInB NB := (projectFirst NB _).comp p2
  let p3 := (projectSecond NB _).comp p2
  let links : Program BunIn (List StripLink) bunInB linksB := (projectFirst linksB _).comp p3
  let p4 := (projectSecond linksB _).comp p3
  let B : Program BunIn ℕ bunInB NB := (projectFirst NB _).comp p4
  let p5 := (projectSecond NB _).comp p4
  let B' : Program BunIn ℕ bunInB NB := (projectFirst NB NB).comp p5
  let e₀ : Program BunIn ℕ bunInB NB := (projectSecond NB NB).comp p5
  let ξ := chainCrossProgram links
  let w := crossAtProgram m ξ
  replaceProgram (withCrossProgram m ξ) (linkNodesAtProgram C s root links)
    (consP (bundleNodeProgram e₀ w B' ξ) (consP (stripAtProgram C s root B B' (linkEndProgram root links))
      (singleProgram (unbundleNodeProgram e₀ w B (chainPartnerProgram links) ξ))))
    ((dropLastFramedList NB).comp (dropP (natProgram 1) (linkLegsProgram.comp (root.fanout links))))
    (consP (B.fanout w) (singleProgram (B'.fanout w)))

/-- Running the program `bundleChainStepProgram (ofTable T)` on `(m, (s, (root, (links, (B, (B', e₀))))))`
returns `T.bundleChainStep m s root links B B' e₀`. -/
theorem bundleChainStepProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (s : Bool) (root : ℕ)
    (links : List StripLink) (B B' e₀ : ℕ) :
    (bundleChainStepProgram (ofTable T)).run (m, (s, (root, (links, (B, (B', e₀)))))) =
      T.bundleChainStep m s root links B B' e₀ := by
  simp only [bundleChainStepProgram, replaceProgram_run, singleProgram_run, consP_run, bundleNodeProgram_run, stripAtProgram_run,
    unbundleNodeProgram_run, chainPartnerProgram_run, linkNodesAtProgram_run, linkEndProgram_run, withCrossProgram_run, crossAtProgram_run,
    chainCrossProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, dropLastFramedList_run,
    dropP_run, natProgram_run, linkLegsProgram_run, List.drop_one, ReplayTable.bundleChainStep]

/-! ## The clearing of a stem -/

/-- The input of `clearStep` and `clearOpt`: the drawing, the shore, the root, the chain, the clearing chain, the two
bundles and the empty word. -/
abbrev ClrIn := Macro × (Bool × (ℕ × (List StripLink × (List (ℕ × ℕ × ℕ) × (ℕ × (ℕ × ℕ))))))

/-- The encoding of the input of `clearStep`. -/
abbrev clrInB : BitEncoding ClrIn :=
  prodBitEncoding MB (prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding linksB (prodBitEncoding tripsB
    (prodBitEncoding NB (prodBitEncoding NB NB))))))

section Clr

variable {I : Type} {eI : BitEncoding I} (x : Program I ClrIn eI clrInB)

/-- The drawing of a clearing input. -/
def clrM : Program I Macro eI MB := (projectFirst MB _).comp x
/-- The shore of a clearing input. -/
def clrS : Program I Bool eI BB := (projectFirst BB _).comp ((projectSecond MB _).comp x)
/-- The root of a clearing input. -/
def clrRoot : Program I ℕ eI NB := (projectFirst NB _).comp ((projectSecond BB _).comp ((projectSecond MB _).comp x))
/-- The rest of a clearing input after the root. -/
def clrRest : Program I (List StripLink × (List (ℕ × ℕ × ℕ) × (ℕ × (ℕ × ℕ)))) eI
    (prodBitEncoding linksB (prodBitEncoding tripsB (prodBitEncoding NB (prodBitEncoding NB NB)))) :=
  (projectSecond NB _).comp ((projectSecond BB _).comp ((projectSecond MB _).comp x))
/-- The chain of a clearing input. -/
def clrLinks : Program I (List StripLink) eI linksB := (projectFirst linksB _).comp (clrRest x)
/-- The clearing chain of a clearing input. -/
def clrTs : Program I (List (ℕ × ℕ × ℕ)) eI tripsB := (projectFirst tripsB _).comp ((projectSecond linksB _).comp
  (clrRest x))
/-- The first bundle of a clearing input. -/
def clrB : Program I ℕ eI NB := (projectFirst NB _).comp ((projectSecond tripsB _).comp ((projectSecond linksB _).comp
  (clrRest x)))
/-- The second bundle of a clearing input. -/
def clrB' : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond tripsB _).comp
  ((projectSecond linksB _).comp (clrRest x))))
/-- The empty word of a clearing input. -/
def clrE : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond tripsB _).comp
  ((projectSecond linksB _).comp (clrRest x))))

/-- Running the program `clrM x` on `i` returns `(x.run i).1`. -/
@[simp] theorem clrM_run (i : I) : (clrM x).run i = (x.run i).1 := rfl
/-- Running the program `clrS x` on `i` returns `(x.run i).2.1`. -/
@[simp] theorem clrS_run (i : I) : (clrS x).run i = (x.run i).2.1 := rfl
/-- Running the program `clrRoot x` on `i` returns `(x.run i).2.2.1`. -/
@[simp] theorem clrRoot_run (i : I) : (clrRoot x).run i = (x.run i).2.2.1 := rfl
/-- Running the program `clrLinks x` on `i` returns `(x.run i).2.2.2.1`. -/
@[simp] theorem clrLinks_run (i : I) : (clrLinks x).run i = (x.run i).2.2.2.1 := rfl
/-- Running the program `clrTs x` on `i` returns `(x.run i).2.2.2.2.1`. -/
@[simp] theorem clrTs_run (i : I) : (clrTs x).run i = (x.run i).2.2.2.2.1 := rfl
/-- Running the program `clrB x` on `i` returns `(x.run i).2.2.2.2.2.1`. -/
@[simp] theorem clrB_run (i : I) : (clrB x).run i = (x.run i).2.2.2.2.2.1 := rfl
/-- Running the program `clrB' x` on `i` returns `(x.run i).2.2.2.2.2.2.1`. -/
@[simp] theorem clrB'_run (i : I) : (clrB' x).run i = (x.run i).2.2.2.2.2.2.1 := rfl
/-- Running the program `clrE x` on `i` returns `(x.run i).2.2.2.2.2.2.2`. -/
@[simp] theorem clrE_run (i : I) : (clrE x).run i = (x.run i).2.2.2.2.2.2.2 := rfl

end Clr

/-- **The clearing of a stem through a COPY node** (`ReplayTable.clearStep`): the chain bundled, then the bundled
strip moved onto the other legs along the clearing chain. -/
def clearStepProgram (C : CoreLabels) : Program ClrIn Macro clrInB MB :=
  let x : Program ClrIn ClrIn clrInB clrInB := Program.identity _
  let bun : Program ClrIn Macro clrInB MB := (bundleChainStepProgram C).comp ((clrM x).fanout ((clrS x).fanout
    ((clrRoot x).fanout ((clrLinks x).fanout ((clrB x).fanout ((clrB' x).fanout (clrE x)))))))
  let m₁ : Program (Macro × ClrIn) Macro (prodBitEncoding MB clrInB) MB := projectFirst MB clrInB
  let y : Program (Macro × ClrIn) ClrIn (prodBitEncoding MB clrInB) clrInB := projectSecond MB clrInB
  let root := clrRoot y
  let links := clrLinks y
  let ts := clrTs y
  let B := clrB y
  let stage := replaceProgram m₁
    (consP (copyNodeProgram C (consP root (chainOldsProgram ts)))
      (singleProgram (stripAtProgram C (clrS y) root B (chainOutProgram B ts) (linkEndProgram root links))))
    (consP (copyNodeProgram C (consP (linkEndProgram root links) (chainNewsProgram ts))) (stripChainProgram C (clrS y) B ts))
    (singleProgram root) (moveStripFreshProgram m₁ root B ts)
  stage.comp (bun.fanout x)

/-- Running the program `clearStepProgram (ofTable T)` on `(m, (s, (root, (links, (ts, (B, (B', e₀)))))))`
returns `T.clearStep m s root links ts B B' e₀`. -/
theorem clearStepProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (s : Bool) (root : ℕ)
    (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) :
    (clearStepProgram (ofTable T)).run (m, (s, (root, (links, (ts, (B, (B', e₀))))))) =
      T.clearStep m s root links ts B B' e₀ := by
  simp only [clearStepProgram, Program.comp_run, Program.fanout_run, Program.identity_run, clrM_run, clrS_run, clrRoot_run,
    clrLinks_run, clrTs_run, clrB_run, clrB'_run, clrE_run, bundleChainStepProgram_run, replaceProgram_run, consP_run,
    singleProgram_run, copyNodeProgram_run, stripAtProgram_run, chainOutProgram_run, linkEndProgram_run, chainOldsProgram_run, chainNewsProgram_run,
    stripChainProgram_run, moveStripFreshProgram_run, projectFirst_run, projectSecond_run, ReplayTable.clearStep]

/-- **The clearing of a stem if it carries strips** (`ReplayTable.clearOpt`): the COPY node read in the reversed
order of its other legs, the clearing along the reversed chain, and the COPY node read back in the order of the new
legs. -/
def clearOptProgram (C : CoreLabels) : Program ClrIn Macro clrInB MB :=
  let x : Program ClrIn ClrIn clrInB clrInB := Program.identity _
  let root := clrRoot x
  let links := clrLinks x
  let ts := clrTs x
  let olds := chainOldsProgram ts
  let news := chainNewsProgram ts
  let lend := linkEndProgram root links
  let m₁ := (permCopyProgram C).comp ((clrM x).fanout ((consP root olds).fanout (consP root (revProgram olds))))
  let m₂ := (clearStepProgram C).comp (m₁.fanout ((clrS x).fanout (root.fanout (links.fanout ((revChainProgram ts).fanout
    ((clrB x).fanout ((clrB' x).fanout (clrE x))))))))
  ifProgram (isNilProgram links) (clrM x) ((permCopyProgram C).comp (m₂.fanout ((consP lend (revProgram news)).fanout (consP lend news))))

/-- Running the program `clearOptProgram (ofTable T)` on `(m, (s, (root, (links, (ts, (B, (B', e₀)))))))`
returns `T.clearOpt m s root links ts B B' e₀`. -/
theorem clearOptProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (s : Bool) (root : ℕ)
    (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) :
    (clearOptProgram (ofTable T)).run (m, (s, (root, (links, (ts, (B, (B', e₀))))))) =
      T.clearOpt m s root links ts B B' e₀ := by
  by_cases h : links = []
  · simp [clearOptProgram, ReplayTable.clearOpt, h]
  · simp only [clearOptProgram, ifProgram_run, isNilProgram_run, Program.comp_run, Program.fanout_run, Program.identity_run, clrM_run,
      clrS_run, clrRoot_run, clrLinks_run, clrTs_run, clrB_run, clrB'_run, clrE_run, permCopyProgram_run, clearStepProgram_run,
      consP_run, revProgram_run, chainOldsProgram_run, chainNewsProgram_run, linkEndProgram_run, revChainProgram_run, ReplayTable.clearOpt, h,
      decide_false, Bool.false_eq_true, ↓reduceIte]

/-! ## The pass of a corner -/

/-- The input of `passStep`: the drawing, the shore, the base and step of the renaming of the old ribbons, the host
path, the corner leg, the two host ribbons read, the host ribbon written, the new leg, the two bundles and the empty
word. -/
abbrev PassIn := Macro × (Bool × ((ℕ × ℕ) × (List FringeLeaf × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))))))

/-- The encoding of the input of `passStep`. -/
abbrev passInB : BitEncoding PassIn :=
  prodBitEncoding MB (prodBitEncoding BB (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding fLsB
    (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB
      (prodBitEncoding NB (prodBitEncoding NB NB))))))))))

section Pass

variable {I : Type} {eI : BitEncoding I} (x : Program I PassIn eI passInB)

/-- The drawing of a pass input. -/
def psM : Program I Macro eI MB := (projectFirst MB _).comp x
/-- The tail of a pass input after the drawing. -/
def psT1 := (projectSecond MB _).comp x
/-- The shore of a pass input. -/
def psS : Program I Bool eI BB := (projectFirst BB _).comp (psT1 x)
/-- The tail of a pass input after the shore. -/
def psT2 := (projectSecond BB _).comp (psT1 x)
/-- The base of the renaming of a pass input. -/
def psB : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectFirst (prodBitEncoding NB NB) _).comp (psT2 x))
/-- The step of the renaming of a pass input. -/
def psK : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectFirst (prodBitEncoding NB NB) _).comp (psT2 x))
/-- The tail of a pass input after the renaming. -/
def psT3 := (projectSecond (prodBitEncoding NB NB) _).comp (psT2 x)
/-- The host path of a pass input. -/
def psFs : Program I (List FringeLeaf) eI fLsB := (projectFirst fLsB _).comp (psT3 x)
/-- The tail of a pass input after the host path. -/
def psT4 := (projectSecond fLsB _).comp (psT3 x)
/-- The corner leg of a pass input. -/
def psL : Program I ℕ eI NB := (projectFirst NB _).comp (psT4 x)
/-- The tail of a pass input after the corner leg. -/
def psT5 := (projectSecond NB _).comp (psT4 x)
/-- The host ribbon read by the corner. -/
def psA : Program I ℕ eI NB := (projectFirst NB _).comp (psT5 x)
/-- The tail after the host ribbon read by the corner. -/
def psT6 := (projectSecond NB _).comp (psT5 x)
/-- The host ribbon read after the path. -/
def psBb : Program I ℕ eI NB := (projectFirst NB _).comp (psT6 x)
/-- The tail after the host ribbon read after the path. -/
def psT7 := (projectSecond NB _).comp (psT6 x)
/-- The host ribbon written by the corner. -/
def psH : Program I ℕ eI NB := (projectFirst NB _).comp (psT7 x)
/-- The tail after the host ribbon written by the corner. -/
def psT8 := (projectSecond NB _).comp (psT7 x)
/-- The new leg. -/
def psG : Program I ℕ eI NB := (projectFirst NB _).comp (psT8 x)
/-- The tail after the new leg. -/
def psT9 := (projectSecond NB _).comp (psT8 x)
/-- The first bundle. -/
def psB1 : Program I ℕ eI NB := (projectFirst NB _).comp (psT9 x)
/-- The second bundle. -/
def psB2 : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (psT9 x))
/-- The empty word. -/
def psE : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (psT9 x))

/-- Running the program `psM x` on `i` returns `(x.run i).1`. -/
@[simp] theorem psM_run (i : I) : (psM x).run i = (x.run i).1 := rfl
/-- Running the program `psS x` on `i` returns `(x.run i).2.1`. -/
@[simp] theorem psS_run (i : I) : (psS x).run i = (x.run i).2.1 := rfl
/-- Running the program `psB x` on `i` returns `(x.run i).2.2.1.1`. -/
@[simp] theorem psB_run (i : I) : (psB x).run i = (x.run i).2.2.1.1 := rfl
/-- Running the program `psK x` on `i` returns `(x.run i).2.2.1.2`. -/
@[simp] theorem psK_run (i : I) : (psK x).run i = (x.run i).2.2.1.2 := rfl
/-- Running the program `psFs x` on `i` returns `(x.run i).2.2.2.1`. -/
@[simp] theorem psFs_run (i : I) : (psFs x).run i = (x.run i).2.2.2.1 := rfl
/-- Running the program `psL x` on `i` returns `(x.run i).2.2.2.2.1`. -/
@[simp] theorem psL_run (i : I) : (psL x).run i = (x.run i).2.2.2.2.1 := rfl
/-- Running the program `psA x` on `i` returns `(x.run i).2.2.2.2.2.1`. -/
@[simp] theorem psA_run (i : I) : (psA x).run i = (x.run i).2.2.2.2.2.1 := rfl
/-- Running the program `psBb x` on `i` returns `(x.run i).2.2.2.2.2.2.1`. -/
@[simp] theorem psBb_run (i : I) : (psBb x).run i = (x.run i).2.2.2.2.2.2.1 := rfl
/-- Running the program `psH x` on `i` returns `(x.run i).2.2.2.2.2.2.2.1`. -/
@[simp] theorem psH_run (i : I) : (psH x).run i = (x.run i).2.2.2.2.2.2.2.1 := rfl
/-- Running the program `psG x` on `i` returns `(x.run i).2.2.2.2.2.2.2.2.1`. -/
@[simp] theorem psG_run (i : I) : (psG x).run i = (x.run i).2.2.2.2.2.2.2.2.1 := rfl
/-- Running the program `psB1 x` on `i` returns `(x.run i).2.2.2.2.2.2.2.2.2.1`. -/
@[simp] theorem psB1_run (i : I) : (psB1 x).run i = (x.run i).2.2.2.2.2.2.2.2.2.1 := rfl
/-- Running the program `psB2 x` on `i` returns `(x.run i).2.2.2.2.2.2.2.2.2.2.1`. -/
@[simp] theorem psB2_run (i : I) : (psB2 x).run i = (x.run i).2.2.2.2.2.2.2.2.2.2.1 := rfl
/-- Running the program `psE x` on `i` returns `(x.run i).2.2.2.2.2.2.2.2.2.2.2`. -/
@[simp] theorem psE_run (i : I) : (psE x).run i = (x.run i).2.2.2.2.2.2.2.2.2.2.2 := rfl

/-- The renaming of the old ribbons of the passed leaves in the slots of the step from `j₀` (`passName b kk j₀`). -/
def psSigmaJ (j₀ : ℕ) : RenProgram I eI := passNameProgram (psB x) (psK x) (natProgram j₀) (pathOldProgram (psFs x))

/-- Running the program `psSigmaJ x j₀` on `(e, i)` returns the value of `passName` given in the
statement. -/
@[simp] theorem psSigmaJ_run (j₀ e : ℕ) (i : I) :
    (psSigmaJ x j₀).run (e, i) =
      passName (x.run i).2.2.1.1 (x.run i).2.2.1.2 j₀ ((x.run i).2.2.2.1.flatMap leafOld) e := by
  simp [psSigmaJ]

/-- The renaming of the old ribbons of the passed leaves (`passName b kk 3`). -/
def psSigma : RenProgram I eI := psSigmaJ x 3

/-- Running the program `psSigma x` on `(e, i)` returns the value of `passName` given in the
statement. -/
@[simp] theorem psSigma_run (e : ℕ) (i : I) :
    (psSigma x).run (e, i) = passName (x.run i).2.2.1.1 (x.run i).2.2.1.2 3 ((x.run i).2.2.2.1.flatMap leafOld) e :=
  psSigmaJ_run x 3 e i

end Pass

/-- **The pass of a corner over a host path** (`ReplayTable.passStep`), the old ribbons of the passed leaves renamed
in the slots of a step from `j₀`. -/
def passStepJP (C : CoreLabels) (j₀ : ℕ) : Program PassIn Macro passInB MB :=
  let x : Program PassIn PassIn passInB passInB := Program.identity _
  let m₁ : Program PassIn Macro passInB MB := withCrossProgram (psM x) (pathCrossingsProgram (psFs x))
  let w₀ : Program PassIn ℕ passInB NB := crossAtProgram (psM x) (pathCrossingsProgram (psFs x))
  let m : Program ((Macro × ℕ) × PassIn) Macro (prodBitEncoding (prodBitEncoding MB NB) passInB) MB :=
    (projectFirst MB NB).comp (projectFirst _ passInB)
  let w : Program ((Macro × ℕ) × PassIn) ℕ (prodBitEncoding (prodBitEncoding MB NB) passInB) NB :=
    (projectSecond MB NB).comp (projectFirst _ passInB)
  let y : Program ((Macro × ℕ) × PassIn) PassIn (prodBitEncoding (prodBitEncoding MB NB) passInB) passInB :=
    projectSecond _ passInB
  let s := psS y
  let fs := psFs y
  let σ := psSigmaJ y j₀
  let ξ := pathCrossingsProgram fs
  let Is := consP (psH y) (pathInternalProgram fs)
  let moved := shiftPathProgram (psA y) (psH y) (mapWithProgram fs (renameLeafProgram (liftRenP σ) (entProgram fLB)))
  let R' := appP (consP (bundleNodeProgram (psE y) w (psB2 y) ξ) (consP (stripAtProgram C s (psL y) (psB1 y) (psB2 y) (psG y))
    (singleProgram (unbundleNodeProgram (psE y) w (psB1 y) σ ξ))))
    (appP (pathNodesProgram C moved) (singleProgram (cornerAtShoreProgram C s (psG y) (psH y) (psBb y))))
  let stage := replaceProgram m (consP (cornerAtShoreProgram C s (psL y) (psA y) (psH y)) (pathNodesProgram C fs)) R' Is
    (bundlePassFreshProgram m σ (pathOldProgram fs) (psL y) (psG y) (psB1 y) (psB2 y) w Is)
  stage.comp ((m₁.fanout w₀).fanout x)

/-- Running the program `passStepJP (ofTable T) j₀` on `(m, (s, ((b, kk), (fs, (ℓ, (a, (bb, (h₀, (g,
(B, (B', e₀)))))))))))` returns `T.passStep m s (passName b kk j₀ (fs.flatMap leafOld)) fs ℓ a
bb h₀ g B B' e₀`. -/
theorem passStepJP_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (j₀ : ℕ) (m : Macro) (s : Bool)
    (b kk : ℕ) (fs : List FringeLeaf) (ℓ a bb h₀ g B B' e₀ : ℕ) :
    (passStepJP (ofTable T) j₀).run (m, (s, ((b, kk), (fs, (ℓ, (a, (bb, (h₀, (g, (B, (B', e₀))))))))))) =
      T.passStep m s (passName b kk j₀ (fs.flatMap leafOld)) fs ℓ a bb h₀ g B B' e₀ := by
  simp only [passStepJP, Program.comp_run, Program.fanout_run, Program.identity_run, projectFirst_run,
    projectSecond_run, replaceProgram_run, consP_run, singleProgram_run, appP_run, withCrossProgram_run, crossAtProgram_run,
    pathCrossingsProgram_run, psM_run, psS_run, psFs_run, psL_run, psA_run, psBb_run, psH_run, psG_run, psB1_run, psB2_run,
    psE_run, psSigmaJ_run, cornerAtShoreProgram_run, pathNodesProgram_run, bundleNodeProgram_run, stripAtProgram_run, unbundleNodeProgram_run,
    shiftPathProgram_run, mapWithProgram_run, renameLeafProgram_run, liftRenP_run, entProgram_run, pathInternalProgram_run, bundlePassFreshProgram_run,
    pathOldProgram_run, ReplayTable.passStep, bundlePassNodes]

/-- **The pass of a corner over a host path** with the renaming in the slots of a step from `3` (`passStepJP`). -/
def passStepP (C : CoreLabels) : Program PassIn Macro passInB MB := passStepJP C 3

/-- Running the program `passStepP (ofTable T)` on `(m, (s, ((b, kk), (fs, (ℓ, (a, (bb, (h₀, (g, (B,
(B', e₀)))))))))))` returns `T.passStep m s (passName b kk 3 (fs.flatMap leafOld)) fs ℓ a bb h₀
g B B' e₀`. -/
theorem passStepP_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (s : Bool) (b kk : ℕ)
    (fs : List FringeLeaf) (ℓ a bb h₀ g B B' e₀ : ℕ) :
    (passStepP (ofTable T)).run (m, (s, ((b, kk), (fs, (ℓ, (a, (bb, (h₀, (g, (B, (B', e₀))))))))))) =
      T.passStep m s (passName b kk 3 (fs.flatMap leafOld)) fs ℓ a bb h₀ g B B' e₀ :=
  passStepJP_run T 3 m s b kk fs ℓ a bb h₀ g B B' e₀

/-- **The pass of a corner if the host path is not empty** (`ReplayTable.passOpt`), the renaming in the slots of a
step from `j₀`. -/
def passOptJP (C : CoreLabels) (j₀ : ℕ) : Program PassIn Macro passInB MB :=
  let x : Program PassIn PassIn passInB passInB := Program.identity _
  ifProgram (isNilProgram (psFs x)) (psM x) (passStepJP C j₀)

/-- Running the program `passOptJP (ofTable T) j₀` on `(m, (s, ((b, kk), (fs, (ℓ, (a, (bb, (h₀, (g,
(B, (B', e₀)))))))))))` returns `T.passOpt m s (passName b kk j₀ (fs.flatMap leafOld)) fs ℓ a bb
h₀ g B B' e₀`. -/
theorem passOptJP_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (j₀ : ℕ) (m : Macro) (s : Bool)
    (b kk : ℕ) (fs : List FringeLeaf) (ℓ a bb h₀ g B B' e₀ : ℕ) :
    (passOptJP (ofTable T) j₀).run (m, (s, ((b, kk), (fs, (ℓ, (a, (bb, (h₀, (g, (B, (B', e₀))))))))))) =
      T.passOpt m s (passName b kk j₀ (fs.flatMap leafOld)) fs ℓ a bb h₀ g B B' e₀ := by
  by_cases h : fs = []
  · simp [passOptJP, ReplayTable.passOpt, h]
  · simp only [passOptJP, ifProgram_run, isNilProgram_run, Program.identity_run, psFs_run, psM_run, h, decide_false,
      Bool.false_eq_true, ↓reduceIte, ReplayTable.passOpt]
    exact passStepJP_run T j₀ m s b kk fs ℓ a bb h₀ g B B' e₀

/-- **The pass of a corner if the host path is not empty**, the renaming in the slots of a step from `3`
(`passOptJP`). -/
def passOptProgram (C : CoreLabels) : Program PassIn Macro passInB MB := passOptJP C 3

/-- Running the program `passOptProgram (ofTable T)` on `(m, (s, ((b, kk), (fs, (ℓ, (a, (bb, (h₀, (g, (B,
(B', e₀)))))))))))` returns `T.passOpt m s (passName b kk 3 (fs.flatMap leafOld)) fs ℓ a bb h₀ g
B B' e₀`. -/
theorem passOptProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (s : Bool) (b kk : ℕ)
    (fs : List FringeLeaf) (ℓ a bb h₀ g B B' e₀ : ℕ) :
    (passOptProgram (ofTable T)).run (m, (s, ((b, kk), (fs, (ℓ, (a, (bb, (h₀, (g, (B, (B', e₀))))))))))) =
      T.passOpt m s (passName b kk 3 (fs.flatMap leafOld)) fs ℓ a bb h₀ g B B' e₀ :=
  passOptJP_run T 3 m s b kk fs ℓ a bb h₀ g B B' e₀

end SymPlGH.Record.Direct.CoreProg
