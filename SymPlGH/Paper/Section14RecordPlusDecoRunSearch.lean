module

public import SymPlGH.Paper.Section14RecordPlusDecoRunSearchSeeds

/-!
# The search for the starts of the chains of `D⁺` as programs (Section 14.10, Lemma 14.47; Lemma 14.23)

The search of `Section14RecordPlusRunsChainSearch` (`seedWalk`, `Record.startWalk`, `Record.letterWalk`,
`Record.bankWalk`, `Record.normStart`, `Record.startLabel`, `Record.startSeed`) is written as programs over the
context of the search of a record (`Record.srCtx`: the contexts of the step test and of the chains of `D⁺`, and the
context of the chains of the expansion with markers). Every walk is the fold `degWalkP` with the fuel
`Record.startFuel`, the number of residual letters and two: no ribbon is enumerated. The steps of the chains are
written as tuples (`StartStep.code`); the starts and the labels are the values of the definitions themselves
(`startSeedP_run`, `startLabelP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB PB ifProgram ifProgram_run andP andP_run wordNodeCodeProgram
  wordNodeCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run takeP takeP_run idxsProgram idxsProgram_run flatMapWithProgram flatMapWithProgram_run wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run getDP getDP_run isNatProgram isNatProgram_run
  ltP ltP_run notP notP_run addP addP_run subP subP_run optCaseE optCaseE_run optMapProgram optMapProgram_run)

/-! ## Walks with mapped labels -/

section Generic

variable {α σ τ : Type} [DecidableEq α] (N : α → List (α × σ)) (stop : α → Option (List σ)) (g : σ → τ)

/-- **The walk with relabelled steps is the relabelled walk.** -/
theorem degWalk_map : ∀ (fuel : ℕ) (prev cur : α),
    degWalk (fun x => (N x).map fun e => (e.1, g e.2)) (fun x => (stop x).map (List.map g)) fuel prev cur =
      (degWalk N stop fuel prev cur).map (List.map g)
  | 0, _, _ => rfl
  | fuel + 1, prev, cur => by
      simp only [degWalk]
      cases hs : stop cur with
      | some t => simp
      | none =>
          simp only [Option.map_none]
          rw [List.find?_map]
          cases hf : (N cur).find? (fun e => decide (e.1 ≠ prev)) with
          | none =>
              have : List.find? ((fun e => decide (e.1 ≠ prev)) ∘ fun e : α × σ => (e.1, g e.2)) (N cur) = none := by
                rw [← hf]; rfl
              rw [this]; rfl
          | some e =>
              have : List.find? ((fun e => decide (e.1 ≠ prev)) ∘ fun e : α × σ => (e.1, g e.2)) (N cur) = some e := by
                rw [← hf]; rfl
              rw [this]
              simp only [Option.map_some, degWalk_map fuel cur e.1, Option.map_map]
              rfl

theorem findSome?_map_map {β γ δ : Type} (f : β → Option γ) (k : γ → δ) :
    ∀ l : List β, (l.findSome? f).map k = l.findSome? fun a => (f a).map k
  | [] => rfl
  | a :: l => by
      have ih := findSome?_map_map f k l
      cases h : f a with
      | none => simp only [List.findSome?_cons, h, Option.map_none]; exact ih
      | some b => simp only [List.findSome?_cons, h, Option.map_some]

theorem findSome?_filterMap {β γ : Type} (f : β → Option γ) :
    ∀ l : List β, l.findSome? f = ((l.map f).filterMap id).head?
  | [] => rfl
  | a :: l => by
      have ih := findSome?_filterMap f l
      cases h : f a with
      | none => simp only [List.findSome?_cons, List.map_cons, h, List.filterMap_cons, id]; exact ih
      | some b => simp only [List.findSome?_cons, List.map_cons, h, List.filterMap_cons, id, List.head?_cons]

end Generic

/-! ## The context of the search of a record -/

/-- **The context of the search**: the contexts of the step test and of the chains of `D⁺`, and the context of the
chains of the expansion with markers. -/
abbrev SrC := SCtx × (CCtx × CCtx)

/-- The encoding of the context of the search. -/
abbrev SrCB : BitEncoding SrC := prodBitEncoding sCtxB (prodBitEncoding CCtxB CCtxB)

section Ctx

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The context of the search of a record.** -/
def Record.srCtx : SrC :=
  (sctxOf (Record.tws Cat K r) (Record.plusD Cat K r),
    (cctxOf (Record.tws Cat K r) (Record.plusD Cat K r) (Cat.n0 r.program), Record.cctx Cat K r))

end Ctx

/-- The tuple of a chain from a start. -/
def chainCode (w : (ℕ × ℕ) × List StartStep) : (ℕ × ℕ) × List SSC := (w.1, w.2.map StartStep.code)

/-- The parameters of a stopping test: the first stop, the second stop, the node of the ribbon, and whether the
second stop counts. -/
abbrev SPar := (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × Bool))

/-- The encoding of the parameters of a stopping test. -/
abbrev SParB : BitEncoding SPar := prodBitEncoding NNB (prodBitEncoding NNB (prodBitEncoding NB BB))

/-- **The stopping test of parameters `sp`**: at the first stop, and at the second with the traversal of the ribbon
backwards. -/
def parStop (sp : SPar) (v : ℕ × ℕ) : Option (List StartStep) :=
  if v = sp.1 then some [] else if sp.2.2.2 = true ∧ v = sp.2.1 then some [.ribbon sp.2.2.1 0 false] else none

theorem stopAt_par (x : ℕ × ℕ) : stopAt x = parStop (x, ((0, 0), (0, false))) := by
  funext v; simp [stopAt, parStop]

theorem startStop_par {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (ℓ : ℕ) (C : Chain) :
    Record.startStop Cat K r ℓ C = parStop (blockLetter (Record.tws Cat K r) ℓ C.2.1 0,
      (blockLetter (Record.tws Cat K r) ℓ C.2.2 0, (ℓ, true))) := by
  funext v; simp [Record.startStop, parStop]

/-- The stopping test of parameters `sp` on tuples. -/
def parStopC (sp : SPar) (v : ℕ × ℕ) : Option (List SSC) :=
  if v = sp.1 then some [] else if sp.2.2.2 = true ∧ v = sp.2.1 then some [(3, sp.2.2.1, 0, false)] else none

theorem parStopC_eq (sp : SPar) (v : ℕ × ℕ) : parStopC sp v = (parStop sp v).map (List.map StartStep.code) := by
  unfold parStopC parStop; split_ifs <;> simp [StartStep.code]

/-! ## The walk of the search as a program -/

/-- The context of a walk: the parameters of the stopping test and the context of the search. -/
abbrev WI := SPar × SrC

/-- The encoding of the context of a walk. -/
abbrev WIB : BitEncoding WI := prodBitEncoding SParB SrCB

/-- The listed neighbours in the context of a walk. -/
def wNbrsP : Program ((ℕ × ℕ) × WI) (List NbC) (prodBitEncoding NNB WIB) (listBitEncoding NbCB) :=
  walkNbrsP ((projectFirst NNB WIB).fanout
    ((projectFirst sCtxB _).comp ((projectSecond SParB SrCB).comp (projectSecond NNB WIB))))

theorem wNbrsP_run (x : ℕ × ℕ) (i : WI) :
    wNbrsP.run (x, i) = walkNbrsC i.2.1.1 i.2.1.2.1 i.2.1.2.2.1 i.2.1.2.2.2 x := by
  rw [wNbrsP, walkNbrsP_run]; rfl

/-- The stopping test in the context of a walk. -/
def wStopProgram : Program ((ℕ × ℕ) × WI) (Option (List SSC)) (prodBitEncoding NNB WIB) (optionBitEncoding (listBitEncoding SSCB)) :=
  let v : Program ((ℕ × ℕ) × WI) (ℕ × ℕ) (prodBitEncoding NNB WIB) NNB := projectFirst NNB WIB
  let sp := (projectFirst SParB SrCB).comp (projectSecond NNB WIB)
  let a := (projectFirst NNB _).comp sp
  let b := (projectFirst NNB _).comp ((projectSecond NNB _).comp sp)
  let l := (projectFirst NB BB).comp ((projectSecond NNB _).comp ((projectSecond NNB _).comp sp))
  let u := (projectSecond NB BB).comp ((projectSecond NNB _).comp ((projectSecond NNB _).comp sp))
  ifProgram (eqPairP v a) (constant _ _ (some []))
    (ifProgram (andP u (eqPairP v b))
      ((optionSome _).comp (singleProgram ((natProgram 3).fanout (l.fanout ((natProgram 0).fanout (constant _ BB false))))))
      (constant _ _ none))

theorem wStopP_run (x : ℕ × ℕ) (i : WI) : wStopProgram.run (x, i) = parStopC i.1 x := by
  obtain ⟨⟨a, b, l, u⟩, sc⟩ := i
  unfold wStopProgram parStopC
  simp only [ifProgram_run, eqPairP_run, andP_run, Program.comp_run, projectFirst_run, projectSecond_run, constant_run,
    optionSome_run, singleProgram_run, Program.fanout_run, natProgram_run]
  by_cases h1 : x = a
  · simp [h1]
  · by_cases h2 : x = b <;> cases u <;> simp [h1, h2]

theorem wNbrsP_size (x : ℕ × ℕ) (i : WI) : ∀ e ∈ wNbrsP.run (x, i), NbCB.size e ≤ 30 * WIB.size i + 60 := by
  intro e he
  rw [wNbrsP_run] at he
  have h := walkNbrsC_size i.2.1 x e he
  have h2 : sCtxB.size i.2.1 ≤ WIB.size i := by
    simp only [WIB, SrCB, prodBitEncoding_size]; omega
  omega

theorem wStopP_size (x : ℕ × ℕ) (i : WI) (t : List SSC) (h : wStopProgram.run (x, i) = some t) :
    (listBitEncoding SSCB).size t ≤ 4 * WIB.size i + 30 := by
  rw [wStopP_run] at h
  unfold parStopC at h
  have hl : NB.size i.1.2.2.1 ≤ WIB.size i := by
    simp only [WIB, SParB, prodBitEncoding_size]; omega
  have h3 : NB.size 3 ≤ 3 := natSize_le_four (by norm_num)
  split_ifs at h
  · simp only [Option.some.injEq] at h; subst h; simp [listBitEncoding_size, listEncodingTokenCount]
  · simp only [Option.some.injEq] at h; subst h
    rw [lsize_singleton]
    simp only [SSCB, prodBitEncoding_size, boolBitEncoding_size, natBitEncoding_size_eq_natSize, Nat.size_zero]
    simp only [natBitEncoding_size_eq_natSize] at h3 hl
    omega

/-- **The walk of the search as a program**, in the context of a walk. -/
def wWalkP {J β : Type} {eJ : BitEncoding J} {eB : BitEncoding β} (fuelL : Program J (List β) eJ (listBitEncoding eB))
    (cur prev : Program J (ℕ × ℕ) eJ NNB) (acc : Program J (List SSC) eJ (listBitEncoding SSCB))
    (ctx : Program J WI eJ WIB) : Program J (Option (List SSC)) eJ (optionBitEncoding (listBitEncoding SSCB)) :=
  degWalkP wNbrsP wStopProgram 30 60 4 30 (fun x i e he => wNbrsP_size x i e he) wStopP_size fuelL cur prev acc ctx

theorem wWalkP_run {J β : Type} {eJ : BitEncoding J} {eB : BitEncoding β}
    (fuelL : Program J (List β) eJ (listBitEncoding eB)) (cur prev : Program J (ℕ × ℕ) eJ NNB)
    (acc : Program J (List SSC) eJ (listBitEncoding SSCB)) (ctx : Program J WI eJ WIB) (j : J) :
    (wWalkP fuelL cur prev acc ctx).run j =
      (degWalk (fun x => walkNbrsC (ctx.run j).2.1.1 (ctx.run j).2.1.2.1 (ctx.run j).2.1.2.2.1 (ctx.run j).2.1.2.2.2 x)
        (parStopC (ctx.run j).1) (fuelL.run j).length (prev.run j) (cur.run j)).map (acc.run j ++ ·) := by
  rw [wWalkP, degWalkP_run]
  congr 2
  · funext x; exact wNbrsP_run x _
  · funext x; exact wStopP_run x _

/-! ## The search from the seeds -/

section Seeds

variable {Z : Type} {eZ : BitEncoding Z} (sx : Program Z SrC eZ SrCB)

/-- The context of the step test of `D⁺`. -/
abbrev sSC : Program Z SCtx eZ sCtxB := (projectFirst sCtxB _).comp sx
/-- The context of the chains of `D⁺`. -/
abbrev sDC : Program Z CCtx eZ CCtxB := (projectFirst CCtxB CCtxB).comp ((projectSecond sCtxB _).comp sx)
/-- The context of the chains of the expansion with markers. -/
abbrev sTC : Program Z CCtx eZ CCtxB := (projectSecond CCtxB CCtxB).comp ((projectSecond sCtxB _).comp sx)

/-- The fuel list of the search: the residual letters of `D⁺` and two more entries. -/
def fuelP : Program Z (List (ℕ × ℕ)) eZ (listBitEncoding NNB) :=
  appP (resLettersP (sDC sx)) (constant _ _ [(0, 0), (0, 0)])

/-- The first present value of a list of options, as a program. -/
def firstSomeE {Y A : Type} {eY : BitEncoding Y} {eA : BitEncoding A}
    (l : Program Y (List (Option A)) eY (listBitEncoding (optionBitEncoding eA))) :
    Program Y (Option A) eY (optionBitEncoding eA) :=
  headE (flatMapWithProgram l (optCaseE (entProgram _) (singleProgram (entProgram _)) (constant _ _ [])))

@[simp] theorem firstSomeE_run {Y A : Type} {eY : BitEncoding Y} {eA : BitEncoding A}
    (l : Program Y (List (Option A)) eY (listBitEncoding (optionBitEncoding eA))) (y : Y) :
    (firstSomeE l).run y = ((l.run y).filterMap id).head? := by
  simp only [firstSomeE, headE_run, flatMapWithProgram_run]
  congr 1
  rw [List.filterMap_eq_flatMap_toList]
  apply List.flatMap_congr
  intro o _
  rw [optCaseE_run]
  cases o <;> simp [constant_run]

/-- The answer of a walk from a seed, with the start of the seed. -/
def withStartP : Program (List SSC × (ℕ × ℕ)) ((ℕ × ℕ) × List SSC) (prodBitEncoding (listBitEncoding SSCB) NNB)
    (prodBitEncoding NNB (listBitEncoding SSCB)) :=
  (projectSecond _ NNB).fanout (projectFirst (listBitEncoding SSCB) _)

/-- **The search from the seeds, as a program**, for the stopping test of parameters `sp`. -/
def seedWalkS (sp : Program Z SPar eZ SParB) : Program Z (Option ((ℕ × ℕ) × List SSC)) eZ
    (optionBitEncoding (prodBitEncoding NNB (listBitEncoding SSCB))) :=
  let sd : Program (SeedC × Z) SeedC (prodBitEncoding SeedCB eZ) SeedCB := entProgram _
  firstSomeE (mapWithProgram (seedsOfP (sDC sx))
    (optMapProgram (wWalkP (inProgram (fuelP sx)) ((projectFirst NNB _).comp ((projectSecond NNB _).comp ((projectSecond NNB _).comp sd)))
        ((projectFirst NNB _).comp ((projectSecond NNB _).comp sd))
        ((projectSecond NNB _).comp ((projectSecond NNB _).comp ((projectSecond NNB _).comp sd)))
        ((inProgram sp).fanout (inProgram sx)))
      ((projectFirst NNB _).comp sd) withStartP [] ((0, 0), [])))

end Seeds

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  {Z : Type} {eZ : BitEncoding Z} (sx : Program Z SrC eZ SrCB)

theorem fuelP_record (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    ((fuelP sx).run z).length = Record.startFuel Cat K r := by
  have hc : (sDC sx).run z = cctxOf (Cat.plusProgram r.program) (Record.plusD Cat K r) (Cat.n0 r.program) := by
    simp only [Program.comp_run, projectFirst_run, projectSecond_run, hsx, Record.srCtx]; rfl
  simp only [fuelP, appP_run, constant_run, List.length_append, resLettersP_run (sDC sx) Cat r.program _ z hc,
    Record.startFuel]
  rfl

/-- The listed neighbours of `D⁺` on tuples are the listed neighbours of `walkNbrs`. -/
theorem nbrs_record :
    (fun x => walkNbrsC (Record.srCtx Cat K r).1.1 (Record.srCtx Cat K r).1.2.1 (Record.srCtx Cat K r).1.2.2.1
      (Record.srCtx Cat K r).1.2.2.2 x) =
    fun x => (walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) x).map fun e => (e.1, e.2.code) := by
  funext x
  exact walkNbrsC_spec (Record.tws Cat K r) (Record.plusD Cat K r) x

/-- **The search from the seeds at a record**: the search `seedWalk` with the fuel `Record.startFuel`. -/
theorem seedWalkS_record (sp : Program Z SPar eZ SParB) (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    (seedWalkS sx sp).run z =
      (seedWalk (Record.tws Cat K r) (Record.plusD Cat K r) (parStop (sp.run z)) (Record.startFuel Cat K r)).map chainCode := by
  have hc : (sDC sx).run z = cctxOf (Record.tws Cat K r) (Record.plusD Cat K r) (Cat.n0 r.program) := by
    simp only [Program.comp_run, projectFirst_run, projectSecond_run, hsx, Record.srCtx]
  unfold seedWalkS seedWalk
  rw [findSome?_map_map, findSome?_filterMap]
  simp only [firstSomeE_run, mapWithProgram_run, seedsOfP_run (sDC sx) _ _ _ z hc, List.map_map]
  congr 2
  apply List.map_congr_left
  intro sd _
  simp only [Function.comp_apply, optMapProgram_run, wWalkP_run, Program.comp_run, Program.fanout_run, inProgram_run,
    entProgram_run, projectFirst_run, projectSecond_run, fuelP_record Cat K r sx z hsx, hsx, nbrs_record]
  have hs : parStopC (sp.run z) = fun v => (parStop (sp.run z) v).map (List.map StartStep.code) := by
    funext v; exact parStopC_eq _ v
  rw [hs, degWalk_map]
  simp only [seedCode, Option.map_map]
  cases degWalk (walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r)) (parStop (sp.run z)) (Record.startFuel Cat K r)
    sd.2.1 sd.2.2.1 <;> simp [withStartP, chainCode]

end Record

/-! ## The search for the start of a ribbon -/

/-- The encoding of a chain from a start. -/
abbrev WCB : BitEncoding ((ℕ × ℕ) × List SSC) := prodBitEncoding NNB (listBitEncoding SSCB)

section Start

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  {Z : Type} {eZ : BitEncoding Z} (sx : Program Z SrC eZ SrCB) (ℓP : Program Z ℕ eZ NB)

theorem chainEndsP_run (X : ℕ) : (chainEndsP P.R.signature).run (X, Record.cctx Cat K r) =
    (Record.chainOfF Cat K r X).map fun C => (C.2.1.code, C.2.2.code) := by
  unfold chainEndsP
  rw [optCaseE_run, chainOfFP_record]
  cases Record.chainOfF Cat K r X <;> simp [Chain.code, endA, endB, optionSome_run, constant_run]

/-- The letter `0` of an occurrence of the node `ℓ`, as a program. -/
abbrev endLetterP {Y : Type} {eY : BitEncoding Y} (lens : Program Y (List ℕ) eY LNB) (ℓ : Program Y ℕ eY NB)
    (B : Program Y OB eY OBB) : Program Y (ℕ × ℕ) eY NNB :=
  occLetterP (getDP ℓ lens 0) B (natProgram 0)

/-- The ends of the chain of the ribbon of `ℓ`, as a program. -/
def ribEndsP : Program Z (Option (OB × OB)) eZ (optionBitEncoding (prodBitEncoding OBB OBB)) :=
  (chainEndsP P.R.signature).comp (ℓP.fanout (sTC sx))

/-- **The search for the start of the ribbon of `ℓ`, as a program.** -/
def startWalkS : Program Z (Option ((ℕ × ℕ) × List SSC)) eZ (optionBitEncoding WCB) :=
  let e : Program ((OB × OB) × Z) (OB × OB) (prodBitEncoding (prodBitEncoding OBB OBB) eZ) (prodBitEncoding OBB OBB) :=
    entProgram _
  let lens := inProgram (cLens (sDC sx))
  optCaseE (ribEndsP (P := P) sx ℓP)
    (seedWalkS (inProgram sx) ((endLetterP lens (inProgram ℓP) ((projectFirst OBB OBB).comp e)).fanout
      ((endLetterP lens (inProgram ℓP) ((projectSecond OBB OBB).comp e)).fanout ((inProgram ℓP).fanout (constant _ BB true)))))
    (constant _ _ none)

theorem ribEndsP_record (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    (ribEndsP (P := P) sx ℓP).run z = (Record.chainOfF Cat K r (ℓP.run z)).map fun C => (C.2.1.code, C.2.2.code) := by
  simp only [ribEndsP, Program.comp_run, Program.fanout_run, projectSecond_run, hsx, Record.srCtx]
  exact chainEndsP_run Cat K r _

theorem lens_record (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    (cLens (sDC sx)).run z = wordLens (Record.tws Cat K r) := by
  simp [hsx, Record.srCtx, cctxOf]

/-- **The search for the start of the ribbon of `ℓ` at a record.** -/
theorem startWalkS_record (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    (startWalkS (P := P) sx ℓP).run z = (Record.startWalk Cat K r (ℓP.run z)).map chainCode := by
  unfold startWalkS Record.startWalk
  rw [optCaseE_run, ribEndsP_record Cat K r sx ℓP z hsx]
  cases hC : Record.chainOfF Cat K r (ℓP.run z) with
  | none => simp [constant_run]
  | some C =>
      simp only [Option.map_some, Option.bind_some]
      rw [seedWalkS_record Cat K r (inProgram sx) _ (_, z) hsx, startStop_par]
      congr 3
      simp only [Program.fanout_run, occLetterP_run, getDP_run, inProgram_run, lens_record Cat K r sx z hsx,
        Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, natProgram_run, constant_run, blockLetter_code]

/-! ## The candidates -/

/-- The tuple of a candidate end: the start, the end, and the tuples of the chain from the start to the end. -/
def codeCd (cd : (ℕ × ℕ) × (ℕ × ℕ) × List StartStep) : (ℕ × ℕ) × (ℕ × ℕ) × List SSC :=
  (cd.1, cd.2.1, cd.2.2.map StartStep.code)

/-- The encoding of a candidate end. -/
abbrev CdB : BitEncoding ((ℕ × ℕ) × (ℕ × ℕ) × List SSC) := prodBitEncoding NNB (prodBitEncoding NNB (listBitEncoding SSCB))

/-- **The two ends of the ribbon of `ℓ` as candidates, as a program.** -/
def ribbonCandsS : Program Z (List ((ℕ × ℕ) × (ℕ × ℕ) × List SSC)) eZ (listBitEncoding CdB) :=
  let lens := inProgram (cLens (sDC sx))
  let e : Program ((OB × OB) × Z) (OB × OB) (prodBitEncoding (prodBitEncoding OBB OBB) eZ) (prodBitEncoding OBB OBB) :=
    entProgram _
  let w : Program (((ℕ × ℕ) × List SSC) × ((OB × OB) × Z)) ((ℕ × ℕ) × List SSC) _ WCB := entProgram _
  let l := inProgram (inProgram ℓP)
  optCaseE (ribEndsP (P := P) sx ℓP)
    (optCaseE (startWalkS (P := P) (inProgram sx) (inProgram ℓP))
      (EvenProg.consP (((projectFirst NNB _).comp w).fanout
          ((endLetterP (inProgram lens) l ((projectFirst OBB OBB).comp (inProgram e))).fanout ((projectSecond NNB _).comp w)))
        (singleProgram (((projectFirst NNB _).comp w).fanout
          ((endLetterP (inProgram lens) l ((projectSecond OBB OBB).comp (inProgram e))).fanout
            (appP ((projectSecond NNB _).comp w)
              (singleProgram ((natProgram 3).fanout (l.fanout ((natProgram 0).fanout (constant _ BB true))))))))))
      (constant _ _ []))
    (constant _ _ [])

/-- **The two ends of the ribbon of `ℓ` as candidates at a record.** -/
theorem ribbonCandsS_record (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    (ribbonCandsS (P := P) sx ℓP).run z = (Record.ribbonCands Cat K r (ℓP.run z)).map codeCd := by
  unfold ribbonCandsS Record.ribbonCands
  rw [optCaseE_run, ribEndsP_record Cat K r sx ℓP z hsx]
  cases hC : Record.chainOfF Cat K r (ℓP.run z) with
  | none => simp [constant_run]
  | some C =>
      simp only [Option.map_some]
      rw [optCaseE_run, startWalkS_record Cat K r (inProgram sx) (inProgram ℓP) (_, z) hsx]
      simp only [inProgram_run]
      cases hW : Record.startWalk Cat K r (ℓP.run z) with
      | none => simp [constant_run]
      | some sp =>
          obtain ⟨s, p⟩ := sp
          simp only [Option.map_some, EvenProg.consP_run, singleProgram_run, Program.fanout_run, Program.comp_run,
            projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, occLetterP_run, getDP_run,
            lens_record Cat K r sx z hsx, natProgram_run, constant_run, appP_run, List.map_cons, List.map_nil, codeCd, chainCode,
            blockLetter_code, List.map_append]
          simp [StartStep.code, hsx, Record.srCtx, cctxOf]

/-- A letter node of the program of the expansion, as a test. -/
def isLetterNodeP {Y : Type} {eY : BitEncoding Y} (ws : Program Y WordProgram eY programBits) (X : Program Y ℕ eY NB) :
    Program Y Bool eY BB :=
  let t := (projectFirst NB _).comp (wordNodeCodeProgram.comp (getDP X ws .empty))
  orB (isNatProgram t 1) (isNatProgram t 2)

theorem isLetterNodeP_run {Y : Type} {eY : BitEncoding Y} (ws : Program Y WordProgram eY programBits)
    (X : Program Y ℕ eY NB) (y : Y) (hws : ws.run y = Record.tws Cat K r) :
    (isLetterNodeP ws X).run y = Record.isLetterNode Cat K r (X.run y) := by
  unfold isLetterNodeP Record.isLetterNode
  simp only [orB, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, wordNodeCodeProgram_run, getDP_run,
    hws, constant_run]
  cases (Record.tws Cat K r).getD (X.run y) .empty with
  | letter c o => cases o <;> simp [Direct.wordNodeCode]
  | _ => simp [Direct.wordNodeCode]

/-- **The candidates: the ends of the ribbons of the letter nodes of the flattened prefix, as a program.** -/
def allCandsS : Program Z (List ((ℕ × ℕ) × (ℕ × ℕ) × List SSC)) eZ (listBitEncoding CdB) :=
  flatMapWithProgram ((idxsProgram wordNodeBits).comp (takeP (cN0 (sDC sx)) (cWs (sDC sx))))
    (ifProgram (isLetterNodeP (inProgram (cWs (sDC sx))) (entProgram NB)) (ribbonCandsS (P := P) (inProgram sx) (entProgram NB)) (constant _ _ []))

/-- **The candidates at a record.** -/
theorem allCandsS_record (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    (allCandsS (P := P) sx).run z = (Record.allCands Cat K r).map codeCd := by
  have hw : (cWs (sDC sx)).run z = Record.tws Cat K r := by simp [hsx, Record.srCtx, cctxOf]
  have hn : (cN0 (sDC sx)).run z = Cat.n0 r.program := by simp [hsx, Record.srCtx, cctxOf]
  unfold allCandsS Record.allCands
  simp only [flatMapWithProgram_run, Program.comp_run, idxsProgram_run, takeP_run, projectFirst_run, projectSecond_run, hsx,
    Record.srCtx, cctxOf, List.length_take, Nat.min_eq_left (n0_le_tws Cat K r), List.map_flatMap]
  apply List.flatMap_congr
  intro ℓ _
  simp only [ifProgram_run, isLetterNodeP_run Cat K r (inProgram (cWs (sDC sx))) (entProgram NB) (ℓ, z) hw, entProgram_run]
  split
  · exact ribbonCandsS_record Cat K r (inProgram sx) (entProgram NB) (ℓ, z) hsx
  · simp [constant_run]

/-- The parameters of the stopping test at a letter. -/
abbrev stopParP {Y : Type} {eY : BitEncoding Y} (x : Program Y (ℕ × ℕ) eY NNB) : Program Y SPar eY SParB :=
  x.fanout ((constant _ NNB (0, 0)).fanout ((natProgram 0).fanout (constant _ BB false)))

/-- **The walk to `x` from a candidate end, as a program.** -/
def fromCandS (xP : Program Z (ℕ × ℕ) eZ NNB) (cdP : Program Z ((ℕ × ℕ) × (ℕ × ℕ) × List SSC) eZ CdB) :
    Program Z (Option ((ℕ × ℕ) × List SSC)) eZ (optionBitEncoding WCB) :=
  let st := (projectFirst NNB _).comp cdP
  let en := (projectFirst NNB _).comp ((projectSecond NNB _).comp cdP)
  let ac := (projectSecond NNB _).comp ((projectSecond NNB _).comp cdP)
  let va : Program (NbC × Z) NbC (prodBitEncoding NbCB eZ) NbCB := entProgram _
  ifProgram (eqPairP en xP) ((optionSome WCB).comp (st.fanout ac))
    (firstSomeE (mapWithProgram (walkNbrsP (en.fanout (sSC sx)))
      (optMapProgram (wWalkP (inProgram (fuelP sx)) ((projectFirst NNB _).comp va) (inProgram en)
          (appP (inProgram ac) (singleProgram ((projectSecond NNB _).comp va))) ((inProgram (stopParP xP)).fanout (inProgram sx)))
        (inProgram st) withStartP [] ((0, 0), []))))

/-- **The walk to `x` from a candidate end at a record.** -/
theorem fromCandS_record (xP : Program Z (ℕ × ℕ) eZ NNB) (cdP : Program Z ((ℕ × ℕ) × (ℕ × ℕ) × List SSC) eZ CdB)
    (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) (cd : (ℕ × ℕ) × (ℕ × ℕ) × List StartStep)
    (hcd : cdP.run z = codeCd cd) :
    (fromCandS sx xP cdP).run z = (Record.fromCand Cat K r (xP.run z) cd).map chainCode := by
  unfold fromCandS Record.fromCand
  simp only [ifProgram_run, eqPairP_run, Program.comp_run, projectFirst_run, projectSecond_run, hcd, codeCd]
  by_cases he : cd.2.1 = xP.run z
  · simp [he, hcd, codeCd, optionSome_run, Program.fanout_run, chainCode]
  simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [findSome?_map_map, findSome?_filterMap]
  simp only [firstSomeE_run, mapWithProgram_run, walkNbrsP_run, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, hcd, codeCd, hsx]
  have hs : (Record.srCtx Cat K r).1 = sctxOf (Record.tws Cat K r) (Record.plusD Cat K r) := rfl
  rw [hs, show walkNbrsC (sctxOf (Record.tws Cat K r) (Record.plusD Cat K r)).1
      (sctxOf (Record.tws Cat K r) (Record.plusD Cat K r)).2.1 (sctxOf (Record.tws Cat K r) (Record.plusD Cat K r)).2.2.1
      (sctxOf (Record.tws Cat K r) (Record.plusD Cat K r)).2.2.2 cd.2.1 =
      (walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) cd.2.1).map fun e => (e.1, e.2.code) from
    walkNbrsC_spec _ _ _]
  simp only [List.map_map]
  congr 2
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, optMapProgram_run, wWalkP_run, Program.comp_run, Program.fanout_run, inProgram_run,
    entProgram_run, projectFirst_run, projectSecond_run, fuelP_record Cat K r sx z hsx, hsx, nbrs_record, hcd, codeCd,
    appP_run, singleProgram_run, constant_run, natProgram_run]
  have hst : parStopC (xP.run z, ((0, 0), (0, false))) =
      fun v => (stopAt (xP.run z) v).map (List.map StartStep.code) := by
    funext v; rw [parStopC_eq, stopAt_par]
  rw [hst, degWalk_map]
  simp only [Option.map_map]
  cases degWalk (walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r)) (stopAt (xP.run z)) (Record.startFuel Cat K r)
    cd.2.1 e.1 <;> simp [withStartP, chainCode]

/-- **The search for a letter, as a program.** -/
def letterWalkS (xP : Program Z (ℕ × ℕ) eZ NNB) : Program Z (Option ((ℕ × ℕ) × List SSC)) eZ (optionBitEncoding WCB) :=
  optCaseE (seedWalkS sx (stopParP xP)) ((optionSome WCB).comp (entProgram _))
    (firstSomeE (mapWithProgram (allCandsS (P := P) sx) (fromCandS (inProgram sx) (inProgram xP) (entProgram _))))

/-- **The search for a letter at a record.** -/
theorem letterWalkS_record (xP : Program Z (ℕ × ℕ) eZ NNB) (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    (letterWalkS (P := P) sx xP).run z = (Record.letterWalk Cat K r (xP.run z)).map chainCode := by
  unfold letterWalkS Record.letterWalk
  rw [optCaseE_run, seedWalkS_record Cat K r sx _ z hsx]
  simp only [Program.fanout_run, constant_run, natProgram_run, ← stopAt_par]
  cases seedWalk (Record.tws Cat K r) (Record.plusD Cat K r) (stopAt (xP.run z)) (Record.startFuel Cat K r) with
  | some w => simp [optionSome_run]
  | none =>
      simp only [Option.map_none, Option.orElse_none, firstSomeE_run, mapWithProgram_run,
        allCandsS_record Cat K r sx z hsx, List.map_map]
      rw [findSome?_map_map, findSome?_filterMap]
      congr 2
      apply List.map_congr_left
      intro cd _
      exact fromCandS_record Cat K r (inProgram sx) (inProgram xP) (entProgram _) (codeCd cd, z) hsx cd rfl

/-! ## The reader after a transport, the normalised start and the label -/

theorem beq_pair (a b : ℕ × ℕ) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem find_isSome_any {β : Type} (p : β → Bool) : ∀ l : List β, (l.find? p).isSome = l.any p
  | [] => rfl
  | a :: l => by
      by_cases h : p a
      · simp [List.find?_cons, h]
      · simp [List.find?_cons, h, find_isSome_any p l]

/-- The leaf tokens of `D⁺`, from the context of the search. -/
abbrev sLt : Program Z (List CToken) eZ TB :=
  (projectFirst TB EntB).comp ((projectSecond LNB _).comp ((projectSecond programBits _).comp (sSC sx)))

/-- **A reader at the leaf `o`, as a test.** -/
def isReadAtS (oP : Program Z ℕ eZ NB) : Program Z Bool eZ BB :=
  andP (ltP oP (lengthProgram (sLt sx))) (isNatProgram (tagP (getDP oP (sLt sx) (0, 0, (0, false), (0, false)))) 1)

theorem isReadAt_tok (o : ℕ) : Record.isReadAt Cat K r o =
    decide (o < ((Record.plusD Cat K r).tokens.filter isLeafTok).length ∧
      (((Record.plusD Cat K r).tokens.filter isLeafTok).getD o (0, 0, (0, false), (0, false))).1 = 1) := by
  unfold Record.isReadAt
  rw [leafFind_eq]
  have ht := leafTok_getElem (Record.plusD Cat K r) o
  cases he : (leavesFrom (Record.plusD Cat K r) 0)[o]? with
  | none =>
      rw [he] at ht
      simp only [Option.map_none] at ht
      have : ¬ o < ((Record.plusD Cat K r).tokens.filter isLeafTok).length := by
        intro h; rw [List.getElem?_eq_getElem h] at ht; simp at ht
      simp [this]
  | some e =>
      rw [he] at ht
      simp only [Option.map_some] at ht
      have h1 : o < ((Record.plusD Cat K r).tokens.filter isLeafTok).length := (List.getElem?_eq_some_iff.mp ht.symm).1
      have h2 : ((Record.plusD Cat K r).tokens.filter isLeafTok)[o] = nodeTok e.2 := by
        rw [List.getElem?_eq_getElem h1] at ht; exact (Option.some.inj ht).symm
      rw [List.getD_eq_getElem _ _ h1, h2]
      obtain ⟨n1, n2⟩ := leaf_not_comp _ 0 e (List.mem_of_getElem? he)
      obtain ⟨o', d⟩ := e
      cases d with
      | comp f g => exact absurd rfl (n1 f g)
      | tensor f g => exact absurd rfl (n2 f g)
      | _ => simp [h1, nodeTok, CExpr.tokens]

theorem isReadAtS_record (oP : Program Z ℕ eZ NB) (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    (isReadAtS sx oP).run z = Record.isReadAt Cat K r (oP.run z) := by
  rw [isReadAt_tok]
  simp only [isReadAtS, andP_run, ltP_run, lengthProgram_run, isNatProgram_run, tagP, Program.comp_run, projectFirst_run,
    projectSecond_run, getDP_run, hsx, Record.srCtx, sctxOf]
  simp

/-- **The reader after a transport, as a program.** -/
def bankWalkS (oP mP : Program Z ℕ eZ NB) : Program Z (Option ((ℕ × ℕ) × List SSC)) eZ (optionBitEncoding WCB) :=
  let o1 := addP oP (natProgram 1)
  ifProgram (isReadAtS sx o1)
    (optMapProgram (headE (filterWithProgram (walkNbrsP ((o1.fanout (natProgram 0)).fanout (sSC sx)))
        (eqPairP ((projectFirst NNB SSCB).comp (entProgram _)) (inProgram (oP.fanout mP)))))
      o1
      (((projectSecond NbCB NB).fanout (natProgram 1)).fanout
        (EvenProg.consP ((natProgram 4).fanout ((projectSecond NbCB NB).fanout ((natProgram 0).fanout (constant _ BB false))))
          (singleProgram ((projectSecond NNB SSCB).comp (projectFirst NbCB NB)))))
      ((0, 0), (0, 0, 0, false)) ((0, 0), []))
    (constant _ _ none)

/-- **The reader after a transport at a record.** -/
theorem bankWalkS_record (oP mP : Program Z ℕ eZ NB) (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    (bankWalkS sx oP mP).run z = (Record.bankWalk Cat K r (oP.run z) (mP.run z)).map chainCode := by
  unfold bankWalkS Record.bankWalk
  simp only [ifProgram_run, isReadAtS_record Cat K r sx _ z hsx, addP_run, natProgram_run]
  split
  · simp only [optMapProgram_run, headE_run, filterWithProgram_run, walkNbrsP_run, eqPairP_run, Program.comp_run,
      Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, addP_run, natProgram_run, hsx]
    rw [show (Record.srCtx Cat K r).1 = sctxOf (Record.tws Cat K r) (Record.plusD Cat K r) from rfl,
      show walkNbrsC (sctxOf (Record.tws Cat K r) (Record.plusD Cat K r)).1
        (sctxOf (Record.tws Cat K r) (Record.plusD Cat K r)).2.1 (sctxOf (Record.tws Cat K r) (Record.plusD Cat K r)).2.2.1
        (sctxOf (Record.tws Cat K r) (Record.plusD Cat K r)).2.2.2 (oP.run z + 1, 0) =
        (walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) (oP.run z + 1, 0)).map fun e => (e.1, e.2.code) from
      walkNbrsC_spec _ _ _]
    rw [← List.head?_filter, List.filter_map, List.head?_map, Option.map_map, Option.map_map]
    simp only [beq_pair]
    congr 1
  · simp [constant_run]

/-- The letters of the readers of `D⁺` with the letter `x`, as a program. -/
def varAtP (xP : Program Z (ℕ × ℕ) eZ NNB) : Program Z (List ((ℕ × ℕ) × ℕ)) eZ (listBitEncoding (prodBitEncoding NNB NB)) :=
  filterWithProgram (varLettersP (sDC sx)) (eqPairP ((projectFirst NNB NB).comp (entProgram _)) (inProgram xP))

theorem varAtP_record (xP : Program Z (ℕ × ℕ) eZ NNB) (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    ((varAtP sx xP).run z).head? = (varLetters (Record.plusD Cat K r) 0 0).find? fun p => p.1 == xP.run z := by
  have ht : ((sDC sx).run z).2.2.2 = (Record.plusD Cat K r).tokens := by simp [hsx, Record.srCtx, cctxOf]
  simp only [varAtP, filterWithProgram_run, varLettersP_run (sDC sx) _ z ht, eqPairP_run, Program.comp_run,
    projectFirst_run, entProgram_run, inProgram_run, beq_pair]
  rw [List.head?_filter]
  rfl

/-- **A start that carries a variable, as a test.** -/
def isVarLetterS (xP : Program Z (ℕ × ℕ) eZ NNB) : Program Z Bool eZ BB :=
  (optionIsSome _).comp (headE (varAtP sx xP))

theorem isVarLetterS_record (xP : Program Z (ℕ × ℕ) eZ NNB) (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    (isVarLetterS sx xP).run z = Record.isVarLetter Cat K r (xP.run z) := by
  simp only [isVarLetterS, Program.comp_run, optionIsSome_run, headE_run, varAtP_record Cat K r sx xP z hsx,
    find_isSome_any, Record.isVarLetter]

/-- **The label of a start, as a program.** -/
def startLabelS (xP : Program Z (ℕ × ℕ) eZ NNB) : Program Z ℕ eZ NB :=
  optCaseE (headE (varAtP sx xP)) ((projectSecond NNB NB).comp (entProgram _)) (natProgram 0)

/-- **The label of a start at a record.** -/
theorem startLabelS_record (xP : Program Z (ℕ × ℕ) eZ NNB) (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    (startLabelS sx xP).run z = Record.startLabel Cat K r (xP.run z) := by
  unfold startLabelS Record.startLabel
  rw [optCaseE_run, headE_run, varAtP_record Cat K r sx xP z hsx]
  cases (varLetters (Record.plusD Cat K r) 0 0).find? (fun p => p.1 == xP.run z) <;> simp

/-- The chain of a start after the chain of the reader after its transport. -/
def prependP : Program (((ℕ × ℕ) × List SSC) × List SSC) ((ℕ × ℕ) × List SSC) (prodBitEncoding WCB (listBitEncoding SSCB)) WCB :=
  ((projectFirst NNB _).comp (projectFirst WCB _)).fanout
    (appP ((projectSecond NNB _).comp (projectFirst WCB _)) (projectSecond WCB _))

/-- **The normalised start, as a program.** -/
def normStartS (wP : Program Z ((ℕ × ℕ) × List SSC) eZ WCB) : Program Z (Option ((ℕ × ℕ) × List SSC)) eZ
    (optionBitEncoding WCB) :=
  let x := (projectFirst NNB _).comp wP
  ifProgram (isVarLetterS sx x) ((optionSome WCB).comp wP)
    (optMapProgram (bankWalkS sx ((projectFirst NB NB).comp x) ((projectSecond NB NB).comp x)) ((projectSecond NNB _).comp wP)
      prependP ((0, 0), []) ((0, 0), []))

/-- **The normalised start at a record.** -/
theorem normStartS_record (wP : Program Z ((ℕ × ℕ) × List SSC) eZ WCB) (z : Z) (hsx : sx.run z = Record.srCtx Cat K r)
    (w : (ℕ × ℕ) × List StartStep) (hw : wP.run z = chainCode w) :
    (normStartS sx wP).run z = (Record.normStart Cat K r w).map chainCode := by
  unfold normStartS Record.normStart
  simp only [ifProgram_run, isVarLetterS_record Cat K r sx _ z hsx, Program.comp_run, projectFirst_run, hw, chainCode]
  split
  · simp [optionSome_run, hw, chainCode]
  · simp only [optMapProgram_run, bankWalkS_record Cat K r sx _ _ z hsx, Program.comp_run, projectFirst_run,
      projectSecond_run, hw, chainCode, Option.map_map]
    congr 1
    funext b
    simp [prependP, chainCode]

/-- **The start of the ribbon of `ℓ` with its chain, normalised, as a program.** -/
def startWalkNS : Program Z (Option ((ℕ × ℕ) × List SSC)) eZ (optionBitEncoding WCB) :=
  optCaseE (startWalkS (P := P) sx ℓP) (normStartS (inProgram sx) (entProgram WCB)) (constant _ _ none)

theorem startWalkNS_record (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    (startWalkNS (P := P) sx ℓP).run z = (Record.startWalkN Cat K r (ℓP.run z)).map chainCode := by
  unfold startWalkNS Record.startWalkN
  rw [optCaseE_run, startWalkS_record Cat K r sx ℓP z hsx]
  cases Record.startWalk Cat K r (ℓP.run z) with
  | none => simp [constant_run]
  | some w => exact normStartS_record Cat K r (inProgram sx) (entProgram WCB) (chainCode w, z) hsx w rfl

/-- The start of a chain, as a program. -/
def startOfP {Y : Type} {eY : BitEncoding Y} (o : Program Y (Option ((ℕ × ℕ) × List SSC)) eY (optionBitEncoding WCB)) :
    Program Y (Option (ℕ × ℕ)) eY (optionBitEncoding NNB) :=
  optMapProgram o (natProgram 0) ((projectFirst NNB _).comp (projectFirst WCB NB)) ((0, 0), []) (0, 0)

@[simp] theorem startOfP_run {Y : Type} {eY : BitEncoding Y}
    (o : Program Y (Option ((ℕ × ℕ) × List SSC)) eY (optionBitEncoding WCB)) (y : Y) :
    (startOfP o).run y = (o.run y).map Prod.fst := by
  simp [startOfP]

/-- **The start of the ribbon of `ℓ`, as a program.** -/
def startSeedS : Program Z (Option (ℕ × ℕ)) eZ (optionBitEncoding NNB) := startOfP (startWalkNS (P := P) sx ℓP)

/-- **The start of the ribbon of `ℓ` at a record.** -/
theorem startSeedS_record (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    (startSeedS (P := P) sx ℓP).run z = Record.startSeed Cat K r (ℓP.run z) := by
  simp only [startSeedS, startOfP_run, startWalkNS_record Cat K r sx ℓP z hsx, Option.map_map, Record.startSeed]
  rfl

/-- **The normalised start found for a letter, as a program.** -/
def letterNormS (xP : Program Z (ℕ × ℕ) eZ NNB) : Program Z (Option ((ℕ × ℕ) × List SSC)) eZ (optionBitEncoding WCB) :=
  optCaseE (letterWalkS (P := P) sx xP) (normStartS (inProgram sx) (entProgram WCB)) (constant _ _ none)

theorem letterNormS_record (xP : Program Z (ℕ × ℕ) eZ NNB) (z : Z) (hsx : sx.run z = Record.srCtx Cat K r) :
    (letterNormS (P := P) sx xP).run z = ((Record.letterWalk Cat K r (xP.run z)).bind (Record.normStart Cat K r)).map chainCode := by
  unfold letterNormS
  rw [optCaseE_run, letterWalkS_record Cat K r sx xP z hsx]
  cases Record.letterWalk Cat K r (xP.run z) with
  | none => simp [constant_run]
  | some w => exact normStartS_record Cat K r (inProgram sx) (entProgram WCB) (chainCode w, z) hsx w rfl

end Start

end SymPlGH.Paper.Section14Record
