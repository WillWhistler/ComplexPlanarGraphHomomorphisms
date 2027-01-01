module

public import SymPlGH.Even.Direct.FnAddrPrograms

/-!
# A run step on band addresses as a program

See Lemma 14.34. A sequence of strict wins by
the same last band on the same line is performed at once, and a power or a whole block has one address. One step of the
reduction on addresses with its record read on addresses (`stepFProgram`); the addresses of the bands under a power of
the winner and once more under it (`recAddrsLProgram`, `recAddrsRProgram`, `newAddrsLProgram`, `newAddrsRProgram`); the
bands of a turn on addresses (`turnBandsFProgram`); the four runs of a winner on addresses (`srcRunPosFProgram`,
`srcRunNegFProgram`, `imgRunPosFProgram`, `imgRunNegFProgram`) and one run step on addresses (`rstepFProgram`), each a
structured program whose run is the operation. The shape of every step is read on the marked system with no marks
(`boolViewProgram`), where the programs of the marked reduction apply.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Algorithm.Bands

/-- The sign of a band of addresses, input `(i, S)`. -/
def revOfNProgram : Program (ℕ × System ℕ) Bool (prodBitEncoding NB sysNB) BB :=
  revOfProgram.comp ((projectFirst _ _).fanout (boolViewProgram.comp (projectSecond _ _)))

/-- Running the program `revOfNProgram` on `(i, S)` returns `S.revOf i`. -/
@[simp] theorem revOfNProgram_run (i : ℕ) (S : System ℕ) : revOfNProgram.run (i, S) = S.revOf i := by
  simp only [revOfNProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    boolViewProgram_run, revOfProgram_run, System.revOf_boolView]

/-- The start of a band of addresses on the source line, input `(i, S)`. -/
def srcStartNProgram : Program (ℕ × System ℕ) ℕ (prodBitEncoding NB sysNB) NB :=
  srcStartProgram.comp ((projectFirst _ _).fanout (boolViewProgram.comp (projectSecond _ _)))

/-- Running the program `srcStartNProgram` on `(i, S)` returns `S.srcStart i`. -/
@[simp] theorem srcStartNProgram_run (i : ℕ) (S : System ℕ) : srcStartNProgram.run (i, S) = S.srcStart i := by
  simp only [srcStartNProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    boolViewProgram_run, srcStartProgram_run, System.srcStart_boolView]

attribute [simp] lenOfNProgram_run fnAtProgram_run boolViewProgram_run

section Steps

variable {B : Type} (eB : BitEncoding B)

/-- The encoding of a system of addresses with its function program. -/
abbrev sysFpB : BitEncoding (System ℕ × List (FnNode B)) := prodBitEncoding sysNB (fPB eB)

/-- The encoding of a run step on addresses: the system, the function program and the records. -/
abbrev fStepB : BitEncoding (System ℕ × List (FnNode B) × List (CRecord ℕ)) :=
  prodBitEncoding sysNB (prodBitEncoding (fPB eB) (listBitEncoding crecBits))

/-- **One step of the reduction on addresses**, its record read on addresses, input `(S, fp)`. -/
def stepFProgram : Program (System ℕ × List (FnNode B)) (Option (System ℕ × List (FnNode B) × List (CRecord ℕ)))
    (sysFpB eB) (optionBitEncoding (fStepB eB)) :=
  let I := sysFpB eB
  let S : Program _ (System ℕ) I sysNB := projectFirst _ _
  let fp : Program _ (List (FnNode B)) I (fPB eB) := projectSecond _ _
  let a? : Program _ (Option ℕ) I (optionBitEncoding NB) := lastOfLineProgram.comp (srcNProgram.comp S)
  let b? : Program _ (Option ℕ) I (optionBitEncoding NB) := lastOfLineProgram.comp (imgNProgram.comp S)
  let a : Program _ ℕ I NB := (optionGetD NB 0).comp a?
  let b : Program _ ℕ I NB := (optionGetD NB 0).comp b?
  let both : Program _ Bool I BB := andP ((optionIsSome NB).comp a?) ((optionIsSome NB).comp b?)
  let la : Program _ ℕ I NB := lenOfNProgram.comp (a.fanout S)
  let lb : Program _ ℕ I NB := lenOfNProgram.comp (b.fanout S)
  let ra : Program _ Bool I BB := revOfNProgram.comp (a.fanout S)
  let rb : Program _ Bool I BB := revOfNProgram.comp (b.fanout S)
  let fa : Program _ ℕ I NB := fnAtProgram.comp (a.fanout S)
  let fb : Program _ ℕ I NB := fnAtProgram.comp (b.fanout S)
  let bands : Program _ (List (Band ℕ)) I (listBitEncoding bandNB) := bandsNProgram.comp S
  let src : Program _ (List ℕ) I LNB := srcNProgram.comp S
  let img : Program _ (List ℕ) I LNB := imgNProgram.comp S
  let srcD : Program _ (List ℕ) I LNB := (dropLastFramedList NB).comp src
  let imgD : Program _ (List ℕ) I LNB := (dropLastFramedList NB).comp img
  let sb : Program _ ℕ I NB := srcStartNProgram.comp (b.fanout S)
  let rab : Program _ Bool I BB := xorP ra rb
  let n : Program _ ℕ I NB := (lengthFramedList (fnNodeBits eB)).comp fp
  let fp' : Program _ (List (FnNode B)) I (fPB eB) := (appendFramedList (fnNodeBits eB)).comp
    (fp.fanout ((singletonFramedList (fnNodeBits eB)).comp ((compNodeProgram eB).comp (fa.fanout fb))))
  let one : Program _ (CRecord ℕ) I crecBits → Program _ (List (CRecord ℕ)) I (listBitEncoding crecBits) :=
    fun r => (singletonFramedList crecBits).comp r
  let isoR : Program _ (System ℕ × List (FnNode B) × List (CRecord ℕ)) I (fStepB eB) :=
    (bands.fanout (srcD.fanout imgD)).fanout (fp.fanout (one (isoRecFProgram.comp (la.fanout (ra.fanout fa)))))
  let set1 : Program _ (List (Band ℕ)) I (listBitEncoding bandNB) :=
    (setFramedList bandNB).comp ((a.fanout ((subtract.comp (la.fanout lb)).fanout (ra.fanout fa))).fanout bands)
  let set2 : Program _ (List (Band ℕ)) I (listBitEncoding bandNB) :=
    (setFramedList bandNB).comp ((b.fanout (lb.fanout (rab.fanout n))).fanout set1)
  let img' : Program _ (List ℕ) I LNB :=
    ifProgram ra (insertBeforeProgram.comp (a.fanout (b.fanout imgD))) (insertAfterProgram.comp (a.fanout (b.fanout imgD)))
  let srcW : Program _ (System ℕ × List (FnNode B) × List (CRecord ℕ)) I (fStepB eB) :=
    (set2.fanout (src.fanout img')).fanout (fp'.fanout (one (moveRecFProgram.comp
      (lb.fanout (sb.fanout (rb.fanout fb))))))
  let set3 : Program _ (List (Band ℕ)) I (listBitEncoding bandNB) :=
    (setFramedList bandNB).comp ((b.fanout ((subtract.comp (lb.fanout la)).fanout (rb.fanout fb))).fanout bands)
  let set4 : Program _ (List (Band ℕ)) I (listBitEncoding bandNB) :=
    (setFramedList bandNB).comp ((a.fanout (la.fanout (rab.fanout n))).fanout set3)
  let src' : Program _ (List ℕ) I LNB :=
    ifProgram rb (insertBeforeProgram.comp (b.fanout (a.fanout srcD))) (insertAfterProgram.comp (b.fanout (a.fanout srcD)))
  let off : Program _ ℕ I NB := ifProgram rb (constant I NB 0) (subtract.comp (lb.fanout la))
  let imgW : Program _ (System ℕ × List (FnNode B) × List (CRecord ℕ)) I (fStepB eB) :=
    (set4.fanout (src'.fanout img)).fanout (fp'.fanout (one (moveRecFProgram.comp
      (la.fanout ((add.comp (sb.fanout off)).fanout (rb.fanout fb))))))
  let set5 : Program _ (List (Band ℕ)) I (listBitEncoding bandNB) :=
    (setFramedList bandNB).comp ((b.fanout (la.fanout (rab.fanout n))).fanout bands)
  let tieR : Program _ (System ℕ × List (FnNode B) × List (CRecord ℕ)) I (fStepB eB) :=
    (set5.fanout (srcD.fanout (replaceFirstProgram.comp (a.fanout (b.fanout imgD))))).fanout
      (fp'.fanout (one (moveRecFProgram.comp (la.fanout (sb.fanout (rb.fanout fb))))))
  let res : Program _ (System ℕ × List (FnNode B) × List (CRecord ℕ)) I (fStepB eB) :=
    ifProgram (eqP a b) isoR (ifProgram (ltP lb la) srcW (ifProgram (ltP la lb) imgW tieR))
  ifProgram both ((optionSome (fStepB eB)).comp res) (constant I _ none)

/-- Running the program `stepFProgram eB` on `(S, fp)` returns `(step S fp).map fun x => (x.1,
x.2.1, [recF x.2.2])`. -/
theorem stepFProgram_run (S : System ℕ) (fp : List (FnNode B)) :
    (stepFProgram eB).run (S, fp) = (step S fp).map fun x => (x.1, x.2.1, [recF x.2.2]) := by
  simp only [stepFProgram, ifProgram_run, eqP, ltP, andP_run, xorProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, srcNProgram_run, imgNProgram_run, bandsNProgram_run, lastOfLineProgram_run,
    optionGetD_run, optionIsSome_run, lenOfNProgram_run, revOfNProgram_run, fnAtProgram_run, dropLastFramedList_run,
    srcStartNProgram_run, equal_run, lessThan_run, subtract_run, add_run, constant_run, setFramedList_run,
    insertBeforeProgram_run, insertAfterProgram_run, replaceFirstProgram_run, isoRecFProgram_run,
    moveRecFProgram_run, optionSome_run, lengthFramedList_run, appendFramedList_run, singletonFramedList_run,
    compNodeProgram_run]
  unfold step
  rcases ha : S.src.getLast? with _ | a <;> rcases hb : S.img.getLast? with _ | b
  · simp
  · simp
  · simp
  · simp only [Option.isSome_some, Bool.and_self, ↓reduceIte, Option.getD_some]
    by_cases hab : a = b
    · simp [hab, recF]
    · by_cases h1 : S.lenOf b < S.lenOf a
      · simp [hab, h1, recF]
      · by_cases h2 : S.lenOf a < S.lenOf b
        · simp [hab, h1, h2, recF]
        · simp [hab, h1, h2, recF]

/-! ## The addresses of the bands -/

/-- An indexed map over the bands reading their numbers is a map over the range. -/
theorem mapIdx_bands_fnAt {γ : Type} (S : System ℕ) (g : ℕ → ℕ → γ) :
    S.bands.mapIdx (fun i bnd => g i bnd.2.2) = (List.range S.bands.length).map fun i => g i (S.fnAt i) := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range]
  rw [System.fnAt_getElem S (by simpa using h1)]

/-- An indexed map over the bands ignoring them is a map over the range. -/
theorem mapIdx_bands_range {γ : Type} (S : System ℕ) (g : ℕ → γ) :
    S.bands.mapIdx (fun i _ => g i) = (List.range S.bands.length).map g := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range]

/-- One entry of the addresses under a power on the left, input `((i, band), (C, o))`: the power when `i ∈ C`, and the
address of the band. -/
def recEntryLProgram : Program ((ℕ × Band ℕ) × (List ℕ × Option ℕ)) (Option ℕ × ℕ)
    (prodBitEncoding (prodBitEncoding NB bandNB) (prodBitEncoding LNB (optionBitEncoding NB))) optLB :=
  let I := prodBitEncoding (prodBitEncoding NB bandNB) (prodBitEncoding LNB (optionBitEncoding NB))
  let i : Program _ ℕ I NB := (projectFirst NB bandNB).comp (projectFirst _ _)
  let f : Program _ ℕ I NB :=
    (projectSecond BB NB).comp ((projectSecond NB _).comp ((projectSecond NB bandNB).comp (projectFirst _ _)))
  let C : Program _ (List ℕ) I LNB := (projectFirst LNB _).comp (projectSecond _ _)
  let o : Program _ (Option ℕ) I (optionBitEncoding NB) := (projectSecond LNB _).comp (projectSecond _ _)
  (ifProgram (natMemberProgram.comp (i.fanout C)) o (constant I _ none)).fanout f

/-- One entry of the addresses under a power on the right, input `((i, band), (C, o))`. -/
def recEntryRProgram : Program ((ℕ × Band ℕ) × (List ℕ × Option ℕ)) (ℕ × Option ℕ)
    (prodBitEncoding (prodBitEncoding NB bandNB) (prodBitEncoding LNB (optionBitEncoding NB))) optRB :=
  let I := prodBitEncoding (prodBitEncoding NB bandNB) (prodBitEncoding LNB (optionBitEncoding NB))
  let i : Program _ ℕ I NB := (projectFirst NB bandNB).comp (projectFirst _ _)
  let f : Program _ ℕ I NB :=
    (projectSecond BB NB).comp ((projectSecond NB _).comp ((projectSecond NB bandNB).comp (projectFirst _ _)))
  let C : Program _ (List ℕ) I LNB := (projectFirst LNB _).comp (projectSecond _ _)
  let o : Program _ (Option ℕ) I (optionBitEncoding NB) := (projectSecond LNB _).comp (projectSecond _ _)
  f.fanout (ifProgram (natMemberProgram.comp (i.fanout C)) o (constant I _ none))

/-- The encoding of the input of the addresses under a power: the system, its program, the address and the exponent
of the power, and the bands read under it. -/
abbrev recInB : BitEncoding ((System ℕ × List (FnNode B)) × ((ℕ × ℕ) × List ℕ)) :=
  prodBitEncoding (sysFpB eB) (prodBitEncoding (prodBitEncoding NB NB) LNB)

/-- **The addresses of the bands under a power on the left**, input `((S, fp), ((x, k), C))`. -/
def recAddrsLProgram : Program ((System ℕ × List (FnNode B)) × ((ℕ × ℕ) × List ℕ)) (List (FnNode B) × List ℕ)
    (recInB eB) (prodBitEncoding (fPB eB) LNB) :=
  let I := recInB eB
  let S : Program _ (System ℕ) I sysNB := (projectFirst _ _).comp (projectFirst _ _)
  let fp : Program _ (List (FnNode B)) I (fPB eB) := (projectSecond _ _).comp (projectFirst _ _)
  let x : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectFirst _ _).comp (projectSecond _ _))
  let k : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectFirst _ _).comp (projectSecond _ _))
  let C : Program _ (List ℕ) I LNB := (projectSecond _ _).comp (projectSecond _ _)
  let pw : Program _ (List (FnNode B) × Option ℕ) I (prodBitEncoding (fPB eB) (optionBitEncoding NB)) :=
    (fpPowProgram eB).comp ((fp.fanout x).fanout k)
  let xs : Program _ (List (Option ℕ × ℕ)) I (listBitEncoding optLB) :=
    (mapFramedList recEntryLProgram).comp ((attachRetainedToFramedList (prodBitEncoding NB bandNB)
      (prodBitEncoding LNB (optionBitEncoding NB))).comp (((enumerateFramedList bandNB).comp
        (bandsNProgram.comp S)).fanout (C.fanout ((projectSecond _ _).comp pw))))
  (fpMulLsProgram eB).comp (((projectFirst _ _).comp pw).fanout xs)

/-- Running the program `recAddrsLProgram eB` on `((S, fp), ((x, k), C))` returns `recAddrsL S fp x
k C`. -/
theorem recAddrsLProgram_run (S : System ℕ) (fp : List (FnNode B)) (x k : ℕ) (C : List ℕ) :
    (recAddrsLProgram eB).run ((S, fp), ((x, k), C)) = recAddrsL S fp x k C := by
  simp only [recAddrsLProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    fpPowProgram_run, bandsNProgram_run, enumerateFramedList_run, attachRetainedToFramedList_run, mapFramedList_run,
    List.map_map, fpMulLsProgram_run]
  unfold recAddrsL
  rw [map_mapIdx_pair]
  rw [show (S.bands.mapIdx fun i a => (Function.comp recEntryLProgram.run
      (fun entry => (entry, (C, (fpPow fp x k).2)))) (i, a)) =
      S.bands.mapIdx (fun i bnd => (fun i f => ((if i ∈ C then (fpPow fp x k).2 else none), f)) i bnd.2.2) by
    congr 1
    funext i bnd
    simp only [Function.comp_apply, recEntryLProgram, ifProgram_run, Program.comp_run, Program.fanout_run,
      projectFirst_run, projectSecond_run, natMemberProgram_run, constant_run, decide_eq_true_eq]]
  rw [mapIdx_bands_fnAt]

/-- Mapping the record entry program over the indexed bands gives, for each band index `i`, its
    function paired with the power address when `i ∈ C` and with `none` otherwise. -/
theorem recAddrsRProgram_run_aux (S : System ℕ) (fp : List (FnNode B)) (x k : ℕ) (C : List ℕ) :
    S.bands.mapIdx (fun i a => (Function.comp recEntryRProgram.run
      (fun entry => (entry, (C, (fpPow fp x k).2)))) (i, a)) =
      (List.range S.bands.length).map fun i => (S.fnAt i, if i ∈ C then (fpPow fp x k).2 else none) := by
  rw [show (S.bands.mapIdx fun i a => (Function.comp recEntryRProgram.run
      (fun entry => (entry, (C, (fpPow fp x k).2)))) (i, a)) =
      S.bands.mapIdx (fun i bnd => (fun i f => (f, (if i ∈ C then (fpPow fp x k).2 else none))) i bnd.2.2) by
    congr 1
    funext i bnd
    simp only [Function.comp_apply, recEntryRProgram, ifProgram_run, Program.comp_run, Program.fanout_run,
      projectFirst_run, projectSecond_run, natMemberProgram_run, constant_run, decide_eq_true_eq]]
  exact mapIdx_bands_fnAt S (fun i f => (f, if i ∈ C then (fpPow fp x k).2 else none))

/-- **The addresses of the bands under a power on the right**, input `((S, fp), ((x, k), C))`. -/
def recAddrsRProgram : Program ((System ℕ × List (FnNode B)) × ((ℕ × ℕ) × List ℕ)) (List (FnNode B) × List ℕ)
    (recInB eB) (prodBitEncoding (fPB eB) LNB) :=
  let I := recInB eB
  let S : Program _ (System ℕ) I sysNB := (projectFirst _ _).comp (projectFirst _ _)
  let fp : Program _ (List (FnNode B)) I (fPB eB) := (projectSecond _ _).comp (projectFirst _ _)
  let x : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectFirst _ _).comp (projectSecond _ _))
  let k : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectFirst _ _).comp (projectSecond _ _))
  let C : Program _ (List ℕ) I LNB := (projectSecond _ _).comp (projectSecond _ _)
  let pw : Program _ (List (FnNode B) × Option ℕ) I (prodBitEncoding (fPB eB) (optionBitEncoding NB)) :=
    (fpPowProgram eB).comp ((fp.fanout x).fanout k)
  let xs : Program _ (List (ℕ × Option ℕ)) I (listBitEncoding optRB) :=
    (mapFramedList recEntryRProgram).comp ((attachRetainedToFramedList (prodBitEncoding NB bandNB)
      (prodBitEncoding LNB (optionBitEncoding NB))).comp (((enumerateFramedList bandNB).comp
        (bandsNProgram.comp S)).fanout (C.fanout ((projectSecond _ _).comp pw))))
  (fpMulRsProgram eB).comp (((projectFirst _ _).comp pw).fanout xs)

/-- Running the program `recAddrsRProgram eB` on `((S, fp), ((x, k), C))` returns `recAddrsR S fp x
k C`. -/
theorem recAddrsRProgram_run (S : System ℕ) (fp : List (FnNode B)) (x k : ℕ) (C : List ℕ) :
    (recAddrsRProgram eB).run ((S, fp), ((x, k), C)) = recAddrsR S fp x k C := by
  simp only [recAddrsRProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    fpPowProgram_run, bandsNProgram_run, enumerateFramedList_run, attachRetainedToFramedList_run, mapFramedList_run,
    List.map_map, fpMulRsProgram_run]
  unfold recAddrsR
  rw [map_mapIdx_pair, recAddrsRProgram_run_aux]

/-- One entry of the addresses once more under `x` on the left, input `((i, band), (U, (x, addrs)))`. -/
def newEntryLProgram : Program ((ℕ × Band ℕ) × (List ℕ × (ℕ × List ℕ))) (Option ℕ × ℕ)
    (prodBitEncoding (prodBitEncoding NB bandNB) (prodBitEncoding LNB (prodBitEncoding NB LNB))) optLB :=
  let I := prodBitEncoding (prodBitEncoding NB bandNB) (prodBitEncoding LNB (prodBitEncoding NB LNB))
  let i : Program _ ℕ I NB := (projectFirst NB bandNB).comp (projectFirst _ _)
  let U : Program _ (List ℕ) I LNB := (projectFirst LNB _).comp (projectSecond _ _)
  let x : Program _ ℕ I NB := (projectFirst NB LNB).comp ((projectSecond LNB _).comp (projectSecond _ _))
  let addrs : Program _ (List ℕ) I LNB := (projectSecond NB LNB).comp ((projectSecond LNB _).comp (projectSecond _ _))
  (ifProgram (natMemberProgram.comp (i.fanout U)) ((optionSome NB).comp x) (constant I _ none)).fanout
    ((selectFramedListGetD NB 0).comp (i.fanout addrs))

/-- One entry of the addresses once more under `x` on the right, input `((i, band), (U, (x, addrs)))`. -/
def newEntryRProgram : Program ((ℕ × Band ℕ) × (List ℕ × (ℕ × List ℕ))) (ℕ × Option ℕ)
    (prodBitEncoding (prodBitEncoding NB bandNB) (prodBitEncoding LNB (prodBitEncoding NB LNB))) optRB :=
  let I := prodBitEncoding (prodBitEncoding NB bandNB) (prodBitEncoding LNB (prodBitEncoding NB LNB))
  let i : Program _ ℕ I NB := (projectFirst NB bandNB).comp (projectFirst _ _)
  let U : Program _ (List ℕ) I LNB := (projectFirst LNB _).comp (projectSecond _ _)
  let x : Program _ ℕ I NB := (projectFirst NB LNB).comp ((projectSecond LNB _).comp (projectSecond _ _))
  let addrs : Program _ (List ℕ) I LNB := (projectSecond NB LNB).comp ((projectSecond LNB _).comp (projectSecond _ _))
  ((selectFramedListGetD NB 0).comp (i.fanout addrs)).fanout
    (ifProgram (natMemberProgram.comp (i.fanout U)) ((optionSome NB).comp x) (constant I _ none))

/-- The encoding of the input of the addresses once more under a band: the system, the address, the bands read under
it, and the program with the addresses. -/
abbrev newInB : BitEncoding ((System ℕ × (ℕ × List ℕ)) × (List (FnNode B) × List ℕ)) :=
  prodBitEncoding (prodBitEncoding sysNB (prodBitEncoding NB LNB)) (prodBitEncoding (fPB eB) LNB)

/-- **The addresses of the bands once more under `x` on the left**, input `((S, (x, U)), q)`. -/
def newAddrsLProgram : Program ((System ℕ × (ℕ × List ℕ)) × (List (FnNode B) × List ℕ)) (List (FnNode B) × List ℕ)
    (newInB eB) (prodBitEncoding (fPB eB) LNB) :=
  let I := newInB eB
  let S : Program _ (System ℕ) I sysNB := (projectFirst _ _).comp (projectFirst _ _)
  let x : Program _ ℕ I NB := (projectFirst NB LNB).comp ((projectSecond _ _).comp (projectFirst _ _))
  let U : Program _ (List ℕ) I LNB := (projectSecond NB LNB).comp ((projectSecond _ _).comp (projectFirst _ _))
  let q1 : Program _ (List (FnNode B)) I (fPB eB) := (projectFirst _ _).comp (projectSecond _ _)
  let q2 : Program _ (List ℕ) I LNB := (projectSecond _ _).comp (projectSecond _ _)
  let xs : Program _ (List (Option ℕ × ℕ)) I (listBitEncoding optLB) :=
    (mapFramedList newEntryLProgram).comp ((attachRetainedToFramedList (prodBitEncoding NB bandNB)
      (prodBitEncoding LNB (prodBitEncoding NB LNB))).comp (((enumerateFramedList bandNB).comp
        (bandsNProgram.comp S)).fanout (U.fanout (x.fanout q2))))
  (fpMulLsProgram eB).comp (q1.fanout xs)

/-- Running the program `newAddrsLProgram eB` on `((S, (x, U)), q)` returns `newAddrsL S x U q`. -/
theorem newAddrsLProgram_run (S : System ℕ) (x : ℕ) (U : List ℕ) (q : List (FnNode B) × List ℕ) :
    (newAddrsLProgram eB).run ((S, (x, U)), q) = newAddrsL S x U q := by
  simp only [newAddrsLProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    bandsNProgram_run, enumerateFramedList_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    fpMulLsProgram_run]
  unfold newAddrsL
  rw [map_mapIdx_pair]
  rw [show (S.bands.mapIdx fun i a => (Function.comp newEntryLProgram.run
      (fun entry => (entry, (U, (x, q.2))))) (i, a)) =
      S.bands.mapIdx (fun i _ => (if i ∈ U then some x else none, q.2.getD i 0)) by
    congr 1
    funext i bnd
    simp only [Function.comp_apply, newEntryLProgram, ifProgram_run, Program.comp_run, Program.fanout_run,
      projectFirst_run, projectSecond_run, natMemberProgram_run, constant_run, decide_eq_true_eq, optionSome_run,
      selectFramedListGetD_run, List.getD_eq_getElem?_getD]]
  rw [mapIdx_bands_range]

/-- **The addresses of the bands once more under `x` on the right**, input `((S, (x, U)), q)`. -/
def newAddrsRProgram : Program ((System ℕ × (ℕ × List ℕ)) × (List (FnNode B) × List ℕ)) (List (FnNode B) × List ℕ)
    (newInB eB) (prodBitEncoding (fPB eB) LNB) :=
  let I := newInB eB
  let S : Program _ (System ℕ) I sysNB := (projectFirst _ _).comp (projectFirst _ _)
  let x : Program _ ℕ I NB := (projectFirst NB LNB).comp ((projectSecond _ _).comp (projectFirst _ _))
  let U : Program _ (List ℕ) I LNB := (projectSecond NB LNB).comp ((projectSecond _ _).comp (projectFirst _ _))
  let q1 : Program _ (List (FnNode B)) I (fPB eB) := (projectFirst _ _).comp (projectSecond _ _)
  let q2 : Program _ (List ℕ) I LNB := (projectSecond _ _).comp (projectSecond _ _)
  let xs : Program _ (List (ℕ × Option ℕ)) I (listBitEncoding optRB) :=
    (mapFramedList newEntryRProgram).comp ((attachRetainedToFramedList (prodBitEncoding NB bandNB)
      (prodBitEncoding LNB (prodBitEncoding NB LNB))).comp (((enumerateFramedList bandNB).comp
        (bandsNProgram.comp S)).fanout (U.fanout (x.fanout q2))))
  (fpMulRsProgram eB).comp (q1.fanout xs)

/-- Running the program `newAddrsRProgram eB` on `((S, (x, U)), q)` returns `newAddrsR S x U q`. -/
theorem newAddrsRProgram_run (S : System ℕ) (x : ℕ) (U : List ℕ) (q : List (FnNode B) × List ℕ) :
    (newAddrsRProgram eB).run ((S, (x, U)), q) = newAddrsR S x U q := by
  simp only [newAddrsRProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    bandsNProgram_run, enumerateFramedList_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    fpMulRsProgram_run]
  unfold newAddrsR
  rw [map_mapIdx_pair]
  rw [show (S.bands.mapIdx fun i a => (Function.comp newEntryRProgram.run
      (fun entry => (entry, (U, (x, q.2))))) (i, a)) =
      S.bands.mapIdx (fun i _ => (q.2.getD i 0, if i ∈ U then some x else none)) by
    congr 1
    funext i bnd
    simp only [Function.comp_apply, newEntryRProgram, ifProgram_run, Program.comp_run, Program.fanout_run,
      projectFirst_run, projectSecond_run, natMemberProgram_run, constant_run, decide_eq_true_eq, optionSome_run,
      selectFramedListGetD_run, List.getD_eq_getElem?_getD]]
  rw [mapIdx_bands_range]

/-! ## The runs on addresses -/

/-- The boolean view keeps the band lengths. -/
theorem lenOf_boolView_fun (S : System ℕ) : (boolView S).lenOf = S.lenOf := funext System.lenOf_boolView

/-- The context of a turn on addresses: the winner, its new length and sign, whether the turn reverses, the bands it
reverses, the address of the winner and the addresses of the bands. -/
abbrev TurnFCtx := (ℕ × ℕ) × (Bool × (Bool × (List ℕ × (ℕ × List ℕ))))

/-- The bit encoding of the turn context with numbers. -/
abbrev turnFCtxB : BitEncoding TurnFCtx :=
  prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding BB (prodBitEncoding BB (prodBitEncoding LNB
    (prodBitEncoding NB LNB))))

/-- One band of a turn on addresses, input `((i, band), context)`. -/
def turnEntryFProgram : Program ((ℕ × Band ℕ) × TurnFCtx) (Band ℕ)
    (prodBitEncoding (prodBitEncoding NB bandNB) turnFCtxB) bandNB :=
  let I := prodBitEncoding (prodBitEncoding NB bandNB) turnFCtxB
  let i : Program _ ℕ I NB := (projectFirst NB bandNB).comp (projectFirst _ _)
  let bnd : Program _ (Band ℕ) I bandNB := (projectSecond NB bandNB).comp (projectFirst _ _)
  let c : Program _ TurnFCtx I turnFCtxB := projectSecond _ _
  let a : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectFirst _ _).comp c)
  let L : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectFirst _ _).comp c)
  let c2 : Program _ (Bool × (Bool × (List ℕ × (ℕ × List ℕ)))) I _ := (projectSecond _ _).comp c
  let ρ : Program _ Bool I BB := (projectFirst BB _).comp c2
  let c3 : Program _ (Bool × (List ℕ × (ℕ × List ℕ))) I _ := (projectSecond BB _).comp c2
  let neg : Program _ Bool I BB := (projectFirst BB _).comp c3
  let c4 : Program _ (List ℕ × (ℕ × List ℕ)) I _ := (projectSecond BB _).comp c3
  let U : Program _ (List ℕ) I LNB := (projectFirst LNB _).comp c4
  let fa : Program _ ℕ I NB := (projectFirst NB LNB).comp ((projectSecond LNB _).comp c4)
  let addrs : Program _ (List ℕ) I LNB := (projectSecond NB LNB).comp ((projectSecond LNB _).comp c4)
  let len : Program _ ℕ I NB := (projectFirst NB _).comp bnd
  let rv : Program _ Bool I BB := (projectFirst BB NB).comp ((projectSecond NB _).comp bnd)
  let ad : Program _ ℕ I NB := (selectFramedListGetD NB 0).comp (i.fanout addrs)
  ifProgram (eqP i a) (L.fanout (ρ.fanout fa))
    (ifProgram neg (ifProgram (natMemberProgram.comp (i.fanout U)) (len.fanout ((notP rv).fanout ad)) bnd)
      (len.fanout (rv.fanout ad)))

/-- Running the turn entry program returns the entry of the turned band, the moved bands, or the old
band. -/
theorem turnEntryFProgram_run (i : ℕ) (bnd : Band ℕ) (a L : ℕ) (ρ neg : Bool) (U : List ℕ) (fa : ℕ)
    (addrs : List ℕ) :
    turnEntryFProgram.run ((i, bnd), ((a, L), (ρ, (neg, (U, (fa, addrs)))))) =
      if i = a then (L, ρ, fa) else if neg then (if i ∈ U then (bnd.1, !bnd.2.1, addrs.getD i 0) else bnd)
        else (bnd.1, bnd.2.1, addrs.getD i 0) := by
  simp only [turnEntryFProgram, ifProgram_run, eqP, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, equal_run, natMemberProgram_run, notP_run, selectFramedListGetD_run,
    List.getD_eq_getElem?_getD]
  by_cases hi : i = a
  · simp [hi]
  · cases neg <;> simp [hi]

/-- **The bands of a turn on addresses**, input `(S, context)`. -/
def turnBandsFProgram : Program (System ℕ × TurnFCtx) (List (Band ℕ)) (prodBitEncoding sysNB turnFCtxB)
    (listBitEncoding bandNB) :=
  (mapFramedList turnEntryFProgram).comp ((attachRetainedToFramedList (prodBitEncoding NB bandNB) turnFCtxB).comp
    (((enumerateFramedList bandNB).comp (bandsNProgram.comp (projectFirst _ _))).fanout (projectSecond _ _)))

/-- Running the turn bands program returns the turned bands. -/
theorem turnBandsFProgram_run (S : System ℕ) (a L : ℕ) (ρ neg : Bool) (U : List ℕ) (fa : ℕ) (addrs : List ℕ) :
    turnBandsFProgram.run (S, ((a, L), (ρ, (neg, (U, (fa, addrs)))))) =
      S.bands.mapIdx fun i bnd => if i = a then (L, ρ, fa) else
        if neg then (if i ∈ U then (bnd.1, !bnd.2.1, addrs.getD i 0) else bnd)
        else (bnd.1, bnd.2.1, addrs.getD i 0) := by
  simp only [turnBandsFProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    bandsNProgram_run, enumerateFramedList_run, attachRetainedToFramedList_run, mapFramedList_run]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_mapIdx, turnEntryFProgram_run]

/-- The move of a band won under its address, input `(c, (S, addrs))`. -/
def moveAtProgram : Program (ℕ × (System ℕ × List ℕ)) (CRecord ℕ) (prodBitEncoding NB (prodBitEncoding sysNB LNB))
    crecBits :=
  let I := prodBitEncoding NB (prodBitEncoding sysNB LNB)
  let c : Program _ ℕ I NB := projectFirst _ _
  let S : Program _ (System ℕ) I sysNB := (projectFirst _ _).comp (projectSecond _ _)
  let addrs : Program _ (List ℕ) I LNB := (projectSecond _ _).comp (projectSecond _ _)
  moveRecFProgram.comp ((lenOfNProgram.comp (c.fanout S)).fanout ((srcStartNProgram.comp (c.fanout S)).fanout
    ((revOfNProgram.comp (c.fanout S)).fanout ((selectFramedListGetD NB 0).comp (c.fanout addrs)))))

/-- Running the program `moveAtProgram` on `(c, (S, addrs))` returns `.move (S.lenOf c) (S.srcStart
c) (S.revOf c) (addrs.getD c 0)`. -/
@[simp] theorem moveAtProgram_run (c : ℕ) (S : System ℕ) (addrs : List ℕ) :
    moveAtProgram.run (c, (S, addrs)) = .move (S.lenOf c) (S.srcStart c) (S.revOf c) (addrs.getD c 0) := by
  simp only [moveAtProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lenOfNProgram_run, srcStartNProgram_run, revOfNProgram_run, selectFramedListGetD_run, moveRecFProgram_run,
    List.getD_eq_getElem?_getD]

/-- The slice of a band with its address, input `(c, S)`. -/
def sliceAtProgram : Program (ℕ × System ℕ) (ℕ × ℕ × Bool × ℕ) (prodBitEncoding NB sysNB) cSlB :=
  srcStartNProgram.fanout (lenOfNProgram.fanout (revOfNProgram.fanout fnAtProgram))

/-- Running the program `sliceAtProgram` on `(c, S)` returns `(S.srcStart c, S.lenOf c, S.revOf c,
S.fnAt c)`. -/
@[simp] theorem sliceAtProgram_run (c : ℕ) (S : System ℕ) :
    sliceAtProgram.run (c, S) = (S.srcStart c, S.lenOf c, S.revOf c, S.fnAt c) := by
  simp only [sliceAtProgram, Program.fanout_run, srcStartNProgram_run, lenOfNProgram_run, revOfNProgram_run,
    fnAtProgram_run]

/-- The addresses of the bands of a system, as the program with the addresses. -/
def bandAddrsProgram : Program (System ℕ × List (FnNode B)) (List (FnNode B) × List ℕ) (sysFpB eB)
    (prodBitEncoding (fPB eB) LNB) :=
  (projectSecond _ _).fanout ((mapFramedList ((projectSecond BB NB).comp (projectSecond NB _))).comp
    (bandsNProgram.comp (projectFirst _ _)))

/-- Running the program `bandAddrsProgram eB` on `(S, fp)` returns `bandAddrs S fp`. -/
theorem bandAddrsProgram_run (S : System ℕ) (fp : List (FnNode B)) :
    (bandAddrsProgram eB).run (S, fp) = bandAddrs S fp := by
  simp only [bandAddrsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, bandsNProgram_run]
  unfold bandAddrs
  congr 1
  rw [← mapIdx_bands_fnAt S (fun _ f => f)]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp

/-- The bit encoding of the input of the run step. -/
abbrev runFInB : BitEncoding ((System ℕ × List (FnNode B)) × ℕ) := prodBitEncoding (sysFpB eB) NB

/-- **A source run of a band keeping its order, on addresses**, input `((S, fp), a)`. -/
def srcRunPosFProgram : Program ((System ℕ × List (FnNode B)) × ℕ) (System ℕ × List (FnNode B) × List (CRecord ℕ))
    (runFInB eB) (fStepB eB) :=
  let I := runFInB eB
  let S : Program _ (System ℕ) I sysNB := (projectFirst _ _).comp (projectFirst _ _)
  let fp : Program _ (List (FnNode B)) I (fPB eB) := (projectSecond _ _).comp (projectFirst _ _)
  let a : Program _ ℕ I NB := projectSecond _ _
  let SB : Program _ (System Bool) I sysB := boolViewProgram.comp S
  let img : Program _ (List ℕ) I LNB := imgNProgram.comp S
  let C : Program _ (List ℕ) I LNB := afterOfProgram.comp (img.fanout a)
  let sl : Program _ ℕ I NB := sumLenProgram.comp (C.fanout SB)
  let la : Program _ ℕ I NB := lenOfNProgram.comp (a.fanout S)
  let k : Program _ ℕ I NB := batchKProgram.comp (sl.fanout la)
  let pl : Program _ ℕ I NB := subtract.comp (la.fanout (multiplication.comp (k.fanout sl)))
  let sp : Program _ (List ℕ × List ℕ) I (prodBitEncoding LNB LNB) := trailSplitProgram.comp (pl.fanout (C.fanout SB))
  let V : Program _ (List ℕ) I LNB := (projectFirst _ _).comp sp
  let U : Program _ (List ℕ) I LNB := (projectSecond _ _).comp sp
  let L : Program _ ℕ I NB := subtract.comp (pl.fanout (sumLenProgram.comp (U.fanout SB)))
  let pre : Program _ (List ℕ) I LNB := (projectFirst _ _).comp ((splitAtFramedList NB).comp
    (((firstIndexFramedList NB).comp (a.fanout img)).fanout img))
  let img' : Program _ (List ℕ) I LNB := (appendFramedList NB).comp (pre.fanout ((consFramedList NB).comp
    (a.fanout ((appendFramedList NB).comp (U.fanout V)))))
  let fa : Program _ ℕ I NB := fnAtProgram.comp (a.fanout S)
  let q1 : Program _ (List (FnNode B) × List ℕ) I (prodBitEncoding (fPB eB) LNB) :=
    (recAddrsLProgram eB).comp ((S.fanout fp).fanout ((fa.fanout k).fanout C))
  let q2 : Program _ (List (FnNode B) × List ℕ) I (prodBitEncoding (fPB eB) LNB) :=
    (newAddrsLProgram eB).comp ((S.fanout (fa.fanout U)).fanout q1)
  let bands' : Program _ (List (Band ℕ)) I (listBitEncoding bandNB) := turnBandsFProgram.comp (S.fanout
    ((a.fanout L).fanout ((constant I BB false).fanout ((constant I BB false).fanout ((constant I LNB []).fanout
      (fa.fanout ((projectSecond _ _).comp q2)))))))
  let kpos : Program _ Bool I BB := ltP (constant I NB 0) k
  let moves : Program _ (List (CRecord ℕ)) I (listBitEncoding crecBits) :=
    (mapFramedList moveAtProgram).comp ((attachRetainedToFramedList NB (prodBitEncoding sysNB LNB)).comp
      (U.fanout (S.fanout ((projectSecond _ _).comp q1))))
  let slices : Program _ (List (ℕ × ℕ × Bool × ℕ)) I (listBitEncoding cSlB) :=
    (mapFramedList sliceAtProgram).comp ((attachRetainedToFramedList NB sysNB).comp (C.fanout S))
  let recs : Program _ (List (CRecord ℕ)) I (listBitEncoding crecBits) := (appendFramedList crecBits).comp
    (moves.fanout (ifProgram kpos ((singletonFramedList crecBits).comp (batchRecFProgram.comp
      (k.fanout (fa.fanout (slices.fanout (constant I BB false)))))) (constant I _ [])))
  (bands'.fanout ((srcNProgram.comp S).fanout img')).fanout (((projectFirst _ _).comp q2).fanout recs)

/-- Running the program `srcRunPosFProgram eB` on `((S, fp), a)` returns `srcRunPosF S fp a`. -/
theorem srcRunPosFProgram_run (S : System ℕ) (fp : List (FnNode B)) (a : ℕ) :
    (srcRunPosFProgram eB).run ((S, fp), a) = srcRunPosF S fp a := by
  simp only [srcRunPosFProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    imgNProgram_run, srcNProgram_run, boolViewProgram_run, afterOfProgram_run, sumLenProgram_run,
    lenOfNProgram_run, batchKProgram_run, multiplication_run, subtract_run, trailSplitProgram_run,
    firstIndexFramedList_run, splitAtFramedList_run, appendFramedList_run, consFramedList_run, ltP, lessThan_run,
    constant_run, turnBandsFProgram_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    fnAtProgram_run, recAddrsLProgram_run, newAddrsLProgram_run, ifProgram_run, singletonFramedList_run,
    batchRecFProgram_run, lenOf_boolView_fun]
  unfold srcRunPosF turnSysF posSplitC posLenC sufLenC
  have hmv : (Function.comp moveAtProgram.run fun entry => (entry, (S, (recAddrsL S fp (S.fnAt a)
      (batchK ((afterOf S.img a).map S.lenOf).sum (S.lenOf a)) (afterOf S.img a)).2))) =
      fun c => .move (S.lenOf c) (S.srcStart c) (S.revOf c) ((recAddrsL S fp (S.fnAt a)
        (batchK ((afterOf S.img a).map S.lenOf).sum (S.lenOf a)) (afterOf S.img a)).2.getD c 0) := by
    funext c
    simp only [Function.comp_apply, moveAtProgram_run]
  have hsl : (Function.comp sliceAtProgram.run fun entry => (entry, S)) =
      fun c => (S.srcStart c, S.lenOf c, S.revOf c, S.fnAt c) := by
    funext c
    simp only [Function.comp_apply, sliceAtProgram_run]
  rw [hmv, hsl]
  by_cases hk : 0 < batchK ((afterOf S.img a).map S.lenOf).sum (S.lenOf a) <;> simp [hk]

/-- The move of a band won under its own address, input `(c, S)`. -/
def turnRecFProgram : Program (ℕ × System ℕ) (CRecord ℕ) (prodBitEncoding NB sysNB) crecBits :=
  moveRecFProgram.comp (lenOfNProgram.fanout (srcStartNProgram.fanout (revOfNProgram.fanout fnAtProgram)))

/-- Running the program `turnRecFProgram` on `(c, S)` returns `.move (S.lenOf c) (S.srcStart c)
(S.revOf c) (S.fnAt c)`. -/
@[simp] theorem turnRecFProgram_run (c : ℕ) (S : System ℕ) :
    turnRecFProgram.run (c, S) = .move (S.lenOf c) (S.srcStart c) (S.revOf c) (S.fnAt c) := by
  simp only [turnRecFProgram, Program.comp_run, Program.fanout_run, lenOfNProgram_run, srcStartNProgram_run,
    revOfNProgram_run, fnAtProgram_run, moveRecFProgram_run]

/-- **A source run of a reversing band, on addresses**, input `((S, fp), a)`. -/
def srcRunNegFProgram : Program ((System ℕ × List (FnNode B)) × ℕ) (System ℕ × List (FnNode B) × List (CRecord ℕ))
    (runFInB eB) (fStepB eB) :=
  let I := runFInB eB
  let S : Program _ (System ℕ) I sysNB := (projectFirst _ _).comp (projectFirst _ _)
  let a : Program _ ℕ I NB := projectSecond _ _
  let SB : Program _ (System Bool) I sysB := boolViewProgram.comp S
  let img : Program _ (List ℕ) I LNB := imgNProgram.comp S
  let C : Program _ (List ℕ) I LNB := afterOfProgram.comp (img.fanout a)
  let la : Program _ ℕ I NB := lenOfNProgram.comp (a.fanout S)
  let sp : Program _ (List ℕ × List ℕ) I (prodBitEncoding LNB LNB) := trailSplitProgram.comp (la.fanout (C.fanout SB))
  let V : Program _ (List ℕ) I LNB := (projectFirst _ _).comp sp
  let U : Program _ (List ℕ) I LNB := (projectSecond _ _).comp sp
  let L : Program _ ℕ I NB := subtract.comp (la.fanout (sumLenProgram.comp (U.fanout SB)))
  let pre : Program _ (List ℕ) I LNB := (projectFirst _ _).comp ((splitAtFramedList NB).comp
    (((firstIndexFramedList NB).comp (a.fanout img)).fanout img))
  let img' : Program _ (List ℕ) I LNB := (appendFramedList NB).comp (((appendFramedList NB).comp
    (pre.fanout ((reverseFramedList NB).comp U))).fanout ((consFramedList NB).comp (a.fanout V)))
  let fa : Program _ ℕ I NB := fnAtProgram.comp (a.fanout S)
  let q : Program _ (List (FnNode B) × List ℕ) I (prodBitEncoding (fPB eB) LNB) :=
    (newAddrsLProgram eB).comp ((S.fanout (fa.fanout U)).fanout ((bandAddrsProgram eB).comp (projectFirst _ _)))
  let bands' : Program _ (List (Band ℕ)) I (listBitEncoding bandNB) := turnBandsFProgram.comp (S.fanout
    ((a.fanout L).fanout ((constant I BB true).fanout ((constant I BB true).fanout (U.fanout
      (fa.fanout ((projectSecond _ _).comp q)))))))
  let recs : Program _ (List (CRecord ℕ)) I (listBitEncoding crecBits) :=
    (mapFramedList turnRecFProgram).comp ((attachRetainedToFramedList NB sysNB).comp (U.fanout S))
  (bands'.fanout ((srcNProgram.comp S).fanout img')).fanout (((projectFirst _ _).comp q).fanout recs)

/-- Running the program `srcRunNegFProgram eB` on `((S, fp), a)` returns `srcRunNegF S fp a`. -/
theorem srcRunNegFProgram_run (S : System ℕ) (fp : List (FnNode B)) (a : ℕ) :
    (srcRunNegFProgram eB).run ((S, fp), a) = srcRunNegF S fp a := by
  simp only [srcRunNegFProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    imgNProgram_run, srcNProgram_run, boolViewProgram_run, afterOfProgram_run, sumLenProgram_run,
    lenOfNProgram_run, subtract_run, trailSplitProgram_run, firstIndexFramedList_run, splitAtFramedList_run,
    appendFramedList_run, consFramedList_run, reverseFramedList_run, constant_run, turnBandsFProgram_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map, fnAtProgram_run, newAddrsLProgram_run,
    bandAddrsProgram_run, lenOf_boolView_fun]
  unfold srcRunNegF turnSysNF negSplitC
  have hmv : (Function.comp turnRecFProgram.run fun entry => (entry, S)) =
      fun c => .move (S.lenOf c) (S.srcStart c) (S.revOf c) (S.fnAt c) := by
    funext c
    simp only [Function.comp_apply, turnRecFProgram_run]
  rw [hmv]
  simp only [↓reduceIte, decide_eq_true_eq]

/-- The consecutive moves are the moves of the bands at their consecutive offsets. -/
theorem consecMovesF_eq_mapIdx (T : System ℕ) (b : ℕ) : ∀ (D : List ℕ) (st : ℕ),
    consecMovesF T b st D =
      D.mapIdx fun t d => CRecord.move (T.lenOf d) (st + ((D.take t).map T.lenOf).sum) false (T.fnAt b)
  | [], _ => rfl
  | d :: D, st => by
      rw [consecMovesF, consecMovesF_eq_mapIdx T b D, List.mapIdx_cons]
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.map_cons,
        List.sum_cons, Nat.add_assoc]

/-- The negated moves are the moves of the bands at their offsets from the right. -/
theorem negMovesF_eq_mapIdx (T : System ℕ) (b s0 : ℕ) : ∀ U : List ℕ,
    negMovesF T b s0 U =
      U.mapIdx fun t u => CRecord.move (T.lenOf u) (s0 + ((U.drop (t + 1)).map T.lenOf).sum) true (T.fnAt b)
  | [] => rfl
  | u :: U => by
      rw [negMovesF, negMovesF_eq_mapIdx T b s0 U, List.mapIdx_cons]
      simp only [List.drop_succ_cons, List.drop_zero, Nat.zero_add]

/-- The input of the moves of a partial image turn: the start, the bands, the system and the address of the winner. -/
abbrev consecInB : BitEncoding (ℕ × (List ℕ × (System ℕ × ℕ))) :=
  prodBitEncoding NB (prodBitEncoding LNB (prodBitEncoding sysNB NB))

/-- **The moves of a partial image turn, on addresses**, input `(st, (D, (S, f)))`. -/
def consecMovesFProgram : Program (ℕ × (List ℕ × (System ℕ × ℕ))) (List (CRecord ℕ)) consecInB
    (listBitEncoding crecBits) :=
  let I := consecInB
  let J := prodBitEncoding (prodBitEncoding NB NB) I
  let t : Program _ ℕ J NB := (projectFirst NB NB).comp (projectFirst _ _)
  let d : Program _ ℕ J NB := (projectSecond NB NB).comp (projectFirst _ _)
  let st : Program _ ℕ J NB := (projectFirst NB _).comp (projectSecond _ _)
  let D : Program _ (List ℕ) J LNB := (projectFirst LNB _).comp ((projectSecond NB _).comp (projectSecond _ _))
  let S : Program _ (System ℕ) J sysNB :=
    (projectFirst sysNB NB).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp (projectSecond _ _)))
  let f : Program _ ℕ J NB :=
    (projectSecond sysNB NB).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp (projectSecond _ _)))
  let pre : Program _ ℕ J NB := sumLenProgram.comp (((projectFirst _ _).comp ((splitAtFramedList NB).comp
    (t.fanout D))).fanout (boolViewProgram.comp S))
  let entry : Program _ (CRecord ℕ) J crecBits :=
    moveRecFProgram.comp ((lenOfNProgram.comp (d.fanout S)).fanout ((add.comp (st.fanout pre)).fanout
      ((constant J BB false).fanout f)))
  (mapFramedList entry).comp ((attachRetainedToFramedList (prodBitEncoding NB NB) I).comp
    (((enumerateFramedList NB).comp ((projectFirst LNB _).comp (projectSecond _ _))).fanout (Program.identity I)))

/-- Running the program `consecMovesFProgram` on `(st, (D, (S, f)))` returns the value of `D.mapIdx`
given in the statement. -/
theorem consecMovesFProgram_run (st : ℕ) (D : List ℕ) (S : System ℕ) (f : ℕ) :
    consecMovesFProgram.run (st, (D, (S, f))) =
      D.mapIdx fun t d => CRecord.move (S.lenOf d) (st + ((D.take t).map S.lenOf).sum) false f := by
  simp only [consecMovesFProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    Program.identity_run, enumerateFramedList_run, attachRetainedToFramedList_run, mapFramedList_run]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_mapIdx, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, splitAtFramedList_run, sumLenProgram_run, boolViewProgram_run, lenOf_boolView_fun,
    lenOfNProgram_run, add_run, constant_run, moveRecFProgram_run]

/-- **The moves of a reversing image run, on addresses**, input `(s0, (U, (S, f)))`. -/
def negMovesFProgram : Program (ℕ × (List ℕ × (System ℕ × ℕ))) (List (CRecord ℕ)) consecInB
    (listBitEncoding crecBits) :=
  let I := consecInB
  let J := prodBitEncoding (prodBitEncoding NB NB) I
  let t : Program _ ℕ J NB := (projectFirst NB NB).comp (projectFirst _ _)
  let u : Program _ ℕ J NB := (projectSecond NB NB).comp (projectFirst _ _)
  let s0 : Program _ ℕ J NB := (projectFirst NB _).comp (projectSecond _ _)
  let U : Program _ (List ℕ) J LNB := (projectFirst LNB _).comp ((projectSecond NB _).comp (projectSecond _ _))
  let S : Program _ (System ℕ) J sysNB :=
    (projectFirst sysNB NB).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp (projectSecond _ _)))
  let f : Program _ ℕ J NB :=
    (projectSecond sysNB NB).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp (projectSecond _ _)))
  let suf : Program _ ℕ J NB := sumLenProgram.comp (((projectSecond _ _).comp ((splitAtFramedList NB).comp
    ((add.comp (t.fanout (constant J NB 1))).fanout U))).fanout (boolViewProgram.comp S))
  let entry : Program _ (CRecord ℕ) J crecBits :=
    moveRecFProgram.comp ((lenOfNProgram.comp (u.fanout S)).fanout ((add.comp (s0.fanout suf)).fanout
      ((constant J BB true).fanout f)))
  (mapFramedList entry).comp ((attachRetainedToFramedList (prodBitEncoding NB NB) I).comp
    (((enumerateFramedList NB).comp ((projectFirst LNB _).comp (projectSecond _ _))).fanout (Program.identity I)))

/-- Running the program `negMovesFProgram` on `(s0, (U, (S, f)))` returns the value of `U.mapIdx`
given in the statement. -/
theorem negMovesFProgram_run (s0 : ℕ) (U : List ℕ) (S : System ℕ) (f : ℕ) :
    negMovesFProgram.run (s0, (U, (S, f))) =
      U.mapIdx fun t u => CRecord.move (S.lenOf u) (s0 + ((U.drop (t + 1)).map S.lenOf).sum) true f := by
  simp only [negMovesFProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    Program.identity_run, enumerateFramedList_run, attachRetainedToFramedList_run, mapFramedList_run]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_mapIdx, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, splitAtFramedList_run, sumLenProgram_run, boolViewProgram_run, lenOf_boolView_fun,
    lenOfNProgram_run, add_run, constant_run, moveRecFProgram_run]

/-- **An image run of a band keeping its order, on addresses**, input `((S, fp), b)`. -/
def imgRunPosFProgram : Program ((System ℕ × List (FnNode B)) × ℕ) (System ℕ × List (FnNode B) × List (CRecord ℕ))
    (runFInB eB) (fStepB eB) :=
  let I := runFInB eB
  let S : Program _ (System ℕ) I sysNB := (projectFirst _ _).comp (projectFirst _ _)
  let fp : Program _ (List (FnNode B)) I (fPB eB) := (projectSecond _ _).comp (projectFirst _ _)
  let b : Program _ ℕ I NB := projectSecond _ _
  let SB : Program _ (System Bool) I sysB := boolViewProgram.comp S
  let src : Program _ (List ℕ) I LNB := srcNProgram.comp S
  let C : Program _ (List ℕ) I LNB := afterOfProgram.comp (src.fanout b)
  let sl : Program _ ℕ I NB := sumLenProgram.comp (C.fanout SB)
  let lb : Program _ ℕ I NB := lenOfNProgram.comp (b.fanout S)
  let k : Program _ ℕ I NB := batchKProgram.comp (sl.fanout lb)
  let pl : Program _ ℕ I NB := subtract.comp (lb.fanout (multiplication.comp (k.fanout sl)))
  let sp : Program _ (List ℕ × List ℕ) I (prodBitEncoding LNB LNB) := trailSplitProgram.comp (pl.fanout (C.fanout SB))
  let V : Program _ (List ℕ) I LNB := (projectFirst _ _).comp sp
  let U : Program _ (List ℕ) I LNB := (projectSecond _ _).comp sp
  let L : Program _ ℕ I NB := subtract.comp (pl.fanout (sumLenProgram.comp (U.fanout SB)))
  let pre : Program _ (List ℕ) I LNB := (projectFirst _ _).comp ((splitAtFramedList NB).comp
    (((firstIndexFramedList NB).comp (b.fanout src)).fanout src))
  let src' : Program _ (List ℕ) I LNB := (appendFramedList NB).comp (pre.fanout ((consFramedList NB).comp
    (b.fanout ((appendFramedList NB).comp (U.fanout V)))))
  let fb : Program _ ℕ I NB := fnAtProgram.comp (b.fanout S)
  let q1 : Program _ (List (FnNode B) × List ℕ) I (prodBitEncoding (fPB eB) LNB) :=
    (recAddrsRProgram eB).comp ((S.fanout fp).fanout ((fb.fanout k).fanout C))
  let q2 : Program _ (List (FnNode B) × List ℕ) I (prodBitEncoding (fPB eB) LNB) :=
    (newAddrsRProgram eB).comp ((S.fanout (fb.fanout U)).fanout q1)
  let bands' : Program _ (List (Band ℕ)) I (listBitEncoding bandNB) := turnBandsFProgram.comp (S.fanout
    ((b.fanout L).fanout ((constant I BB false).fanout ((constant I BB false).fanout ((constant I LNB []).fanout
      (fb.fanout ((projectSecond _ _).comp q2)))))))
  let kpos : Program _ Bool I BB := ltP (constant I NB 0) k
  let st : Program _ ℕ I NB := add.comp ((sumLenProgram.comp (pre.fanout SB)).fanout L)
  let moves : Program _ (List (CRecord ℕ)) I (listBitEncoding crecBits) :=
    consecMovesFProgram.comp (st.fanout (U.fanout (S.fanout fb)))
  let sb : Program _ ℕ I NB := srcStartNProgram.comp (b.fanout S)
  let slice : Program _ (ℕ × ℕ × Bool × ℕ) I cSlB :=
    (add.comp (sb.fanout pl)).fanout (sl.fanout ((constant I BB false).fanout fb))
  let recs : Program _ (List (CRecord ℕ)) I (listBitEncoding crecBits) := (appendFramedList crecBits).comp
    (moves.fanout (ifProgram kpos ((singletonFramedList crecBits).comp (batchRecFProgram.comp
      (k.fanout (fb.fanout (((singletonFramedList cSlB).comp slice).fanout (constant I BB true)))))) (constant I _ [])))
  (bands'.fanout (src'.fanout (imgNProgram.comp S))).fanout (((projectFirst _ _).comp q2).fanout recs)

/-- Running the program `imgRunPosFProgram eB` on `((S, fp), b)` returns `imgRunPosF S fp b`. -/
theorem imgRunPosFProgram_run (S : System ℕ) (fp : List (FnNode B)) (b : ℕ) :
    (imgRunPosFProgram eB).run ((S, fp), b) = imgRunPosF S fp b := by
  simp only [imgRunPosFProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    imgNProgram_run, srcNProgram_run, boolViewProgram_run, afterOfProgram_run, sumLenProgram_run,
    lenOfNProgram_run, batchKProgram_run, multiplication_run, subtract_run, trailSplitProgram_run,
    firstIndexFramedList_run, splitAtFramedList_run, appendFramedList_run, consFramedList_run, ltP, lessThan_run,
    constant_run, turnBandsFProgram_run, fnAtProgram_run, recAddrsRProgram_run, newAddrsRProgram_run, ifProgram_run,
    singletonFramedList_run, batchRecFProgram_run, lenOf_boolView_fun, consecMovesFProgram_run, add_run,
    srcStartNProgram_run]
  unfold imgRunPosF turnSysFI posSplitC posLenC sufLenC
  rw [consecMovesF_eq_mapIdx]
  by_cases hk : 0 < batchK ((afterOf S.src b).map S.lenOf).sum (S.lenOf b) <;> simp [hk]

/-- **An image run of a reversing band, on addresses**, input `((S, fp), b)`. -/
def imgRunNegFProgram : Program ((System ℕ × List (FnNode B)) × ℕ) (System ℕ × List (FnNode B) × List (CRecord ℕ))
    (runFInB eB) (fStepB eB) :=
  let I := runFInB eB
  let S : Program _ (System ℕ) I sysNB := (projectFirst _ _).comp (projectFirst _ _)
  let b : Program _ ℕ I NB := projectSecond _ _
  let SB : Program _ (System Bool) I sysB := boolViewProgram.comp S
  let src : Program _ (List ℕ) I LNB := srcNProgram.comp S
  let C : Program _ (List ℕ) I LNB := afterOfProgram.comp (src.fanout b)
  let lb : Program _ ℕ I NB := lenOfNProgram.comp (b.fanout S)
  let sp : Program _ (List ℕ × List ℕ) I (prodBitEncoding LNB LNB) := trailSplitProgram.comp (lb.fanout (C.fanout SB))
  let V : Program _ (List ℕ) I LNB := (projectFirst _ _).comp sp
  let U : Program _ (List ℕ) I LNB := (projectSecond _ _).comp sp
  let L : Program _ ℕ I NB := subtract.comp (lb.fanout (sumLenProgram.comp (U.fanout SB)))
  let pre : Program _ (List ℕ) I LNB := (projectFirst _ _).comp ((splitAtFramedList NB).comp
    (((firstIndexFramedList NB).comp (b.fanout src)).fanout src))
  let src' : Program _ (List ℕ) I LNB := (appendFramedList NB).comp (((appendFramedList NB).comp
    (pre.fanout ((reverseFramedList NB).comp U))).fanout ((consFramedList NB).comp (b.fanout V)))
  let fb : Program _ ℕ I NB := fnAtProgram.comp (b.fanout S)
  let q : Program _ (List (FnNode B) × List ℕ) I (prodBitEncoding (fPB eB) LNB) :=
    (newAddrsRProgram eB).comp ((S.fanout (fb.fanout U)).fanout ((bandAddrsProgram eB).comp (projectFirst _ _)))
  let bands' : Program _ (List (Band ℕ)) I (listBitEncoding bandNB) := turnBandsFProgram.comp (S.fanout
    ((b.fanout L).fanout ((constant I BB true).fanout ((constant I BB true).fanout (U.fanout
      (fb.fanout ((projectSecond _ _).comp q)))))))
  let recs : Program _ (List (CRecord ℕ)) I (listBitEncoding crecBits) :=
    negMovesFProgram.comp ((sumLenProgram.comp (pre.fanout SB)).fanout (U.fanout (S.fanout fb)))
  (bands'.fanout (src'.fanout (imgNProgram.comp S))).fanout (((projectFirst _ _).comp q).fanout recs)

/-- Running the program `imgRunNegFProgram eB` on `((S, fp), b)` returns `imgRunNegF S fp b`. -/
theorem imgRunNegFProgram_run (S : System ℕ) (fp : List (FnNode B)) (b : ℕ) :
    (imgRunNegFProgram eB).run ((S, fp), b) = imgRunNegF S fp b := by
  simp only [imgRunNegFProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    imgNProgram_run, srcNProgram_run, boolViewProgram_run, afterOfProgram_run, sumLenProgram_run,
    lenOfNProgram_run, subtract_run, trailSplitProgram_run, firstIndexFramedList_run, splitAtFramedList_run,
    appendFramedList_run, consFramedList_run, reverseFramedList_run, constant_run, turnBandsFProgram_run,
    fnAtProgram_run, newAddrsRProgram_run, bandAddrsProgram_run, lenOf_boolView_fun, negMovesFProgram_run]
  unfold imgRunNegF turnSysNFI negSplitC
  rw [negMovesF_eq_mapIdx]
  simp only [↓reduceIte, decide_eq_true_eq]

/-! ## One run step on addresses -/

/-- **One run step on addresses**: a whole maximal run of wins of one band, or an isolation or a tie, input
`(S, fp)`. -/
def rstepFProgram : Program (System ℕ × List (FnNode B)) (Option (System ℕ × List (FnNode B) × List (CRecord ℕ)))
    (sysFpB eB) (optionBitEncoding (fStepB eB)) :=
  let I := sysFpB eB
  let S : Program _ (System ℕ) I sysNB := projectFirst _ _
  let a? : Program _ (Option ℕ) I (optionBitEncoding NB) := lastOfLineProgram.comp (srcNProgram.comp S)
  let b? : Program _ (Option ℕ) I (optionBitEncoding NB) := lastOfLineProgram.comp (imgNProgram.comp S)
  let a : Program _ ℕ I NB := (optionGetD NB 0).comp a?
  let b : Program _ ℕ I NB := (optionGetD NB 0).comp b?
  let both : Program _ Bool I BB := andP ((optionIsSome NB).comp a?) ((optionIsSome NB).comp b?)
  let la : Program _ ℕ I NB := lenOfNProgram.comp (a.fanout S)
  let lb : Program _ ℕ I NB := lenOfNProgram.comp (b.fanout S)
  let ra : Program _ Bool I BB := revOfNProgram.comp (a.fanout S)
  let rb : Program _ Bool I BB := revOfNProgram.comp (b.fanout S)
  let ne : Program _ Bool I BB := notP (eqP a b)
  let c1 : Program _ Bool I BB := andP both (andP ne (ltP lb la))
  let c2 : Program _ Bool I BB := andP both (andP ne (ltP la lb))
  let srcR : Program _ (System ℕ × List (FnNode B) × List (CRecord ℕ)) I (fStepB eB) :=
    ifProgram ra ((srcRunNegFProgram eB).comp ((Program.identity I).fanout a))
      ((srcRunPosFProgram eB).comp ((Program.identity I).fanout a))
  let imgR : Program _ (System ℕ × List (FnNode B) × List (CRecord ℕ)) I (fStepB eB) :=
    ifProgram rb ((imgRunNegFProgram eB).comp ((Program.identity I).fanout b))
      ((imgRunPosFProgram eB).comp ((Program.identity I).fanout b))
  ifProgram c1 ((optionSome (fStepB eB)).comp srcR) (ifProgram c2 ((optionSome (fStepB eB)).comp imgR) (stepFProgram eB))

/-- Running the program `rstepFProgram eB` on `(S, fp)` returns `rstepF S fp`. -/
theorem rstepFProgram_run (S : System ℕ) (fp : List (FnNode B)) : (rstepFProgram eB).run (S, fp) = rstepF S fp := by
  simp only [rstepFProgram, ifProgram_run, eqP, ltP, andP_run, notP_run, Program.comp_run, Program.fanout_run,
    Program.identity_run, projectFirst_run, srcNProgram_run, imgNProgram_run, lastOfLineProgram_run, optionGetD_run,
    optionIsSome_run, lenOfNProgram_run, revOfNProgram_run, equal_run, lessThan_run, optionSome_run,
    srcRunNegFProgram_run, srcRunPosFProgram_run, imgRunNegFProgram_run, imgRunPosFProgram_run, stepFProgram_run]
  unfold rstepF
  rcases ha : S.src.getLast? with _ | a <;> rcases hb : S.img.getLast? with _ | b
  · simp
  · simp
  · simp
  · simp only [Option.isSome_some, Bool.and_self, Bool.true_and, Option.getD_some]
    by_cases hab : a = b
    · simp [hab]
    · by_cases h1 : S.lenOf b < S.lenOf a
      · cases S.revOf a <;> simp [hab, h1]
      · by_cases h2 : S.lenOf a < S.lenOf b
        · cases S.revOf b <;> simp [hab, h1, h2]
        · simp [hab, h1, h2]

end Steps

end SymPlGH.Record.Direct.CompileProg
