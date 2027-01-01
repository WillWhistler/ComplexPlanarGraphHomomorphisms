module

public import SymPlGH.Algorithm.Bands.FnValueProps
public import SymPlGH.Even.Direct.IdWordProgram
public import SymPlGH.Even.Direct.FnAddrPrograms
public import SymPlGH.Even.Direct.Compile.CompileProgramLens
public import SymPlGH.Even.Direct.Compile.CompileProgramCutsIter
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# The reconstruction on addresses on the decorated program as programs

See Lemma 14.34. The operations of the
reconstruction of the values on addresses written on the decorated program are structured programs: the push of a
decoration (`pushDecoProgram`), an isolation (`isoDProgram`), a move (`moveDProgram`), the slices of a batch as a
threaded fold (`sliceWordsProgram`), the word repeated by a batch (`batchBaseDProgram`), and the blocks of powers by
doubling as a threaded fold over the bits of the count with the power of the function program carried along
(`geoWordDProgram`). The states of both folds are bounded by a polynomial in the input for all inputs
(`sliceWords_prefixBound`, `geo_prefixBound`): the power stays below the length of the program, the base and the first
power plus twice the bits read (`PowGrowth`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram
open SymPlGH.Algorithm.Bands

/-! ## Pushes, isolations and moves -/

/-- `((ps, a), h) ↦ push ps (.deco h a)`. -/
def pushDecoProgram : Program ((DecoProgram × ℕ) × ℕ) (DecoProgram × ℕ) sNB pNB :=
  let I := sNB
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ NB).comp (projectFirst _ _)
  let a : Program _ ℕ I NB := (projectSecond decoProgramBits NB).comp (projectFirst _ _)
  let h : Program _ ℕ I NB := projectSecond _ _
  let codes : Program _ (List (ℕ × ℕ × ℕ × ℕ × Bool)) I (listBitEncoding dCB) :=
    (singletonFramedList dCB).comp ((constant I NB 4).fanout (h.fanout (a.fanout ((constant I NB 0).fanout
      (constant I BB false)))))
  let node : Program _ DecoProgram I decoProgramBits :=
    Structured.Program.ofEncodedWord decoProgramBits ((encodeAsBits (listBitEncoding dCB)).comp codes)
      (fun x => [DecoNode.deco x.2 x.1.2]) fun x => by
        simp only [Program.comp_run, encodeAsBits_run]
        have : codes.run x = [DecoNode.deco x.2 x.1.2].map decoNodeCode := by
          simp [codes, constant_run, projectFirst_run, projectSecond_run, decoNodeCode, a, h]
        rw [this]
        exact listBitEncoding_encode_map_of_encode_eq decoNodeBits dCB decoNodeCode (fun _ => rfl) _
  ((appendFramedList decoNodeBits).comp (ps.fanout node)).fanout ((lengthFramedList decoNodeBits).comp ps)

/-- Under `h`, running the program `pushDecoProgram` on `(q, h)` returns `push q.1 (.deco h q.2)`. -/
theorem pushDecoProgram_run (q : DecoProgram × ℕ) (h : ℕ) :
    pushDecoProgram.run (q, h) = push q.1 (.deco h q.2) := by
  obtain ⟨ps, a⟩ := q
  simp [pushDecoProgram, push, projectFirst_run, appendFramedList_run, lengthFramedList_run]

/-- **An isolation on the decorated program** (`isoD`), input `((ps, root), (w, f))`. -/
def isoDProgram : Program ((DecoProgram × ℕ) × (ℕ × ℕ)) (DecoProgram × ℕ) (prodBitEncoding pNB (prodBitEncoding NB NB))
    pNB :=
  let I := prodBitEncoding pNB (prodBitEncoding NB NB)
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ NB).comp (projectFirst _ _)
  let root : Program _ ℕ I NB := (projectSecond decoProgramBits NB).comp (projectFirst _ _)
  let w : Program _ ℕ I NB := (projectFirst NB NB).comp (projectSecond _ _)
  let f : Program _ ℕ I NB := (projectSecond NB NB).comp (projectSecond _ _)
  let u : Program _ (DecoProgram × ℕ) I pNB := pushIdProgram.comp (ps.fanout (constant I NB 0))
  let d : Program _ (DecoProgram × ℕ) I pNB := pushDecoProgram.comp (u.fanout f)
  let r : Program _ (DecoProgram × ℕ) I pNB := repProgram.comp (d.fanout w)
  pushCopyProgram.comp ((((projectFirst _ NB).comp r).fanout root).fanout ((projectSecond _ NB).comp r))

/-- Running the program `isoDProgram` on `((ps, root), (w, f))` returns `isoD ps root w f`. -/
theorem isoDProgram_run (ps : DecoProgram) (root w f : ℕ) :
    isoDProgram.run ((ps, root), (w, f)) = isoD ps root w f := by
  simp only [isoDProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    pushIdProgram_run, pushDecoProgram_run, repProgram_run, pushCopyProgram_run']
  rfl

/-- **A move on the decorated program** (`moveD`), input `((ps, root), (l, s, ρ, f))`. -/
def moveDProgram : Program ((DecoProgram × ℕ) × (ℕ × ℕ × Bool × ℕ)) (DecoProgram × ℕ) (prodBitEncoding pNB cSlB) pNB :=
  let I := prodBitEncoding pNB cSlB
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ NB).comp (projectFirst _ _)
  let root : Program _ ℕ I NB := (projectSecond decoProgramBits NB).comp (projectFirst _ _)
  let l : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let s : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp (projectSecond _ _))
  let ρ : Program _ Bool I BB :=
    (projectFirst BB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (projectSecond _ _)))
  let f : Program _ ℕ I NB :=
    (projectSecond BB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (projectSecond _ _)))
  let sr : Program _ (DecoProgram × ℕ) I pNB := sliceNodeProgram.comp (ps.fanout (root.fanout (s.fanout (l.fanout ρ))))
  let d : Program _ (DecoProgram × ℕ) I pNB := pushDecoProgram.comp (sr.fanout f)
  pushCopyProgram.comp ((((projectFirst _ NB).comp d).fanout root).fanout ((projectSecond _ NB).comp d))

/-- Running the program `moveDProgram` on `((ps, root), (l, s, ρ, f))` returns `moveD ps root l s ρ
f`. -/
theorem moveDProgram_run (ps : DecoProgram) (root l s : ℕ) (ρ : Bool) (f : ℕ) :
    moveDProgram.run ((ps, root), (l, s, ρ, f)) = moveD ps root l s ρ f := by
  simp only [moveDProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    sliceNodeProgram_run, pushDecoProgram_run, pushCopyProgram_run']
  rfl

/-! ## The slices of a batch -/

/-- The step of the slices of a batch, the address of the sliced word carried. -/
def sliceWordStepS (x : ((DecoProgram × ℕ) × ℕ) × (ℕ × ℕ × Bool × ℕ)) : (DecoProgram × ℕ) × ℕ :=
  (sliceWordFD x.1.2 x.1.1 x.2, x.1.2)

/-- One slice of a batch, as a program. -/
def sliceWordClient0 : Program (((DecoProgram × ℕ) × ℕ) × (ℕ × ℕ × Bool × ℕ)) ((DecoProgram × ℕ) × ℕ)
    (prodBitEncoding sNB cSlB) sNB :=
  let I := prodBitEncoding sNB cSlB
  let ps : Program _ DecoProgram I decoProgramBits :=
    (projectFirst _ NB).comp ((projectFirst _ NB).comp (projectFirst _ _))
  let acc : Program _ ℕ I NB := (projectSecond decoProgramBits NB).comp ((projectFirst _ NB).comp (projectFirst _ _))
  let root : Program _ ℕ I NB := (projectSecond pNB NB).comp (projectFirst _ _)
  let s : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let l : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp (projectSecond _ _))
  let ρ : Program _ Bool I BB :=
    (projectFirst BB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (projectSecond _ _)))
  let f : Program _ ℕ I NB :=
    (projectSecond BB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (projectSecond _ _)))
  let sr : Program _ (DecoProgram × ℕ) I pNB := sliceNodeProgram.comp (ps.fanout (root.fanout (s.fanout (l.fanout ρ))))
  let d : Program _ (DecoProgram × ℕ) I pNB := pushDecoProgram.comp (sr.fanout f)
  (pushCopyProgram.comp ((((projectFirst _ NB).comp d).fanout acc).fanout ((projectSecond _ NB).comp d))).fanout root

/-- Running the program `sliceWordClient0` on `x` returns `sliceWordStepS x`. -/
theorem sliceWordClient0_run (x : ((DecoProgram × ℕ) × ℕ) × (ℕ × ℕ × Bool × ℕ)) :
    sliceWordClient0.run x = sliceWordStepS x := by
  obtain ⟨⟨⟨ps, acc⟩, root⟩, ⟨s, l, ρ, f⟩⟩ := x
  simp only [sliceWordClient0, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    sliceNodeProgram_run, pushDecoProgram_run, pushCopyProgram_run']
  rfl

/-- **One slice of a batch**, its run the step. -/
def sliceWordClient : Program (((DecoProgram × ℕ) × ℕ) × (ℕ × ℕ × Bool × ℕ)) ((DecoProgram × ℕ) × ℕ)
    (prodBitEncoding sNB cSlB) sNB :=
  sliceWordClient0.transport sliceWordStepS sliceWordClient0_run

/-- Folding the slice word step program is folding the slice word step. -/
theorem foldl_sliceWordStepS (root : ℕ) : ∀ (sl : List (ℕ × ℕ × Bool × ℕ)) (q : DecoProgram × ℕ),
    sl.foldl (fun st e => sliceWordStepS (st, e)) (q, root) = (sl.foldl (sliceWordFD root) q, root)
  | [], _ => rfl
  | x :: sl, q => by
      rw [List.foldl_cons, List.foldl_cons, ← foldl_sliceWordStepS root sl]
      rfl

/-- The intermediate states of the slice word fold are bounded by a monomial in the input size. -/
theorem sliceWords_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound sNB cSlB sliceWordStepS (monomialMajorant decoFoldConstant 4) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding sNB cSlB).size (st, entries) =
      2 * sNB.size st + 1 + (listBitEncoding cSlB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding sNB cSlB).size (st, entries) = n at hin ⊢
  obtain ⟨⟨ps, acc⟩, root⟩ := st
  have run : TM2ThreadedListFold.stateAfter sliceWordStepS ((ps, acc), root) consumed =
      (consumed.foldl (sliceWordFD root) (ps, acc), root) := foldl_sliceWordStepS root consumed (ps, acc)
  rw [run]
  have hst := sNB_size ((ps, acc), root)
  simp only at hst
  obtain ⟨m, hmdef⟩ : ∃ m, m = 20 * (n + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hnm : n ≤ m := by omega
  have hL0 : ps.length ≤ n := by have := decoLength_le_size ps; omega
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize cSlB entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hF : FOK m ps := fOK_mono (fOK_of_size ps) (by omega)
  have hE : ∀ x ∈ consumed, natBitEncoding.size x.1 ≤ m ∧ natBitEncoding.size x.2.1 ≤ m ∧
      natBitEncoding.size x.2.2.2 ≤ m := by
    intro x hx
    have hx' : x ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hx
    have h1 : cSlB.size x ≤ (listBitEncoding cSlB).size entries := elementSize_le_listBitEncodingSize cSlB hx'
    have e3 : cSlB.size x = 2 * natBitEncoding.size x.1 + 1 + (2 * natBitEncoding.size x.2.1 + 1 +
        (2 * boolBitEncoding.size x.2.2.1 + 1 + natBitEncoding.size x.2.2.2)) := by simp only [prodBitEncoding_size]
    omega
  have hbig : ps.length + consumed.length * (2 * (ps.length + 3 * consumed.length) + 5) ≤ m := by
    have : consumed.length * (2 * (ps.length + 3 * consumed.length) + 5) ≤ n * (8 * n + 5) :=
      Nat.mul_le_mul hc (by omega)
    have h2 : n * (8 * n + 5) + n ≤ 20 * (n + 1) ^ 2 := by nlinarith
    omega
  obtain ⟨-, g1, -, g3, g4⟩ := foldl_sliceWordFD_props root (m := m) (by omega) consumed (ps, acc) ps.length
    (depthLE_length _) hF (by simp only; omega) hE hbig
  generalize consumed.foldl (sliceWordFD root) (ps, acc) = fin at g1 g3 g4 ⊢
  simp only at g1
  have := sNB_size_le (st := (fin, root)) hmdef g3 (by simp only; omega) g4 (by simp only; omega)
  rw [monomialMajorant_eval, decoFoldConstant]
  exact this

/-- **The slices of a batch**, input `((q, root), slices)`. -/
def sliceWordsProgram : Program (((DecoProgram × ℕ) × ℕ) × List (ℕ × ℕ × Bool × ℕ)) (DecoProgram × ℕ)
    (prodBitEncoding sNB (listBitEncoding cSlB)) pNB :=
  (projectFirst pNB NB).comp (threadedListFold sNB cSlB sliceWordClient decoFoldConstant 4 sliceWords_prefixBound)

/-- Running the program `sliceWordsProgram` on `((q, root), sl)` returns `sl.foldl (sliceWordFD
root) q`. -/
theorem sliceWordsProgram_run (q : DecoProgram × ℕ) (root : ℕ) (sl : List (ℕ × ℕ × Bool × ℕ)) :
    sliceWordsProgram.run ((q, root), sl) = sl.foldl (sliceWordFD root) q := by
  simp only [sliceWordsProgram, Program.comp_run, projectFirst_run]
  exact congrArg Prod.fst (foldl_sliceWordStepS root sl q)

/-- The length of a slice. -/
def sliceLenProgram : Program (ℕ × ℕ × Bool × ℕ) ℕ cSlB NB := (projectFirst NB _).comp (projectSecond NB _)

/-- The encoding of the input of the word repeated by a batch. -/
abbrev batchInB : BitEncoding ((DecoProgram × ℕ) × (ℕ × List (ℕ × ℕ × Bool × ℕ) × Bool)) :=
  prodBitEncoding pNB (prodBitEncoding NB (prodBitEncoding (listBitEncoding cSlB) BB))

/-- **The word repeated by a batch on the decorated program** (`batchBaseD`), input `((ps, root), (t, slices, img))`. -/
def batchBaseDProgram : Program ((DecoProgram × ℕ) × (ℕ × List (ℕ × ℕ × Bool × ℕ) × Bool)) (DecoProgram × ℕ)
    batchInB pNB :=
  let I := batchInB
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ NB).comp (projectFirst _ _)
  let root : Program _ ℕ I NB := (projectSecond decoProgramBits NB).comp (projectFirst _ _)
  let t : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let sl : Program _ (List (ℕ × ℕ × Bool × ℕ)) I (listBitEncoding cSlB) :=
    (projectFirst _ BB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let img : Program _ Bool I BB := (projectSecond _ BB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let tot : Program _ ℕ I NB := naturalListSum.comp ((mapFramedList sliceLenProgram).comp sl)
  let lr : Program _ ℕ I NB := (selectFramedListGetD NB 0).comp (root.fanout (lensProgram.comp ps))
  let st : Program _ ℕ I NB := subtract.comp (lr.fanout tot)
  let w : Program _ (DecoProgram × ℕ) I pNB := idSliceProgram.comp (ps.fanout (root.fanout (st.fanout tot)))
  let e : Program _ (DecoProgram × ℕ) I pNB := pushEmptyProgram.comp ps
  ifProgram img (pushDecoProgram.comp (w.fanout t)) (sliceWordsProgram.comp ((e.fanout root).fanout sl))

/-- Running the program `batchBaseDProgram` on `((ps, root), (t, sl, img))` returns `batchBaseD ps
root t sl img`. -/
theorem batchBaseDProgram_run (ps : DecoProgram) (root t : ℕ) (sl : List (ℕ × ℕ × Bool × ℕ)) (img : Bool) :
    batchBaseDProgram.run ((ps, root), (t, sl, img)) = batchBaseD ps root t sl img := by
  have hl : (lensOf ps)[root]?.getD 0 = len ps root := by
    rw [← List.getD_eq_getElem?_getD]
    exact lensOf_getD ps root
  have hs : sl.map sliceLenProgram.run = sl.map fun x => x.2.1 := rfl
  simp only [batchBaseDProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    naturalListSum_run, mapFramedList_run, selectFramedListGetD_run, lensProgram_run, subtract_run,
    idSliceProgram_run, pushDecoProgram_run, pushEmptyProgram_run, sliceWordsProgram_run, hl, hs]
  unfold batchBaseD
  cases img <;> rfl

/-! ## The blocks of powers -/

/-- `((ps, w), o) ↦ appOD ps o w`. -/
def appODProgram : Program ((DecoProgram × ℕ) × Option ℕ) (DecoProgram × ℕ) (prodBitEncoding pNB (optionBitEncoding NB))
    pNB :=
  let I := prodBitEncoding pNB (optionBitEncoding NB)
  let q : Program _ (DecoProgram × ℕ) I pNB := projectFirst _ _
  let o : Program _ (Option ℕ) I (optionBitEncoding NB) := projectSecond _ _
  ifProgram ((optionIsSome NB).comp o) (pushDecoProgram.comp (q.fanout ((optionGetD NB 0).comp o))) q

/-- Running the program `appODProgram` on `((ps, w), o)` returns `appOD ps o w`. -/
theorem appODProgram_run (ps : DecoProgram) (w : ℕ) (o : Option ℕ) :
    appODProgram.run ((ps, w), o) = appOD ps o w := by
  cases o <;> simp [appODProgram, appOD, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    optionIsSome_run, optionGetD_run, pushDecoProgram_run]

/-- `(((ps, a), b), desc) ↦ push ps (if desc then .cat a b else .cat b a)`. -/
def catDirProgram : Program (((DecoProgram × ℕ) × ℕ) × Bool) (DecoProgram × ℕ) (prodBitEncoding sNB BB) pNB :=
  let I := prodBitEncoding sNB BB
  let ps : Program _ DecoProgram I decoProgramBits :=
    (projectFirst _ NB).comp ((projectFirst _ NB).comp (projectFirst _ _))
  let a : Program _ ℕ I NB := (projectSecond decoProgramBits NB).comp ((projectFirst _ NB).comp (projectFirst _ _))
  let b : Program _ ℕ I NB := (projectSecond pNB NB).comp (projectFirst _ _)
  let d : Program _ Bool I BB := projectSecond _ _
  ifProgram d (pushCopyProgram.comp ((ps.fanout a).fanout b)) (pushCopyProgram.comp ((ps.fanout b).fanout a))

/-- Running the program `catDirProgram` on `((q, b), desc)` returns `push q.1 (if desc then .cat q.2
b else .cat b q.2)`. -/
theorem catDirProgram_run (q : DecoProgram × ℕ) (b : ℕ) (desc : Bool) :
    catDirProgram.run ((q, b), desc) = push q.1 (if desc then .cat q.2 b else .cat b q.2) := by
  obtain ⟨ps, a⟩ := q
  cases desc <;> simp [catDirProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    pushCopyProgram_run']

/-- The state of the blocks of powers: the decorated program with the current word, the function program with the
power, and the base, the repeated word and the direction carried. -/
abbrev GeoSt (B : Type) := ((DecoProgram × ℕ) × (List (FnNode B) × Option ℕ)) × ((ℕ × ℕ) × Bool)

/-- The step of the blocks of powers, the base, the repeated word and the direction carried. -/
def geoStepS {B : Type} (x : GeoSt B × Bool) : GeoSt B := (geoBitD x.1.2.1.1 x.1.2.1.2 x.1.2.2 x.1.1 x.2, x.1.2)

/-- Folding the geometric step program is folding the geometric bit. -/
theorem foldl_geoStepS {B : Type} (t y : ℕ) (desc : Bool) : ∀ (bs : List Bool)
    (q : (DecoProgram × ℕ) × (List (FnNode B) × Option ℕ)),
    bs.foldl (fun st e => geoStepS (st, e)) (q, ((t, y), desc)) = (bs.foldl (geoBitD t y desc) q, ((t, y), desc))
  | [], _ => rfl
  | b :: bs, q => by
      rw [List.foldl_cons, List.foldl_cons, ← foldl_geoStepS t y desc bs]
      rfl

section Geo

variable {B : Type} (eB : BitEncoding B)

/-- The encoding of a function program with a power. -/
abbrev fpOB : BitEncoding (List (FnNode B) × Option ℕ) := prodBitEncoding (fPB eB) (optionBitEncoding NB)

/-- The encoding of the decorated program with the current word and the function program with the power. -/
abbrev geoQB : BitEncoding ((DecoProgram × ℕ) × (List (FnNode B) × Option ℕ)) := prodBitEncoding pNB (fpOB eB)

/-- The encoding of the state of the blocks of powers. -/
abbrev geoSB : BitEncoding (GeoSt B) := prodBitEncoding (geoQB eB) (prodBitEncoding (prodBitEncoding NB NB) BB)

/-- One bit of the blocks of powers, as a program. -/
def geoClient0 : Program (GeoSt B × Bool) (GeoSt B) (prodBitEncoding (geoSB eB) BB) (geoSB eB) :=
  let I := prodBitEncoding (geoSB eB) BB
  let q : Program _ (DecoProgram × ℕ) I pNB := (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let w : Program _ ℕ I NB := (projectSecond decoProgramBits NB).comp q
  let fpo : Program _ (List (FnNode B) × Option ℕ) I (fpOB eB) :=
    (projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let o : Program _ (Option ℕ) I (optionBitEncoding NB) := (projectSecond (fPB eB) _).comp fpo
  let cr : Program _ ((ℕ × ℕ) × Bool) I (prodBitEncoding (prodBitEncoding NB NB) BB) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let t : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectFirst _ BB).comp cr)
  let y : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectFirst _ BB).comp cr)
  let desc : Program _ Bool I BB := (projectSecond _ BB).comp cr
  let bit : Program _ Bool I BB := projectSecond _ _
  let a : Program _ (DecoProgram × ℕ) I pNB := appODProgram.comp (q.fanout o)
  let d : Program _ (DecoProgram × ℕ) I pNB := catDirProgram.comp ((a.fanout w).fanout desc)
  let e : Program _ (DecoProgram × ℕ) I pNB := pushDecoProgram.comp (d.fanout t)
  let f : Program _ (DecoProgram × ℕ) I pNB := catDirProgram.comp ((e.fanout y).fanout desc)
  let pw : Program _ (List (FnNode B) × Option ℕ) I (fpOB eB) :=
    (projectFirst _ NB).comp ((powClient eB).comp ((fpo.fanout t).fanout bit))
  ((ifProgram bit f d).fanout pw).fanout cr

/-- Running the program `geoClient0 eB` on `x` returns `geoStepS x`. -/
theorem geoClient0_run (x : GeoSt B × Bool) : (geoClient0 eB).run x = geoStepS x := by
  obtain ⟨⟨⟨⟨ps, w⟩, ⟨fp, o⟩⟩, ⟨⟨t, y⟩, desc⟩⟩, bit⟩ := x
  simp only [geoClient0, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ifProgram_run,
    appODProgram_run, catDirProgram_run, pushDecoProgram_run, powClient, Program.transport_run]
  cases bit <;> rfl

/-- **One bit of the blocks of powers**, its run the step. -/
def geoClient : Program (GeoSt B × Bool) (GeoSt B) (prodBitEncoding (geoSB eB) BB) (geoSB eB) :=
  (geoClient0 eB).transport geoStepS (geoClient0_run eB)

/-- The bit size of the geometric state is the sum of the sizes of its components with framing bits. -/
theorem geoSB_size (st : GeoSt B) : (geoSB eB).size st =
    2 * (2 * (2 * decoProgramBits.size st.1.1.1 + 1 + natBitEncoding.size st.1.1.2) + 1 +
      (2 * (fPB eB).size st.1.2.1 + 1 + (optionBitEncoding NB).size st.1.2.2)) + 1 +
      (2 * (2 * natBitEncoding.size st.2.1.1 + 1 + natBitEncoding.size st.2.1.2) + 1 + 1) := by
  simp only [prodBitEncoding_size, boolBitEncoding_size]

/-- The constant of the bound of the states of the blocks of powers. -/
def geoConstant : ℕ := 500000

/-- The intermediate states of the geometric fold are bounded by a monomial in the input size. -/
theorem geo_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (geoSB eB) BB (geoStepS (B := B))
      (monomialMajorant geoConstant 4) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding (geoSB eB) BB).size (st, entries) =
      2 * (geoSB eB).size st + 1 + (listBitEncoding BB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding (geoSB eB) BB).size (st, entries) = n at hin ⊢
  obtain ⟨⟨⟨ps, w⟩, ⟨fp, o⟩⟩, ⟨⟨t, y⟩, desc⟩⟩ := st
  have run : TM2ThreadedListFold.stateAfter geoStepS (((ps, w), (fp, o)), ((t, y), desc)) consumed =
      (consumed.foldl (geoBitD t y desc) ((ps, w), (fp, o)), ((t, y), desc)) := foldl_geoStepS t y desc consumed _
  rw [run]
  have hst := geoSB_size eB (((ps, w), (fp, o)), ((t, y), desc))
  simp only at hst
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize BB entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hL0 : ps.length ≤ n := by have := decoLength_le_size ps; omega
  have hfl : fp.length ≤ n := by
    have : fp.length ≤ (fPB eB).size fp := length_le_listBitEncodingSize (fnNodeBits eB) fp
    omega
  have hoz : natBitEncoding.size (o.getD 0) + 1 ≤ (optionBitEncoding NB).size o := by
    cases o with
    | none =>
        simp only [Option.getD_none, optionBitEncoding_size_none]
        exact le_of_eq rfl
    | some p =>
        simp only [Option.getD_some, optionBitEncoding_size_some, NB]
        exact le_refl _
  obtain ⟨m, hmdef⟩ : ∃ m, m = 20 * (n + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hnm : n ≤ m := by omega
  have hF : FOK m ps := fOK_mono (fOK_of_size ps) (by omega)
  -- the bound of the power
  obtain ⟨P, hP⟩ : ∃ P, P = fp.length + t + o.getD 0 := ⟨_, rfl⟩
  have hK : natBitEncoding.size (P + 2 * consumed.length) ≤ 5 * n + 2 := by
    have h1 := natBitEncoding_size_add_le (fp.length + 2 * consumed.length + t) (o.getD 0)
    have h2 := natBitEncoding_size_add_le (fp.length + 2 * consumed.length) t
    have h3 := nsz_le_self (fp.length + 2 * consumed.length)
    rw [show P + 2 * consumed.length = fp.length + 2 * consumed.length + t + o.getD 0 by omega]
    omega
  have hinv0 : PowGrowth fp P 0 (fp, o) := powGrowth_start fp (fun p hp => by
    rw [Option.mem_def] at hp
    subst hp
    simp only [Option.getD_some] at hP
    omega)
  obtain ⟨-, g2, -, g4, g5⟩ := foldl_geoBitD_props t y desc (m := m) (by omega) (by omega) (fp0 := fp) (P := P)
    (by omega) (by omega) consumed ((ps, w), (fp, o)) ps.length 0 (depthLE_length _) hF (by simp only; omega) hinv0
    (by rw [Nat.zero_add]; omega) (by simp only; omega)
  obtain ⟨e, he, hel, hnodes, ho⟩ := foldl_powGrowth (P := P) (x := t) (by omega) (by omega) consumed 0 (fp, o) hinv0
  rw [Nat.zero_add] at hel hnodes ho
  have hsnd := foldl_geoBitD_snd t y desc consumed ((ps, w), (fp, o))
  generalize consumed.foldl (geoBitD t y desc) ((ps, w), (fp, o)) = fin at g2 g4 g5 hsnd ⊢
  obtain ⟨⟨ps', w'⟩, ⟨fp', o'⟩⟩ := fin
  simp only at g2 g4 g5 hsnd
  rw [← hsnd] at he ho
  simp only at he ho
  subst he
  -- the decorated program
  have hp1 := pNB_size_le (st := (ps', w')) hmdef g4 (by simp only; omega) g5
  have hpe : pNB.size (ps', w') = 2 * decoProgramBits.size ps' + 1 + natBitEncoding.size w' :=
    prodBitEncoding_size _ _ _
  -- the function program
  have hK' : ∀ z ∈ e, (fnNodeBits eB).size z ≤ 15 * n + 10 := by
    intro z hz
    obtain ⟨a, c, rfl, ha, hc'⟩ := hnodes z hz
    rw [fnNodeBits_comp_size]
    have := natBitEncoding_size_mono ha
    have := natBitEncoding_size_mono hc'
    omega
  have he1 : (fPB eB).size e ≤ 2 * (e.length * (15 * n + 10 + 1) + 1) :=
    listBitEncoding_size_le (fnNodeBits eB) e (15 * n + 10) hK'
  have happ : (fPB eB).size (fp ++ e) + 2 = (fPB eB).size fp + (fPB eB).size e :=
    listBitEncoding_size_append (fnNodeBits eB) fp e
  have hel' : e.length * (15 * n + 10 + 1) ≤ 2 * n * (15 * n + 11) := Nat.mul_le_mul (by omega) le_rfl
  have hoz' : (optionBitEncoding NB).size o' ≤ 5 * n + 3 := by
    cases o' with
    | none => simp
    | some p =>
        have := natBitEncoding_size_mono (ho p rfl)
        simp only [optionBitEncoding_size_some, NB]
        omega
  have hfin := geoSB_size eB (((ps', w'), (fp ++ e, o')), ((t, y), desc))
  simp only at hfin
  have hq : 2 * n * (15 * n + 11) = 30 * (n * n) + 22 * n := by ring
  have h4 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : n * n + n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  rw [monomialMajorant_eval, geoConstant]
  omega

/-- The encoding of the input of the blocks of powers: the decorated program and the function program, and the base,
the repeated word, the direction and the count. -/
abbrev geoInB : BitEncoding ((DecoProgram × List (FnNode B)) × (((ℕ × ℕ) × Bool) × ℕ)) :=
  prodBitEncoding (prodBitEncoding decoProgramBits (fPB eB))
    (prodBitEncoding (prodBitEncoding (prodBitEncoding NB NB) BB) NB)

/-- **The blocks `t^j y` for `j < k` on the decorated program** (`geoWordD`), input `((ps, fp), (((t, y), desc), k))`:
a threaded fold over the bits of `k` from the leading one. -/
def geoWordDProgram : Program ((DecoProgram × List (FnNode B)) × (((ℕ × ℕ) × Bool) × ℕ))
    ((DecoProgram × ℕ) × (List (FnNode B) × Option ℕ)) (geoInB eB) (geoQB eB) :=
  let I := geoInB eB
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp (projectFirst _ _)
  let fp : Program _ (List (FnNode B)) I (fPB eB) := (projectSecond _ _).comp (projectFirst _ _)
  let cr : Program _ ((ℕ × ℕ) × Bool) I (prodBitEncoding (prodBitEncoding NB NB) BB) :=
    (projectFirst _ NB).comp (projectSecond _ _)
  let k : Program _ ℕ I NB := (projectSecond _ NB).comp (projectSecond _ _)
  let init : Program _ (GeoSt B) I (geoSB eB) :=
    ((pushEmptyProgram.comp ps).fanout (fp.fanout (constant I (optionBitEncoding NB) none))).fanout cr
  let bits : Program _ (List Bool) I (listBitEncoding BB) := (reverseFramedList BB).comp (naturalBitsProgram.comp k)
  (projectFirst (geoQB eB) _).comp ((threadedListFold (geoSB eB) BB (geoClient eB) geoConstant 4
    (geo_prefixBound eB)).comp (init.fanout bits))

/-- Running the program `geoWordDProgram eB` on `((ps, fp), (((t, y), desc), k))` returns `geoWordD
ps fp t y k desc`. -/
theorem geoWordDProgram_run (ps : DecoProgram) (fp : List (FnNode B)) (t y k : ℕ) (desc : Bool) :
    (geoWordDProgram eB).run ((ps, fp), (((t, y), desc), k)) = geoWordD ps fp t y k desc := by
  simp only [geoWordDProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, pushEmptyProgram_run, naturalBitsProgram_run, reverseFramedList_run]
  rw [natBitEncoding_encode, TM2NatShift.encodeNat_eq_bits]
  exact congrArg Prod.fst (foldl_geoStepS t y desc k.bits.reverse (push ps .empty, (fp, none)))

end Geo

end SymPlGH.Record.Direct.CompileProg
