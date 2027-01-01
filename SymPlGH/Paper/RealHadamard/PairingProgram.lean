module

public import SymPlGH.Paper.RealHadamard.PairingFixed
public import SymPlGH.Paper.RealHadamard.PrefixSumsProgram
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# The coded partner map in polynomial time

Structured programs for the pieces of `partnerCode`: degrees and the first vertex of odd
degree, the flip of one twin bit, the paired index at a failing degree-two step (a fixed table
of size `2q³`), the recolouring of a cluster, and the replay of the coded run as a threaded
fold whose state is the steps read, the indices and a flag.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarCounting.Statement SymPlGH.Paper.Example

noncomputable section

abbrev PairingProgram.N := natBitEncoding
open PairingProgram
abbrev B_pairingProgram := boolBitEncoding
abbrev PairingProgram.L {α : Type} (e : BitEncoding α) := listBitEncoding e
abbrev PairingProgram.P {α β : Type} (a : BitEncoding α) (b : BitEncoding β) := prodBitEncoding a b
abbrev PairingProgram.S := stepCodeEncoding
abbrev PairingProgram.EL := L (P N N)

/-- The encoding of a coded colour. -/
abbrev colourCodeEncoding : BitEncoding ColourCode := P B_pairingProgram (P N B_pairingProgram)

abbrev PairingProgram.CE := colourCodeEncoding

abbrev PairingProgram.fstQ {I α β : Type} {IE : BitEncoding I} {A : BitEncoding α} {Bt : BitEncoding β}
    (p : Program I (α × β) IE (P A Bt)) : Program I α IE A := (projectFirst A Bt).comp p

abbrev PairingProgram.sndQ {I α β : Type} {IE : BitEncoding I} {A : BitEncoding α} {Bt : BitEncoding β}
    (p : Program I (α × β) IE (P A Bt)) : Program I β IE Bt := (projectSecond A Bt).comp p

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

theorem projectFirst_run_fun {α β : Type} (A : BitEncoding α) (B' : BitEncoding β) :
    (projectFirst A B').run = fun p => p.1 := rfl

theorem projectSecond_run_fun {α β : Type} (A : BitEncoding α) (B' : BitEncoding β) :
    (projectSecond A B').run = fun p => p.2 := rfl

theorem comp_run_fun {α β γ : Type} {A : BitEncoding α} {B' : BitEncoding β} {C : BitEncoding γ}
    (g : Program β γ B' C) (f : Program α β A B') : (g.comp f).run = fun x => g.run (f.run x) := rfl

section Combinators

variable {I : Type} {IE : BitEncoding I}

def bAnd (a b : Program I Bool IE B_pairingProgram) : Program I Bool IE B_pairingProgram :=
  (ofFiniteDomain (P B_pairingProgram B_pairingProgram) B_pairingProgram fun p : Bool × Bool => p.1 && p.2).comp (a.fanout b)

def bNot (a : Program I Bool IE B_pairingProgram) : Program I Bool IE B_pairingProgram :=
  (ofFiniteDomain B_pairingProgram B_pairingProgram fun b : Bool => !b).comp a

def PairingProgram.nEq (a b : Program I ℕ IE N) : Program I Bool IE B_pairingProgram := equal.comp (a.fanout b)

theorem bAnd_run (a b : Program I Bool IE B_pairingProgram) (x : I) :
    (bAnd a b).run x = (a.run x && b.run x) := rfl
theorem bNot_run (a : Program I Bool IE B_pairingProgram) (x : I) : (bNot a).run x = !a.run x := rfl
theorem nEq_run (a b : Program I ℕ IE N) (x : I) :
    (nEq a b).run x = decide (a.run x = b.run x) := rfl

end Combinators

/-! ### Degrees and the first vertex of odd degree -/

/-- The degree of a vertex, from the vertex and the edge list. -/
def degreeProgram : Program (ℕ × List (ℕ × ℕ)) ℕ (P N EL) N := by
  let IE := P N EL
  let y : Program _ ℕ IE N := projectFirst _ _
  let edges : Program _ (List (ℕ × ℕ)) IE EL := projectSecond _ _
  let att := (attachRetainedToFramedList (P N N) N).comp (edges.fanout y)
  let isSrc : Program ((ℕ × ℕ) × ℕ) Bool (P (P N N) N) B_pairingProgram :=
    nEq (fstQ (projectFirst (P N N) N)) (projectSecond (P N N) N)
  let isDst : Program ((ℕ × ℕ) × ℕ) Bool (P (P N N) N) B_pairingProgram :=
    nEq (sndQ (projectFirst (P N N) N)) (projectSecond (P N N) N)
  let c₁ := (lengthFramedList (P (P N N) N)).comp ((filterFramedList isSrc).comp att)
  let c₂ := (lengthFramedList (P (P N N) N)).comp ((filterFramedList isDst).comp att)
  exact (add.comp (c₁.fanout c₂)).transport (fun p => codeDegree p.2 p.1) (by
    rintro ⟨y, edges⟩
    simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      add_run, lengthFramedList_run, filterFramedList_run, attachRetainedToFramedList_run,
      codeDegree, List.filter_map, List.length_map]
    rfl)

@[simp] theorem degreeProgram_run (y : ℕ) (edges : List (ℕ × ℕ)) :
    degreeProgram.run (y, edges) = codeDegree edges y := rfl

/-- The vertices of odd degree, at most the first one. -/
def oddList (n : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  ((List.range n).filter fun y => codeDegree edges y % 2 = 1).take 1

theorem oddList_eq (n : ℕ) (edges : List (ℕ × ℕ)) :
    oddList n edges = (firstOdd n edges).toList := by
  unfold oddList firstOdd
  rw [← List.head?_filter]
  cases (List.range n).filter (fun y => decide (codeDegree edges y % 2 = 1)) with
  | nil => rfl
  | cons a l => rfl

/-- The first vertex of odd degree, as a list of length at most one. -/
def oddListProgram : Program (ℕ × List (ℕ × ℕ)) (List ℕ) (P unaryNatBitEncoding EL) (L N) := by
  let IE := P unaryNatBitEncoding EL
  let rn := unaryRange.comp (projectFirst unaryNatBitEncoding EL)
  let edges : Program _ (List (ℕ × ℕ)) IE EL := projectSecond _ _
  let att := (attachRetainedToFramedList N EL).comp (rn.fanout edges)
  let odd : Program (ℕ × List (ℕ × ℕ)) Bool (P N EL) B_pairingProgram := parity.comp degreeProgram
  let sel := (mapFramedList (projectFirst N EL)).comp ((filterFramedList odd).comp att)
  exact ((takeFramedList N).comp ((constant IE N 1).fanout sel)).transport
    (fun p => oddList p.1 p.2) (by
      rintro ⟨n, edges⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
          projectSecond_run,
        constant_run, takeFramedList_run, mapFramedList_run, filterFramedList_run,
        attachRetainedToFramedList_run, unaryRange_run, oddList, List.filter_map, List.map_map]
      simp [Function.comp_def, parity_run])

@[simp] theorem oddListProgram_run (n : ℕ) (edges : List (ℕ × ℕ)) :
    oddListProgram.run (n, edges) = oddList n edges := rfl

/-! ### The flip of one twin bit -/

/-- Flip the twin bit at the first listed vertex. -/
def flipAt (vs : List ℕ) (w : List ColourCode) : List ColourCode :=
  w.set (vs.getD 0 0) (flipCode (w.getD (vs.getD 0 0) (false, 0, false)))

/-- `flipAt` as a program. -/
def flipAtProgram : Program (List ℕ × List ColourCode) (List ColourCode) (P (L N) (L CE))
    (L CE) := by
  let IE := P (L N) (L CE)
  let vs : Program _ (List ℕ) IE (L N) := projectFirst _ _
  let w : Program _ (List ColourCode) IE (L CE) := projectSecond _ _
  let v := (selectFramedListGetD N 0).comp ((constant IE N 0).fanout vs)
  let c := (selectFramedListGetD CE (false, 0, false)).comp (v.fanout w)
  let c' : Program _ ColourCode IE CE := (fstQ c).fanout
      ((fstQ (sndQ c)).fanout (bNot (sndQ (sndQ c))))
  exact ((setFramedList CE).comp ((v.fanout c').fanout w)).transport (fun p => flipAt p.1 p.2) (by
    rintro ⟨vs, w⟩
    simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      constant_run, selectFramedListGetD_run, setFramedList_run, bNot_run, flipAt, flipCode,
      List.getD_eq_getElem?_getD])

@[simp] theorem flipAtProgram_run (vs : List ℕ) (w : List ColourCode) :
    flipAtProgram.run (vs, w) = flipAt vs w := rfl

/-! ### The paired index -/

/-- The keys of the table of paired indices. -/
def cpKeys (q : ℕ) : List (Bool × ℕ × ℕ × ℕ) :=
  [false, true].flatMap fun b => (List.range q).flatMap fun i => (List.range q).flatMap fun j =>
    (List.range q).map fun k => (b, i, j, k)

/-- The paired index by table lookup. -/
def cpProgram (H : Matrix (Fin q) (Fin q) ℤ) :
    Program (Bool × ℕ × ℕ × ℕ) ℕ (P B_pairingProgram (P N (P N N))) N :=
  (fixedFiniteValueTableProgram (P B_pairingProgram (P N (P N N))) N (cpKeys q)
    (fun k => cpCode H k.1 k.2.1 k.2.2.1 k.2.2.2) 0).transport
    (fun k => cpCode H k.1 k.2.1 k.2.2.1 k.2.2.2) (by
      rintro ⟨b, i, j, k⟩
      by_cases h : (b, i, j, k) ∈ cpKeys q
      · exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ h
      · have hijk : ¬ (i < q ∧ j < q ∧ k < q) := by
          intro hijk
          apply h
          simp only [cpKeys, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons]
          exact ⟨b, by cases b <;> simp, i, hijk.1, j, hijk.2.1, k, hijk.2.2, rfl⟩
        rw [fixedFiniteValueTableProgram_run, List.idxOf_eq_length h]
        simp [cpCode, hijk])

@[simp] theorem cpProgram_run (b : Bool) (i j k : ℕ) :
    (cpProgram H).run (b, i, j, k) = cpCode H b i j k := rfl

/-! ### Recolouring a cluster -/

/-- One entry of the recolouring: the index `c` if the representative is `z`. -/
def recolourEntryProgram :
    Program ((ℕ × ℕ) × (List StepCode × (ℕ × ℕ))) ℕ (P (P N N) (P (L S) (P N N))) N := by
  let IE := P (P N N) (P (L S) (P N N))
  let e : Program _ (ℕ × ℕ) IE (P N N) := projectFirst _ _
  let r : Program _ (List StepCode × (ℕ × ℕ)) IE (P (L S) (P N N)) := projectSecond _ _
  let x := fstQ e
  let cx := sndQ e
  let pre := fstQ r
  let z := fstQ (sndQ r)
  let c := sndQ (sndQ r)
  let rep := codeRepProgram.comp (x.fanout pre)
  exact (selectByBool N).comp ((nEq rep z).fanout (c.fanout cx))

/-- `recolourCode` as a program: every colour index whose representative is `z` becomes `c`. -/
def recolourProgram :
    Program (List StepCode × (ℕ × ℕ) × List ℕ) (List ℕ) (P (L S) (P (P N N) (L N))) (L N) := by
  let IE := P (L S) (P (P N N) (L N))
  let pre : Program _ (List StepCode) IE (L S) := projectFirst _ _
  let zc := fstQ (projectSecond (L S) (P (P N N) (L N)))
  let col := sndQ (projectSecond (L S) (P (P N N) (L N)))
  let en := (enumerateFramedList N).comp col
  let att := (attachRetainedToFramedList (P N N) (P (L S) (P N N))).comp (en.fanout (pre.fanout zc))
  exact ((mapFramedList recolourEntryProgram).comp att).transport
    (fun p => recolourCode p.1 p.2.1.1 p.2.1.2 p.2.2) (by
      rintro ⟨pre, ⟨z, c⟩, col⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
          projectSecond_run,
        mapFramedList_run, attachRetainedToFramedList_run, enumerateFramedList_run, recolourCode,
        List.map_map]
      apply List.ext_getElem (by simp)
      intro i h₁ h₂
      simp +zetaDelta [recolourEntryProgram, nEq_run, codeRepProgram_run, selectByBool_run]
      by_cases h : codeRep pre i = z <;> simp [h])

@[simp] theorem recolourProgram_run (pre : List StepCode) (z c : ℕ) (col : List ℕ) :
    recolourProgram.run (pre, (z, c), col) = recolourCode pre z c col := rfl

/-! ### The replay of the coded run -/

abbrev PSE : BitEncoding PairState := P (L S) (P (L N) B_pairingProgram)
abbrev PEE : BitEncoding (StepCode × List Bool) := P S (L B_pairingProgram)

/-- One step of the replay, the shores attached to the step. -/
def pairStepFn (H : Matrix (Fin q) (Fin q) ℤ) (p : PairState × (StepCode × List Bool)) :
    PairState :=
  pairStep H p.2.2 p.1 p.2.1

/-- `pairStepFn` as a program. -/
def pairStepProgram (H : Matrix (Fin q) (Fin q) ℤ) :
    Program (PairState × (StepCode × List Bool)) PairState (P PSE PEE) PSE := by
  let IE := P PSE PEE
  let st : Program _ PairState IE PSE := projectFirst _ _
  let en : Program _ (StepCode × List Bool) IE PEE := projectSecond _ _
  let pre := fstQ st
  let col := fstQ (sndQ st)
  let done := sndQ (sndQ st)
  let s := fstQ en
  let sides := sndQ en
  let tag := fstQ s
  let z := fstQ (sndQ s)
  let u := fstQ (sndQ (sndQ s))
  let v := fstQ (sndQ (sndQ (sndQ s)))
  let gu := (selectFramedListGetD N 0).comp (u.fanout col)
  let gv := (selectFramedListGetD N 0).comp (v.fanout col)
  let gz := (selectFramedListGetD N 0).comp (z.fanout col)
  let sz := (selectFramedListGetD B_pairingProgram false).comp (z.fanout sides)
  let cond := bAnd (bNot done) (bAnd (nEq tag (constant IE N 2)) (bNot (nEq gu gv)))
  let c' := (cpProgram H).comp (sz.fanout (gz.fanout (gu.fanout gv)))
  let newPre := (appendFramedList S).comp (pre.fanout ((singletonFramedList S).comp s))
  let recol := recolourProgram.comp (pre.fanout ((z.fanout c').fanout col))
  let yes : Program _ PairState IE PSE := newPre.fanout (recol.fanout (constant IE B_pairingProgram true))
  let no : Program _ PairState IE PSE := newPre.fanout (col.fanout done)
  exact ((selectByBool PSE).comp (cond.fanout (yes.fanout no))).transport (pairStepFn H) (by
    rintro ⟨⟨pre, col, done⟩, ⟨t, z, u, v, e, f⟩, sides⟩
    simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      constant_run, selectByBool_run, selectFramedListGetD_run, bAnd_run, bNot_run, nEq_run,
      cpProgram_run, appendFramedList_run, singletonFramedList_run, recolourProgram_run,
      pairStepFn, pairStep, List.getD_eq_getElem?_getD]
    cases done <;> by_cases h2 : t = 2 <;> by_cases h3 : col[u]?.getD 0 = col[v]?.getD 0 <;>
      simp [h2, h3])

@[simp] theorem pairStepProgram_run (p : PairState × (StepCode × List Bool)) :
    (pairStepProgram H).run p = pairStepFn H p := rfl

theorem prod_size_fst {α β : Type} (A : BitEncoding α) (B' : BitEncoding β) (p : α × β) :
    A.size p.1 ≤ (prodBitEncoding A B').size p := by
  rw [prodBitEncoding_size]; omega

theorem prod_size_snd {α β : Type} (A : BitEncoding α) (B' : BitEncoding β) (p : α × β) :
    B'.size p.2 ≤ (prodBitEncoding A B').size p := by
  rw [prodBitEncoding_size]; omega

theorem list_size_bound {α : Type} (E : BitEncoding α) (l : List α) {len bound : ℕ}
    (hlen : l.length ≤ len) (h : ∀ a ∈ l, E.size a ≤ bound) :
    (L E).size l ≤ 2 * (len * (bound + 1) + 1) := by
  have := listBitEncoding_size_le E l bound h
  have : l.length * (bound + 1) ≤ len * (bound + 1) := Nat.mul_le_mul_right _ hlen
  change (listBitEncoding E).size l ≤ _
  omega

theorem pairStep_inv (H : Matrix (Fin q) (Fin q) ℤ) (initial : PairState) :
    ∀ consumed : List (StepCode × List Bool),
      (stateAfter (pairStepFn H) initial consumed).1 = initial.1 ++ consumed.map Prod.fst ∧
      (stateAfter (pairStepFn H) initial consumed).2.1.length = initial.2.1.length ∧
      ∀ c ∈ (stateAfter (pairStepFn H) initial consumed).2.1, c ∈ initial.2.1 ∨ c ≤ q := by
  intro consumed
  induction consumed using List.reverseRecOn with
  | nil => exact ⟨by simp, rfl, fun c hc => Or.inl hc⟩
  | append_singleton used entry ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [stateAfter_append_singleton]
    set st := stateAfter (pairStepFn H) initial used
    unfold pairStepFn pairStep
    split_ifs with hc
    · refine ⟨by simp [h1], by simp [recolourCode, h2], fun c hc' => ?_⟩
      simp only [recolourCode, List.mem_iff_getElem, List.length_mapIdx, List.getElem_mapIdx] at hc'
      obtain ⟨i, hi, rfl⟩ := hc'
      split_ifs
      · right
        unfold cpCode
        split_ifs
        · exact le_of_lt (Fin.isLt _)
        · exact Nat.zero_le _
      · exact h3 _ (List.getElem_mem hi)
    · exact ⟨by simp [h1], h2, h3⟩

theorem pairStep_prefixBound (H : Matrix (Fin q) (Fin q) ℤ) :
    IntermediateStateSizeBound PSE PEE (pairStepFn H)
      (monomialMajorant (16 * (natBitEncoding.size q + 4)) 2) := by
  intro initial entries consumed remaining hsplit
  simp only [monomialMajorant_eval]
  obtain ⟨h1, h2, h3⟩ := pairStep_inv H initial consumed
  set st := stateAfter (pairStepFn H) initial consumed
  set X := (inputEncoding PSE PEE).size (initial, entries) with hX
  have hinit : PSE.size initial ≤ X := prod_size_fst PSE (listBitEncoding PEE) (initial, entries)
  have hpre0 : (listBitEncoding stepCodeEncoding).size initial.1 ≤ X :=
    (prod_size_fst (listBitEncoding stepCodeEncoding)
      (prodBitEncoding (listBitEncoding natBitEncoding) boolBitEncoding) initial).trans hinit
  have hcol0 : (listBitEncoding natBitEncoding).size initial.2.1 ≤ X :=
    ((prod_size_fst (listBitEncoding natBitEncoding) boolBitEncoding initial.2).trans
      (prod_size_snd (listBitEncoding stepCodeEncoding)
        (prodBitEncoding (listBitEncoding natBitEncoding) boolBitEncoding) initial)).trans hinit
  have hcons : consumed.length ≤ X := by
    have := entriesLength_le_inputSize PSE PEE initial entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hcodes : (listBitEncoding stepCodeEncoding).size (consumed.map Prod.fst) ≤ 2 *
      (X * (X + 1) + 1) := by
    refine list_size_bound stepCodeEncoding _ (by simpa using hcons) fun c hc => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    have hpe : p ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hp
    exact (prod_size_fst stepCodeEncoding (listBitEncoding boolBitEncoding) p).trans
      (entrySize_le_inputSize PSE PEE initial hpe)
  have hpre : (listBitEncoding stepCodeEncoding).size st.1 ≤ X + 2 * (X * (X + 1) + 1) := by
    rw [h1]
    have := listBitEncoding_size_append stepCodeEncoding initial.1 (consumed.map Prod.fst)
    omega
  have hcol : (listBitEncoding natBitEncoding).size st.2.1 ≤ 2 *
      (X * (X + natBitEncoding.size q + 1) + 1) := by
    refine list_size_bound natBitEncoding _ (by
      rw [h2]; exact (length_le_listBitEncodingSize natBitEncoding _).trans hcol0) fun c hc => ?_
    rcases h3 c hc with hc | hc
    · have := elementSize_le_listBitEncodingSize natBitEncoding hc
      omega
    · have := natBitEncoding_size_mono hc
      omega
  have hst : PSE.size st = 2 * (listBitEncoding stepCodeEncoding).size st.1 + 1 +
      (2 * (listBitEncoding natBitEncoding).size st.2.1 + 1 + 1) := by
    show (prodBitEncoding (listBitEncoding stepCodeEncoding)
      (prodBitEncoding (listBitEncoding natBitEncoding) boolBitEncoding)).size st = _
    rw [prodBitEncoding_size, prodBitEncoding_size, boolBitEncoding_size]
  rw [hst]
  nlinarith

/-- **The replay of the coded run as a program**, on the shores, the coded steps and the
indices. -/
def codePairingProgram (H : Matrix (Fin q) (Fin q) ℤ) :
    Program (List Bool × List StepCode × List ℕ) (List ℕ) (P (L B_pairingProgram) (P (L S) (L N))) (L N) := by
  let IE := P (L B_pairingProgram) (P (L S) (L N))
  let sides : Program _ (List Bool) IE (L B_pairingProgram) := projectFirst _ _
  let codes := fstQ (projectSecond (L B_pairingProgram) (P (L S) (L N)))
  let col := sndQ (projectSecond (L B_pairingProgram) (P (L S) (L N)))
  let init : Program _ PairState IE PSE :=
    (constant IE (L S) []).fanout (col.fanout (constant IE B_pairingProgram false))
  let entries := (attachRetainedToFramedList S (L B_pairingProgram)).comp (codes.fanout sides)
  let fold := (threadedListFold PSE PEE (pairStepProgram H) _ 2 (pairStep_prefixBound H)).comp
    (init.fanout entries)
  exact (fstQ (sndQ fold)).transport (fun p => codePairing H p.1 p.2.1 p.2.2) (by
    rintro ⟨sides, codes, col⟩
    simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      constant_run, attachRetainedToFramedList_run, codePairing]
    show (List.foldl (fun st e => pairStepFn H (st, e)) ([], col, false)
      (codes.map fun c => (c, sides))).2.1 = _
    rw [List.foldl_map]
    rfl)

@[simp] theorem codePairingProgram_run (sides : List Bool) (codes : List StepCode)
    (col : List ℕ) : (codePairingProgram H).run (sides, codes, col) =
        codePairing H sides codes col :=
  rfl

/-! ### The partner map -/

abbrev PairingProgram.XE := P unaryNatBitEncoding EL

/-- One entry of the coded colouring with the new index from the replay. -/
def pairedEntryProgram :
    Program ((ℕ × ColourCode) × List ℕ) ColourCode (P (P N CE) (L N)) CE := by
  let IE := P (P N CE) (L N)
  let ic : Program _ (ℕ × ColourCode) IE (P N CE) := projectFirst _ _
  let col : Program _ (List ℕ) IE (L N) := projectSecond _ _
  let i := fstQ ic
  let c := sndQ ic
  exact (fstQ c).fanout (((selectFramedListGetD N 0).comp (i.fanout col)).fanout (sndQ (sndQ c)))

/-- **The coded partner map as a program**, along a run computed by `runP`. -/
def partnerProgram (H : Matrix (Fin q) (Fin q) ℤ)
    (runP : Program (ℕ × List (ℕ × ℕ)) (List StepCode) XE (L S)) :
    Program ((ℕ × List (ℕ × ℕ)) × List ColourCode) (List ColourCode) (P XE (L CE)) (L CE) := by
  let IE := P XE (L CE)
  let x : Program _ (ℕ × List (ℕ × ℕ)) IE XE := projectFirst _ _
  let w : Program _ (List ColourCode) IE (L CE) := projectSecond _ _
  let odd := oddListProgram.comp x
  let hasOdd := bNot (nEq ((lengthFramedList N).comp odd) (constant IE N 0))
  let flipped := flipAtProgram.comp (odd.fanout w)
  let sides := (mapFramedList (projectFirst B_pairingProgram (P N B_pairingProgram))).comp w
  let col := (mapFramedList (fstQ (projectSecond B_pairingProgram (P N B_pairingProgram)))).comp w
  let codes := runP.comp x
  let col' := (codePairingProgram H).comp (sides.fanout (codes.fanout col))
  let paired := (mapFramedList pairedEntryProgram).comp
    ((attachRetainedToFramedList (P N CE) (L N)).comp
        (((enumerateFramedList CE).comp w).fanout col'))
  exact ((selectByBool (L CE)).comp (hasOdd.fanout (flipped.fanout paired))).transport
    (fun p => partnerCode H (fun n e => runP.run (n, e)) p.1 p.2) (by
      rintro ⟨⟨n, edges⟩, w⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
          projectSecond_run,
        constant_run, selectByBool_run, bNot_run, nEq_run, lengthFramedList_run,
        oddListProgram_run, flipAtProgram_run, mapFramedList_run, codePairingProgram_run,
        attachRetainedToFramedList_run, enumerateFramedList_run, oddList_eq, comp_run_fun,
        projectFirst_run_fun]
      unfold partnerCode
      cases h : firstOdd n edges with
      | some v => simp [flipAt]
      | none =>
        simp only [Option.toList_none, List.length_nil, decide_true, Bool.not_true]
        simp only [Bool.false_eq_true, ite_false]
        apply List.ext_getElem (by simp)
        intro i h₁ h₂
        simp [pairedEntryProgram, List.getD_eq_getElem?_getD])

@[simp] theorem partnerProgram_run
    (runP : Program (ℕ × List (ℕ × ℕ)) (List StepCode) XE (L S))
    (x : ℕ × List (ℕ × ℕ)) (w : List ColourCode) :
    (partnerProgram H runP).run (x, w) = partnerCode H (fun n e => runP.run (n, e)) x w := rfl

end

end SymPlGH.Paper.RealHadamard
