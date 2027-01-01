module

public import SymPlGH.Even.Direct.IdWordDecoProps
public import SymPlGH.Even.Direct.Compile.CompileProgramCutsFold
public import SymPlGH.Even.Direct.LabelStartsProgram
public import SymPlGH.Even.Direct.Replay.ReplayStepProgram
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-!
# The operations of the reconstruction as programs

See Lemma 14.34. A cut copies only the partial nodes and returns full subtrees by address, and a repetition
is written by the binary digits of its count. The operations of the reconstruction of the identifier word on the
decorated program are structured programs: the pushes (`pushEmptyProgram`, `pushIdProgram`), a subword by two cuts of
`pieceProgram` (`idSliceProgram`, `sliceNodeProgram`), and three threaded folds, each with the depth bound
growing by a constant per entry and the program by a polynomial (`slices_prefixBound`, `rep_prefixBound`,
`chain_prefixBound`): the concatenation of slices (`slicesNodeProgram`), the repetition by the bits of the count from
the binary bits (`repProgram`) and the chain of identifiers (`chainProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram
open SymPlGH.Algorithm.Bands

/-! ## Sizes of decorated programs -/

/-- The bit size of a decorated node is the sum of the sizes of its code fields with framing bits. -/
theorem decoNodeBits_size (x : DecoNode) : decoNodeBits.size x = 2 * natBitEncoding.size (decoNodeCode x).1 + 1 +
    (2 * natBitEncoding.size (decoNodeCode x).2.1 + 1 + (2 * natBitEncoding.size (decoNodeCode x).2.2.1 + 1 +
      (2 * natBitEncoding.size (decoNodeCode x).2.2.2.1 + 1 + boolBitEncoding.size (decoNodeCode x).2.2.2.2))) := by
  show dCB.size (decoNodeCode x) = _
  simp only [prodBitEncoding_size]

/-- A bounded decorated node has bit size at most `6 m + 12`. -/
theorem decoNodeSize_le {m : ℕ} {x : DecoNode} (h : NodeBitsOK m x) : decoNodeBits.size x ≤ 6 * m + 12 := by
  have e3 := decoNodeBits_size x
  have t4 : natBitEncoding.size (decoNodeCode x).1 ≤ 3 :=
    (natBitEncoding_size_mono (decoTag_le x)).trans (size_le_of_lt_two_pow (by norm_num))
  have hb : boolBitEncoding.size (decoNodeCode x).2.2.2.2 = 1 := rfl
  obtain ⟨a, b, c⟩ := h
  omega

/-- **A decorated program with numbers of at most `m` bits** has at most `2 (|ps| (6 m + 13) + 1)` bits. -/
theorem decoProgram_size_le {ps : DecoProgram} {m : ℕ} (hF : FOK m ps) :
    decoProgramBits.size ps ≤ 2 * (ps.length * (6 * m + 13) + 1) :=
  listBitEncoding_size_le _ _ _ fun x hx => decoNodeSize_le (hF x hx)

/-- **The numbers of a decorated program have at most as many bits as the program.** -/
theorem fOK_of_size (ps : DecoProgram) : FOK (decoProgramBits.size ps) ps := by
  intro x hx
  have h1 : decoNodeBits.size x ≤ decoProgramBits.size ps := elementSize_le_listBitEncodingSize decoNodeBits hx
  have e3 := decoNodeBits_size x
  omega

/-- The length of a decorated program is at most its bit size. -/
theorem decoLength_le_size (ps : DecoProgram) : ps.length ≤ decoProgramBits.size ps :=
  length_le_listBitEncodingSize decoNodeBits ps

/-! ## Pushes and subwords -/

/-- `ps ↦ push ps .empty`. -/
def pushEmptyProgram : Program DecoProgram (DecoProgram × ℕ) decoProgramBits pNB :=
  let I := decoProgramBits
  let ps : Program _ DecoProgram I decoProgramBits := Program.identity _
  let codes : Program _ (List (ℕ × ℕ × ℕ × ℕ × Bool)) I (listBitEncoding dCB) :=
    constant I (listBitEncoding dCB) [(0, 0, 0, 0, false)]
  let node : Program _ DecoProgram I decoProgramBits :=
    Structured.Program.ofEncodedWord decoProgramBits ((encodeAsBits (listBitEncoding dCB)).comp codes)
      (fun _ => [DecoNode.empty]) fun _ => by
        simp only [Program.comp_run, encodeAsBits_run, constant_run, codes]
        exact listBitEncoding_encode_map_of_encode_eq decoNodeBits dCB decoNodeCode (fun _ => rfl) [DecoNode.empty]
  ((appendFramedList decoNodeBits).comp (ps.fanout node)).fanout ((lengthFramedList decoNodeBits).comp ps)

/-- Running the program `pushEmptyProgram` on `ps` returns `push ps .empty`. -/
theorem pushEmptyProgram_run (ps : DecoProgram) : pushEmptyProgram.run ps = push ps .empty := by
  simp [pushEmptyProgram, push, appendFramedList_run, lengthFramedList_run]

/-- `(ps, c) ↦ push ps (idLetter c)`. -/
def pushIdProgram : Program (DecoProgram × ℕ) (DecoProgram × ℕ) pNB pNB :=
  pushStartProgram.comp ((projectFirst _ _).fanout ((projectSecond _ _).fanout (constant pNB NB 0)))

/-- Running the program `pushIdProgram` on `(ps, c)` returns `push ps (idLetter c)`. -/
theorem pushIdProgram_run (ps : DecoProgram) (c : ℕ) : pushIdProgram.run (ps, c) = push ps (idLetter c) := by
  simp only [pushIdProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    pushStartProgram_run]
  rfl

/-- Running the push copy program pushes a concatenation. -/
theorem pushCopyProgram_run' (q : DecoProgram × ℕ) (b : ℕ) : pushCopyProgram.run (q, b) = push q.1 (.cat q.2 b) :=
  pushCopyProgram_run q.1 q.2 b

/-- `(ps, (i, s, l)) ↦ idSliceD ps i s l`, by two cuts. -/
def idSliceProgram :
    Program (DecoProgram × (ℕ × ℕ × ℕ)) (DecoProgram × ℕ) (prodBitEncoding decoProgramBits CodeB) pNB :=
  let I := prodBitEncoding decoProgramBits CodeB
  let ps : Program _ DecoProgram I decoProgramBits := projectFirst _ _
  let i : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let s : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let l : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let p1 : Program _ (DecoProgram × ℕ) I pNB :=
    pieceProgram.comp (ps.fanout (i.fanout (s.fanout (constant I BB false))))
  pieceProgram.comp (((projectFirst _ NB).comp p1).fanout (((projectSecond _ NB).comp p1).fanout
    (l.fanout (constant I BB true))))

/-- Running the program `idSliceProgram` on `(ps, (i, s, l))` returns `idSliceD ps i s l`. -/
theorem idSliceProgram_run (ps : DecoProgram) (i s l : ℕ) : idSliceProgram.run (ps, (i, s, l)) = idSliceD ps i s l := by
  simp only [idSliceProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    pieceProgram_run]
  rfl

/-- The bit encoding of a slice. -/
abbrev SlB : BitEncoding (ℕ × ℕ × Bool) := prodBitEncoding NB (prodBitEncoding NB BB)

/-- `(ps, (root, sl)) ↦ sliceNodeD ps root sl`. -/
def sliceNodeProgram : Program (DecoProgram × (ℕ × (ℕ × ℕ × Bool))) (DecoProgram × ℕ)
    (prodBitEncoding decoProgramBits (prodBitEncoding NB SlB)) pNB :=
  let I := prodBitEncoding decoProgramBits (prodBitEncoding NB SlB)
  let ps : Program _ DecoProgram I decoProgramBits := projectFirst _ _
  let root : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let sl : Program _ (ℕ × ℕ × Bool) I SlB := (projectSecond NB _).comp (projectSecond _ _)
  let s : Program _ ℕ I NB := (projectFirst NB _).comp sl
  let l : Program _ ℕ I NB := (projectFirst NB BB).comp ((projectSecond NB _).comp sl)
  let ρ : Program _ Bool I BB := (projectSecond NB BB).comp ((projectSecond NB _).comp sl)
  let q : Program _ (DecoProgram × ℕ) I pNB := idSliceProgram.comp (ps.fanout (root.fanout (s.fanout l)))
  ifProgram ρ (pushDualProgram.comp q) q

/-- Running the program `sliceNodeProgram` on `(ps, (root, sl))` returns `sliceNodeD ps root sl`. -/
theorem sliceNodeProgram_run (ps : DecoProgram) (root : ℕ) (sl : ℕ × ℕ × Bool) :
    sliceNodeProgram.run (ps, (root, sl)) = sliceNodeD ps root sl := by
  obtain ⟨s, l, ρ⟩ := sl
  simp only [sliceNodeProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    idSliceProgram_run]
  unfold sliceNodeD
  cases ρ
  · rfl
  · simp only [↓reduceIte]
    rw [← Prod.mk.eta (p := idSliceD ps root s l), pushDualProgram_run]

/-! ## The concatenation of slices -/

/-- The bit encoding of the slices state. -/
abbrev sNB : BitEncoding ((DecoProgram × ℕ) × ℕ) := prodBitEncoding pNB NB

/-- The step of the concatenation of slices, the address of the sliced word carried. -/
def slicesStepS (x : ((DecoProgram × ℕ) × ℕ) × (ℕ × ℕ × Bool)) : (DecoProgram × ℕ) × ℕ :=
  (slicesStepD x.1.2 x.1.1 x.2, x.1.2)

/-- One slice of a concatenation, as a program. -/
def slicesClient0 : Program (((DecoProgram × ℕ) × ℕ) × (ℕ × ℕ × Bool)) ((DecoProgram × ℕ) × ℕ)
    (prodBitEncoding sNB SlB) sNB :=
  let I := prodBitEncoding sNB SlB
  let ps : Program _ DecoProgram I decoProgramBits :=
    (projectFirst _ NB).comp ((projectFirst _ NB).comp (projectFirst _ _))
  let acc : Program _ ℕ I NB := (projectSecond decoProgramBits NB).comp ((projectFirst _ NB).comp (projectFirst _ _))
  let root : Program _ ℕ I NB := (projectSecond pNB NB).comp (projectFirst _ _)
  let sl : Program _ (ℕ × ℕ × Bool) I SlB := projectSecond _ _
  let q : Program _ (DecoProgram × ℕ) I pNB := sliceNodeProgram.comp (ps.fanout (root.fanout sl))
  (pushCopyProgram.comp ((((projectFirst _ NB).comp q).fanout acc).fanout ((projectSecond _ NB).comp q))).fanout root

/-- Running the program `slicesClient0` on `x` returns `slicesStepS x`. -/
theorem slicesClient0_run (x : ((DecoProgram × ℕ) × ℕ) × (ℕ × ℕ × Bool)) : slicesClient0.run x = slicesStepS x := by
  obtain ⟨⟨⟨ps, acc⟩, root⟩, sl⟩ := x
  simp only [slicesClient0, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    sliceNodeProgram_run, pushCopyProgram_run']
  rfl

/-- **One slice of a concatenation**, its run the step. -/
def slicesClient : Program (((DecoProgram × ℕ) × ℕ) × (ℕ × ℕ × Bool)) ((DecoProgram × ℕ) × ℕ)
    (prodBitEncoding sNB SlB) sNB :=
  slicesClient0.transport slicesStepS slicesClient0_run

/-- Folding the slices step program is folding the slices step. -/
theorem foldl_slicesStepS : ∀ (sls : List (ℕ × ℕ × Bool)) (ps : DecoProgram) (acc root : ℕ),
    sls.foldl (fun st e => slicesStepS (st, e)) ((ps, acc), root) = (slicesNodeD ps root acc sls, root)
  | [], _, _, _ => rfl
  | sl :: rest, ps, acc, root => by
      rw [List.foldl_cons, foldl_slicesStepS rest]
      rfl

/-- The bit size of the slices state is the sum of the sizes of its components with framing bits. -/
theorem sNB_size (st : (DecoProgram × ℕ) × ℕ) :
    sNB.size st = 2 * (2 * decoProgramBits.size st.1.1 + 1 + natBitEncoding.size st.1.2) + 1 +
      natBitEncoding.size st.2 := by
  simp only [prodBitEncoding_size]

/-- The constant of the prefix bound of the concatenation of slices. -/
def slicesConstant : ℕ := 110000

/-- The intermediate states of the slices fold are bounded by a monomial in the input size. -/
theorem slices_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound sNB SlB slicesStepS (monomialMajorant slicesConstant 4) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding sNB SlB).size (st, entries) =
      2 * sNB.size st + 1 + (listBitEncoding SlB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding sNB SlB).size (st, entries) = n at hin ⊢
  obtain ⟨⟨ps, acc⟩, root⟩ := st
  have run : TM2ThreadedListFold.stateAfter slicesStepS ((ps, acc), root) consumed =
      (slicesNodeD ps root acc consumed, root) := foldl_slicesStepS consumed ps acc root
  rw [run]
  have hst := sNB_size ((ps, acc), root)
  simp only at hst
  obtain ⟨m, hmdef⟩ : ∃ m, m = 20 * (n + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hnm : n ≤ m := by omega
  have hL0 : ps.length ≤ n := by have := decoLength_le_size ps; omega
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize SlB entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hF : FOK m ps := fOK_mono (fOK_of_size ps) (by omega)
  have hr : natBitEncoding.size root ≤ m := by omega
  have ha : natBitEncoding.size acc ≤ m := by omega
  have hE : ∀ sl ∈ consumed, natBitEncoding.size sl.1 ≤ m ∧ natBitEncoding.size sl.2.1 ≤ m := by
    intro sl hsl
    have hsl' : sl ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hsl
    have h1 : SlB.size sl ≤ (listBitEncoding SlB).size entries := elementSize_le_listBitEncodingSize SlB hsl'
    have e3 : SlB.size sl = 2 * natBitEncoding.size sl.1 + 1 + (2 * natBitEncoding.size sl.2.1 + 1 +
        boolBitEncoding.size sl.2.2) := by simp only [prodBitEncoding_size]
    omega
  have hbig : ps.length + consumed.length * (2 * (ps.length + 2 * consumed.length) + 4) +
      2 * (ps.length + 2 * consumed.length) + 4 ≤ m := by
    have : consumed.length * (2 * (ps.length + 2 * consumed.length) + 4) ≤ n * (6 * n + 4) :=
      Nat.mul_le_mul hc (by omega)
    have h2 : n * (6 * n + 4) + 7 * n + 4 ≤ 20 * (n + 1) ^ 2 := by nlinarith
    omega
  obtain ⟨-, g1, -, g3, g4⟩ := slicesNodeD_props root hr consumed ps acc ps.length (depthLE_length _) hF ha hE hbig
  generalize slicesNodeD ps root acc consumed = fin at g1 g3 g4 ⊢
  have hLf : fin.1.length ≤ m := by
    have : consumed.length * (2 * (ps.length + 2 * consumed.length) + 4) ≤ m := by omega
    omega
  have p1 := decoProgram_size_le g3
  have hfin := sNB_size (fin, root)
  simp only at hfin
  have q1 : fin.1.length * (6 * m + 13) ≤ m * (6 * m + 13) := Nat.mul_le_mul hLf (le_refl _)
  have q4 : m + 1 ≤ 41 * (n + 1) ^ 2 := by rw [hmdef]; nlinarith
  have q5 : 60 * (m + 1) ^ 2 ≤ 110000 * (n + 1) ^ 4 := by
    have := Nat.pow_le_pow_left q4 2
    have e : (41 * (n + 1) ^ 2) ^ 2 = 1681 * (n + 1) ^ 4 := by ring
    omega
  have q6 : 8 * (m * (6 * m + 13)) + 3 * m + 11 ≤ 60 * (m + 1) ^ 2 := by nlinarith
  calc sNB.size (fin, root) ≤ 60 * (m + 1) ^ 2 := by omega
    _ ≤ 110000 * (n + 1) ^ 4 := q5
    _ = (monomialMajorant slicesConstant 4).eval n := by rw [monomialMajorant_eval, slicesConstant]

/-- **The concatenation of slices**, input `(((ps, acc), root), slices)`. -/
def slicesNodeProgram : Program (((DecoProgram × ℕ) × ℕ) × List (ℕ × ℕ × Bool)) (DecoProgram × ℕ)
    (prodBitEncoding sNB (listBitEncoding SlB)) pNB :=
  (projectFirst pNB NB).comp (threadedListFold sNB SlB slicesClient slicesConstant 4 slices_prefixBound)

/-- Running the program `slicesNodeProgram` on `((q, root), sls)` returns `slicesNodeD q.1 root q.2
sls`. -/
theorem slicesNodeProgram_run (q : DecoProgram × ℕ) (root : ℕ) (sls : List (ℕ × ℕ × Bool)) :
    slicesNodeProgram.run ((q, root), sls) = slicesNodeD q.1 root q.2 sls := by
  obtain ⟨ps, acc⟩ := q
  simp only [slicesNodeProgram, Program.comp_run, projectFirst_run]
  exact congrArg Prod.fst (foldl_slicesStepS sls ps acc root)

/-! ## Repetition by the bits of the count -/

/-- The bound of a carried state of a decorated fold. -/
theorem sNB_size_le {st : (DecoProgram × ℕ) × ℕ} {m n : ℕ} (hm : m = 20 * (n + 1) ^ 2) (hF : FOK m st.1.1)
    (hL : st.1.1.length ≤ m) (h1 : natBitEncoding.size st.1.2 ≤ m) (h2 : natBitEncoding.size st.2 ≤ m) :
    sNB.size st ≤ 110000 * (n + 1) ^ 4 := by
  have p1 := decoProgram_size_le hF
  have hfin := sNB_size st
  have q1 : st.1.1.length * (6 * m + 13) ≤ m * (6 * m + 13) := Nat.mul_le_mul hL (le_refl _)
  have q4 : m + 1 ≤ 41 * (n + 1) ^ 2 := by
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have q5 : 60 * (m + 1) ^ 2 ≤ 110000 * (n + 1) ^ 4 := by
    have := Nat.pow_le_pow_left q4 2
    have e : (41 * (n + 1) ^ 2) ^ 2 = 1681 * (n + 1) ^ 4 := by ring
    omega
  have q6 : 8 * (m * (6 * m + 13)) + 3 * m + 11 ≤ 60 * (m + 1) ^ 2 := by nlinarith
  omega

/-- The bound of a decorated program with an address. -/
theorem pNB_size_le {st : DecoProgram × ℕ} {m n : ℕ} (hm : m = 20 * (n + 1) ^ 2) (hF : FOK m st.1)
    (hL : st.1.length ≤ m) (h1 : natBitEncoding.size st.2 ≤ m) : pNB.size st ≤ 110000 * (n + 1) ^ 4 := by
  have p1 := decoProgram_size_le hF
  have hfin : pNB.size st = 2 * decoProgramBits.size st.1 + 1 + natBitEncoding.size st.2 := prodBitEncoding_size _ _ _
  have q1 : st.1.length * (6 * m + 13) ≤ m * (6 * m + 13) := Nat.mul_le_mul hL (le_refl _)
  have q4 : m + 1 ≤ 41 * (n + 1) ^ 2 := by
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have q5 : 60 * (m + 1) ^ 2 ≤ 110000 * (n + 1) ^ 4 := by
    have := Nat.pow_le_pow_left q4 2
    have e : (41 * (n + 1) ^ 2) ^ 2 = 1681 * (n + 1) ^ 4 := by ring
    omega
  have q6 : 8 * (m * (6 * m + 13)) + 3 * m + 11 ≤ 60 * (m + 1) ^ 2 := by nlinarith
  omega

/-- The step of a repetition, the repeated address carried. -/
def repStepS (x : ((DecoProgram × ℕ) × ℕ) × Bool) : (DecoProgram × ℕ) × ℕ := (repStepD x.1.2 x.1.1 x.2, x.1.2)

/-- One bit of a repetition, as a program. -/
def repClient0 : Program (((DecoProgram × ℕ) × ℕ) × Bool) ((DecoProgram × ℕ) × ℕ) (prodBitEncoding sNB BB) sNB :=
  let I := prodBitEncoding sNB BB
  let ps : Program _ DecoProgram I decoProgramBits :=
    (projectFirst _ NB).comp ((projectFirst _ NB).comp (projectFirst _ _))
  let cur : Program _ ℕ I NB := (projectSecond decoProgramBits NB).comp ((projectFirst _ NB).comp (projectFirst _ _))
  let a : Program _ ℕ I NB := (projectSecond pNB NB).comp (projectFirst _ _)
  let b : Program _ Bool I BB := projectSecond _ _
  let d : Program _ (DecoProgram × ℕ) I pNB := pushCopyProgram.comp ((ps.fanout cur).fanout cur)
  let e : Program _ (DecoProgram × ℕ) I pNB :=
    pushCopyProgram.comp ((((projectFirst _ NB).comp d).fanout ((projectSecond _ NB).comp d)).fanout a)
  (ifProgram b e d).fanout a

/-- Running the program `repClient0` on `x` returns `repStepS x`. -/
theorem repClient0_run (x : ((DecoProgram × ℕ) × ℕ) × Bool) : repClient0.run x = repStepS x := by
  obtain ⟨⟨⟨ps, cur⟩, a⟩, b⟩ := x
  simp only [repClient0, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ifProgram_run,
    pushCopyProgram_run']
  unfold repStepS repStepD
  cases b <;> rfl

/-- **One bit of a repetition**, its run the step. -/
def repClient : Program (((DecoProgram × ℕ) × ℕ) × Bool) ((DecoProgram × ℕ) × ℕ) (prodBitEncoding sNB BB) sNB :=
  repClient0.transport repStepS repClient0_run

/-- Folding the repetition step program is folding the repetition step. -/
theorem foldl_repStepS (a : ℕ) : ∀ (bs : List Bool) (q : DecoProgram × ℕ),
    bs.foldl (fun st e => repStepS (st, e)) (q, a) = (bs.foldl (repStepD a) q, a)
  | [], _ => rfl
  | b :: bs, q => by
      rw [List.foldl_cons, List.foldl_cons, ← foldl_repStepS a bs]
      rfl

/-- The constant of the prefix bounds of the folds of the reconstruction. -/
def decoFoldConstant : ℕ := 110000

/-- The intermediate states of the repetition fold are bounded by a monomial in the input size. -/
theorem rep_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound sNB BB repStepS (monomialMajorant decoFoldConstant 4) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding sNB BB).size (st, entries) =
      2 * sNB.size st + 1 + (listBitEncoding BB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding sNB BB).size (st, entries) = n at hin ⊢
  obtain ⟨⟨ps, cur⟩, a⟩ := st
  have run : TM2ThreadedListFold.stateAfter repStepS ((ps, cur), a) consumed =
      (consumed.foldl (repStepD a) (ps, cur), a) := foldl_repStepS a consumed (ps, cur)
  rw [run]
  have hst := sNB_size ((ps, cur), a)
  simp only at hst
  obtain ⟨m, hmdef⟩ : ∃ m, m = 20 * (n + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hnm : n ≤ m := by omega
  have hL0 : ps.length ≤ n := by have := decoLength_le_size ps; omega
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize BB entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hF : FOK m ps := fOK_mono (fOK_of_size ps) (by omega)
  obtain ⟨-, g1, -, g3, g4⟩ := foldl_repStepD_props a (m := m) (by omega) consumed (ps, cur) ps.length
    (depthLE_length _) hF (by simp only; omega) (by simp only; omega)
  generalize consumed.foldl (repStepD a) (ps, cur) = fin at g1 g3 g4 ⊢
  simp only at g1
  have := sNB_size_le (st := (fin, a)) hmdef g3 (by simp only; omega) g4 (by simp only; omega)
  rw [monomialMajorant_eval, decoFoldConstant]
  exact this

/-- **A repetition by doubling**, input `((ps, a), n)`: the bits of `n` from the binary bits, most
significant first. -/
def repProgram : Program ((DecoProgram × ℕ) × ℕ) (DecoProgram × ℕ) sNB pNB :=
  let I := sNB
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ NB).comp (projectFirst _ _)
  let a : Program _ ℕ I NB := (projectSecond decoProgramBits NB).comp (projectFirst _ _)
  let n : Program _ ℕ I NB := projectSecond _ _
  let init : Program _ ((DecoProgram × ℕ) × ℕ) I sNB := (pushEmptyProgram.comp ps).fanout a
  let bits : Program _ (List Bool) I (listBitEncoding BB) := (reverseFramedList BB).comp (naturalBitsProgram.comp n)
  (projectFirst pNB NB).comp ((threadedListFold sNB BB repClient decoFoldConstant 4 rep_prefixBound).comp
    (init.fanout bits))

/-- Running the program `repProgram` on `(q, n)` returns `repD q.1 q.2 n`. -/
theorem repProgram_run (q : DecoProgram × ℕ) (n : ℕ) : repProgram.run (q, n) = repD q.1 q.2 n := by
  obtain ⟨ps, a⟩ := q
  simp only [repProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    pushEmptyProgram_run, naturalBitsProgram_run, reverseFramedList_run]
  rw [natBitEncoding_encode, TM2NatShift.encodeNat_eq_bits]
  exact congrArg Prod.fst (foldl_repStepS a n.bits.reverse (push ps .empty))

/-! ## Chains of identifiers -/

/-- The step of a chain. -/
def chainStepS (x : (DecoProgram × ℕ) × ℕ) : DecoProgram × ℕ := chainStepD x.1 x.2

/-- One identifier of a chain, as a program. -/
def chainClient0 : Program ((DecoProgram × ℕ) × ℕ) (DecoProgram × ℕ) (prodBitEncoding pNB NB) pNB :=
  let I := prodBitEncoding pNB NB
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ NB).comp (projectFirst _ _)
  let cur : Program _ ℕ I NB := (projectSecond decoProgramBits NB).comp (projectFirst _ _)
  let x : Program _ ℕ I NB := projectSecond _ _
  let u : Program _ (DecoProgram × ℕ) I pNB := pushIdProgram.comp (ps.fanout x)
  pushCopyProgram.comp ((((projectFirst _ NB).comp u).fanout cur).fanout ((projectSecond _ NB).comp u))

/-- Running the program `chainClient0` on `x` returns `chainStepS x`. -/
theorem chainClient0_run (x : (DecoProgram × ℕ) × ℕ) : chainClient0.run x = chainStepS x := by
  obtain ⟨⟨ps, cur⟩, y⟩ := x
  simp only [chainClient0, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    pushIdProgram_run, pushCopyProgram_run']
  rfl

/-- **One identifier of a chain**, its run the step. -/
def chainClient : Program ((DecoProgram × ℕ) × ℕ) (DecoProgram × ℕ) (prodBitEncoding pNB NB) pNB :=
  chainClient0.transport chainStepS chainClient0_run

/-- The intermediate states of the chain fold are bounded by a monomial in the input size. -/
theorem chain_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound pNB NB chainStepS (monomialMajorant decoFoldConstant 4) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding pNB NB).size (st, entries) =
      2 * pNB.size st + 1 + (listBitEncoding NB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding pNB NB).size (st, entries) = n at hin ⊢
  obtain ⟨ps, cur⟩ := st
  have run : TM2ThreadedListFold.stateAfter chainStepS (ps, cur) consumed = consumed.foldl chainStepD (ps, cur) := rfl
  rw [run]
  have hst : pNB.size (ps, cur) = 2 * decoProgramBits.size ps + 1 + natBitEncoding.size cur :=
    prodBitEncoding_size _ _ _
  obtain ⟨m, hmdef⟩ : ∃ m, m = 20 * (n + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hnm : n ≤ m := by omega
  have hL0 : ps.length ≤ n := by have := decoLength_le_size ps; omega
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize NB entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hF : FOK m ps := fOK_mono (fOK_of_size ps) (by omega)
  have hE : ∀ x ∈ consumed, natBitEncoding.size x ≤ m := by
    intro x hx
    have hx' : x ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hx
    have : natBitEncoding.size x ≤ (listBitEncoding NB).size entries := elementSize_le_listBitEncodingSize NB hx'
    omega
  obtain ⟨-, g1, -, g3, g4⟩ := foldl_chainStepD_props consumed (ps, cur) ps.length (depthLE_length _) hF
    (by simp only; omega) hE (by simp only; omega)
  generalize consumed.foldl chainStepD (ps, cur) = fin at g1 g3 g4 ⊢
  simp only at g1
  have hlen : fin.1.length ≤ m := by omega
  have := pNB_size_le hmdef g3 hlen g4
  rw [monomialMajorant_eval, decoFoldConstant]
  exact this

/-- **A chain of identifiers**, input `(ps, identifiers)`. -/
def chainProgram : Program (DecoProgram × List ℕ) (DecoProgram × ℕ) (prodBitEncoding decoProgramBits LNB) pNB :=
  (threadedListFold pNB NB chainClient decoFoldConstant 4 chain_prefixBound).comp
    ((pushEmptyProgram.comp (projectFirst _ _)).fanout (projectSecond _ _))

/-- Running the program `chainProgram` on `(ps, l)` returns `chainD ps l`. -/
theorem chainProgram_run (ps : DecoProgram) (l : List ℕ) : chainProgram.run (ps, l) = chainD ps l := by
  simp only [chainProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    pushEmptyProgram_run]
  rfl

end SymPlGH.Record.Direct.CompileProg
