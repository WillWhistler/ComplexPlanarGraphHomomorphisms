module

public import SymPlGH.Even.Direct.IdWordPrograms
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# The identifier word as a program

See Lemma 14.34. The reconstruction of the
identifier word from the records of the reduction by run steps is one threaded fold of a structured program over the
records (`idWordProgram`): its client decodes a record and runs its operation (`recClient`), an isolation of unmarked
orbits written as a chain of at most `|B|` identifiers read off a unary bound `B` (`isoIdsProgram`). Every record raises
the depth bound and writes nodes by a polynomial in its size, the bound and the depth bound (`idRecD_props`), so the
states are polynomial in the input of the fold (`idRec_prefixBound`). Its run is the reconstruction on the decorated
program with the widths bounded by `|B|` (`idWordProgram_run`), and below the bound the identifier word of the records
written on the decorated program (`idWordProgram_run_toDeco`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram
open SymPlGH.Algorithm.Bands

/-! ## The encoding of the records -/

/-- **The code of a record of the marked reduction**: a tag, two numbers, two bits and the slices. -/
def mrecCode : MRecord → ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool)
  | .iso w ρ m => (0, w, 0, ρ, m, [])
  | .move l s ρ => (1, l, s, ρ, false, [])
  | .batch k sl => (2, k, 0, false, false, sl)

/-- The record of a code. -/
def mrecDecode : ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool) → Option MRecord
  | (0, w, _, ρ, m, _) => some (.iso w ρ m)
  | (1, l, s, ρ, _, _) => some (.move l s ρ)
  | (2, k, _, _, _, sl) => some (.batch k sl)
  | _ => none

/-- The encoding of the code of a record. -/
abbrev mRCB : BitEncoding (ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool)) :=
  prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding BB (prodBitEncoding BB
    (listBitEncoding SlB)))))

/-- **The bit encoding of a record of the marked reduction.** -/
def mrecBits : BitEncoding MRecord where
  encode x := mRCB.encode (mrecCode x)
  decode bits := (mRCB.decode bits).bind mrecDecode
  decode_encode x := by
    rw [Computability.Encoding.decode_encode]
    cases x <;> rfl

/-- Read a record as its code (the same bits). -/
def mrecCodeProgram : Program MRecord (ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool)) mrecBits mRCB :=
  Structured.Program.ofEncodedWord mRCB (encodeAsBits mrecBits) mrecCode fun _ => rfl

/-- Running the program `mrecCodeProgram` on `x` returns `mrecCode x`. -/
@[simp] theorem mrecCodeProgram_run (x : MRecord) : mrecCodeProgram.run x = mrecCode x := rfl

/-- The bit size of a marked record is the size of its code. -/
theorem mrecBits_size (x : MRecord) : mrecBits.size x = mRCB.size (mrecCode x) := rfl

/-! ## The identifiers of an isolation -/

/-- The encoding of a unary bound. -/
abbrev UnitsB : BitEncoding (List Unit) := listBitEncoding unitBitEncoding

/-- `(t, (c, w, ρ)) ↦` the identifier at the offset `t` of an isolated interval of width `w` after `c`. -/
def isoIdProgram :
    Program (ℕ × (ℕ × ℕ × Bool)) ℕ (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB BB))) NB :=
  let I := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB BB))
  let t : Program _ ℕ I NB := projectFirst _ _
  let c : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let w : Program _ ℕ I NB := (projectFirst NB BB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let ρ : Program _ Bool I BB := (projectSecond NB BB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let c1 : Program _ ℕ I NB := add.comp (c.fanout (constant I NB 1))
  let r : Program _ ℕ I NB := subtract.comp ((subtract.comp (w.fanout (constant I NB 1))).fanout t)
  let mn : Program _ ℕ I NB := ifProgram (ltP t r) t r
  ifProgram ρ (add.comp (c1.fanout mn)) (add.comp (c1.fanout t))

/-- Running the program `isoIdProgram` on `(t, (c, w, ρ))` returns `if ρ then c + 1 + min t (w - 1 -
t) else c + 1 + t`. -/
theorem isoIdProgram_run (t c w : ℕ) (ρ : Bool) :
    isoIdProgram.run (t, (c, w, ρ)) = if ρ then c + 1 + min t (w - 1 - t) else c + 1 + t := by
  simp only [isoIdProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, add_run, subtract_run, ltP_run]
  cases ρ
  · rfl
  · simp only [↓reduceIte, decide_eq_true_eq]
    by_cases h : t < w - 1 - t
    · rw [ite_eq_left h, Nat.min_eq_left h.le]
    · rw [ite_eq_right h, Nat.min_eq_right (by omega)]

/-- `(a, b) ↦ min a b`. -/
def minProgram : Program (ℕ × ℕ) ℕ (prodBitEncoding NB NB) NB :=
  ifProgram (ltP (projectFirst NB NB) (projectSecond NB NB)) (projectFirst NB NB) (projectSecond NB NB)

/-- Running the program `minProgram` on `(a, b)` returns `min a b`. -/
theorem minProgram_run (a b : ℕ) : minProgram.run (a, b) = min a b := by
  simp only [minProgram, ifProgram_run, ltP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lessThan_run]
  by_cases h : a < b
  · simp [h, Nat.min_eq_left h.le]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]

/-- **The identifiers of an isolated interval**, input `((c, w, ρ), B)`: the width bounded by the length of the unary
bound `B`. -/
def isoIdsProgram : Program ((ℕ × ℕ × Bool) × List Unit) (List ℕ)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) UnitsB) LNB :=
  let I := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) UnitsB
  let c : Program _ ℕ I NB := (projectFirst NB _).comp (projectFirst _ _)
  let w : Program _ ℕ I NB := (projectFirst NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let ρ : Program _ Bool I BB := (projectSecond NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let B : Program _ (List Unit) I UnitsB := projectSecond _ _
  let lB : Program _ ℕ I NB := (lengthFramedList unitBitEncoding).comp B
  let w' : Program _ ℕ I NB := minProgram.comp (w.fanout lB)
  let idx : Program _ (List ℕ) I LNB :=
    (mapFramedList (projectFirst NB unitBitEncoding)).comp ((enumerateFramedList unitBitEncoding).comp
      ((projectFirst _ _).comp ((splitAtFramedList unitBitEncoding).comp (w'.fanout B))))
  (mapFramedList isoIdProgram).comp ((attachRetainedToFramedList NB _).comp (idx.fanout (c.fanout (w'.fanout ρ))))

/-- Running the program `isoIdsProgram` on `((c, w, ρ), B)` returns `isoIds c (min w B.length) ρ`. -/
theorem isoIdsProgram_run (c w : ℕ) (ρ : Bool) (B : List Unit) :
    isoIdsProgram.run ((c, w, ρ), B) = isoIds c (min w B.length) ρ := by
  simp only [isoIdsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    minProgram_run, lengthFramedList_run, splitAtFramedList_run, enumerateFramedList_run, mapFramedList_run,
    attachRetainedToFramedList_run, List.map_map]
  have hidx : ((List.take (min w B.length) B).mapIdx fun i e => (i, e)).map Prod.fst = List.range (min w B.length) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp
  unfold isoIds
  rw [← hidx, List.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply, projectFirst_run, isoIdProgram_run]

/-! ## One record -/

/-- The bit encoding of the identifier state. -/
abbrev idStB : BitEncoding IdStD := prodBitEncoding decoProgramBits (prodBitEncoding NB NB)

/-- The state of the fold of the reconstruction: the unary bound and the decorated state. -/
abbrev RStB : BitEncoding (List Unit × IdStD) := prodBitEncoding UnitsB idStB

/-- The step of the fold of the reconstruction. -/
def idRecS (x : (List Unit × IdStD) × MRecord) : List Unit × IdStD := (x.1.1, idRecD x.1.1.length x.1.2 x.2)

/-- One record of the reconstruction, as a program. -/
def recClient0 : Program ((List Unit × IdStD) × MRecord) (List Unit × IdStD) (prodBitEncoding RStB mrecBits) RStB :=
  let I := prodBitEncoding RStB mrecBits
  let B : Program _ (List Unit) I UnitsB := (projectFirst UnitsB idStB).comp (projectFirst _ _)
  let st : Program _ IdStD I idStB := (projectSecond UnitsB idStB).comp (projectFirst _ _)
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp st
  let root : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond _ _).comp st)
  let c : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond _ _).comp st)
  let code : Program _ (ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool)) I mRCB :=
    mrecCodeProgram.comp (projectSecond _ _)
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let b : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let ρ : Program _ Bool I BB := (projectFirst BB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp code)))
  let mk : Program _ Bool I BB := (projectFirst BB _).comp ((projectSecond BB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp ((projectSecond NB _).comp code))))
  let sl : Program _ (List (ℕ × ℕ × Bool)) I (listBitEncoding SlB) := (projectSecond BB _).comp
    ((projectSecond BB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))))
  let fin (q : Program _ (DecoProgram × ℕ) I pNB) (c' : Program _ ℕ I NB) : Program _ IdStD I idStB :=
    let r : Program _ (DecoProgram × ℕ) I pNB :=
      pushCopyProgram.comp ((((projectFirst _ NB).comp q).fanout root).fanout ((projectSecond _ NB).comp q))
    ((projectFirst _ NB).comp r).fanout (((projectSecond _ NB).comp r).fanout c')
  -- an isolation of marked orbits
  let u : Program _ (DecoProgram × ℕ) I pNB := pushIdProgram.comp (ps.fanout (constant I NB 0))
  let isoT : Program _ IdStD I idStB := fin (repProgram.comp (u.fanout a)) c
  -- an isolation of unmarked orbits
  let lB : Program _ ℕ I NB := (lengthFramedList unitBitEncoding).comp B
  let w' : Program _ ℕ I NB := minProgram.comp (a.fanout lB)
  let ids : Program _ (List ℕ) I LNB := isoIdsProgram.comp ((c.fanout (a.fanout ρ)).fanout B)
  let cnt : Program _ ℕ I NB := ifProgram ρ (divTwo.comp (add.comp (w'.fanout (constant I NB 1)))) w'
  let isoF : Program _ IdStD I idStB := fin (chainProgram.comp (ps.fanout ids)) (add.comp (c.fanout cnt))
  -- a move
  let mv : Program _ IdStD I idStB := fin (sliceNodeProgram.comp (ps.fanout (root.fanout (b.fanout (a.fanout ρ))))) c
  -- a batch
  let e : Program _ (DecoProgram × ℕ) I pNB := pushEmptyProgram.comp ps
  let bs : Program _ (DecoProgram × ℕ) I pNB := slicesNodeProgram.comp ((e.fanout root).fanout sl)
  let bt : Program _ IdStD I idStB := fin (repProgram.comp (bs.fanout a)) c
  B.fanout (ifProgram (eqP tag (constant I NB 0)) (ifProgram mk isoT isoF) (ifProgram (eqP tag (constant I NB 1)) mv bt))

/-- Running the program `recClient0` on `x` returns `idRecS x`. -/
theorem recClient0_run (x : (List Unit × IdStD) × MRecord) : recClient0.run x = idRecS x := by
  obtain ⟨⟨B, ps, root, c⟩, r⟩ := x
  cases r with
  | iso w ρ m =>
      cases m
      · simp only [recClient0, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ifProgram_run,
          eqP_run, constant_run, mrecCodeProgram_run, mrecCode, lengthFramedList_run, isoIdsProgram_run,
          chainProgram_run, pushCopyProgram_run', add_run, divTwo_run, minProgram_run]
        unfold idRecS idRecD isoCount
        cases ρ <;> rfl
      · simp only [recClient0, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ifProgram_run,
          eqP_run, constant_run, mrecCodeProgram_run, mrecCode, pushIdProgram_run, repProgram_run,
          pushCopyProgram_run']
        rfl
  | move l s ρ =>
      simp only [recClient0, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ifProgram_run,
        eqP_run, constant_run, mrecCodeProgram_run, mrecCode, sliceNodeProgram_run, pushCopyProgram_run']
      rfl
  | batch k sl =>
      simp only [recClient0, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ifProgram_run,
        eqP_run, constant_run, mrecCodeProgram_run, mrecCode, pushEmptyProgram_run, slicesNodeProgram_run,
        repProgram_run, pushCopyProgram_run']
      rfl

/-- **One record of the reconstruction**, its run the step. -/
def recClient : Program ((List Unit × IdStD) × MRecord) (List Unit × IdStD) (prodBitEncoding RStB mrecBits) RStB :=
  recClient0.transport idRecS recClient0_run

/-! ## The fold over the records -/

/-- Folding the identifier record program is folding the decorated identifier record step. -/
theorem foldl_idRecS (B : List Unit) : ∀ (rs : List MRecord) (st : IdStD),
    rs.foldl (fun s e => idRecS (s, e)) (B, st) = (B, rs.foldl (idRecD B.length) st)
  | [], _ => rfl
  | x :: rs, st => by
      rw [List.foldl_cons, List.foldl_cons, ← foldl_idRecS B rs]
      rfl

/-- The record node bound is monotone. -/
theorem recNodesD_mono {H H' E E' B B' : ℕ} (hH : H ≤ H') (hE : E ≤ E') (hB : B ≤ B') :
    recNodesD H E B ≤ recNodesD H' E' B' := by
  unfold recNodesD
  have : E * (2 * (H + 2 * E) + 4) ≤ E' * (2 * (H' + 2 * E') + 4) := Nat.mul_le_mul hE (by omega)
  omega

/-- The bit size of a record state is the sum of the sizes of its components with framing bits. -/
theorem rStB_size (B : List Unit) (st : IdStD) :
    RStB.size (B, st) = 2 * UnitsB.size B + 1 + (2 * decoProgramBits.size st.1 + 1 +
      (2 * natBitEncoding.size st.2.1 + 1 + natBitEncoding.size st.2.2)) := by
  simp only [prodBitEncoding_size]

/-- The bits of a record bound its numbers. -/
theorem recBitsOK_of_size {n : ℕ} (x : MRecord) (hx : mrecBits.size x ≤ n) : RecBitsOK n n x := by
  rw [mrecBits_size] at hx
  cases x with
  | iso w ρ b =>
      show w.bits.length ≤ n
      rw [Nat.size_eq_bits_len, ← natBitEncoding_size_eq_natSize]
      simp only [mrecCode, prodBitEncoding_size, NB] at hx
      omega
  | move l s ρ =>
      simp only [mrecCode, prodBitEncoding_size, NB] at hx
      exact ⟨by omega, by omega⟩
  | batch k sl =>
      simp only [mrecCode, prodBitEncoding_size, NB] at hx
      have hl : sl.length ≤ (listBitEncoding SlB).size sl := length_le_listBitEncodingSize SlB sl
      refine ⟨?_, by omega, fun y hy => ?_⟩
      · rw [Nat.size_eq_bits_len, ← natBitEncoding_size_eq_natSize]
        omega
      · have h1 : SlB.size y ≤ (listBitEncoding SlB).size sl := elementSize_le_listBitEncodingSize SlB hy
        have e3 : SlB.size y = 2 * natBitEncoding.size y.1 + 1 + (2 * natBitEncoding.size y.2.1 + 1 +
            boolBitEncoding.size y.2.2) := by simp only [prodBitEncoding_size, NB]
        exact ⟨by omega, by omega⟩

/-- The constant of the prefix bound of the reconstruction. -/
def idRecConstant : ℕ := 520000

/-- A quartic bound used for the identifier records. -/
theorem idRec_poly1 (n : ℕ) :
    n + n * (10 * n ^ 3 + 20 * n ^ 2 + 14 * n + 6) + 2 * (n + (n + 1) * (5 * n + 2)) + 8 ≤ 100 * (n + 1) ^ 4 := by
  nlinarith

/-- A quartic bound used for the identifier records. -/
theorem idRec_poly2 (n : ℕ) : n + (n + 1) * (n + 1) ≤ 100 * (n + 1) ^ 4 := by
  have h1 : (n + 1) * (n + 1) = (n + 1) ^ 2 := by ring
  have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  omega

/-- A cubic bound on the record nodes. -/
theorem idRec_poly3 (n : ℕ) : recNodesD (5 * n ^ 2 + 3 * n) n n ≤ 10 * n ^ 3 + 20 * n ^ 2 + 14 * n + 6 := by
  unfold recNodesD
  nlinarith

/-- A quadratic bound used for the identifier records. -/
theorem idRec_poly4 {n m : ℕ} (h : n ≤ m) :
    2 * n + 1 + (2 * (2 * (m * (6 * m + 13) + 1)) + 1 + (2 * m + 1 + m)) ≤ 50 * (m + 1) ^ 2 := by
  nlinarith

/-- `n * n + 1` is at most `(n + 1) ^ 2`. -/
theorem idRec_poly5 (n : ℕ) : n * n + 1 ≤ (n + 1) * (n + 1) := by nlinarith

/-- The intermediate states of the identifier record fold are bounded by a monomial in the input
size. -/
theorem idRec_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound RStB mrecBits idRecS (monomialMajorant idRecConstant 8) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding RStB mrecBits).size (st, entries) =
      2 * RStB.size st + 1 + (listBitEncoding mrecBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding RStB mrecBits).size (st, entries) = n at hin ⊢
  obtain ⟨B, ps, root, c⟩ := st
  have run : TM2ThreadedListFold.stateAfter idRecS (B, (ps, root, c)) consumed =
      (B, consumed.foldl (idRecD B.length) (ps, root, c)) := foldl_idRecS B consumed (ps, root, c)
  rw [run]
  have hst := rStB_size B (ps, root, c)
  simp only at hst
  have hB : B.length ≤ n := by
    have : B.length ≤ UnitsB.size B := length_le_listBitEncodingSize unitBitEncoding B
    omega
  have hL0 : ps.length ≤ n := by have := decoLength_le_size ps; omega
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize mrecBits entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  obtain ⟨m, hmdef⟩ : ∃ m, m = 100 * (n + 1) ^ 4 := ⟨_, rfl⟩
  have hsq : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hnm : n ≤ m := by omega
  have hF : FOK m ps := fOK_mono (fOK_of_size ps) (by omega)
  have hrec : ∀ x ∈ consumed, RecBitsOK m n x := by
    intro x hx
    have hx' : x ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hx
    have h1 : mrecBits.size x ≤ (listBitEncoding mrecBits).size entries :=
      elementSize_le_listBitEncodingSize mrecBits hx'
    exact RecBitsOK.mono hnm (recBitsOK_of_size x (by omega))
  -- the depth bound and the nodes
  have hδ : recDepthD n B.length ≤ 5 * n + 2 := by unfold recDepthD; omega
  have hH' : ps.length + consumed.length * recDepthD n B.length ≤ 5 * n ^ 2 + 3 * n := by
    have : consumed.length * recDepthD n B.length ≤ n * (5 * n + 2) := Nat.mul_le_mul hc hδ
    nlinarith
  have hN : recNodesD (ps.length + consumed.length * recDepthD n B.length) n B.length ≤
      recNodesD (5 * n ^ 2 + 3 * n) n n := recNodesD_mono hH' le_rfl hB
  have hN' := idRec_poly3 n
  have hcN : consumed.length * recNodesD (ps.length + consumed.length * recDepthD n B.length) n B.length ≤
      n * (10 * n ^ 3 + 20 * n ^ 2 + 14 * n + 6) := Nat.mul_le_mul hc (le_trans hN hN')
  have hD2 : (consumed.length + 1) * recDepthD n B.length ≤ (n + 1) * (5 * n + 2) := Nat.mul_le_mul (by omega) hδ
  have hpoly := idRec_poly1 n
  have hcB : (consumed.length + 1) * (B.length + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hpoly2 := idRec_poly2 n
  obtain ⟨g1, -, g3, g4, g5⟩ := foldl_idRecD_props B.length n consumed (ps, root, c) ps.length (depthLE_length _) hF
    (by simp only; omega) hrec (by simp only; omega) (by simp only; omega)
  simp only at g1 g5
  generalize consumed.foldl (idRecD B.length) (ps, root, c) = fin at g1 g3 g4 g5 ⊢
  have hLf : fin.1.length ≤ m := by omega
  have p1 := decoProgram_size_le g3
  have hfin := rStB_size B fin
  have q1 : fin.1.length * (6 * m + 13) ≤ m * (6 * m + 13) := Nat.mul_le_mul hLf (le_refl _)
  have hcm : consumed.length * B.length ≤ n * n := Nat.mul_le_mul hc hB
  have hc2 : natBitEncoding.size fin.2.2 ≤ m := by
    have h1 := natBitEncoding_size_mono g5
    have h2 := natBitEncoding_size_add_le c (consumed.length * B.length)
    have h3 := nsz_le_self (consumed.length * B.length)
    have h4 := idRec_poly5 n
    omega
  have q4 : m + 1 ≤ 101 * (n + 1) ^ 4 := by
    have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have q5 : 50 * (m + 1) ^ 2 ≤ 520000 * (n + 1) ^ 8 := by
    have := Nat.pow_le_pow_left q4 2
    have e : (101 * (n + 1) ^ 4) ^ 2 = 10201 * (n + 1) ^ 8 := by ring
    omega
  have q6 := idRec_poly4 hnm
  have hUB : UnitsB.size B ≤ n := by omega
  calc RStB.size (B, fin) ≤ 50 * (m + 1) ^ 2 := by omega
    _ ≤ 520000 * (n + 1) ^ 8 := q5
    _ = (monomialMajorant idRecConstant 8).eval n := by rw [monomialMajorant_eval, idRecConstant]

/-- **The identifier word of a list of records as a program**, input `(records, B)`: the word program and its root,
the widths of the isolations of unmarked orbits bounded by `|B|`. -/
def idWordProgram : Program (List MRecord × List Unit) (DecoProgram × ℕ)
    (prodBitEncoding (listBitEncoding mrecBits) UnitsB) pNB :=
  let I := prodBitEncoding (listBitEncoding mrecBits) UnitsB
  let init : Program _ (List Unit × IdStD) I RStB :=
    (projectSecond _ _).fanout (constant I idStB ([DecoNode.empty], 0, 0))
  let fold : Program _ (List Unit × IdStD) I RStB :=
    (threadedListFold RStB mrecBits recClient idRecConstant 8 idRec_prefixBound).comp (init.fanout (projectFirst _ _))
  let st : Program _ IdStD I idStB := (projectSecond UnitsB idStB).comp fold
  ((projectFirst _ _).comp st).fanout ((projectFirst NB NB).comp ((projectSecond _ _).comp st))

/-- Running the identifier word program returns the folded identifier records. -/
theorem idWordProgram_run (rs : List MRecord) (B : List Unit) :
    idWordProgram.run (rs, B) = ((rs.foldl (idRecD B.length) ([DecoNode.empty], 0, 0)).1,
      (rs.foldl (idRecD B.length) ([DecoNode.empty], 0, 0)).2.1) := by
  have h := foldl_idRecS B rs ([DecoNode.empty], 0, 0)
  simp only [idWordProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run]
  change ((rs.foldl (fun s e => idRecS (s, e)) (B, ([DecoNode.empty], 0, 0))).2.1,
    (rs.foldl (fun s e => idRecS (s, e)) (B, ([DecoNode.empty], 0, 0))).2.2.1) = _
  rw [h]

/-- **Below the bound, the program writes the identifier word of the records** on the decorated program. -/
theorem idWordProgram_run_toDeco (rs : List MRecord) (B : List Unit)
    (h : ∀ w ρ, MRecord.iso w ρ false ∈ rs → w ≤ B.length) :
    idWordProgram.run (rs, B) =
      (WProg.toDeco (rs.foldl idRecM ([.nil], 0, 0)).1, (rs.foldl idRecM ([.nil], 0, 0)).2.1) := by
  rw [idWordProgram_run]
  have e := foldl_idRecD_of_le h ([.nil], 0, 0)
  rw [show stToDeco ([.nil], 0, 0) = ([DecoNode.empty], 0, 0) from rfl] at e
  rw [e]
  rfl

/-- **Every isolation of unmarked orbits has width at most twice the identifiers used.** -/
theorem iso_width_le : ∀ (rs : List MRecord) (st : IdState), st.2.1 < st.1.length → ∀ w ρ,
    MRecord.iso w ρ false ∈ rs → w ≤ 2 * ((rs.foldl idRecM st).2.2 - st.2.2)
  | [], _, _, _, _, h => absurd h List.not_mem_nil
  | x :: rs, st, hst, w, ρ, h => by
      obtain ⟨h1, -, -, h4⟩ := idRecM_spec st hst x
      have hge := foldl_count_ge rs (idRecM st x) h1
      have hx := mrecCount_ge st.2.2 x
      rw [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h
      · rw [h4] at hge
        have := le_two_mul_isoCount w ρ
        simp only [mrecCount, Bool.false_eq_true, ↓reduceIte] at hge
        omega
      · have := iso_width_le rs (idRecM st x) h1 w ρ h
        rw [h4] at this hge
        omega

/-- **The identifier word from the run steps as a program**: with the budget `D` doubled, for a well-formed marked
system with at most `|D|` unmarked orbits, the word program of the identifiers from the run steps written on the
decorated program. -/
theorem idWordProgram_runRecords {S : System Bool} (hS : S.WF) (D : List Unit) (hD : unmarkedCount S ≤ D.length) :
    idWordProgram.run (runRecords S, D ++ D) = (WProg.toDeco (idWordR S).1, (idWordR S).2) := by
  refine idWordProgram_run_toDeco _ _ fun w ρ hw => ?_
  have h := iso_width_le (runRecords S) ([.nil], 0, 0) (by simp) w ρ hw
  have hc : ((runRecords S).foldl idRecM ([.nil], 0, 0)).2.2 = unmarkedCount S := unmarkedCountR_eq hS
  simp only at h
  rw [hc] at h
  rw [List.length_append]
  omega

end SymPlGH.Record.Direct.CompileProg
