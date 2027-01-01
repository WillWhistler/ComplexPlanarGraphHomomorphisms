module

public import SymPlGH.Even.Direct.FnValuePrograms
public import SymPlGH.Even.Direct.FnReduceProgram

/-!
# The value word from the run steps as a program

See Lemma 14.34. The reconstruction of the
values on addresses on the decorated program is one threaded fold of a structured program over the records of the run
steps (`valRecClient`): its client decodes a record and runs its operation, an isolation, a move, or a batch as the word
it repeats followed by the blocks of powers by doubling. Every record raises the depth bound by a constant times its
bits and writes polynomially many nodes, and the function program grows by composite nodes of bounded numbers
(`valRecFD_props`), so the states are polynomial in the input of the fold for all inputs (`valRec_prefixBound`). After
the reduction by run steps (`runRecordsFProgram`) it computes the value word from the run steps written on the decorated
program, with its function program (`valueWordFProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram
open SymPlGH.Algorithm.Bands

/-! ## The bits of a record -/

/-- The bit size of a sum is at most the sum of the sizes plus one per summand. -/
theorem nsz_sum_le : ∀ l : List ℕ, natBitEncoding.size l.sum ≤ (l.map fun v => natBitEncoding.size v + 1).sum
  | [] => by
      simp only [List.sum_nil, List.map_nil]
      exact le_of_eq rfl
  | a :: l => by
      have h1 := natBitEncoding_size_add_le a l.sum
      have h2 := nsz_sum_le l
      simp only [List.sum_cons, List.map_cons]
      omega

/-- The total length of the slices of a batch has at most as many bits as the slices. -/
theorem sliceSum_size_le (sl : List (ℕ × ℕ × Bool × ℕ)) :
    natBitEncoding.size (sl.map fun x => x.2.1).sum ≤ (listBitEncoding cSlB).size sl := by
  have h1 := nsz_sum_le (sl.map fun x => x.2.1)
  rw [List.map_map] at h1
  have h2 : (sl.map ((fun v => natBitEncoding.size v + 1) ∘ fun x => x.2.1)).sum ≤
      (sl.map fun x => cSlB.size x + 1).sum :=
    List.sum_le_sum fun x _ => by
      simp only [Function.comp_apply, prodBitEncoding_size, boolBitEncoding_size, NB]
      omega
  rw [listBitEncoding_size_eq_sum]
  omega

/-- **The bits of a record bound its numbers.** -/
theorem recBitsOKF_of_size {n : ℕ} (x : CRecord ℕ) (hx : crecBits.size x ≤ n) : RecBitsOKF n n x := by
  rw [crecBits_size] at hx
  cases x with
  | iso w ρ f =>
      simp only [crecCode, prodBitEncoding_size, NB] at hx
      refine ⟨?_, by omega⟩
      rw [Nat.size_eq_bits_len, ← natBitEncoding_size_eq_natSize]
      omega
  | move l s ρ f =>
      simp only [crecCode, prodBitEncoding_size, NB] at hx
      exact ⟨by omega, by omega, by omega⟩
  | batch k t sl img =>
      simp only [crecCode, prodBitEncoding_size, NB] at hx
      have hl : sl.length ≤ (listBitEncoding cSlB).size sl := length_le_listBitEncodingSize cSlB sl
      have hs := sliceSum_size_le sl
      refine ⟨?_, by omega, by omega, fun y hy => ?_, by omega⟩
      · rw [Nat.size_eq_bits_len, ← natBitEncoding_size_eq_natSize]
        omega
      · have h1 : cSlB.size y ≤ (listBitEncoding cSlB).size sl := elementSize_le_listBitEncodingSize cSlB hy
        have e3 : cSlB.size y = 2 * natBitEncoding.size y.1 + 1 + (2 * natBitEncoding.size y.2.1 + 1 +
            (2 * boolBitEncoding.size y.2.2.1 + 1 + natBitEncoding.size y.2.2.2)) := by
          simp only [prodBitEncoding_size, NB]
        exact ⟨by omega, by omega, by omega⟩

section Fold

variable {B : Type} (eB : BitEncoding B)

/-- The encoding of the state of the reconstruction on addresses: the decorated program, the current word and the
function program. -/
abbrev vStB : BitEncoding (ValStD B) := prodBitEncoding decoProgramBits (prodBitEncoding NB (fPB eB))

/-- One record of the reconstruction on addresses, as a program. -/
def valRecClient0 : Program (ValStD B × CRecord ℕ) (ValStD B) (prodBitEncoding (vStB eB) crecBits) (vStB eB) :=
  let I := prodBitEncoding (vStB eB) crecBits
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp (projectFirst _ _)
  let root : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond _ _).comp (projectFirst _ _))
  let fp : Program _ (List (FnNode B)) I (fPB eB) :=
    (projectSecond NB _).comp ((projectSecond _ _).comp (projectFirst _ _))
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I cRCB :=
    crecCodeProgram.comp (projectSecond _ _)
  let r1 : Program _ (ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I _ := (projectSecond NB _).comp code
  let r2 : Program _ (ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I _ := (projectSecond NB _).comp r1
  let r3 : Program _ (ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I _ := (projectSecond NB _).comp r2
  let r4 : Program _ (Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I _ := (projectSecond NB _).comp r3
  let r5 : Program _ (Bool × List (ℕ × ℕ × Bool × ℕ)) I _ := (projectSecond BB _).comp r4
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a : Program _ ℕ I NB := (projectFirst NB _).comp r1
  let b : Program _ ℕ I NB := (projectFirst NB _).comp r2
  let c : Program _ ℕ I NB := (projectFirst NB _).comp r3
  let ρ : Program _ Bool I BB := (projectFirst BB _).comp r4
  let img : Program _ Bool I BB := (projectFirst BB _).comp r5
  let sl : Program _ (List (ℕ × ℕ × Bool × ℕ)) I (listBitEncoding cSlB) := (projectSecond BB _).comp r5
  let fin (q : Program _ (DecoProgram × ℕ) I pNB) : Program _ (ValStD B) I (vStB eB) :=
    ((projectFirst _ NB).comp q).fanout (((projectSecond _ NB).comp q).fanout fp)
  -- an isolation
  let isoT : Program _ (ValStD B) I (vStB eB) := fin (isoDProgram.comp ((ps.fanout root).fanout (a.fanout c)))
  -- a move
  let mv : Program _ (ValStD B) I (vStB eB) :=
    fin (moveDProgram.comp ((ps.fanout root).fanout (a.fanout (b.fanout (ρ.fanout c)))))
  -- a batch
  let bq : Program _ (DecoProgram × ℕ) I pNB :=
    batchBaseDProgram.comp ((ps.fanout root).fanout (c.fanout (sl.fanout img)))
  let nimg : Program _ Bool I BB := ifProgram img (constant I BB false) (constant I BB true)
  let g : Program _ ((DecoProgram × ℕ) × (List (FnNode B) × Option ℕ)) I (geoQB eB) :=
    (geoWordDProgram eB).comp ((((projectFirst _ NB).comp bq).fanout fp).fanout
      (((c.fanout ((projectSecond _ NB).comp bq)).fanout nimg).fanout a))
  let gq : Program _ (DecoProgram × ℕ) I pNB := (projectFirst _ _).comp g
  let r : Program _ (DecoProgram × ℕ) I pNB :=
    pushCopyProgram.comp ((((projectFirst _ NB).comp gq).fanout root).fanout ((projectSecond _ NB).comp gq))
  let bt : Program _ (ValStD B) I (vStB eB) := ((projectFirst _ NB).comp r).fanout (((projectSecond _ NB).comp r).fanout
    ((projectFirst (fPB eB) _).comp ((projectSecond _ _).comp g)))
  ifProgram (eqP tag (constant I NB 0)) isoT (ifProgram (eqP tag (constant I NB 1)) mv bt)

/-- Running the program `valRecClient0 eB` on `x` returns `valRecFD x.1 x.2`. -/
theorem valRecClient0_run (x : ValStD B × CRecord ℕ) : (valRecClient0 eB).run x = valRecFD x.1 x.2 := by
  obtain ⟨⟨ps, root, fp⟩, r⟩ := x
  cases r with
  | iso w ρ f =>
      simp only [valRecClient0, ifProgram_run, eqP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, constant_run, crecCodeProgram_run, crecCode, isoDProgram_run]
      rfl
  | move l s ρ f =>
      simp only [valRecClient0, ifProgram_run, eqP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, constant_run, crecCodeProgram_run, crecCode, moveDProgram_run]
      rfl
  | batch k t sl img =>
      simp only [valRecClient0, ifProgram_run, eqP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, constant_run, crecCodeProgram_run, crecCode, batchBaseDProgram_run, geoWordDProgram_run,
        pushCopyProgram_run']
      cases img <;> rfl

/-- **One record of the reconstruction on addresses**, its run the record. -/
def valRecClient : Program (ValStD B × CRecord ℕ) (ValStD B) (prodBitEncoding (vStB eB) crecBits) (vStB eB) :=
  (valRecClient0 eB).transport (fun x => valRecFD x.1 x.2) (valRecClient0_run eB)

/-- The constant of the bound of the states of the reconstruction on addresses. -/
def valConstant : ℕ := 1100000

/-- A cubic bound on the value nodes. -/
theorem valRec_poly1 (n : ℕ) : valNodesD (7 * n ^ 2 + 4 * n) n ≤ 14 * n ^ 3 + 28 * n ^ 2 + 17 * n + 6 := by
  unfold valNodesD
  nlinarith

/-- A quartic bound used for the value fold. -/
theorem valRec_poly2 (n : ℕ) :
    n + n * (14 * n ^ 3 + 28 * n ^ 2 + 17 * n + 6) + 2 * (n + (n + 1) * (7 * n + 3)) + 8 ≤ 100 * (n + 1) ^ 4 := by
  nlinarith

/-- A quadratic bound used for the value fold. -/
theorem valRec_poly3 {n m : ℕ} (h : n ≤ m) :
    4 * (m * (6 * m + 13) + 1) + 2 + 2 * m + 2 * (m * (3 * m + 4 + 1) + 1) + n + 1 ≤ 100 * (m + 1) ^ 2 := by
  nlinarith

/-- The intermediate states of the value fold are bounded by a monomial in the input size. -/
theorem valRec_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (vStB eB) crecBits
      (fun x : ValStD B × CRecord ℕ => valRecFD x.1 x.2) (monomialMajorant valConstant 8) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding (vStB eB) crecBits).size (st, entries) =
      2 * (vStB eB).size st + 1 + (listBitEncoding crecBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding (vStB eB) crecBits).size (st, entries) = n at hin ⊢
  obtain ⟨ps, root, fp⟩ := st
  have run : TM2ThreadedListFold.stateAfter (fun x : ValStD B × CRecord ℕ => valRecFD x.1 x.2) (ps, root, fp)
      consumed = consumed.foldl valRecFD (ps, root, fp) := rfl
  rw [run]
  have hst : (vStB eB).size (ps, root, fp) = 2 * decoProgramBits.size ps + 1 +
      (2 * natBitEncoding.size root + 1 + (fPB eB).size fp) := by
    simp only [prodBitEncoding_size]
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize crecBits entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hL0 : ps.length ≤ n := by have := decoLength_le_size ps; omega
  have hfl : fp.length ≤ n := by
    have : fp.length ≤ (fPB eB).size fp := length_le_listBitEncodingSize (fnNodeBits eB) fp
    omega
  obtain ⟨m, hmdef⟩ : ∃ m, m = 100 * (n + 1) ^ 4 := ⟨_, rfl⟩
  have hsq : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hnm : n ≤ m := by omega
  have hF : FOK m ps := fOK_mono (fOK_of_size ps) (by omega)
  have hrec : ∀ x ∈ consumed, RecBitsOKF n n x := fun x hx => recBitsOKF_of_size x (by
    have hx' : x ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hx
    have := elementSize_le_listBitEncodingSize crecBits hx'
    omega)
  -- the depth bound and the nodes
  have hδ : valDepthD n = 7 * n + 3 := rfl
  have hH' : ps.length + consumed.length * valDepthD n ≤ 7 * n ^ 2 + 4 * n := by
    have : consumed.length * valDepthD n ≤ n * (7 * n + 3) := Nat.mul_le_mul hc (le_of_eq hδ)
    nlinarith
  have hN := valNodesD_mono (E := n) hH'
  have hN' := valRec_poly1 n
  have hcN : consumed.length * valNodesD (ps.length + consumed.length * valDepthD n) n ≤
      n * (14 * n ^ 3 + 28 * n ^ 2 + 17 * n + 6) := Nat.mul_le_mul hc (le_trans hN hN')
  have hD2 : (consumed.length + 1) * valDepthD n ≤ (n + 1) * (7 * n + 3) := Nat.mul_le_mul (by omega) (le_of_eq hδ)
  have hpoly := valRec_poly2 n
  have hL : natBitEncoding.size (fp.length + 2 * n * (consumed.length + 1)) + n + 1 ≤ m := by
    have h1 := nsz_le_self (fp.length + 2 * n * (consumed.length + 1))
    have h2 : 2 * n * (consumed.length + 1) ≤ 2 * n * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : n + 2 * n * (n + 1) + n + 1 ≤ 100 * (n + 1) ^ 4 := by nlinarith
    omega
  obtain ⟨g1, -, g3, g4, e, he, hel, hnodes⟩ := foldl_valRecFD_props n n (m := m) hnm consumed (ps, root, fp)
    ps.length (depthLE_length _) hF (by simp only; omega) hrec (by simp only; exact hL) (by simp only; omega)
  simp only at g1
  generalize consumed.foldl valRecFD (ps, root, fp) = fin at g1 g3 g4 he ⊢
  obtain ⟨ps', root', fp'⟩ := fin
  simp only at g1 g3 g4 he
  subst he
  have hLf : ps'.length ≤ m := by omega
  have p1 := decoProgram_size_le g3
  have q1 : ps'.length * (6 * m + 13) ≤ m * (6 * m + 13) := Nat.mul_le_mul hLf le_rfl
  -- the function program
  have hK : ∀ z ∈ e, (fnNodeBits eB).size z ≤ 3 * m + 4 := by
    intro z hz
    obtain ⟨a, c, rfl, ha, hc'⟩ := hnodes z hz
    rw [fnNodeBits_comp_size]
    omega
  have he1 : (fPB eB).size e ≤ 2 * (e.length * (3 * m + 4 + 1) + 1) :=
    listBitEncoding_size_le (fnNodeBits eB) e (3 * m + 4) hK
  have happ : (fPB eB).size (fp ++ e) + 2 = (fPB eB).size fp + (fPB eB).size e :=
    listBitEncoding_size_append (fnNodeBits eB) fp e
  have hel2 : e.length ≤ m := by
    have : 2 * n * consumed.length ≤ 2 * n * n := Nat.mul_le_mul_left _ hc
    have : 2 * n * n ≤ 100 * (n + 1) ^ 4 := by nlinarith
    omega
  have q2 : e.length * (3 * m + 4 + 1) ≤ m * (3 * m + 4 + 1) := Nat.mul_le_mul hel2 le_rfl
  have hfin : (vStB eB).size (ps', root', fp ++ e) = 2 * decoProgramBits.size ps' + 1 +
      (2 * natBitEncoding.size root' + 1 + (fPB eB).size (fp ++ e)) := by
    simp only [prodBitEncoding_size]
  have q4 : m + 1 ≤ 101 * (n + 1) ^ 4 := by
    have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have q5 : 100 * (m + 1) ^ 2 ≤ 1100000 * (n + 1) ^ 8 := by
    have := Nat.pow_le_pow_left q4 2
    have e' : (101 * (n + 1) ^ 4) ^ 2 = 10201 * (n + 1) ^ 8 := by ring
    omega
  have q6 := valRec_poly3 hnm
  rw [monomialMajorant_eval, valConstant]
  omega

/-- **The value word from the run steps as a program**: the reduction by run steps, then the reconstruction of the
values on addresses as one threaded fold over its records, from the empty word with the function program of the
reduction. -/
def valueWordFProgram : Program (System B) (ValStD B) (sysBE eB) (vStB eB) :=
  let I := sysBE eB
  let red : Program _ ((System ℕ × List (FnNode B)) × List (CRecord ℕ)) I (redFB eB) := runRecordsFProgram eB
  let fp : Program _ (List (FnNode B)) I (fPB eB) := (projectSecond sysNB _).comp ((projectFirst _ _).comp red)
  let rs : Program _ (List (CRecord ℕ)) I (listBitEncoding crecBits) := (projectSecond _ _).comp red
  let init : Program _ (ValStD B) I (vStB eB) :=
    (constant I decoProgramBits [DecoNode.empty]).fanout ((constant I NB 0).fanout fp)
  (threadedListFold (vStB eB) crecBits (valRecClient eB) valConstant 8 (valRec_prefixBound eB)).comp (init.fanout rs)

/-- **On a well-formed coded system the program computes the value word from the run steps** written on the decorated
program, with its root and its function program. -/
theorem valueWordFProgram_run {S : System B} (hS : S.WF) :
    (valueWordFProgram eB).run S = (WProg.toDeco (valueWordF S).1, (valueWordF S).2.1, (valueWordF S).2.2) := by
  obtain ⟨h1, h2⟩ := runRecordsFProgram_run eB hS
  simp only [valueWordFProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, threadedListFold_run, TM2ThreadedListFold.foldWords, valRecClient, Program.transport_run]
  rw [h1, h2]
  exact foldl_valRecFD (runRecordsF S).1 ([.nil], 0, (runRecordsF S).2)

end Fold

end SymPlGH.Record.Direct.CompileProg
