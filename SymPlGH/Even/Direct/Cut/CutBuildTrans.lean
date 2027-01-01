module

public import SymPlGH.Even.Direct.Cut.CutBuildNF
public import SymPlGH.Even.Direct.IdWordPrograms

/-!
# The value word as decorated nodes, as programs

Lemma 14.23 (a cut descends one path of the current program and writes the
two pieces at each node of it; a power or a whole block has one address; the words are references to earlier
words, of polynomial size).

* `keySliceStep`, `slicesProgram`: the subwords of the root of the value word at the slices of the runs
  (`WProg.sliceAll`), each cut out on the decorated program by the two cuts of `idSliceProgram`; a cut keeps
  the depth bound and adds at most `2 (depth + 1)` nodes, so every prefix state is polynomial in the input
  (`keySliceStep_prefixBound`).
* `repDeco_eq`, `repDecoProgram`, `constCopiesProgram`: `n` copies of a node by doubling are a fold over the binary
  digits of `n`, most significant first, by the doubling step `repClient`; the copies of a constant decorated letter.
* `transStepD`, `translateProgram`: the value word as decorated nodes (`translate`) by one threaded fold over its
  nodes read as decorated nodes; a node writes two nodes or the doubled copies of a constant letter, whose number is
  linear in the bit length of the length of its word, and lengths gain at most one bit per node, so every prefix state
  is polynomial in the input (`trStep_prefixBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands
open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.DecoProgram (DepthLE depthLE_length)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run LNB pNB sNB CodeB dCB FOK fOK_mono fOK_of_size
  decoLength_le_size decoProgram_size_le idSliceProgram idSliceProgram_run repClient rep_prefixBound
  decoFoldConstant foldl_repStepS decoCodeProgram decoCodeProgram_run lt_two_pow_of_size size_le_of_lt_two_pow
  listBitEncoding_size_eq_sum nsz_le_self)
open SymPlGH.Record.Direct.AccProg (fstP sndP fstP_run sndP_run two_mul_le_two_pow)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  consP consP_run addP addP_run notP notP_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The lengths of appended lists. -/
local macro "lensimp" : tactic => `(tactic| simp only [List.length_append, List.length_cons, List.length_nil])

/-! ## Arithmetic of the bounds -/

/-- A square bound used for the translation sizes. -/
theorem sq_le_pow_four (n c : ℕ) : (c * (n + 1) ^ 2 + 1) ^ 2 ≤ (c + 1) ^ 2 * (n + 1) ^ 4 := by
  have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : c * (n + 1) ^ 2 + 1 ≤ (c + 1) * (n + 1) ^ 2 := by nlinarith
  calc (c * (n + 1) ^ 2 + 1) ^ 2 ≤ ((c + 1) * (n + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = (c + 1) ^ 2 * (n + 1) ^ 4 := by ring

/-! ## The subwords of the root at the slices of the runs -/

/-- The encoding of the state of the slices: the decorated program, the nodes of the slices and the root. -/
abbrev sLB : BitEncoding ((DecoProgram × List ℕ) × ℕ) := prodBitEncoding (prodBitEncoding decoProgramBits LNB) NB

/-- **One slice**: the subword of the root at a key cut out on the decorated program, its node appended. -/
def keySliceStep (st : (DecoProgram × List ℕ) × ℕ) (k : ℕ × ℕ) : (DecoProgram × List ℕ) × ℕ :=
  (((idSliceD st.1.1 st.2 k.1 k.2).1, st.1.2 ++ [(idSliceD st.1.1 st.2 k.1 k.2).2]), st.2)

/-- **The slices on the decorated program are those of the word program** (`WProg.sliceAll`). -/
theorem foldl_keySliceStep (root : ℕ) : ∀ (ks : List (ℕ × ℕ)) (wp : WProg) (acc : List ℕ),
    ks.foldl keySliceStep ((WProg.toDeco wp, acc), root) =
      ((WProg.toDeco (WProg.sliceAll root wp ks).1, acc ++ (WProg.sliceAll root wp ks).2), root)
  | [], wp, acc => by simp [WProg.sliceAll]
  | k :: ks, wp, acc => by
      have h : keySliceStep ((WProg.toDeco wp, acc), root) k =
          ((WProg.toDeco (WProg.slice wp root k.1 k.2).1, acc ++ [(WProg.slice wp root k.1 k.2).2]), root) := by
        simp only [keySliceStep, idSliceD, WProg.slice_toDeco]
      rw [List.foldl_cons, h, foldl_keySliceStep root ks]
      simp [WProg.sliceAll]

/-- One slice, as a program. -/
def keySliceStepProgram0 : Program (((DecoProgram × List ℕ) × ℕ) × (ℕ × ℕ)) ((DecoProgram × List ℕ) × ℕ)
    (prodBitEncoding sLB (prodBitEncoding NB NB)) sLB :=
  let I := prodBitEncoding sLB (prodBitEncoding NB NB)
  let st : Program _ ((DecoProgram × List ℕ) × ℕ) I sLB := projectFirst _ _
  let k : Program _ (ℕ × ℕ) I (prodBitEncoding NB NB) := projectSecond _ _
  let root : Program _ ℕ I NB := sndP st
  let q : Program _ (DecoProgram × ℕ) I pNB := idSliceProgram.comp ((fstP (fstP st)).fanout (root.fanout k))
  ((fstP q).fanout (appP (sndP (fstP st)) (singleProgram (sndP q)))).fanout root

/-- Running the program `keySliceStepProgram0` on `x` returns `keySliceStep x.1 x.2`. -/
theorem keySliceStepProgram0_run (x : ((DecoProgram × List ℕ) × ℕ) × (ℕ × ℕ)) :
    keySliceStepProgram0.run x = keySliceStep x.1 x.2 := by
  obtain ⟨⟨⟨D, acc⟩, r⟩, s, l⟩ := x
  simp only [keySliceStepProgram0, Program.fanout_run, Program.comp_run, fstP_run, sndP_run, projectFirst_run,
    projectSecond_run, idSliceProgram_run, appP_run, singleProgram_run, keySliceStep]

/-- **One slice**, its run the step. -/
def keySliceStepProgram : Program (((DecoProgram × List ℕ) × ℕ) × (ℕ × ℕ)) ((DecoProgram × List ℕ) × ℕ)
    (prodBitEncoding sLB (prodBitEncoding NB NB)) sLB :=
  keySliceStepProgram0.transport (fun x => keySliceStep x.1 x.2) keySliceStepProgram0_run

/-- Folding the key slice step keeps the depth and number bounds. -/
theorem foldl_keySliceStep_props {m H : ℕ} : ∀ (ks : List (ℕ × ℕ)) (st : (DecoProgram × List ℕ) × ℕ),
    DepthLE st.1.1 H → FOK m st.1.1 → (∀ v ∈ st.1.2, natBitEncoding.size v ≤ m) → natBitEncoding.size st.2 ≤ m →
      (∀ k ∈ ks, natBitEncoding.size k.1 ≤ m ∧ natBitEncoding.size k.2 ≤ m) →
      st.1.1.length + ks.length * (2 * H + 2) + 2 * H + 3 ≤ m →
      DepthLE (ks.foldl keySliceStep st).1.1 H ∧ FOK m (ks.foldl keySliceStep st).1.1 ∧
        (∀ v ∈ (ks.foldl keySliceStep st).1.2, natBitEncoding.size v ≤ m) ∧
        (ks.foldl keySliceStep st).1.1.length ≤ st.1.1.length + ks.length * (2 * H + 2) ∧
        (ks.foldl keySliceStep st).1.2.length = st.1.2.length + ks.length ∧ (ks.foldl keySliceStep st).2 = st.2
  | [], st, hD, hF, hA, _, _, _ => ⟨hD, hF, hA, by simp, by simp, rfl⟩
  | k :: ks, st, hD, hF, hA, hr, hk, hm => by
      obtain ⟨hs, hl⟩ := hk k List.mem_cons_self
      simp only [List.length_cons] at hm
      have hsm := add_one_mul ks.length (2 * H + 2)
      obtain ⟨-, l1, d1, -, f1, s1⟩ := idSliceD_props st.1.1 st.2 k.1 k.2 hD hF (by omega) hr hs hl
      have e1 : (keySliceStep st k).1.1 = (idSliceD st.1.1 st.2 k.1 k.2).1 := rfl
      have e2 : (keySliceStep st k).1.2.length = st.1.2.length + 1 := by simp [keySliceStep]
      have e3 : (keySliceStep st k).2 = st.2 := rfl
      have hA1 : ∀ v ∈ (keySliceStep st k).1.2, natBitEncoding.size v ≤ m := by
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact hA v hv
        · rw [List.mem_singleton.mp hv]; exact s1
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := foldl_keySliceStep_props ks (keySliceStep st k) (by rw [e1]; exact d1)
        (by rw [e1]; exact f1) hA1 (by rw [e3]; exact hr) (fun k' h => hk k' (List.mem_cons_of_mem _ h))
        (by rw [e1]; omega)
      rw [e1] at b4
      rw [e3] at b6
      refine ⟨b1, b2, b3, ?_, ?_, b6⟩
      · simp only [List.foldl_cons, List.length_cons]
        omega
      · simp only [List.foldl_cons, List.length_cons]
        omega

/-- The constant of the prefix bound of the slices. -/
def keySlicesConstant : ℕ := 3000

/-- **Every prefix state of the slices is polynomial in the input**: a cut keeps the depth bound of the program (at
most its length) and adds at most twice the depth plus two nodes, its numbers below the length. -/
theorem keySliceStep_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound sLB (prodBitEncoding NB NB) (fun x => keySliceStep x.1 x.2)
      (monomialMajorant keySlicesConstant 4) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding sLB (prodBitEncoding NB NB)).size (st, entries) =
      2 * sLB.size st + 1 + (listBitEncoding (prodBitEncoding NB NB)).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding sLB (prodBitEncoding NB NB)).size (st, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => keySliceStep x.1 x.2) st consumed =
      consumed.foldl keySliceStep st := rfl
  rw [run]
  obtain ⟨⟨D, acc⟩, r⟩ := st
  have hs1 : sLB.size ((D, acc), r) = 2 * (2 * decoProgramBits.size D + 1 + LNB.size acc) + 1 +
      natBitEncoding.size r := by
    simp only [sLB, prodBitEncoding_size]
  obtain ⟨m, hm⟩ : ∃ m, m = 4 * (n + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hnm : n ≤ m := by omega
  have hlD : D.length ≤ n := by have := decoLength_le_size D; omega
  have hF : FOK m D := fOK_mono (fOK_of_size D) (by omega)
  have hA : ∀ v ∈ acc, natBitEncoding.size v ≤ m := fun v hv => by
    have : natBitEncoding.size v ≤ LNB.size acc := elementSize_le_listBitEncodingSize NB hv
    omega
  have hlA : acc.length ≤ LNB.size acc := length_le_listBitEncodingSize NB acc
  have hK : ∀ k ∈ consumed, natBitEncoding.size k.1 ≤ m ∧ natBitEncoding.size k.2 ≤ m := fun k hk => by
    have hmem : k ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hk
    have h1 := elementSize_le_listBitEncodingSize (prodBitEncoding NB NB) hmem
    have h2 : (prodBitEncoding NB NB).size k = 2 * natBitEncoding.size k.1 + 1 + natBitEncoding.size k.2 :=
      prodBitEncoding_size _ _ _
    omega
  have hlE := length_le_listBitEncodingSize (prodBitEncoding NB NB) entries
  have hc : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have hcn : consumed.length ≤ n := by omega
  have key : D.length + consumed.length * (2 * D.length + 2) + 2 * D.length + 3 ≤ m := by
    have : consumed.length * (2 * D.length + 2) ≤ n * (2 * n + 2) := Nat.mul_le_mul hcn (by omega)
    nlinarith
  obtain ⟨-, b2, b3, b4, b5, b6⟩ := foldl_keySliceStep_props consumed ((D, acc), r) (depthLE_length D) hF hA
    (by simp only; omega) hK key
  generalize consumed.foldl keySliceStep ((D, acc), r) = fin at b2 b3 b4 b5 b6 ⊢
  obtain ⟨⟨D', acc'⟩, r'⟩ := fin
  simp only at b2 b3 b4 b5 b6
  subst b6
  have e1 := decoProgram_size_le b2
  have e2 : LNB.size acc' ≤ 2 * (acc'.length * (m + 1) + 1) := listBitEncoding_size_le _ _ _ b3
  have e3 : sLB.size ((D', acc'), r') = 2 * (2 * decoProgramBits.size D' + 1 + LNB.size acc') + 1 +
      natBitEncoding.size r' := by
    simp only [sLB, prodBitEncoding_size]
  have hD' : D'.length ≤ m := by omega
  have hA' : acc'.length ≤ m := by omega
  have k1 : D'.length * (6 * m + 13) ≤ m * (6 * m + 13) := Nat.mul_le_mul hD' le_rfl
  have k2 : acc'.length * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul hA' le_rfl
  have k3 : 2 * (2 * (2 * (m * (6 * m + 13) + 1)) + 1 + 2 * (m * (m + 1) + 1)) + 1 + m ≤ 60 * (m + 1) ^ 2 := by
    nlinarith
  have k4 := sq_le_pow_four n 4
  rw [← hm] at k4
  rw [monomialMajorant_eval, keySlicesConstant]
  have : natBitEncoding.size r' ≤ m := by omega
  nlinarith

/-- **The subwords of the root at a list of slices, on the decorated program**, by one threaded fold. -/
def keySlicesFoldProgram : Program (((DecoProgram × List ℕ) × ℕ) × List (ℕ × ℕ)) ((DecoProgram × List ℕ) × ℕ)
    (prodBitEncoding sLB (listBitEncoding (prodBitEncoding NB NB))) sLB :=
  threadedListFold sLB (prodBitEncoding NB NB) keySliceStepProgram keySlicesConstant 4 keySliceStep_prefixBound

/-- **The subwords of the root at the slices** (`WProg.sliceAll`), input `((wp, root), keys)`: the decorated program of
the extended word program and the nodes of the slices. -/
def slicesProgram : Program ((WProg × ℕ) × List (ℕ × ℕ)) (DecoProgram × List ℕ)
    (prodBitEncoding (prodBitEncoding wProgBits NB) (listBitEncoding (prodBitEncoding NB NB)))
    (prodBitEncoding decoProgramBits LNB) :=
  let I := prodBitEncoding (prodBitEncoding wProgBits NB) (listBitEncoding (prodBitEncoding NB NB))
  let init : Program _ ((DecoProgram × List ℕ) × ℕ) I sLB :=
    ((wProgAsDecoProgram.comp (fstP (projectFirst _ _))).fanout (constant I LNB [])).fanout (sndP (projectFirst _ _))
  fstP (keySlicesFoldProgram.comp (init.fanout (projectSecond _ _)))

/-- Running the program `slicesProgram` on `((wp, root), ks)` returns `(WProg.toDeco (WProg.sliceAll
root wp ks).1, (WProg.sliceAll root wp ks).2)`. -/
theorem slicesProgram_run (wp : WProg) (root : ℕ) (ks : List (ℕ × ℕ)) :
    slicesProgram.run ((wp, root), ks) =
      (WProg.toDeco (WProg.sliceAll root wp ks).1, (WProg.sliceAll root wp ks).2) := by
  have h := foldl_keySliceStep root ks wp []
  simp only [List.nil_append] at h
  simp only [slicesProgram, fstP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    sndP_run, wProgAsDecoProgram_run, constant_run]
  exact congrArg Prod.fst h

/-! ## Decorated nodes written by programs -/

section Nodes

variable {I : Type} {eI : BitEncoding I}

/-- **A decorated node from its code**, the code computed by a program. -/
def decoNodeProgram (code : Program I (ℕ × ℕ × ℕ × ℕ × Bool) eI dCB) (f : I → DecoNode)
    (h : ∀ i, code.run i = decoNodeCode (f i)) : Program I DecoNode eI decoNodeBits :=
  Structured.Program.ofEncodedWord decoNodeBits ((encodeAsBits dCB).comp code) f fun i => by
    simp only [Program.comp_run, encodeAsBits_run, h]
    rfl

/-- The concatenation node of two addresses. -/
def catNodeP (l r : Program I ℕ eI NB) : Program I DecoNode eI decoNodeBits :=
  decoNodeProgram ((constant eI NB 2).fanout (l.fanout (r.fanout ((constant eI NB 0).fanout (constant eI BB false)))))
    (fun i => .cat (l.run i) (r.run i)) fun _ => rfl

/-- The dual node of an address. -/
def dualNodeP (a : Program I ℕ eI NB) : Program I DecoNode eI decoNodeBits :=
  decoNodeProgram ((constant eI NB 3).fanout (a.fanout ((constant eI NB 0).fanout ((constant eI NB 0).fanout
    (constant eI BB false))))) (fun i => .dual (a.run i)) fun _ => rfl

/-- The decoration node of a group word and an address. -/
def decoNodeP (g a : Program I ℕ eI NB) : Program I DecoNode eI decoNodeBits :=
  decoNodeProgram ((constant eI NB 4).fanout (g.fanout (a.fanout ((constant eI NB 0).fanout (constant eI BB false)))))
    (fun i => .deco (g.run i) (a.run i)) fun _ => rfl

/-- The letter node of a letter and a start. -/
def letterNodeP (c : Program I Letter eI (prodBitEncoding NB BB)) (st : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) :
    Program I DecoNode eI decoNodeBits :=
  decoNodeProgram ((constant eI NB 1).fanout ((fstP c).fanout ((fstP st).fanout ((sndP st).fanout (sndP c)))))
    (fun i => .letter (c.run i, st.run i)) fun _ => rfl

/-- Running the program `catNodeP l r` on `i` returns `.cat (l.run i) (r.run i)`. -/
@[simp] theorem catNodeP_run (l r : Program I ℕ eI NB) (i : I) : (catNodeP l r).run i = .cat (l.run i) (r.run i) :=
  rfl
/-- Running the program `dualNodeP a` on `i` returns `.dual (a.run i)`. -/
@[simp] theorem dualNodeP_run (a : Program I ℕ eI NB) (i : I) : (dualNodeP a).run i = .dual (a.run i) := rfl
/-- Running the program `decoNodeP g a` on `i` returns `.deco (g.run i) (a.run i)`. -/
@[simp] theorem decoNodeProgram_run (g a : Program I ℕ eI NB) (i : I) : (decoNodeP g a).run i = .deco (g.run i) (a.run i) :=
  rfl
/-- Running the program `letterNodeP c st` on `i` returns `.letter (c.run i, st.run i)`. -/
@[simp] theorem letterNodeP_run (c : Program I Letter eI (prodBitEncoding NB BB))
    (st : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) (i : I) :
    (letterNodeP c st).run i = .letter (c.run i, st.run i) := rfl

end Nodes

/-! ## Copies of a node by doubling -/

/-- **`n` copies of a node by doubling are a fold over the binary digits of `n`**, most significant first, of the
doubling step (node `0` read as the empty word). -/
theorem repDeco_eq (ps : DecoProgram) (d : ℕ) : ∀ n, repDeco ps d n = n.bits.reverse.foldl (repStepD d) (ps, 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | k
    · simp [repDeco]
    · have hrec := ih ((k + 1) / 2) (by omega)
      rw [bits_of_ne (by omega : k + 1 ≠ 0), List.reverse_cons, List.foldl_append, ← hrec]
      generalize hh : repDeco ps d ((k + 1) / 2) = h
      by_cases he : (k + 1) % 2 = 0
      · have hr : repDeco ps d (k + 1) = (h.1 ++ [.cat h.2 h.2], h.1.length) := by
          rw [repDeco, ite_eq_left he, hh]
        have hb : decide ((k + 1) % 2 = 1) = false := by simp only [decide_eq_false_iff_not]; omega
        rw [hr, hb]
        rfl
      · have hr : repDeco ps d (k + 1) = (h.1 ++ [.cat h.2 h.2, .cat h.1.length d], h.1.length + 1) := by
          rw [repDeco, ite_eq_right he, hh]
        have hb : decide ((k + 1) % 2 = 1) = true := by simp only [decide_eq_true_eq]; omega
        rw [hr, hb]
        simp [repStepD, DecoProgram.push]

/-- **`n` copies of the word of a node by doubling** (`repDeco`), input `((ps, d), n)`: the bits of `n` from the
binary bits of `naturalBitsProgram`, most significant first, with the doubling step `repClient`. -/
def repDecoProgram : Program ((DecoProgram × ℕ) × ℕ) (DecoProgram × ℕ) sNB pNB :=
  let I := sNB
  let ps : Program _ DecoProgram I decoProgramBits := fstP (projectFirst pNB NB)
  let d : Program _ ℕ I NB := sndP (projectFirst pNB NB)
  let n : Program _ ℕ I NB := projectSecond _ _
  let init : Program _ ((DecoProgram × ℕ) × ℕ) I sNB := (ps.fanout (constant I NB 0)).fanout d
  let bits : Program _ (List Bool) I (listBitEncoding BB) := (reverseFramedList BB).comp (naturalBitsProgram.comp n)
  (projectFirst pNB NB).comp ((threadedListFold sNB BB repClient decoFoldConstant 4 rep_prefixBound).comp
    (init.fanout bits))

/-- Running the program `repDecoProgram` on `((ps, d), n)` returns `repDeco ps d n`. -/
theorem repDecoProgram_run (ps : DecoProgram) (d n : ℕ) : repDecoProgram.run ((ps, d), n) = repDeco ps d n := by
  simp only [repDecoProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, fstP_run,
    sndP_run, constant_run, naturalBitsProgram_run, reverseFramedList_run]
  rw [natBitEncoding_encode, TM2NatShift.encodeNat_eq_bits, repDeco_eq]
  exact congrArg Prod.fst (foldl_repStepS d n.bits.reverse (ps, 0))

/-- The encoding of the input of the copies of a constant: the program, the letter with its start, the group word and
the count. -/
abbrev cCIB : BitEncoding (DecoProgram × (Letter × (ℕ × ℕ)) × ℕ × ℕ) :=
  prodBitEncoding decoProgramBits (prodBitEncoding (prodBitEncoding (prodBitEncoding NB BB) (prodBitEncoding NB NB))
    (prodBitEncoding NB NB))

/-- **`n` copies of a constant decorated letter** (`constCopies`), input `(ps, (c, s), g, n)`: the letter with its start
under one decoration, then its copies by doubling. -/
def constCopiesProgram : Program (DecoProgram × (Letter × (ℕ × ℕ)) × ℕ × ℕ) (DecoProgram × ℕ) cCIB pNB :=
  let I := cCIB
  let ps : Program _ DecoProgram I decoProgramBits := projectFirst _ _
  let cs : Program _ (Letter × (ℕ × ℕ)) I (prodBitEncoding (prodBitEncoding NB BB) (prodBitEncoding NB NB)) :=
    fstP (projectSecond _ _)
  let g : Program _ ℕ I NB := fstP (sndP (projectSecond _ _))
  let n : Program _ ℕ I NB := sndP (sndP (projectSecond _ _))
  let len : Program _ ℕ I NB := (lengthFramedList decoNodeBits).comp ps
  let ps' : Program _ DecoProgram I decoProgramBits :=
    appP ps (consP (letterNodeP (fstP cs) (sndP cs)) (singleProgram (decoNodeP g len)))
  repDecoProgram.comp ((ps'.fanout (addP len (constant I NB 1))).fanout n)

/-- Running the program `constCopiesProgram` on `(ps, (c, s), g, n)` returns `constCopies ps c s g
n`. -/
theorem constCopiesProgram_run (ps : DecoProgram) (c : Letter) (s : ℕ × ℕ) (g n : ℕ) :
    constCopiesProgram.run (ps, (c, s), g, n) = constCopies ps c s g n := by
  simp only [constCopiesProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, fstP_run,
    sndP_run, appP_run, consP_run, singleProgram_run, letterNodeP_run, decoNodeProgram_run, addP_run, constant_run,
    lengthFramedList_run, repDecoProgram_run, constCopies]

/-- **The copies of a constant letter keep the bounds**: two nodes and two per binary digit of the count are written,
their numbers below the bound. -/
theorem constCopies_props (ps : DecoProgram) (c : Letter) (s : ℕ × ℕ) (g n : ℕ) {m : ℕ} (hF : FOK m ps)
    (hm : ps.length + 2 * n.bits.length + 5 ≤ m) (hc : natBitEncoding.size c.1 ≤ m)
    (hs1 : natBitEncoding.size s.1 ≤ m) (hs2 : natBitEncoding.size s.2 ≤ m) (hg : natBitEncoding.size g ≤ m) :
    (∃ extra, (constCopies ps c s g n).1 = ps ++ extra) ∧
      (constCopies ps c s g n).1.length ≤ ps.length + 2 * n.bits.length + 2 ∧ FOK m (constCopies ps c s g n).1 ∧
      natBitEncoding.size (constCopies ps c s g n).2 ≤ m := by
  set ps' := ps ++ [DecoNode.letter (c, s), DecoNode.deco g ps.length] with hps'
  have hF' : FOK m ps' := hF.append (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨hc, hs1, hs2⟩
    · exact ⟨hg, nsz_le_of_le (show ps.length ≤ m by omega), nsz_zero m⟩)
  have hl' : ps'.length = ps.length + 2 := by simp [hps']
  obtain ⟨⟨e, he⟩, l1, -, f1, s1⟩ := foldl_repStepD_props (ps.length + 1) (m := m) (nsz_le_of_le (by omega))
    n.bits.reverse (ps', 0) ps'.length (depthLE_length _) hF' (nsz_zero m) (by simp only [List.length_reverse]; omega)
  have hc' : constCopies ps c s g n = n.bits.reverse.foldl (repStepD (ps.length + 1)) (ps', 0) := by
    rw [constCopies, repDeco_eq]
  rw [hc']
  simp only [List.length_reverse] at l1
  refine ⟨⟨[DecoNode.letter (c, s), DecoNode.deco g ps.length] ++ e, by rw [he, hps', List.append_assoc]⟩, by omega,
    f1, s1⟩

/-! ## The value word as decorated nodes -/

/-- **One node of the value word read as a decorated node**: the step of the node of the word program it encodes. -/
def transStepD (nfs : List CutNF) (st : DecoProgram × List (ℕ × ℕ × ℕ)) (d : DecoNode) :
    DecoProgram × List (ℕ × ℕ × ℕ) :=
  transStep nfs st (WNode.ofDeco d)

/-- Folding the decorated translation step over the decorated program is folding the translation
step. -/
theorem foldl_transStepD (nfs : List CutNF) (wp : WProg) (st : DecoProgram × List (ℕ × ℕ × ℕ)) :
    (WProg.toDeco wp).foldl (transStepD nfs) st = wp.foldl (transStep nfs) st := by
  simp only [WProg.toDeco, List.foldl_map, transStepD, WNode.ofDeco_toDeco]

/-- **The application of a normal form to the node of an entry**: two decorations, or the doubled copies of a constant
letter and of its dual. -/
def transApp (X : CutNF) (D : DecoProgram) (E : List (ℕ × ℕ × ℕ)) (ea : ℕ × ℕ × ℕ) :
    DecoProgram × List (ℕ × ℕ × ℕ) :=
  match X with
  | .act t g => (D ++ [.deco g (if t then ea.2.1 else ea.1), .deco g (if t then ea.1 else ea.2.1)],
      E ++ [(D.length, D.length + 1, ea.2.2)])
  | .cst c s g => ((constCopies (constCopies D c s g ea.2.2).1 (dualLetter c) s g ea.2.2).1,
      E ++ [((constCopies D c s g ea.2.2).2, (constCopies (constCopies D c s g ea.2.2).1 (dualLetter c) s g ea.2.2).2,
        ea.2.2)])

/-- The translation step at an application node applies the normal form. -/
theorem transStep_app (nfs : List CutNF) (st : DecoProgram × List (ℕ × ℕ × ℕ)) (f a : ℕ) :
    transStep nfs st (.app f a) = transApp (nfs.getD f nfDefault) st.1 st.2 (st.2.getD a (0, 0, 0)) := rfl

/-- The encoding of the translation so far: the decorated program and the entries of the nodes. -/
abbrev TSB : BitEncoding (DecoProgram × List (ℕ × ℕ × ℕ)) := prodBitEncoding decoProgramBits (listBitEncoding CodeB)
/-- The encoding of the state of the translation: the normal forms and the translation so far. -/
abbrev tRB : BitEncoding (List CutNF × (DecoProgram × List (ℕ × ℕ × ℕ))) :=
  prodBitEncoding (listBitEncoding cutNFBits) TSB
/-- The input of one node of the translation. -/
abbrev TrIn := (List CutNF × (DecoProgram × List (ℕ × ℕ × ℕ))) × DecoNode
/-- The encoding of the input of one node of the translation. -/
abbrev tRIB : BitEncoding TrIn := prodBitEncoding tRB decoNodeBits

section TransPrograms

/-- The normal forms of the state. -/
def trNfs : Program TrIn (List CutNF) tRIB (listBitEncoding cutNFBits) := fstP (projectFirst tRB decoNodeBits)
/-- The decorated program of the state. -/
def trD : Program TrIn DecoProgram tRIB decoProgramBits := fstP (sndP (projectFirst tRB decoNodeBits))
/-- The entries of the state. -/
def trE : Program TrIn (List (ℕ × ℕ × ℕ)) tRIB (listBitEncoding CodeB) := sndP (sndP (projectFirst tRB decoNodeBits))
/-- The code of the node. -/
def trC : Program TrIn (ℕ × ℕ × ℕ × ℕ × Bool) tRIB dCB := decoCodeProgram.comp (projectSecond tRB decoNodeBits)
/-- The tag of the node. -/
def trTag : Program TrIn ℕ tRIB NB := fstP trC
/-- The first number of the node. -/
def trX : Program TrIn ℕ tRIB NB := fstP (sndP trC)
/-- The second number of the node. -/
def trY : Program TrIn ℕ tRIB NB := fstP (sndP (sndP trC))
/-- The entry at the first number. -/
def trEX : Program TrIn (ℕ × ℕ × ℕ) tRIB CodeB := getDP trX trE (0, 0, 0)
/-- The entry at the second number. -/
def trEY : Program TrIn (ℕ × ℕ × ℕ) tRIB CodeB := getDP trY trE (0, 0, 0)
/-- The length of the decorated program. -/
def trLen : Program TrIn ℕ tRIB NB := (lengthFramedList decoNodeBits).comp trD

/-- Running the program `trNfs` on `x` returns `x.1.1`. -/
@[simp] theorem trNfs_run (x : TrIn) : trNfs.run x = x.1.1 := rfl
/-- Running the program `trD` on `x` returns `x.1.2.1`. -/
@[simp] theorem trD_run (x : TrIn) : trD.run x = x.1.2.1 := rfl
/-- Running the program `trE` on `x` returns `x.1.2.2`. -/
@[simp] theorem trE_run (x : TrIn) : trE.run x = x.1.2.2 := rfl
/-- Running the program `trTag` on `x` returns `(decoNodeCode x.2).1`. -/
@[simp] theorem trTag_run (x : TrIn) : trTag.run x = (decoNodeCode x.2).1 := rfl
/-- Running the program `trX` on `x` returns `(decoNodeCode x.2).2.1`. -/
@[simp] theorem trX_run (x : TrIn) : trX.run x = (decoNodeCode x.2).2.1 := rfl
/-- Running the program `trY` on `x` returns `(decoNodeCode x.2).2.2.1`. -/
@[simp] theorem trY_run (x : TrIn) : trY.run x = (decoNodeCode x.2).2.2.1 := rfl
/-- Running the program `trEX` on `x` returns `x.1.2.2.getD (decoNodeCode x.2).2.1 (0, 0, 0)`. -/
@[simp] theorem trEX_run (x : TrIn) : trEX.run x = x.1.2.2.getD (decoNodeCode x.2).2.1 (0, 0, 0) := by
  simp [trEX]
/-- Running the program `trEY` on `x` returns `x.1.2.2.getD (decoNodeCode x.2).2.2.1 (0, 0, 0)`. -/
@[simp] theorem trEY_run (x : TrIn) : trEY.run x = x.1.2.2.getD (decoNodeCode x.2).2.2.1 (0, 0, 0) := by
  simp [trEY]
/-- Running the program `trLen` on `x` returns `x.1.2.1.length`. -/
@[simp] theorem trLen_run (x : TrIn) : trLen.run x = x.1.2.1.length := by
  simp [trLen]

/-- The encoding of the input of an application: the normal form, the program, the entries and the entry applied to. -/
abbrev TAB : BitEncoding (CutNF × DecoProgram × List (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  prodBitEncoding cutNFBits (prodBitEncoding decoProgramBits (prodBitEncoding (listBitEncoding CodeB) CodeB))

/-- **The application of a normal form to the node of an entry** (`transApp`), as a program. -/
def transAppProgram : Program (CutNF × DecoProgram × List (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) (DecoProgram × List (ℕ × ℕ × ℕ))
    TAB TSB :=
  let I := TAB
  let xc : Program _ (ℕ × Bool × ℕ × Letter × (ℕ × ℕ)) I nFCB := cutNFCodeProgram.comp (projectFirst _ _)
  let D : Program _ DecoProgram I decoProgramBits := fstP (projectSecond _ _)
  let E : Program _ (List (ℕ × ℕ × ℕ)) I (listBitEncoding CodeB) := fstP (sndP (projectSecond _ _))
  let ea : Program _ (ℕ × ℕ × ℕ) I CodeB := sndP (sndP (projectSecond _ _))
  let t : Program _ Bool I BB := fstP (sndP xc)
  let g : Program _ ℕ I NB := fstP (sndP (sndP xc))
  let a : Program _ Letter I (prodBitEncoding NB BB) := fstP (sndP (sndP (sndP xc)))
  let st : Program _ (ℕ × ℕ) I (prodBitEncoding NB NB) := sndP (sndP (sndP (sndP xc)))
  let len : Program _ ℕ I NB := (lengthFramedList decoNodeBits).comp D
  let n : Program _ ℕ I NB := sndP (sndP ea)
  let q1 : Program _ (DecoProgram × ℕ) I pNB := constCopiesProgram.comp (D.fanout ((a.fanout st).fanout (g.fanout n)))
  let q2 : Program _ (DecoProgram × ℕ) I pNB := constCopiesProgram.comp ((fstP q1).fanout
    ((((fstP a).fanout (notP (sndP a))).fanout st).fanout (g.fanout n)))
  ifProgram (isNatProgram (fstP xc) 0)
    ((appP D (consP (decoNodeP g (ifProgram t (fstP (sndP ea)) (fstP ea)))
        (singleProgram (decoNodeP g (ifProgram t (fstP ea) (fstP (sndP ea))))))).fanout
      (appP E (singleProgram (len.fanout ((addP len (constant I NB 1)).fanout n)))))
    ((fstP q2).fanout (appP E (singleProgram ((sndP q1).fanout ((sndP q2).fanout n)))))

/-- Running the program `transAppProgram` on `(X, D, E, ea)` returns `transApp X D E ea`. -/
theorem transAppProgram_run (X : CutNF) (D : DecoProgram) (E : List (ℕ × ℕ × ℕ)) (ea : ℕ × ℕ × ℕ) :
    transAppProgram.run (X, D, E, ea) = transApp X D E ea := by
  rcases X with ⟨t, g⟩ | ⟨c, st, g⟩
  · cases t <;> simp [transAppProgram, cutNFCode, transApp]
  · simp [transAppProgram, cutNFCode, transApp, constCopiesProgram_run, dualLetter]

/-- The nodes written by a node other than an application: two letters, two concatenations, two duals, or none. -/
def trNodes : Program TrIn (List DecoNode) tRIB decoProgramBits :=
  ifProgram (isNatProgram trTag 1) (constant tRIB decoProgramBits [.letter ((0, false), (0, 0)), .letter ((0, true), (0, 0))])
    (ifProgram (isNatProgram trTag 2)
      (consP (catNodeP (fstP trEX) (fstP trEY)) (singleProgram (catNodeP (fstP (sndP trEX)) (fstP (sndP trEY)))))
      (ifProgram (isNatProgram trTag 3) (consP (dualNodeP (fstP (sndP trEX))) (singleProgram (dualNodeP (fstP trEX))))
        (constant tRIB decoProgramBits [])))

/-- The entry of a node other than an application. -/
def trEntry : Program TrIn (ℕ × ℕ × ℕ) tRIB CodeB :=
  let one : Program TrIn ℕ tRIB NB := constant tRIB NB 1
  let pair (z : Program TrIn ℕ tRIB NB) : Program TrIn (ℕ × ℕ × ℕ) tRIB CodeB :=
    trLen.fanout ((addP trLen one).fanout z)
  ifProgram (isNatProgram trTag 1) (pair one)
    (ifProgram (isNatProgram trTag 2) (pair (addP (sndP (sndP trEX)) (sndP (sndP trEY))))
      (ifProgram (isNatProgram trTag 3) (pair (sndP (sndP trEX))) (constant tRIB CodeB (0, 0, 0))))

/-- **One node of the translation**, as a program: an application by `transAppProgram`, any other node by its nodes
and its entry. -/
def trStepProgram0 : Program TrIn (List CutNF × (DecoProgram × List (ℕ × ℕ × ℕ))) tRIB tRB :=
  let app : Program TrIn (DecoProgram × List (ℕ × ℕ × ℕ)) tRIB TSB :=
    transAppProgram.comp ((getDP trX trNfs nfDefault).fanout (trD.fanout (trE.fanout trEY)))
  trNfs.fanout (ifProgram (isNatProgram trTag 4) app ((appP trD trNodes).fanout (appP trE (singleProgram trEntry))))

/-- Running the program `trStepProgram0` on `x` returns `(x.1.1, transStepD x.1.1 x.1.2 x.2)`. -/
theorem trStepProgram0_run (x : TrIn) : trStepProgram0.run x = (x.1.1, transStepD x.1.1 x.1.2 x.2) := by
  obtain ⟨⟨nfs, D, E⟩, d⟩ := x
  simp only [trStepProgram0, trEntry, trNodes, Program.fanout_run, Program.comp_run, appP_run, singleProgram_run,
    consP_run, ifProgram_run, isNatProgram_run, trNfs_run, trD_run, trE_run, trTag_run, trX_run, trEX_run, trEY_run, trLen_run,
    catNodeP_run, dualNodeP_run, constant_run, addP_run, fstP_run, sndP_run, getDP_run, transAppProgram_run]
  rcases d with _ | p | ⟨l, r⟩ | i | ⟨h, i⟩
  · simp [decoNodeCode, transStepD, WNode.ofDeco, transStep]
  · simp [decoNodeCode, transStepD, WNode.ofDeco, transStep]
  · simp [decoNodeCode, transStepD, WNode.ofDeco, transStep]
  · simp [decoNodeCode, transStepD, WNode.ofDeco, transStep]
  · simp [decoNodeCode, transStepD, WNode.ofDeco, transStep_app]

/-- **One node of the translation**, its run the step. -/
def trStepProgram : Program TrIn (List CutNF × (DecoProgram × List (ℕ × ℕ × ℕ))) tRIB tRB :=
  trStepProgram0.transport (fun x => (x.1.1, transStepD x.1.1 x.1.2 x.2)) trStepProgram0_run

end TransPrograms

/-! ### The states of the translation -/

/-- The bounds of a state of the translation: the numbers of the program and the addresses of the entries of at most
`m` bits, the program at most `m` long, the lengths below `2 ^ L`. -/
def TrBound (m L : ℕ) (st : DecoProgram × List (ℕ × ℕ × ℕ)) : Prop :=
  FOK m st.1 ∧ st.1.length ≤ m ∧
    ∀ e ∈ st.2, natBitEncoding.size e.1 ≤ m ∧ natBitEncoding.size e.2.1 ≤ m ∧ e.2.2 < 2 ^ L

/-- The fields of an entry read with default from bounded entries are bounded. -/
theorem entry_getD {m L : ℕ} {E : List (ℕ × ℕ × ℕ)}
    (hE : ∀ e ∈ E, natBitEncoding.size e.1 ≤ m ∧ natBitEncoding.size e.2.1 ≤ m ∧ e.2.2 < 2 ^ L) (i : ℕ) :
    natBitEncoding.size (E.getD i (0, 0, 0)).1 ≤ m ∧ natBitEncoding.size (E.getD i (0, 0, 0)).2.1 ≤ m ∧
      (E.getD i (0, 0, 0)).2.2 < 2 ^ L := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : E[i]? with
  | none => exact ⟨nsz_zero m, nsz_zero m, Nat.two_pow_pos L⟩
  | some e => exact hE e (List.mem_of_getElem? hi)

/-- Pushing bounded nodes keeps the translation bound. -/
theorem trBound_push {m L : ℕ} {D' : DecoProgram} {E : List (ℕ × ℕ × ℕ)} {e : ℕ × ℕ × ℕ}
    (hE : ∀ e ∈ E, natBitEncoding.size e.1 ≤ m ∧ natBitEncoding.size e.2.1 ≤ m ∧ e.2.2 < 2 ^ L)
    (hF : FOK m D') (hl : D'.length ≤ m)
    (he : natBitEncoding.size e.1 ≤ m ∧ natBitEncoding.size e.2.1 ≤ m ∧ e.2.2 < 2 ^ (L + 1)) :
    TrBound m (L + 1) (D', E ++ [e]) := by
  refine ⟨hF, hl, fun e' he' => ?_⟩
  rcases List.mem_append.mp he' with he' | he'
  · obtain ⟨a, b, c⟩ := hE e' he'
    exact ⟨a, b, by rw [pow_succ]; omega⟩
  · rw [List.mem_singleton.mp he']; exact he

/-- Appending two bounded nodes keeps the number bound. -/
theorem fOK_two {m : ℕ} {D : DecoProgram} (hF : FOK m D) {x y : DecoNode} (hx : NodeBitsOK m x)
    (hy : NodeBitsOK m y) : FOK m (D ++ [x, y]) :=
  hF.append fun z hz => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy

/-- **An application keeps the bounds of the translation.** -/
theorem transApp_props {m L : ℕ} {X : CutNF} {D : DecoProgram} {E : List (ℕ × ℕ × ℕ)} {ea : ℕ × ℕ × ℕ}
    (hX : NFLT (2 ^ m) X) (hF : FOK m D)
    (hE : ∀ e ∈ E, natBitEncoding.size e.1 ≤ m ∧ natBitEncoding.size e.2.1 ≤ m ∧ e.2.2 < 2 ^ L)
    (ha : natBitEncoding.size ea.1 ≤ m ∧ natBitEncoding.size ea.2.1 ≤ m ∧ ea.2.2 < 2 ^ L)
    (hm : D.length + 4 * L + 8 ≤ m) :
    TrBound m (L + 1) (transApp X D E ea) ∧ (transApp X D E ea).1.length ≤ D.length + 4 * L + 8 ∧
      (transApp X D E ea).2.length = E.length + 1 := by
  obtain ⟨a1, a2, a3⟩ := ha
  have hlen : natBitEncoding.size D.length ≤ m := nsz_le_of_le (by omega)
  have hlen1 : natBitEncoding.size (D.length + 1) ≤ m := nsz_le_of_le (by omega)
  have hea : ea.2.2 < 2 ^ (L + 1) := by rw [pow_succ]; omega
  rcases X with ⟨t, g⟩ | ⟨c, st, g⟩
  · obtain ⟨x1, -, -, -⟩ := hX
    have hg : natBitEncoding.size g ≤ m := size_le_of_lt_two_pow x1
    have hF' : FOK m (D ++ [.deco g (if t then ea.2.1 else ea.1), .deco g (if t then ea.1 else ea.2.1)]) := by
      cases t
      · exact fOK_two hF ⟨hg, a1, nsz_zero m⟩ ⟨hg, a2, nsz_zero m⟩
      · exact fOK_two hF ⟨hg, a2, nsz_zero m⟩ ⟨hg, a1, nsz_zero m⟩
    exact ⟨trBound_push hE hF' (by lensimp; omega) ⟨hlen, hlen1, hea⟩,
      by simp only [transApp]; lensimp; omega, by simp only [transApp]; lensimp⟩
  · obtain ⟨x1, x2, x3, x4⟩ := hX
    have hbits : ea.2.2.bits.length ≤ L := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr a3
    obtain ⟨-, l1, f1, s1⟩ := constCopies_props D c st g ea.2.2 hF (by omega) (size_le_of_lt_two_pow x2)
      (size_le_of_lt_two_pow x3) (size_le_of_lt_two_pow x4) (size_le_of_lt_two_pow x1)
    obtain ⟨-, l2, f2, s2⟩ := constCopies_props (constCopies D c st g ea.2.2).1 (dualLetter c) st g ea.2.2 f1
      (by omega) (size_le_of_lt_two_pow x2) (size_le_of_lt_two_pow x3) (size_le_of_lt_two_pow x4)
      (size_le_of_lt_two_pow x1)
    exact ⟨trBound_push hE f2 (by omega) ⟨s1, s2, hea⟩, by simp only [transApp]; omega,
      by simp only [transApp]; lensimp⟩

/-- **One node keeps the bounds of the translation**: at most `4 L + 8` nodes are written and the lengths gain at
most one bit. -/
theorem transStepD_props {m L : ℕ} {nfs : List CutNF} (hN : ∀ f ∈ nfs, NFLT (2 ^ m) f)
    {st : DecoProgram × List (ℕ × ℕ × ℕ)} (d : DecoNode) (h : TrBound m L st) (hm : st.1.length + 4 * L + 8 ≤ m) :
    TrBound m (L + 1) (transStepD nfs st d) ∧ (transStepD nfs st d).1.length ≤ st.1.length + 4 * L + 8 ∧
      (transStepD nfs st d).2.length = st.2.length + 1 := by
  obtain ⟨D, E⟩ := st
  obtain ⟨hF, hlD, hE⟩ := h
  simp only at hm hlD hF hE
  have hlen : natBitEncoding.size D.length ≤ m := nsz_le_of_le (by omega)
  have hlen1 : natBitEncoding.size (D.length + 1) ≤ m := nsz_le_of_le (by omega)
  have hone : 1 < 2 ^ (L + 1) := Nat.one_lt_two_pow (by omega)
  rcases d with _ | p | ⟨l, r⟩ | i | ⟨g, i⟩
  · simp only [transStepD, WNode.ofDeco, transStep]
    exact ⟨trBound_push hE hF hlD ⟨nsz_zero m, nsz_zero m, Nat.two_pow_pos _⟩, by omega, by lensimp⟩
  · simp only [transStepD, WNode.ofDeco, transStep]
    have hF' := fOK_two hF (x := .letter ((0, false), (0, 0))) (y := .letter ((0, true), (0, 0)))
      ⟨nsz_zero m, nsz_zero m, nsz_zero m⟩ ⟨nsz_zero m, nsz_zero m, nsz_zero m⟩
    exact ⟨trBound_push hE hF' (by lensimp; omega) ⟨hlen, hlen1, hone⟩, by lensimp; omega,
      by lensimp⟩
  · obtain ⟨a1, a2, a3⟩ := entry_getD hE l
    obtain ⟨b1, b2, b3⟩ := entry_getD hE r
    simp only [transStepD, WNode.ofDeco, transStep]
    have hF' := fOK_two hF (x := .cat (E.getD l (0, 0, 0)).1 (E.getD r (0, 0, 0)).1)
      (y := .cat (E.getD l (0, 0, 0)).2.1 (E.getD r (0, 0, 0)).2.1) ⟨a1, b1, nsz_zero m⟩ ⟨a2, b2, nsz_zero m⟩
    exact ⟨trBound_push hE hF' (by lensimp; omega)
      ⟨hlen, hlen1, by dsimp only; rw [pow_succ]; omega⟩,
      by lensimp; omega,
      by lensimp⟩
  · obtain ⟨a1, a2, a3⟩ := entry_getD hE i
    simp only [transStepD, WNode.ofDeco, transStep]
    have hF' := fOK_two hF (x := .dual (E.getD i (0, 0, 0)).2.1) (y := .dual (E.getD i (0, 0, 0)).1)
      ⟨a2, nsz_zero m, nsz_zero m⟩ ⟨a1, nsz_zero m, nsz_zero m⟩
    exact ⟨trBound_push hE hF' (by lensimp; omega)
      ⟨hlen, hlen1, by dsimp only; rw [pow_succ]; omega⟩,
      by lensimp; omega,
      by lensimp⟩
  · rw [transStepD, WNode.ofDeco, transStep_app]
    exact transApp_props (getD_nfLT hN (Nat.two_pow_pos m) g) hF hE (entry_getD hE i) hm

/-- Folding the decorated translation step keeps the translation bound. -/
theorem foldl_transStepD_props {m Lmax : ℕ} {nfs : List CutNF} (hN : ∀ f ∈ nfs, NFLT (2 ^ m) f) :
    ∀ (ds : List DecoNode) (st : DecoProgram × List (ℕ × ℕ × ℕ)) (L : ℕ), TrBound m L st → L + ds.length ≤ Lmax →
      st.1.length + ds.length * (4 * Lmax + 8) + 4 * Lmax + 8 ≤ m →
      TrBound m (L + ds.length) (ds.foldl (transStepD nfs) st) ∧
        (ds.foldl (transStepD nfs) st).1.length ≤ st.1.length + ds.length * (4 * Lmax + 8) ∧
        (ds.foldl (transStepD nfs) st).2.length = st.2.length + ds.length
  | [], st, L, h, _, _ => ⟨by simpa using h, by simp, by simp⟩
  | d :: ds, st, L, h, hL, hm => by
      simp only [List.length_cons] at hL hm
      have hsm := add_one_mul ds.length (4 * Lmax + 8)
      obtain ⟨a1, a2, a3⟩ := transStepD_props hN d h (by omega)
      obtain ⟨b1, b2, b3⟩ := foldl_transStepD_props (Lmax := Lmax) hN ds (transStepD nfs st d) (L + 1) a1 (by omega)
        (by omega)
      have e : L + 1 + ds.length = L + (ds.length + 1) := by omega
      rw [e] at b1
      refine ⟨by simpa only [List.foldl_cons, List.length_cons] using b1, ?_, ?_⟩
      · simp only [List.foldl_cons, List.length_cons]
        omega
      · simp only [List.foldl_cons, List.length_cons]
        omega

/-- Folding the translation step with its context is folding the decorated step. -/
theorem foldl_trStep (nfs : List CutNF) : ∀ (ds : List DecoNode) (st : DecoProgram × List (ℕ × ℕ × ℕ)),
    ds.foldl (fun s d => (s.1, transStepD s.1 s.2 d)) (nfs, st) = (nfs, ds.foldl (transStepD nfs) st)
  | [], _ => rfl
  | d :: ds, st => by
      simp only [List.foldl_cons]
      exact foldl_trStep nfs ds _

/-- The constant of the prefix bound of the translation. -/
def transConstant : ℕ := 20000

/-- **Every prefix state of the translation is polynomial in the input**: with `n` the input size, the lengths stay
below `2 ^ (2 n)`, a node writes at most `8 n + 8` nodes, so the program has at most `20 (n + 1) ^ 2` nodes, each
with numbers of at most that many bits. -/
theorem trStep_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound tRB decoNodeBits (fun x => (x.1.1, transStepD x.1.1 x.1.2 x.2))
      (monomialMajorant transConstant 4) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding tRB decoNodeBits).size (st, entries) =
      2 * tRB.size st + 1 + (listBitEncoding decoNodeBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding tRB decoNodeBits).size (st, entries) = n at hin ⊢
  obtain ⟨nfs, D, E⟩ := st
  have run : TM2ThreadedListFold.stateAfter (fun x => (x.1.1, transStepD x.1.1 x.1.2 x.2)) (nfs, (D, E)) consumed =
      (nfs, consumed.foldl (transStepD nfs) (D, E)) := foldl_trStep nfs consumed (D, E)
  rw [run]
  have hs : tRB.size (nfs, (D, E)) = 2 * (listBitEncoding cutNFBits).size nfs + 1 +
      (2 * decoProgramBits.size D + 1 + (listBitEncoding CodeB).size E) := by
    simp only [tRB, TSB, prodBitEncoding_size]
  obtain ⟨m, hm⟩ : ∃ m, m = 20 * (n + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hnm : 2 * n + 1 ≤ m := by nlinarith
  have hN : ∀ f ∈ nfs, NFLT (2 ^ m) f := fun f hf => nfLT_of_size (by
    have := elementSize_le_listBitEncodingSize cutNFBits hf
    omega)
  have hlD : D.length ≤ n := by have := decoLength_le_size D; omega
  have hE : ∀ e ∈ E, natBitEncoding.size e.1 ≤ m ∧ natBitEncoding.size e.2.1 ≤ m ∧ e.2.2 < 2 ^ n := by
    intro e he
    have h1 := elementSize_le_listBitEncodingSize CodeB he
    have h2 : CodeB.size e = 2 * natBitEncoding.size e.1 + 1 + (2 * natBitEncoding.size e.2.1 + 1 +
        natBitEncoding.size e.2.2) := by simp only [CodeB, prodBitEncoding_size, NB]
    exact ⟨by omega, by omega, lt_two_pow_of_size (by omega)⟩
  have hI : TrBound m n (D, E) := ⟨fOK_mono (fOK_of_size D) (by omega), by simp only; omega, hE⟩
  have hlE : E.length ≤ (listBitEncoding CodeB).size E := length_le_listBitEncodingSize CodeB E
  have hlS := length_le_listBitEncodingSize decoNodeBits entries
  have hc : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have hcn : consumed.length ≤ n := by omega
  have key : D.length + consumed.length * (4 * (2 * n) + 8) + 4 * (2 * n) + 8 ≤ m := by
    have : consumed.length * (4 * (2 * n) + 8) ≤ n * (8 * n + 8) := Nat.mul_le_mul hcn (by omega)
    nlinarith
  obtain ⟨⟨b1, b2, b3⟩, b4, b5⟩ := foldl_transStepD_props hN consumed (D, E) n hI (by omega) key
  generalize consumed.foldl (transStepD nfs) (D, E) = fin at b1 b2 b3 b4 b5 ⊢
  obtain ⟨D', E'⟩ := fin
  simp only at b1 b2 b3 b4 b5
  have e1 := decoProgram_size_le b1
  have hent : ∀ e ∈ E', CodeB.size e ≤ 5 * m + 2 := by
    intro e he
    obtain ⟨c1, c2, c3⟩ := b3 e he
    have c4 : natBitEncoding.size e.2.2 ≤ m := size_le_of_lt_two_pow (lt_of_lt_of_le c3
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : CodeB.size e = 2 * natBitEncoding.size e.1 + 1 + (2 * natBitEncoding.size e.2.1 + 1 +
        natBitEncoding.size e.2.2) := by simp only [CodeB, prodBitEncoding_size, NB]
    omega
  have e2 : (listBitEncoding CodeB).size E' ≤ 2 * (E'.length * (5 * m + 2 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ hent
  have e3 : tRB.size (nfs, (D', E')) = 2 * (listBitEncoding cutNFBits).size nfs + 1 +
      (2 * decoProgramBits.size D' + 1 + (listBitEncoding CodeB).size E') := by
    simp only [tRB, TSB, prodBitEncoding_size]
  have hE' : E'.length ≤ m := by omega
  have k1 : D'.length * (6 * m + 13) ≤ m * (6 * m + 13) := Nat.mul_le_mul b2 le_rfl
  have k2 : E'.length * (5 * m + 2 + 1) ≤ m * (5 * m + 3) := Nat.mul_le_mul hE' le_rfl
  have k3 : 2 * m + 1 + (2 * (2 * (m * (6 * m + 13) + 1)) + 1 + 2 * (m * (5 * m + 3) + 1)) ≤ 40 * (m + 1) ^ 2 := by
    nlinarith
  have k4 := sq_le_pow_four n 20
  rw [← hm] at k4
  rw [monomialMajorant_eval, transConstant]
  nlinarith

/-- **The translation of the nodes of a decorated program after a state**, by one threaded fold. -/
def transFoldProgram : Program ((List CutNF × (DecoProgram × List (ℕ × ℕ × ℕ))) × List DecoNode)
    (List CutNF × (DecoProgram × List (ℕ × ℕ × ℕ))) (prodBitEncoding tRB (listBitEncoding decoNodeBits)) tRB :=
  threadedListFold tRB decoNodeBits trStepProgram transConstant 4 trStep_prefixBound

/-- **The value word as decorated nodes** (`translate`), input the normal forms and the decorated program of the value
word. -/
def translateProgram : Program (List CutNF × DecoProgram) (DecoProgram × List (ℕ × ℕ × ℕ))
    (prodBitEncoding (listBitEncoding cutNFBits) decoProgramBits) TSB :=
  let I := prodBitEncoding (listBitEncoding cutNFBits) decoProgramBits
  let init : Program _ (List CutNF × (DecoProgram × List (ℕ × ℕ × ℕ))) I tRB :=
    (projectFirst _ _).fanout (constant I TSB ([.empty], []))
  sndP (transFoldProgram.comp (init.fanout (projectSecond _ _)))

/-- Running the program `translateProgram` on `(nfs, WProg.toDeco wp)` returns `translate nfs wp`. -/
theorem translateProgram_run (nfs : List CutNF) (wp : WProg) :
    translateProgram.run (nfs, WProg.toDeco wp) = translate nfs wp := by
  have h := foldl_trStep nfs (WProg.toDeco wp) ([.empty], [])
  have h2 := foldl_transStepD nfs wp ([.empty], [])
  simp only [translateProgram, sndP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run]
  show (List.foldl (fun s d => (s.1, transStepD s.1 s.2 d)) (nfs, ([.empty], [])) (WProg.toDeco wp)).2 = _
  rw [h, h2]
  rfl

end SymPlGH.Record.Direct.CutGraph
