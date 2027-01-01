module

public import SymPlGH.Even.Direct.CompactSLP
public import SymPlGH.Even.Direct.Compile.CompileProgramCutsFold
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Even.Direct.Cut.CutBuildTrans
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics

/-!
# The images of the nodes of the straight-line program as a program

Lemma 14.23 (a cut descends one path of the current program and writes
the two pieces at each node of it; the program has polynomial size and is computed in polynomial time).

The image of one node (`transStep`) is computed by one program (`transStepProgram`): an interval by two descents
(`pieceProgram`), a concatenation or a dual by one new node, a source by its address. Along the nodes the depth bound
of the program grows by at most one per node, a node adds at most twice the depth bound plus two nodes, and every number
keeps at most `16 n² + 40 n + 40` bits (`transFold_props`), so the states of the fold have a prefix bound of degree four
(`trans_prefixBound`) and the images of all nodes are computed by a threaded fold (`transNodesP`, `transNodesProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run pieceProgram pieceProgram_run FOK piece_props nsz_le_self
  lt_two_pow_of_size size_le_of_lt_two_pow decoTag_le dCB)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Record.Direct.CutGraph (catNodeP catNodeP_run dualNodeP dualNodeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run addP addP_run appP appP_run singleProgram
  singleProgram_run)
open SymPlGH.Record.Direct.DecoProgram (DepthLE depthLE_push depthLE_length)

/-! ## One node -/

/-- The bit encoding of a source quadruple. -/
abbrev SrcB : BitEncoding (ℕ × ℕ × ℕ × ℕ) := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))

/-- The bit encoding of the translation state. -/
abbrev tStB : BitEncoding (DecoProgram × List ℕ) := prodBitEncoding decoProgramBits (listBitEncoding NB)

/-- The bit encoding of a translation entry. -/
abbrev tEntB : BitEncoding (KNode × (ℕ × ℕ × ℕ × ℕ)) := prodBitEncoding knodeBits SrcB

/-- The code of a node of the straight-line program. -/
def knodeCodeProgram : Program KNode (ℕ × ℕ × ℕ × ℕ) knodeBits knodeCodeBits :=
  Program.ofEncodedWord knodeCodeBits (encodeAsBits knodeBits) knodeCode fun _ => rfl

/-- Running the program `knodeCodeProgram` on `n` returns `knodeCode n`. -/
@[simp] theorem knodeCodeProgram_run (n : KNode) : knodeCodeProgram.run n = knodeCode n := rfl

/-- **The image of a node of the straight-line program** as a program, input `((program, images), (node, sources))`. -/
def transStepProgram : Program ((DecoProgram × List ℕ) × (KNode × (ℕ × ℕ × ℕ × ℕ))) (DecoProgram × List ℕ)
    (prodBitEncoding tStB tEntB) tStB :=
  let I := prodBitEncoding tStB tEntB
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp (projectFirst _ _)
  let imgs : Program _ (List ℕ) I (listBitEncoding NB) := (projectSecond _ _).comp (projectFirst _ _)
  let code : Program _ (ℕ × ℕ × ℕ × ℕ) I knodeCodeBits := knodeCodeProgram.comp ((projectFirst _ _).comp (projectSecond _ _))
  let src : Program _ (ℕ × ℕ × ℕ × ℕ) I SrcB := (projectSecond _ _).comp (projectSecond _ _)
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let b : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let c : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let s1 : Program _ ℕ I NB := (projectFirst NB _).comp src
  let s2 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp src)
  let s3 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp src))
  let s4 : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp src))
  let flag : Program _ Bool I BB := isNatProgram a 1
  let p1 : Program _ (DecoProgram × ℕ) I (prodBitEncoding decoProgramBits NB) :=
    pieceProgram.comp (ps.fanout ((getDP a imgs 0).fanout ((addP b c).fanout (constant I BB true))))
  let p2 : Program _ (DecoProgram × ℕ) I (prodBitEncoding decoProgramBits NB) :=
    pieceProgram.comp (((projectFirst _ _).comp p1).fanout (((projectSecond _ _).comp p1).fanout
      (b.fanout (constant I BB false))))
  let portsR : Program _ (DecoProgram × List ℕ) I tStB := ps.fanout (appP imgs (singleProgram (ifProgram flag s2 s1)))
  let repsR : Program _ (DecoProgram × List ℕ) I tStB := ps.fanout (appP imgs (singleProgram (ifProgram flag s4 s3)))
  let subR : Program _ (DecoProgram × List ℕ) I tStB :=
    ((projectFirst _ _).comp p2).fanout (appP imgs (singleProgram ((projectSecond _ _).comp p2)))
  let catR : Program _ (DecoProgram × List ℕ) I tStB :=
    (appP ps (singleProgram (catNodeP (getDP a imgs 0) (getDP b imgs 0)))).fanout (appP imgs (singleProgram (lengthProgram ps)))
  let dualR : Program _ (DecoProgram × List ℕ) I tStB :=
    (appP ps (singleProgram (dualNodeP (getDP a imgs 0)))).fanout (appP imgs (singleProgram (lengthProgram ps)))
  let emptyR : Program _ (DecoProgram × List ℕ) I tStB := ps.fanout (appP imgs (singleProgram (natProgram 0)))
  ifProgram (isNatProgram tag 0) portsR (ifProgram (isNatProgram tag 1) repsR (ifProgram (isNatProgram tag 2) subR (ifProgram (isNatProgram tag 3) catR
    (ifProgram (isNatProgram tag 4) dualR emptyR))))

/-- Running the program `transStepProgram` on `(st, (n, src))` returns `transStep src st n`. -/
theorem transStepProgram_run (st : DecoProgram × List ℕ) (n : KNode) (src : ℕ × ℕ × ℕ × ℕ) :
    transStepProgram.run (st, (n, src)) = transStep src st n := by
  rcases n with b | b | ⟨u, k, m⟩ | ⟨u, v⟩ | u | _ <;> (try cases b) <;>
    simp [transStepProgram, transStep, knodeCode, srcAddr, slice, DecoProgram.push, pieceProgram_run]

/-- The client of the fold of the images. -/
def transStepClient : Program ((DecoProgram × List ℕ) × (KNode × (ℕ × ℕ × ℕ × ℕ))) (DecoProgram × List ℕ)
    (prodBitEncoding tStB tEntB) tStB :=
  transStepProgram.transport (fun x => transStep x.2.2 x.1 x.2.1) fun x => transStepProgram_run x.1 x.2.1 x.2.2

/-! ## The size of the images -/

/-- The numbers of an entry have at most `m` bits: the first letter and the end of an interval, and the addresses of
the sources. -/
def NOK (m : ℕ) (e : KNode × (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  natBitEncoding.size (knodeCode e.1).2.2.1 ≤ m ∧
    natBitEncoding.size ((knodeCode e.1).2.2.1 + (knodeCode e.1).2.2.2) ≤ m ∧
    natBitEncoding.size e.2.1 ≤ m ∧ natBitEncoding.size e.2.2.1 ≤ m ∧ natBitEncoding.size e.2.2.2.1 ≤ m ∧
    natBitEncoding.size e.2.2.2.2 ≤ m

/-- A depth bound holds for every larger bound. -/
theorem depthLE_mono {ps : DecoProgram} {H H' : ℕ} (h : DepthLE ps H) (hH : H ≤ H') : DepthLE ps H' :=
  fun i => (h i).trans hH

/-- An entry read with default zero from a list of bounded numbers is bounded. -/
theorem getD_size {m : ℕ} {l : List ℕ} (h : ∀ v ∈ l, natBitEncoding.size v ≤ m) (u : ℕ) :
    natBitEncoding.size (l.getD u 0) ≤ m := by
  rcases Nat.lt_or_ge u l.length with hu | hu
  · rw [List.getD_eq_getElem _ _ hu]
    exact h _ (List.getElem_mem hu)
  · rw [List.getD_eq_default _ _ hu]
    exact (nsz_le_self 0).trans (Nat.zero_le _)

/-- Pushing a node whose codes are bounded keeps the number bound of the program. -/
theorem fok_push {m : ℕ} {ps : DecoProgram} (hF : FOK m ps) {n : DecoNode}
    (h1 : natBitEncoding.size (decoNodeCode n).2.1 ≤ m) (h2 : natBitEncoding.size (decoNodeCode n).2.2.1 ≤ m)
    (h3 : natBitEncoding.size (decoNodeCode n).2.2.2.1 ≤ m) : FOK m (ps ++ [n]) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hF x hx
  · rw [List.mem_singleton] at hx
    subst hx
    exact ⟨h1, h2, h3⟩

/-- Appending a bounded number to a list of bounded numbers keeps the bound. -/
theorem size_append_one {m : ℕ} {l : List ℕ} (h : ∀ v ∈ l, natBitEncoding.size v ≤ m) {x : ℕ}
    (hx : natBitEncoding.size x ≤ m) : ∀ v ∈ l ++ [x], natBitEncoding.size v ≤ m := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact h v hv
  · rw [List.mem_singleton] at hv
    subst hv
    exact hx

/-- **One image keeps the depth, the numbers and the length bounded** (Lemma 14.34). -/
theorem transStep_props {m H : ℕ} (st : DecoProgram × List ℕ) (e : KNode × (ℕ × ℕ × ℕ × ℕ)) (hH : DepthLE st.1 H)
    (hF : FOK m st.1) (hI : ∀ v ∈ st.2, natBitEncoding.size v ≤ m) (hE : NOK m e) (hm : st.1.length + 2 * H + 4 ≤ m) :
    DepthLE (transStep e.2 st e.1).1 (H + 1) ∧ FOK m (transStep e.2 st e.1).1 ∧
      (∀ v ∈ (transStep e.2 st e.1).2, natBitEncoding.size v ≤ m) ∧
      (transStep e.2 st e.1).1.length ≤ st.1.length + 2 * H + 2 ∧
      (transStep e.2 st e.1).2.length = st.2.length + 1 := by
  obtain ⟨ps, imgs⟩ := st
  obtain ⟨n, src⟩ := e
  simp only [NOK] at hE
  obtain ⟨hk, hkn, h1, h2, h3, h4⟩ := hE
  simp only at hH hF hI hm ⊢
  have hz : natBitEncoding.size 0 ≤ m := (nsz_le_self 0).trans (Nat.zero_le _)
  have hL : natBitEncoding.size ps.length ≤ m := (nsz_le_self _).trans (by omega)
  cases n with
  | ports b =>
      have hs : natBitEncoding.size (srcAddr src b false) ≤ m := by
        cases b
        · exact h1
        · exact h2
      exact ⟨depthLE_mono hH (Nat.le_succ H), hF, size_append_one hI hs,
        show ps.length ≤ ps.length + 2 * H + 2 by omega,
        show (imgs ++ [srcAddr src b false]).length = imgs.length + 1 by simp⟩
  | reps b =>
      have hs : natBitEncoding.size (srcAddr src b true) ≤ m := by
        cases b
        · exact h3
        · exact h4
      exact ⟨depthLE_mono hH (Nat.le_succ H), hF, size_append_one hI hs,
        show ps.length ≤ ps.length + 2 * H + 2 by omega,
        show (imgs ++ [srcAddr src b true]).length = imgs.length + 1 by simp⟩
  | sub u k l =>
      simp only [knodeCode] at hk hkn
      have hi := getD_size hI u
      obtain ⟨⟨x1, hx1, hl1⟩, hD1, -, hF1, hs1⟩ := piece_props ps (imgs.getD u 0) (k + l) true hH hF (by omega) hi hkn
      obtain ⟨⟨x2, hx2, hl2⟩, hD2, -, hF2, hs2⟩ := piece_props (DecoProgram.piece ps (imgs.getD u 0) (k + l) true).1
        (DecoProgram.piece ps (imgs.getD u 0) (k + l) true).2 k false hD1 hF1
        (by rw [hx1, List.length_append]; omega) hs1 hk
      have hlen : (slice ps (imgs.getD u 0) k l).1.length ≤ ps.length + 2 * H + 2 := by
        unfold slice
        rw [hx2, hx1]
        simp only [List.length_append]
        omega
      exact ⟨depthLE_mono hD2 (Nat.le_succ H), hF2, size_append_one hI hs2, hlen,
        show (imgs ++ [(slice ps (imgs.getD u 0) k l).2]).length = imgs.length + 1 by simp⟩
  | cat u v =>
      exact ⟨depthLE_push hH _, fok_push hF (getD_size hI u) (getD_size hI v) hz, size_append_one hI hL,
        show (ps ++ [DecoNode.cat (imgs.getD u 0) (imgs.getD v 0)]).length ≤ ps.length + 2 * H + 2 by
          rw [List.length_append, List.length_singleton]; omega,
        show (imgs ++ [ps.length]).length = imgs.length + 1 by simp⟩
  | dual u =>
      exact ⟨depthLE_push hH _, fok_push hF (getD_size hI u) hz hz, size_append_one hI hL,
        show (ps ++ [DecoNode.dual (imgs.getD u 0)]).length ≤ ps.length + 2 * H + 2 by
          rw [List.length_append, List.length_singleton]; omega,
        show (imgs ++ [ps.length]).length = imgs.length + 1 by simp⟩
  | empty =>
      exact ⟨depthLE_mono hH (Nat.le_succ H), hF, size_append_one hI hz,
        show ps.length ≤ ps.length + 2 * H + 2 by omega,
        show (imgs ++ [0]).length = imgs.length + 1 by simp⟩

/-- **Along the nodes** the depth bound grows by at most one per node, a node adds at most twice the depth bound plus
two nodes, and the numbers keep at most `m` bits. -/
theorem transFold_props {m : ℕ} : ∀ (es : List (KNode × (ℕ × ℕ × ℕ × ℕ))) (st : DecoProgram × List ℕ) (H : ℕ),
    DepthLE st.1 H → FOK m st.1 → (∀ v ∈ st.2, natBitEncoding.size v ≤ m) → (∀ e ∈ es, NOK m e) →
    st.1.length + es.length * (2 * (H + es.length) + 2) + 2 * (H + es.length) + 4 ≤ m →
    DepthLE (es.foldl (fun s e => transStep e.2 s e.1) st).1 (H + es.length) ∧
      FOK m (es.foldl (fun s e => transStep e.2 s e.1) st).1 ∧
      (∀ v ∈ (es.foldl (fun s e => transStep e.2 s e.1) st).2, natBitEncoding.size v ≤ m) ∧
      (es.foldl (fun s e => transStep e.2 s e.1) st).1.length ≤ st.1.length + es.length * (2 * (H + es.length) + 2) ∧
      (es.foldl (fun s e => transStep e.2 s e.1) st).2.length = st.2.length + es.length
  | [], st, H, hH, hF, hI, _, _ => ⟨by simpa using hH, hF, hI, by simp, by simp⟩
  | e :: es, st, H, hH, hF, hI, hE, hm => by
      simp only [List.length_cons] at hm
      obtain ⟨g1, g2, g3, g4, g5⟩ := transStep_props st e hH hF hI (hE e (by simp)) (by
        have : 0 ≤ (es.length + 1) * (2 * (H + (es.length + 1)) + 2) := Nat.zero_le _
        nlinarith)
      obtain ⟨f1, f2, f3, f4, f5⟩ := transFold_props es (transStep e.2 st e.1) (H + 1) g1 g2 g3
        (fun e' he' => hE e' (by simp [he'])) (by
          have e1 : (es.length + 1) * (2 * (H + (es.length + 1)) + 2) =
              es.length * (2 * (H + (es.length + 1)) + 2) + (2 * (H + (es.length + 1)) + 2) := by ring
          rw [e1] at hm
          have e2 : H + 1 + es.length = H + (es.length + 1) := by ring
          rw [e2]
          omega)
      rw [List.foldl_cons]
      have e3 : H + 1 + es.length = H + (es.length + 1) := by ring
      rw [e3] at f1 f4
      refine ⟨by simpa [List.length_cons] using f1, f2, f3, ?_, ?_⟩
      · simp only [List.length_cons]
        have e4 : (es.length + 1) * (2 * (H + (es.length + 1)) + 2) =
            es.length * (2 * (H + (es.length + 1)) + 2) + (2 * (H + (es.length + 1)) + 2) := by ring
        rw [e4]
        omega
      · rw [f5, g5]
        simp only [List.length_cons]
        omega

/-- The constant of the prefix bound of the images. -/
def transConstant : ℕ := 400000

/-- The bit size of a node is the bit size of its code. -/
theorem knodeBits_size (n : KNode) : knodeBits.size n = knodeCodeBits.size (knodeCode n) := rfl

/-- The intermediate states of the translation fold are bounded by a monomial in the input size. -/
theorem trans_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound tStB tEntB (fun x => transStep x.2.2 x.1 x.2.1)
      (monomialMajorant transConstant 4) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding tStB tEntB).size (st, entries) =
      2 * tStB.size st + 1 + (listBitEncoding tEntB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding tStB tEntB).size (st, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => transStep x.2.2 x.1 x.2.1) st consumed =
      consumed.foldl (fun s e => transStep e.2 s e.1) st := rfl
  rw [run]
  have hst : tStB.size st = 2 * decoProgramBits.size st.1 + 1 + (listBitEncoding NB).size st.2 :=
    prodBitEncoding_size _ _ _
  set m := 16 * n ^ 2 + 40 * n + 40 with hmdef
  have hnm : n ≤ m := by nlinarith
  have hL0 : st.1.length ≤ n := by
    have : st.1.length ≤ decoProgramBits.size st.1 := length_le_listBitEncodingSize decoNodeBits st.1
    omega
  have hI0 : st.2.length ≤ n := by
    have : st.2.length ≤ (listBitEncoding NB).size st.2 := length_le_listBitEncodingSize _ _
    omega
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize tEntB entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hF : FOK m st.1 := by
    intro x hx
    have h1 : decoNodeBits.size x ≤ decoProgramBits.size st.1 := elementSize_le_listBitEncodingSize decoNodeBits hx
    have e2 : decoNodeBits.size x = dCB.size (decoNodeCode x) := rfl
    have e3 : dCB.size (decoNodeCode x) = 2 * natBitEncoding.size (decoNodeCode x).1 + 1 +
        (2 * natBitEncoding.size (decoNodeCode x).2.1 + 1 + (2 * natBitEncoding.size (decoNodeCode x).2.2.1 + 1 +
          (2 * natBitEncoding.size (decoNodeCode x).2.2.2.1 + 1 + boolBitEncoding.size (decoNodeCode x).2.2.2.2))) := by
      simp only [prodBitEncoding_size]
    omega
  have hI : ∀ v ∈ st.2, natBitEncoding.size v ≤ m := by
    intro v hv
    have h1 : natBitEncoding.size v ≤ (listBitEncoding NB).size st.2 := elementSize_le_listBitEncodingSize _ hv
    omega
  have hE : ∀ e ∈ consumed, NOK m e := by
    intro e he
    have he' : e ∈ entries := by rw [hsplit]; exact List.mem_append_left _ he
    have h1 : tEntB.size e ≤ (listBitEncoding tEntB).size entries := elementSize_le_listBitEncodingSize tEntB he'
    have e3 : tEntB.size e = 2 * (2 * natBitEncoding.size (knodeCode e.1).1 + 1 +
        (2 * natBitEncoding.size (knodeCode e.1).2.1 + 1 + (2 * natBitEncoding.size (knodeCode e.1).2.2.1 + 1 +
          natBitEncoding.size (knodeCode e.1).2.2.2))) + 1 +
        (2 * natBitEncoding.size e.2.1 + 1 + (2 * natBitEncoding.size e.2.2.1 + 1 +
          (2 * natBitEncoding.size e.2.2.2.1 + 1 + natBitEncoding.size e.2.2.2.2))) := by
      simp only [prodBitEncoding_size, knodeBits_size]
    refine ⟨by omega, ?_, by omega, by omega, by omega, by omega⟩
    have hb := lt_two_pow_of_size (show natBitEncoding.size (knodeCode e.1).2.2.1 ≤ n by omega)
    have hc' := lt_two_pow_of_size (show natBitEncoding.size (knodeCode e.1).2.2.2 ≤ n by omega)
    have hsum : (knodeCode e.1).2.2.1 + (knodeCode e.1).2.2.2 < 2 ^ (n + 1) := by rw [pow_succ]; omega
    exact (size_le_of_lt_two_pow hsum).trans (by omega)
  have hbig : st.1.length + consumed.length * (2 * (st.1.length + consumed.length) + 2) +
      2 * (st.1.length + consumed.length) + 4 ≤ m := by
    have : consumed.length * (2 * (st.1.length + consumed.length) + 2) ≤ n * (4 * n + 2) :=
      Nat.mul_le_mul hc (by omega)
    nlinarith
  obtain ⟨_, g2, g3, g4, g5⟩ := transFold_props consumed st st.1.length (depthLE_length _) hF hI hE hbig
  set fin := consumed.foldl (fun s e => transStep e.2 s e.1) st
  have hLf : fin.1.length ≤ m := by
    have : consumed.length * (2 * (st.1.length + consumed.length) + 2) ≤ n * (4 * n + 2) :=
      Nat.mul_le_mul hc (by omega)
    nlinarith
  have hTf : fin.2.length ≤ m := by omega
  have p1 : decoProgramBits.size fin.1 ≤ 2 * (fin.1.length * (6 * m + 12 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun x hx => by
      obtain ⟨a, b, c⟩ := g2 x hx
      have e2 : decoNodeBits.size x = dCB.size (decoNodeCode x) := rfl
      have e3 : dCB.size (decoNodeCode x) = 2 * natBitEncoding.size (decoNodeCode x).1 + 1 +
          (2 * natBitEncoding.size (decoNodeCode x).2.1 + 1 + (2 * natBitEncoding.size (decoNodeCode x).2.2.1 + 1 +
            (2 * natBitEncoding.size (decoNodeCode x).2.2.2.1 + 1 +
              boolBitEncoding.size (decoNodeCode x).2.2.2.2))) := by
        simp only [prodBitEncoding_size]
      have t4 : natBitEncoding.size (decoNodeCode x).1 ≤ 3 :=
        (natBitEncoding_size_mono (decoTag_le x)).trans (size_le_of_lt_two_pow (by norm_num))
      have hb : boolBitEncoding.size (decoNodeCode x).2.2.2.2 = 1 := rfl
      omega
  have p2 : (listBitEncoding NB).size fin.2 ≤ 2 * (fin.2.length * (m + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun t ht => g3 t ht
  have hfin : tStB.size fin = 2 * decoProgramBits.size fin.1 + 1 + (listBitEncoding NB).size fin.2 :=
    prodBitEncoding_size _ _ _
  have q1 : fin.1.length * (6 * m + 12 + 1) ≤ m * (6 * m + 13) := Nat.mul_le_mul hLf (le_refl _)
  have q2 : fin.2.length * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul hTf (le_refl _)
  have q3 : 4 * (m * (6 * m + 13)) + 2 * (m * (m + 1)) + 7 ≤ 40 * (m + 1) ^ 2 := by nlinarith
  have q4 : m + 1 ≤ 97 * (n + 1) ^ 2 := by rw [hmdef]; nlinarith
  have q5 : 40 * (m + 1) ^ 2 ≤ 400000 * (n + 1) ^ 4 := by
    have := Nat.pow_le_pow_left q4 2
    have e : (97 * (n + 1) ^ 2) ^ 2 = 9409 * (n + 1) ^ 4 := by ring
    omega
  calc tStB.size fin ≤ 40 * (m + 1) ^ 2 := by omega
    _ ≤ 400000 * (n + 1) ^ 4 := q5
    _ = (monomialMajorant transConstant 4).eval n := by rw [monomialMajorant_eval, transConstant]

/-! ## The images of all nodes -/

/-- The bit encoding of the input of the node translation. -/
abbrev tNInB : BitEncoding (DecoProgram × ((ℕ × ℕ × ℕ × ℕ) × List KNode)) :=
  prodBitEncoding decoProgramBits (prodBitEncoding SrcB (listBitEncoding knodeBits))

/-- **The images of the nodes of a straight-line program** as a program (Lemma 14.34), input
`(program, (sources, nodes))`. -/
def transNodesP : Program (DecoProgram × ((ℕ × ℕ × ℕ × ℕ) × List KNode)) (DecoProgram × List ℕ) tNInB tStB :=
  let I := tNInB
  let Q : Program _ DecoProgram I decoProgramBits := projectFirst _ _
  let src : Program _ (ℕ × ℕ × ℕ × ℕ) I SrcB := (projectFirst _ _).comp (projectSecond _ _)
  let ns : Program _ (List KNode) I (listBitEncoding knodeBits) := (projectSecond _ _).comp (projectSecond _ _)
  let entries : Program _ (List (KNode × (ℕ × ℕ × ℕ × ℕ))) I (listBitEncoding tEntB) :=
    (attachRetainedToFramedList knodeBits SrcB).comp (ns.fanout src)
  (threadedListFold tStB tEntB transStepClient transConstant 4 trans_prefixBound).comp
    ((Q.fanout (constant I (listBitEncoding NB) [])).fanout entries)

/-- **The program computes the images of the nodes.** -/
theorem transNodesProgram_run (Q : DecoProgram) (src : ℕ × ℕ × ℕ × ℕ) (ns : List KNode) :
    transNodesP.run (Q, (src, ns)) = transNodes src Q ns := by
  have h : (ns.map fun n => (n, src)).foldl (fun s e => transStep e.2 s e.1) (Q, []) = transNodes src Q ns := by
    rw [List.foldl_map]
    rfl
  simp only [transNodesP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    attachRetainedToFramedList_run]
  exact h

end KeyRuns

end SymPlGH.Record.Direct
