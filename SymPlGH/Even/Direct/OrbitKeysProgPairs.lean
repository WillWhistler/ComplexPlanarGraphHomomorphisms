module

public import SymPlGH.Even.Direct.OrbitKeysDelta
public import SymPlGH.Even.Direct.FnValueFold
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Even.Direct.RunStepProgram

/-!
# The pairs of nodes of the keys as programs

See Lemma 14.34.

The nodes of the straight-line program of the keys written as programs: a node of letters of an earlier node, the
concatenation of two earlier nodes, an earlier node in reversed dual order and the empty node (`subKP`, `catKP`,
`dualKP`, `emptyKP`), and the pairs of nodes written after `n` nodes (`push2Program`, `pairCatProgram`, `pairSubProgram`, `pairRevProgram`,
`pairEmptyProgram`, `pairFlipProgram`), each with its run lemma.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.KeyRuns
open SymPlGH.Record.Direct.CompileProg (NB BB cSlB ifProgram ifProgram_run size_le_of_lt_two_pow lt_two_pow_of_size)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run appP appP_run singleProgram singleProgram_run consP consP_run getDP
  getDP_run)

/-! ## Encodings -/

/-- The encoding of a list of nodes. -/
abbrev kNsB : BitEncoding (List KNode) := listBitEncoding knodeBits

/-- The encoding of a pair of nodes. -/
abbrev prB : BitEncoding (ℕ × ℕ) := prodBitEncoding NB NB

/-- The encoding of new nodes with a pair. -/
abbrev nPB : BitEncoding (List KNode × (ℕ × ℕ)) := prodBitEncoding kNsB prB

section Gen

variable {I : Type} {eI : BitEncoding I}

/-! ## Nodes -/

/-- **A node of letters of an earlier node** as a program. -/
def subKP (u k l : Program I ℕ eI NB) : Program I KNode eI knodeBits :=
  Program.ofEncodedWord knodeBits ((encodeAsBits knodeCodeBits).comp ((natProgram 2).fanout (u.fanout (k.fanout l))))
    (fun i => .sub (u.run i) (k.run i) (l.run i)) fun i => by
      simp only [Program.comp_run, Program.fanout_run, natProgram_run, encodeAsBits_run]
      rfl

/-- Running the program `subKP u k l` on `i` returns `.sub (u.run i) (k.run i) (l.run i)`. -/
@[simp] theorem subKP_run (u k l : Program I ℕ eI NB) (i : I) :
    (subKP u k l).run i = .sub (u.run i) (k.run i) (l.run i) := rfl

/-- **The concatenation of two earlier nodes** as a program. -/
def catKP (u v : Program I ℕ eI NB) : Program I KNode eI knodeBits :=
  Program.ofEncodedWord knodeBits ((encodeAsBits knodeCodeBits).comp
    ((natProgram 3).fanout (u.fanout (v.fanout (natProgram 0))))) (fun i => .cat (u.run i) (v.run i)) fun i => by
      simp only [Program.comp_run, Program.fanout_run, natProgram_run, encodeAsBits_run]
      rfl

/-- Running the program `catKP u v` on `i` returns `.cat (u.run i) (v.run i)`. -/
@[simp] theorem catKP_run (u v : Program I ℕ eI NB) (i : I) : (catKP u v).run i = .cat (u.run i) (v.run i) := rfl

/-- **An earlier node in reversed dual order** as a program. -/
def dualKP (u : Program I ℕ eI NB) : Program I KNode eI knodeBits :=
  Program.ofEncodedWord knodeBits ((encodeAsBits knodeCodeBits).comp
    ((natProgram 4).fanout (u.fanout ((natProgram 0).fanout (natProgram 0))))) (fun i => .dual (u.run i)) fun i => by
      simp only [Program.comp_run, Program.fanout_run, natProgram_run, encodeAsBits_run]
      rfl

/-- Running the program `dualKP u` on `i` returns `.dual (u.run i)`. -/
@[simp] theorem dualKP_run (u : Program I ℕ eI NB) (i : I) : (dualKP u).run i = .dual (u.run i) := rfl

/-- The empty node. -/
def emptyKP : Program I KNode eI knodeBits := constant eI knodeBits .empty

/-- Running the program `emptyKP (eI := eI)` on `i` returns `.empty`. -/
@[simp] theorem emptyKP_run (i : I) : (emptyKP (eI := eI)).run i = .empty := by simp [emptyKP]

/-! ## Pairs -/

/-- The first node of a pair. -/
def fstP (x : Program I (ℕ × ℕ) eI prB) : Program I ℕ eI NB := (projectFirst NB NB).comp x

/-- The second node of a pair. -/
def sndP (x : Program I (ℕ × ℕ) eI prB) : Program I ℕ eI NB := (projectSecond NB NB).comp x

/-- Running the program `fstP x` on `i` returns `(x.run i).1`. -/
@[simp] theorem fstP_run (x : Program I (ℕ × ℕ) eI prB) (i : I) : (fstP x).run i = (x.run i).1 := by
  simp [fstP]

/-- Running the program `sndP x` on `i` returns `(x.run i).2`. -/
@[simp] theorem sndP_run (x : Program I (ℕ × ℕ) eI prB) (i : I) : (sndP x).run i = (x.run i).2 := by
  simp [sndP]

/-- The new nodes of nodes with a pair. -/
def nodesP (q : Program I (List KNode × (ℕ × ℕ)) eI nPB) : Program I (List KNode) eI kNsB :=
  (projectFirst kNsB prB).comp q

/-- The pair of nodes with a pair. -/
def pairP (q : Program I (List KNode × (ℕ × ℕ)) eI nPB) : Program I (ℕ × ℕ) eI prB :=
  (projectSecond kNsB prB).comp q

/-- Running the program `nodesP q` on `i` returns `(q.run i).1`. -/
@[simp] theorem nodesP_run (q : Program I (List KNode × (ℕ × ℕ)) eI nPB) (i : I) :
    (nodesP q).run i = (q.run i).1 := by
  simp [nodesP]

/-- Running the program `pairP q` on `i` returns `(q.run i).2`. -/
@[simp] theorem pairP_run (q : Program I (List KNode × (ℕ × ℕ)) eI nPB) (i : I) :
    (pairP q).run i = (q.run i).2 := by
  simp [pairP]

/-- **Two nodes pushed after `n` nodes and the new nodes**, with their pair, as a program. -/
def push2Program (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB) (a b : Program I KNode eI knodeBits) :
    Program I (List KNode × (ℕ × ℕ)) eI nPB :=
  (appP d (consP a (singleProgram b))).fanout ((addP n (lengthProgram d)).fanout (addP (addP n (lengthProgram d)) (natProgram 1)))

/-- Running the program `push2Program n d a b` on `i` returns `push2D (n.run i) (d.run i) (a.run i) (b.run
i)`. -/
@[simp] theorem push2Program_run (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB)
    (a b : Program I KNode eI knodeBits) (i : I) :
    (push2Program n d a b).run i = push2D (n.run i) (d.run i) (a.run i) (b.run i) := by
  simp [push2Program, push2D]

/-- The concatenations of two pairs, as a program. -/
def pairCatProgram (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB) (x y : Program I (ℕ × ℕ) eI prB) :
    Program I (List KNode × (ℕ × ℕ)) eI nPB :=
  push2Program n d (catKP (fstP x) (fstP y)) (catKP (sndP x) (sndP y))

/-- Running the program `pairCatProgram n d x y` on `i` returns `pairCatD (n.run i) (d.run i) (x.run i)
(y.run i)`. -/
@[simp] theorem pairCatProgram_run (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB)
    (x y : Program I (ℕ × ℕ) eI prB) (i : I) :
    (pairCatProgram n d x y).run i = pairCatD (n.run i) (d.run i) (x.run i) (y.run i) := by
  simp [pairCatProgram, pairCatD]

/-- The letters `k ≤ i < k + l` of a pair, as a program. -/
def pairSubProgram (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB) (x : Program I (ℕ × ℕ) eI prB)
    (k l : Program I ℕ eI NB) : Program I (List KNode × (ℕ × ℕ)) eI nPB :=
  push2Program n d (subKP (fstP x) k l) (subKP (sndP x) k l)

/-- Running the program `pairSubProgram n d x k l` on `i` returns `pairSubD (n.run i) (d.run i) (x.run i)
(k.run i) (l.run i)`. -/
@[simp] theorem pairSubProgram_run (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB)
    (x : Program I (ℕ × ℕ) eI prB) (k l : Program I ℕ eI NB) (i : I) :
    (pairSubProgram n d x k l).run i = pairSubD (n.run i) (d.run i) (x.run i) (k.run i) (l.run i) := by
  simp [pairSubProgram, pairSubD]

/-- A pair in reversed dual order, as a program. -/
def pairRevProgram (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB) (x : Program I (ℕ × ℕ) eI prB) :
    Program I (List KNode × (ℕ × ℕ)) eI nPB :=
  push2Program n d (dualKP (sndP x)) (dualKP (fstP x))

/-- Running the program `pairRevProgram n d x` on `i` returns `pairRevD (n.run i) (d.run i) (x.run i)`. -/
@[simp] theorem pairRevProgram_run (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB)
    (x : Program I (ℕ × ℕ) eI prB) (i : I) :
    (pairRevProgram n d x).run i = pairRevD (n.run i) (d.run i) (x.run i) := by
  simp [pairRevProgram, pairRevD]

/-- The empty pair, as a program. -/
def pairEmptyProgram (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB) :
    Program I (List KNode × (ℕ × ℕ)) eI nPB :=
  push2Program n d emptyKP emptyKP

/-- Running the program `pairEmptyProgram n d` on `i` returns `pairEmptyD (n.run i) (d.run i)`. -/
@[simp] theorem pairEmptyProgram_run (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB) (i : I) :
    (pairEmptyProgram n d).run i = pairEmptyD (n.run i) (d.run i) := by
  simp [pairEmptyProgram, pairEmptyD]

/-- A pair read the other way round when flagged, as a program. -/
def pairFlipProgram (b : Program I Bool eI BB) (x : Program I (ℕ × ℕ) eI prB) : Program I (ℕ × ℕ) eI prB :=
  ifProgram b ((sndP x).fanout (fstP x)) x

/-- Running the program `pairFlipProgram b x` on `i` returns `pairFlip (b.run i) (x.run i)`. -/
@[simp] theorem pairFlipProgram_run (b : Program I Bool eI BB) (x : Program I (ℕ × ℕ) eI prB) (i : I) :
    (pairFlipProgram b x).run i = pairFlip (b.run i) (x.run i) := by
  simp only [pairFlipProgram, ifProgram_run, Program.fanout_run, sndP_run, fstP_run, pairFlip]

end Gen

/-! ## Bounds of nodes -/

/-- **The numbers of a node are below `V`.** -/
def KnodeLT (V : ℕ) : KNode → Prop
  | .ports _ => True
  | .reps _ => True
  | .sub u k n => u < V ∧ k < V ∧ n < V
  | .cat u v => u < V ∧ v < V
  | .dual u => u < V
  | .empty => True

/-- A number below `2 ^ k` has bit size at most `k`. -/
theorem nsz_lt {c k : ℕ} (h : c < 2 ^ k) : natBitEncoding.size c ≤ k := size_le_of_lt_two_pow h

/-- **A node with numbers below `2 ^ E` has at most `5 E + 10` bits.** -/
theorem knodeBits_size_le {E : ℕ} {x : KNode} (h : KnodeLT (2 ^ E) x) : knodeBits.size x ≤ 5 * E + 10 := by
  have e : knodeBits.size x = knodeCodeBits.size (knodeCode x) := rfl
  have s : ∀ v, v < 2 ^ E → natBitEncoding.size v ≤ E := fun v hv => size_le_of_lt_two_pow hv
  have z0 : natBitEncoding.size 0 ≤ 0 := nsz_lt (k := 0) (by norm_num)
  have z1 : natBitEncoding.size 1 ≤ 1 := nsz_lt (k := 1) (by norm_num)
  have z2 : natBitEncoding.size 2 ≤ 2 := nsz_lt (k := 2) (by norm_num)
  have z3 : natBitEncoding.size 3 ≤ 2 := nsz_lt (k := 2) (by norm_num)
  have z4 : natBitEncoding.size 4 ≤ 3 := nsz_lt (k := 3) (by norm_num)
  have z5 : natBitEncoding.size 5 ≤ 3 := nsz_lt (k := 3) (by norm_num)
  rw [e]
  rcases x with b | b | ⟨u, k, n⟩ | ⟨u, v⟩ | u | _
  · have h1 : natBitEncoding.size (if b then 1 else 0) ≤ 1 := by split_ifs <;> omega
    simp only [knodeCode, prodBitEncoding_size]
    omega
  · have h1 : natBitEncoding.size (if b then 1 else 0) ≤ 1 := by split_ifs <;> omega
    simp only [knodeCode, prodBitEncoding_size]
    omega
  · obtain ⟨h1, h2, h3⟩ := h
    have := s u h1
    have := s k h2
    have := s n h3
    simp only [knodeCode, prodBitEncoding_size]
    omega
  · obtain ⟨h1, h2⟩ := h
    have := s u h1
    have := s v h2
    simp only [knodeCode, prodBitEncoding_size]
    omega
  · simp only [KnodeLT] at h
    have := s u h
    simp only [knodeCode, prodBitEncoding_size]
    omega
  · simp only [knodeCode, prodBitEncoding_size]
    omega

/-- A list of nodes with numbers below `2 ^ E` has at most `2 (length (5 E + 11) + 1)` bits. -/
theorem knsB_size_le {E : ℕ} {l : List KNode} (h : ∀ x ∈ l, KnodeLT (2 ^ E) x) :
    kNsB.size l ≤ 2 * (l.length * (5 * E + 10 + 1) + 1) :=
  listBitEncoding_size_le knodeBits l (5 * E + 10) fun x hx => knodeBits_size_le (h x hx)

/-- A number below `2 ^ E` has at most `E` bits; a pair of them at most `3 E + 1`. -/
theorem prB_size_le {E : ℕ} {x : ℕ × ℕ} (h1 : x.1 < 2 ^ E) (h2 : x.2 < 2 ^ E) : prB.size x ≤ 3 * E + 1 := by
  have a := size_le_of_lt_two_pow h1
  have b := size_le_of_lt_two_pow h2
  have e : prB.size x = 2 * natBitEncoding.size x.1 + 1 + natBitEncoding.size x.2 := prodBitEncoding_size _ _ _
  omega

/-- Room for a number below a power of two: `2 ^ A + c ≤ 2 ^ (A + c)`. -/
theorem pow_add_room (A c : ℕ) : 2 ^ A + c ≤ 2 ^ (A + c) := by
  have h1 : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  rw [Nat.pow_add]
  nlinarith

/-! ## The repetition of a pair -/

/-- The state of the repetition of a pair: the number of nodes before, the pair repeated, the new nodes and their
current pair. -/
abbrev RSt := (ℕ × (ℕ × ℕ)) × (List KNode × (ℕ × ℕ))

/-- The encoding of the state of the repetition. -/
abbrev RStB : BitEncoding RSt := prodBitEncoding (prodBitEncoding NB prB) nPB

/-- One binary digit of the repetition on its state. -/
def repBitS (s : RSt × Bool) : RSt := (s.1.1, repBitD s.1.1.1 s.1.1.2 s.1.2 s.2)

/-- One binary digit of the repetition, as a program. -/
def repBitClient0 : Program (RSt × Bool) RSt (prodBitEncoding RStB BB) RStB :=
  let I := prodBitEncoding RStB BB
  let prm : Program _ (ℕ × (ℕ × ℕ)) I (prodBitEncoding NB prB) := (projectFirst _ _).comp (projectFirst _ _)
  let n : Program _ ℕ I NB := (projectFirst NB prB).comp prm
  let x : Program _ (ℕ × ℕ) I prB := (projectSecond NB prB).comp prm
  let st : Program _ (List KNode × (ℕ × ℕ)) I nPB := (projectSecond _ _).comp (projectFirst _ _)
  let b : Program _ Bool I BB := projectSecond _ _
  let c1 := pairCatProgram n (nodesP st) (pairP st) (pairP st)
  let c2 := pairCatProgram n (nodesP c1) (pairP c1) x
  prm.fanout (ifProgram b c2 c1)

/-- Running the program `repBitClient0` on `s` returns `repBitS s`. -/
theorem repBitClient0_run (s : RSt × Bool) : repBitClient0.run s = repBitS s := by
  obtain ⟨⟨⟨n, x⟩, ⟨d, q⟩⟩, b⟩ := s
  cases b <;> simp [repBitClient0, repBitS, repBitD]

/-- One binary digit of the repetition, its run the step. -/
def repBitClient : Program (RSt × Bool) RSt (prodBitEncoding RStB BB) RStB :=
  repBitClient0.transport repBitS repBitClient0_run

/-- Folding the repetition bit program is folding the offset repetition bit. -/
theorem foldl_repBitS (n : ℕ) (x : ℕ × ℕ) : ∀ (bs : List Bool) (dq : List KNode × (ℕ × ℕ)),
    bs.foldl (fun s b => repBitS (s, b)) ((n, x), dq) = ((n, x), bs.foldl (repBitD n x) dq)
  | [], _ => rfl
  | b :: bs, dq => by
      rw [List.foldl_cons, List.foldl_cons]
      exact foldl_repBitS n x bs _

/-- **The shape of the repetition**: at most four new nodes a digit, with numbers below any bound with room. -/
theorem foldl_repBitD_shape {V n : ℕ} {x : ℕ × ℕ} (hx1 : x.1 < V) (hx2 : x.2 < V) :
    ∀ (bs : List Bool) (d : List KNode) (q : ℕ × ℕ), q.1 < V → q.2 < V → n + d.length + 4 * bs.length ≤ V →
      ∃ e, (bs.foldl (repBitD n x) (d, q)).1 = d ++ e ∧ e.length ≤ 4 * bs.length ∧ (∀ z ∈ e, KnodeLT V z) ∧
        (bs.foldl (repBitD n x) (d, q)).2.1 < V ∧ (bs.foldl (repBitD n x) (d, q)).2.2 < V
  | [], d, q, h1, h2, _ => ⟨[], by simp, by simp, by simp, h1, h2⟩
  | b :: bs, d, q, h1, h2, hr => by
      rw [List.foldl_cons]
      have hlen : (b :: bs).length = bs.length + 1 := rfl
      cases b
      · have e1 : repBitD n x (d, q) false = (d ++ [.cat q.1 q.1, .cat q.2 q.2], (n + d.length, n + d.length + 1)) :=
          rfl
        rw [e1]
        obtain ⟨e, he, hel, hlt, g1, g2⟩ := foldl_repBitD_shape (n := n) hx1 hx2 bs (d ++ [.cat q.1 q.1, .cat q.2 q.2])
          (n + d.length, n + d.length + 1) (by simp only; omega) (by simp only; omega)
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        refine ⟨[.cat q.1 q.1, .cat q.2 q.2] ++ e, by rw [he, List.append_assoc], by simp; omega, ?_, g1, g2⟩
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact ⟨h1, h1⟩
          · exact ⟨h2, h2⟩
        · exact hlt z hz
      · have e1 : repBitD n x (d, q) true = (d ++ [.cat q.1 q.1, .cat q.2 q.2] ++ [.cat (n + d.length) x.1,
            .cat (n + d.length + 1) x.2], (n + (d.length + 2), n + (d.length + 2) + 1)) := by
          simp [repBitD, pairCatD, push2D]
        rw [e1]
        obtain ⟨e, he, hel, hlt, g1, g2⟩ := foldl_repBitD_shape (n := n) hx1 hx2 bs
          (d ++ [.cat q.1 q.1, .cat q.2 q.2] ++ [.cat (n + d.length) x.1, .cat (n + d.length + 1) x.2])
          (n + (d.length + 2), n + (d.length + 2) + 1) (by simp only; omega) (by simp only; omega)
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        refine ⟨[.cat q.1 q.1, .cat q.2 q.2, .cat (n + d.length) x.1, .cat (n + d.length + 1) x.2] ++ e,
          by rw [he]; simp, by simp; omega, ?_, g1, g2⟩
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact ⟨h1, h1⟩
          · exact ⟨h2, h2⟩
          · exact ⟨by omega, hx1⟩
          · exact ⟨by omega, hx2⟩
        · exact hlt z hz

/-- The constant of the bound of the states of the repetition. -/
def repConstant : ℕ := 1000

/-- The intermediate states of the repetition fold are bounded by a monomial in the input size. -/
theorem repBit_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound RStB BB repBitS (monomialMajorant repConstant 2) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding RStB BB).size (st, entries) =
      2 * RStB.size st + 1 + (listBitEncoding BB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding RStB BB).size (st, entries) = A at hin ⊢
  obtain ⟨⟨n, x⟩, ⟨d, q⟩⟩ := st
  have run : TM2ThreadedListFold.stateAfter repBitS ((n, x), (d, q)) consumed =
      ((n, x), consumed.foldl (repBitD n x) (d, q)) := foldl_repBitS n x consumed _
  rw [run]
  have hst : RStB.size ((n, x), (d, q)) = 2 * (2 * natBitEncoding.size n + 1 + prB.size x) + 1 +
      (2 * kNsB.size d + 1 + prB.size q) := by
    simp only [prodBitEncoding_size]
  have hx : prB.size x = 2 * natBitEncoding.size x.1 + 1 + natBitEncoding.size x.2 := prodBitEncoding_size _ _ _
  have hq : prB.size q = 2 * natBitEncoding.size q.1 + 1 + natBitEncoding.size q.2 := prodBitEncoding_size _ _ _
  have hc : consumed.length ≤ A := by
    have := length_le_listBitEncodingSize BB entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hdl : d.length ≤ A := by
    have : d.length ≤ kNsB.size d := length_le_listBitEncodingSize knodeBits d
    omega
  have hn : n < 2 ^ A := lt_two_pow_of_size (by omega)
  have hx1 : x.1 < 2 ^ A := lt_two_pow_of_size (by omega)
  have hx2 : x.2 < 2 ^ A := lt_two_pow_of_size (by omega)
  have hq1 : q.1 < 2 ^ A := lt_two_pow_of_size (by omega)
  have hq2 : q.2 < 2 ^ A := lt_two_pow_of_size (by omega)
  have hroom := pow_add_room A (5 * A)
  have hmono : 2 ^ A ≤ 2 ^ (A + 5 * A) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e, he, hel, hlt, g1, g2⟩ := foldl_repBitD_shape (V := 2 ^ (A + 5 * A)) (n := n) (x := x)
    (by omega) (by omega) consumed d q (by omega) (by omega) (by omega)
  generalize consumed.foldl (repBitD n x) (d, q) = fin at he g1 g2 ⊢
  obtain ⟨d', q'⟩ := fin
  simp only at he
  subst he
  have g1' : q'.1 < 2 ^ (A + 5 * A) := g1
  have g2' : q'.2 < 2 ^ (A + 5 * A) := g2
  have happ : kNsB.size (d ++ e) + 2 = kNsB.size d + kNsB.size e := listBitEncoding_size_append knodeBits d e
  have hke := knsB_size_le hlt
  have hpq := prB_size_le g1' g2'
  have hfin : RStB.size ((n, x), (d ++ e, q')) = 2 * (2 * natBitEncoding.size n + 1 + prB.size x) + 1 +
      (2 * kNsB.size (d ++ e) + 1 + prB.size q') := by
    simp only [prodBitEncoding_size]
  have k1 : e.length * (5 * (A + 5 * A) + 10 + 1) ≤ (4 * A) * (30 * A + 11) := Nat.mul_le_mul (by omega) (by omega)
  have k2 : 2 * (2 * ((4 * A) * (30 * A + 11) + 1)) + 3 * (A + 5 * A) + 1 + 4 * A ≤ 1000 * (A + 1) ^ 2 := by
    nlinarith
  rw [monomialMajorant_eval, repConstant]
  omega

/-! ## The repetition as a program -/

section Gen2

variable {I : Type} {eI : BitEncoding I}

/-- **A pair repeated `k` times after `n` nodes and the new nodes `d`**, as a program (`pairRepD`). -/
def pairRepProgram (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB) (x : Program I (ℕ × ℕ) eI prB)
    (k : Program I ℕ eI NB) : Program I (List KNode × (ℕ × ℕ)) eI nPB :=
  let init : Program I RSt eI RStB := (n.fanout x).fanout (pairEmptyProgram n d)
  let bits : Program I (List Bool) eI (listBitEncoding BB) := (reverseFramedList BB).comp (naturalBitsProgram.comp k)
  (projectSecond _ _).comp ((threadedListFold RStB BB repBitClient repConstant 2 repBit_prefixBound).comp
    (init.fanout bits))

/-- Running the program `pairRepProgram n d x k` on `i` returns `pairRepD (n.run i) (d.run i) (x.run i)
(k.run i)`. -/
@[simp] theorem pairRepProgram_run (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB)
    (x : Program I (ℕ × ℕ) eI prB) (k : Program I ℕ eI NB) (i : I) :
    (pairRepProgram n d x k).run i = pairRepD (n.run i) (d.run i) (x.run i) (k.run i) := by
  simp only [pairRepProgram, Program.comp_run, Program.fanout_run, projectSecond_run, naturalBitsProgram_run,
    reverseFramedList_run, pairEmptyProgram_run]
  rw [natBitEncoding_encode, TM2NatShift.encodeNat_eq_bits]
  show (((k.run i).bits.reverse.foldl (fun s b => repBitS (s, b)) ((n.run i, x.run i), pairEmptyD (n.run i)
    (d.run i))).2) = _
  rw [foldl_repBitS]
  rfl

end Gen2

/-! ## Growth of the nodes -/

/-- **New nodes after `d`**: at most `k` of them, with numbers below `V`, and the pair below `V`. -/
def GrowOK (V : ℕ) (d : List KNode) (k : ℕ) (r : List KNode × (ℕ × ℕ)) : Prop :=
  ∃ e, r.1 = d ++ e ∧ e.length ≤ k ∧ (∀ z ∈ e, KnodeLT V z) ∧ r.2.1 < V ∧ r.2.2 < V

/-- A growth bound holds for every larger number of added nodes. -/
theorem GrowOK.mono {V k k' : ℕ} {d : List KNode} {r : List KNode × (ℕ × ℕ)} (h : GrowOK V d k r)
    (hk : k ≤ k') : GrowOK V d k' r := by
  obtain ⟨e, he, hel, hlt, h1, h2⟩ := h
  exact ⟨e, he, by omega, hlt, h1, h2⟩

/-- A growth bound bounds the length of the result. -/
theorem GrowOK.len {V k : ℕ} {d : List KNode} {r : List KNode × (ℕ × ℕ)} (h : GrowOK V d k r) :
    r.1.length ≤ d.length + k := by
  obtain ⟨e, he, hel, -, -, -⟩ := h
  rw [he, List.length_append]
  omega

/-- Growth bounds compose with added counts. -/
theorem GrowOK.trans {V k k' : ℕ} {d : List KNode} {r r' : List KNode × (ℕ × ℕ)} (h : GrowOK V d k r)
    (h' : GrowOK V r.1 k' r') : GrowOK V d (k + k') r' := by
  obtain ⟨e, he, hel, hlt, -, -⟩ := h
  obtain ⟨e', he', hel', hlt', h1, h2⟩ := h'
  refine ⟨e ++ e', by rw [he', he, List.append_assoc], by simp; omega, fun z hz => ?_, h1, h2⟩
  rcases List.mem_append.mp hz with hz | hz
  · exact hlt z hz
  · exact hlt' z hz

/-- Pushing two bounded nodes grows by two. -/
theorem push2D_grow {V n : ℕ} (d : List KNode) {a b : KNode} (ha : KnodeLT V a) (hb : KnodeLT V b)
    (hr : n + d.length + 2 ≤ V) : GrowOK V d 2 (push2D n d a b) := by
  refine ⟨[a, b], rfl, by simp, fun z hz => ?_, by simp only [push2D]; omega, by simp only [push2D]; omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ha
  · exact hb

/-- The offset concatenation pair of bounded pairs grows by two. -/
theorem pairCatD_grow {V n : ℕ} (d : List KNode) {x y : ℕ × ℕ} (hx1 : x.1 < V) (hx2 : x.2 < V) (hy1 : y.1 < V)
    (hy2 : y.2 < V) (hr : n + d.length + 2 ≤ V) : GrowOK V d 2 (pairCatD n d x y) :=
  push2D_grow d ⟨hx1, hy1⟩ ⟨hx2, hy2⟩ hr

/-- The offset sub pair of bounded data grows by two. -/
theorem pairSubD_grow {V n : ℕ} (d : List KNode) {x : ℕ × ℕ} {k l : ℕ} (hx1 : x.1 < V) (hx2 : x.2 < V)
    (hk : k < V) (hl : l < V) (hr : n + d.length + 2 ≤ V) : GrowOK V d 2 (pairSubD n d x k l) :=
  push2D_grow d ⟨hx1, hk, hl⟩ ⟨hx2, hk, hl⟩ hr

/-- The offset dual pair of a bounded pair grows by two. -/
theorem pairRevD_grow {V n : ℕ} (d : List KNode) {x : ℕ × ℕ} (hx1 : x.1 < V) (hx2 : x.2 < V)
    (hr : n + d.length + 2 ≤ V) : GrowOK V d 2 (pairRevD n d x) :=
  push2D_grow d (a := .dual x.2) (b := .dual x.1) hx2 hx1 hr

/-- The offset empty pair grows by two. -/
theorem pairEmptyD_grow {V n : ℕ} (d : List KNode) (hr : n + d.length + 2 ≤ V) :
    GrowOK V d 2 (pairEmptyD n d) :=
  push2D_grow d trivial trivial hr

/-- Flipping a bounded pair keeps it bounded. -/
theorem pairFlip_lt {V : ℕ} (b : Bool) {x : ℕ × ℕ} (h1 : x.1 < V) (h2 : x.2 < V) :
    (pairFlip b x).1 < V ∧ (pairFlip b x).2 < V := by
  cases b
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

/-- **The growth of the repetition of a pair.** -/
theorem pairRepD_grow {V n : ℕ} (d : List KNode) {x : ℕ × ℕ} (k : ℕ) (hx1 : x.1 < V) (hx2 : x.2 < V)
    (hr : n + d.length + 2 + 4 * k.bits.length ≤ V) : GrowOK V d (2 + 4 * k.bits.length) (pairRepD n d x k) := by
  have h0 := pairEmptyD_grow (n := n) d (V := V) (by omega)
  obtain ⟨e0, he0, hel0, hlt0, g1, g2⟩ := h0
  have hl0 : (pairEmptyD n d).1.length ≤ d.length + 2 := by rw [he0, List.length_append]; omega
  obtain ⟨e, he, hel, hlt, f1, f2⟩ := foldl_repBitD_shape (V := V) (n := n) (x := x) hx1 hx2 k.bits.reverse
    (pairEmptyD n d).1 (pairEmptyD n d).2 g1 g2 (by rw [List.length_reverse]; omega)
  refine ⟨e0 ++ e, ?_, ?_, fun z hz => ?_, f1, f2⟩
  · show (k.bits.reverse.foldl (repBitD n x) (pairEmptyD n d)).1 = _
    rw [he, he0, List.append_assoc]
  · rw [List.length_reverse] at hel
    simp only [List.length_append]
    omega
  · rcases List.mem_append.mp hz with hz | hz
    · exact hlt0 z hz
    · exact hlt z hz

/-! ## The slices of a batch -/

/-- **The growth of a slice of a pair.** -/
theorem slicePairD_grow {V n : ℕ} (d : List KNode) {root : ℕ × ℕ} {s l : ℕ} (ρ : Bool) (hr1 : root.1 < V)
    (hr2 : root.2 < V) (hs : s < V) (hl : l < V) (hr : n + d.length + 4 ≤ V) :
    GrowOK V d 4 (slicePairD n d root s l ρ) := by
  have h1 := pairSubD_grow (n := n) d hr1 hr2 hs hl (by omega)
  cases ρ
  · exact h1.mono (by omega)
  · have hl1 := h1.len
    have hh := h1
    obtain ⟨-, -, -, -, g1, g2⟩ := hh
    exact h1.trans (pairRevD_grow _ g1 g2 (by omega))

/-- **The growth of one slice of a batch.** -/
theorem sliceStepD_grow {V n : ℕ} (bits : ℕ → Bool) {root : ℕ × ℕ} (acc : List KNode × (ℕ × ℕ))
    (x : ℕ × ℕ × Bool × ℕ) (hr1 : root.1 < V) (hr2 : root.2 < V) (hs : x.1 < V) (hl : x.2.1 < V)
    (ha1 : acc.2.1 < V) (ha2 : acc.2.2 < V) (hr : n + acc.1.length + 6 ≤ V) :
    GrowOK V acc.1 6 (sliceStepD n bits root acc x) := by
  have h1 := slicePairD_grow (n := n) acc.1 x.2.2.1 hr1 hr2 hs hl (by omega)
  have hl1 := h1.len
  have hh := h1
  obtain ⟨-, -, -, -, g1, g2⟩ := hh
  have f := pairFlip_lt (bits x.2.2.2) g1 g2
  exact h1.trans (pairCatD_grow _ ha1 ha2 f.1 f.2 (by omega))

/-- **The growth of the slices of a batch**: at most six nodes a slice. -/
theorem foldl_sliceStepD_grow {V n : ℕ} (bits : ℕ → Bool) {root : ℕ × ℕ} (hr1 : root.1 < V) (hr2 : root.2 < V) :
    ∀ (sl : List (ℕ × ℕ × Bool × ℕ)) (acc : List KNode × (ℕ × ℕ)), (∀ x ∈ sl, x.1 < V ∧ x.2.1 < V) →
      acc.2.1 < V → acc.2.2 < V → n + acc.1.length + 6 * sl.length ≤ V →
        GrowOK V acc.1 (6 * sl.length) (sl.foldl (sliceStepD n bits root) acc)
  | [], acc, _, h1, h2, _ => ⟨[], by simp, by simp, by simp, h1, h2⟩
  | x :: sl, acc, hsl, h1, h2, hr => by
      rw [List.foldl_cons]
      have hlen : (x :: sl).length = sl.length + 1 := rfl
      have hx := hsl x List.mem_cons_self
      have g := sliceStepD_grow (n := n) bits acc x hr1 hr2 hx.1 hx.2 h1 h2 (by omega)
      have gl := g.len
      have gg := g
      obtain ⟨-, -, -, -, g1, g2⟩ := gg
      have rest := foldl_sliceStepD_grow (n := n) bits hr1 hr2 sl (sliceStepD n bits root acc x)
        (fun y hy => hsl y (List.mem_cons_of_mem _ hy)) g1 g2 (by omega)
      exact (g.trans rest).mono (by omega)

/-- The state of the slices of a batch: the number of nodes before, the parities of the codes and the root pair,
the new nodes and the current pair. -/
abbrev SSt := ((ℕ × List Bool) × (ℕ × ℕ)) × (List KNode × (ℕ × ℕ))

/-- The encoding of the state of the slices. -/
abbrev sStB : BitEncoding SSt := prodBitEncoding (prodBitEncoding (prodBitEncoding NB (listBitEncoding BB)) prB) nPB

/-- One slice of a batch on its state. -/
def sliceStepS (s : SSt × (ℕ × ℕ × Bool × ℕ)) : SSt :=
  (s.1.1, sliceStepD s.1.1.1.1 (fun f => s.1.1.1.2.getD f false) s.1.1.2 s.1.2 s.2)

section Gen3

variable {I : Type} {eI : BitEncoding I}

/-- A slice of a pair, as a program (`slicePairD`). -/
def slicePairProgram (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB) (root : Program I (ℕ × ℕ) eI prB)
    (s l : Program I ℕ eI NB) (ρ : Program I Bool eI BB) : Program I (List KNode × (ℕ × ℕ)) eI nPB :=
  ifProgram ρ (pairRevProgram n (nodesP (pairSubProgram n d root s l)) (pairP (pairSubProgram n d root s l))) (pairSubProgram n d root s l)

/-- Running the program `slicePairProgram n d root s l ρ` on `i` returns `slicePairD (n.run i) (d.run i)
(root.run i) (s.run i) (l.run i) (ρ.run i)`. -/
@[simp] theorem slicePairProgram_run (n : Program I ℕ eI NB) (d : Program I (List KNode) eI kNsB)
    (root : Program I (ℕ × ℕ) eI prB) (s l : Program I ℕ eI NB) (ρ : Program I Bool eI BB) (i : I) :
    (slicePairProgram n d root s l ρ).run i = slicePairD (n.run i) (d.run i) (root.run i) (s.run i) (l.run i) (ρ.run i) := by
  simp only [slicePairProgram, ifProgram_run, pairRevProgram_run, nodesP_run, pairP_run, pairSubProgram_run, slicePairD]

end Gen3

/-- One slice of a batch, as a program. -/
def sliceClient0 : Program (SSt × (ℕ × ℕ × Bool × ℕ)) SSt (prodBitEncoding sStB cSlB) sStB :=
  let I := prodBitEncoding sStB cSlB
  let prm : Program _ ((ℕ × List Bool) × (ℕ × ℕ)) I _ := (projectFirst _ _).comp (projectFirst _ _)
  let n : Program _ ℕ I NB := (projectFirst NB _).comp ((projectFirst _ prB).comp prm)
  let bl : Program _ (List Bool) I (listBitEncoding BB) := (projectSecond NB _).comp ((projectFirst _ prB).comp prm)
  let root : Program _ (ℕ × ℕ) I prB := (projectSecond _ prB).comp prm
  let st : Program _ (List KNode × (ℕ × ℕ)) I nPB := (projectSecond _ _).comp (projectFirst _ _)
  let x : Program _ (ℕ × ℕ × Bool × ℕ) I cSlB := projectSecond _ _
  let s : Program _ ℕ I NB := (projectFirst NB _).comp x
  let l : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp x)
  let ρ : Program _ Bool I BB := (projectFirst BB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp x))
  let f : Program _ ℕ I NB := (projectSecond BB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp x))
  let sp := slicePairProgram n (nodesP st) root s l ρ
  prm.fanout (pairCatProgram n (nodesP sp) (pairP st) (pairFlipProgram (getDP f bl false) (pairP sp)))

/-- Running the program `sliceClient0` on `s` returns `sliceStepS s`. -/
theorem sliceClient0_run (s : SSt × (ℕ × ℕ × Bool × ℕ)) : sliceClient0.run s = sliceStepS s := by
  obtain ⟨⟨⟨⟨n, bl⟩, root⟩, ⟨d, q⟩⟩, ⟨a, b, ρ, f⟩⟩ := s
  simp [sliceClient0, sliceStepS, sliceStepD]

/-- One slice of a batch, its run the step. -/
def sliceClient : Program (SSt × (ℕ × ℕ × Bool × ℕ)) SSt (prodBitEncoding sStB cSlB) sStB :=
  sliceClient0.transport sliceStepS sliceClient0_run

/-- Folding the slice step program is folding the offset slice step. -/
theorem foldl_sliceStepS (n : ℕ) (bl : List Bool) (root : ℕ × ℕ) :
    ∀ (sl : List (ℕ × ℕ × Bool × ℕ)) (dq : List KNode × (ℕ × ℕ)),
      sl.foldl (fun s x => sliceStepS (s, x)) (((n, bl), root), dq) =
        (((n, bl), root), sl.foldl (sliceStepD n (fun f => bl.getD f false) root) dq)
  | [], _ => rfl
  | x :: sl, dq => by
      rw [List.foldl_cons, List.foldl_cons]
      exact foldl_sliceStepS n bl root sl _

/-- The constant of the bound of the states of the slices. -/
def sliceConstant : ℕ := 2000

/-- The intermediate states of the slice fold are bounded by a monomial in the input size. -/
theorem slice_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound sStB cSlB sliceStepS (monomialMajorant sliceConstant 2) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding sStB cSlB).size (st, entries) =
      2 * sStB.size st + 1 + (listBitEncoding cSlB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding sStB cSlB).size (st, entries) = A at hin ⊢
  obtain ⟨⟨⟨n, bl⟩, root⟩, ⟨d, q⟩⟩ := st
  have run : TM2ThreadedListFold.stateAfter sliceStepS (((n, bl), root), (d, q)) consumed =
      (((n, bl), root), consumed.foldl (sliceStepD n (fun f => bl.getD f false) root) (d, q)) :=
    foldl_sliceStepS n bl root consumed _
  rw [run]
  have hst : sStB.size (((n, bl), root), (d, q)) = 2 * (2 * (2 * natBitEncoding.size n + 1 +
      (listBitEncoding BB).size bl) + 1 + prB.size root) + 1 + (2 * kNsB.size d + 1 + prB.size q) := by
    simp only [prodBitEncoding_size]
  have hr : prB.size root = 2 * natBitEncoding.size root.1 + 1 + natBitEncoding.size root.2 :=
    prodBitEncoding_size _ _ _
  have hq : prB.size q = 2 * natBitEncoding.size q.1 + 1 + natBitEncoding.size q.2 := prodBitEncoding_size _ _ _
  have hc : consumed.length ≤ A := by
    have := length_le_listBitEncodingSize cSlB entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hdl : d.length ≤ A := by
    have : d.length ≤ kNsB.size d := length_le_listBitEncodingSize knodeBits d
    omega
  have hn : n < 2 ^ A := lt_two_pow_of_size (by omega)
  have hroom := pow_add_room A (7 * A)
  have hmono : 2 ^ A ≤ 2 ^ (A + 7 * A) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsl : ∀ x ∈ consumed, x.1 < 2 ^ (A + 7 * A) ∧ x.2.1 < 2 ^ (A + 7 * A) := by
    intro x hx
    have hx' : x ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hx
    have h1 := elementSize_le_listBitEncodingSize cSlB hx'
    have e3 : cSlB.size x = 2 * natBitEncoding.size x.1 + 1 + (2 * natBitEncoding.size x.2.1 + 1 +
        (2 * boolBitEncoding.size x.2.2.1 + 1 + natBitEncoding.size x.2.2.2)) := by
      simp only [prodBitEncoding_size, NB]
    have a1 : x.1 < 2 ^ A := lt_two_pow_of_size (by omega)
    have a2 : x.2.1 < 2 ^ A := lt_two_pow_of_size (by omega)
    omega
  have g := foldl_sliceStepD_grow (V := 2 ^ (A + 7 * A)) (n := n) (fun f => bl.getD f false) (root := root)
    (by have : root.1 < 2 ^ A := lt_two_pow_of_size (by omega); omega)
    (by have : root.2 < 2 ^ A := lt_two_pow_of_size (by omega); omega) consumed (d, q) hsl
    (by have : q.1 < 2 ^ A := lt_two_pow_of_size (by omega); simp only; omega)
    (by have : q.2 < 2 ^ A := lt_two_pow_of_size (by omega); simp only; omega) (by simp only; omega)
  obtain ⟨e, he, hel, hlt, g1, g2⟩ := g
  generalize consumed.foldl (sliceStepD n (fun f => bl.getD f false) root) (d, q) = fin at he g1 g2 ⊢
  obtain ⟨d', q'⟩ := fin
  simp only at he
  subst he
  have g1' : q'.1 < 2 ^ (A + 7 * A) := g1
  have g2' : q'.2 < 2 ^ (A + 7 * A) := g2
  have happ : kNsB.size (d ++ e) + 2 = kNsB.size d + kNsB.size e := listBitEncoding_size_append knodeBits d e
  have hke := knsB_size_le hlt
  have hpq := prB_size_le g1' g2'
  have hfin : sStB.size (((n, bl), root), (d ++ e, q')) = 2 * (2 * (2 * natBitEncoding.size n + 1 +
      (listBitEncoding BB).size bl) + 1 + prB.size root) + 1 + (2 * kNsB.size (d ++ e) + 1 + prB.size q') := by
    simp only [prodBitEncoding_size]
  have k1 : e.length * (5 * (A + 7 * A) + 10 + 1) ≤ (6 * A) * (40 * A + 11) := Nat.mul_le_mul (by omega) (by omega)
  have k2 : 2 * (2 * ((6 * A) * (40 * A + 11) + 1)) + 3 * (A + 7 * A) + 1 + 4 * A ≤ 2000 * (A + 1) ^ 2 := by
    nlinarith
  rw [monomialMajorant_eval, sliceConstant]
  omega

section Gen4

variable {I : Type} {eI : BitEncoding I}

/-- **The slices of a batch of a pair after `n` nodes and the new nodes `d`**, as a program: the fold of
`sliceStepD` from the empty pair. -/
def sliceFoldProgram (n : Program I ℕ eI NB) (bl : Program I (List Bool) eI (listBitEncoding BB))
    (root : Program I (ℕ × ℕ) eI prB) (sl : Program I (List (ℕ × ℕ × Bool × ℕ)) eI (listBitEncoding cSlB))
    (d : Program I (List KNode) eI kNsB) : Program I (List KNode × (ℕ × ℕ)) eI nPB :=
  let init : Program I SSt eI sStB := ((n.fanout bl).fanout root).fanout (pairEmptyProgram n d)
  (projectSecond _ _).comp ((threadedListFold sStB cSlB sliceClient sliceConstant 2 slice_prefixBound).comp
    (init.fanout sl))

/-- Running the slice fold program folds the offset slice step over the slices. -/
@[simp] theorem sliceFoldP_run (n : Program I ℕ eI NB) (bl : Program I (List Bool) eI (listBitEncoding BB))
    (root : Program I (ℕ × ℕ) eI prB) (sl : Program I (List (ℕ × ℕ × Bool × ℕ)) eI (listBitEncoding cSlB))
    (d : Program I (List KNode) eI kNsB) (i : I) :
    (sliceFoldProgram n bl root sl d).run i = (sl.run i).foldl (sliceStepD (n.run i) (fun f => (bl.run i).getD f false)
      (root.run i)) (pairEmptyD (n.run i) (d.run i)) := by
  simp only [sliceFoldProgram, Program.comp_run, Program.fanout_run, projectSecond_run, pairEmptyProgram_run]
  show ((sl.run i).foldl (fun s x => sliceStepS (s, x)) (((n.run i, bl.run i), root.run i),
    pairEmptyD (n.run i) (d.run i))).2 = _
  rw [foldl_sliceStepS]

end Gen4

end SymPlGH.Record.Direct.OrbitKeys
