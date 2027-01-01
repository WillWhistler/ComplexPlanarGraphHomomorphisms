module

public import SymPlGH.Even.Direct.EndPiecesFold
public import SymPlGH.Even.Direct.RReduceProgram
public import SymPlGH.Even.Direct.Core.CoreListOps

/-!
# The fold over the tokens of a recipe as a program

See Lemma 14.34. Each list exposed by a subrecipe consists of intervals of leaf lists: a leaf supplies a
constant number, a tensor concatenates, and a composite keeps the outer lists and consumes the middle lists. The pairing
of two lists of runs is a threaded fold of one step over `|as| + |bs|` entries (`runPairStep`, `pairRuns_eq_fold`,
`pairRunsProgram`). The fold over the tokens with a stack of the completed subrecipes is a threaded fold whose client
pushes the data of a leaf from any leaf program or combines the two last subrecipes (`jstepClient`, `jfoldProgram`). Its
states are polynomial in the input for every leaf program: the numbers stay below a power of two fixed by the input and
the output bound of the leaf program, the runs grow by the leaves and the pieces by the leaves and the pairings
(`foldl_jstepE_props`, `stack_size_le`, `jfold_prefixBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.JoinProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run listBitEncoding_size_eq_sum lt_two_pow_of_size
  size_le_of_lt_two_pow)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run leP leP_run addP addP_run subP subP_run
  appP appP_run singleProgram singleProgram_run consP consP_run isNatProgram isNatProgram_run notP notP_run)
open SymPlGH.Record.Direct.CoreProg (minP minP_run lengthProgram lengthProgram_run dropP dropP_run natProgram natProgram_run)

/-! ## The pairing of runs by steps -/

/-- **One step of the pairing of two lists of runs**: the head piece of the first runs, and the rest of the runs. -/
def runPairStep (s : JTriple) : JTriple :=
  match s.1, s.2.1 with
  | a :: as, b :: bs =>
      (consRest a (min a.2.1 b.2.1) as, consRest b (min a.2.1 b.2.1) bs, s.2.2 ++ [headPiece a b (min a.2.1 b.2.1)])
  | _, _ => s

/-- Iterating the run pair step appends the pieces of pairing the runs. -/
theorem iterate_runPairStep : ∀ (fuel : ℕ) (as bs : List Run) (acc : List Piece),
    (runPairStep^[fuel] (as, bs, acc)).2.2 = acc ++ pairRunsAux fuel as bs
  | 0, _, _, acc => by simp [pairRunsAux]
  | fuel + 1, [], bs, acc => by
      rw [Function.iterate_fixed (show runPairStep ([], bs, acc) = ([], bs, acc) from rfl)]
      simp [pairRunsAux]
  | fuel + 1, a :: as, [], acc => by
      rw [Function.iterate_fixed (show runPairStep (a :: as, [], acc) = (a :: as, [], acc) from rfl)]
      simp [pairRunsAux]
  | fuel + 1, a :: as, b :: bs, acc => by
      rw [Function.iterate_succ_apply]
      show (runPairStep^[fuel] (consRest a (min a.2.1 b.2.1) as, consRest b (min a.2.1 b.2.1) bs,
        acc ++ [headPiece a b (min a.2.1 b.2.1)])).2.2 = _
      rw [iterate_runPairStep fuel, pairRunsAux, List.append_assoc, List.singleton_append]

/-- Folding a step that ignores the entries iterates it as often as the list is long. -/
theorem foldl_const_iterate {α β : Type} (f : α → α) : ∀ (l : List β) (x : α),
    l.foldl (fun s _ => f s) x = f^[l.length] x
  | [], _ => rfl
  | _ :: l, x => by rw [List.foldl_cons, foldl_const_iterate f l, List.length_cons, Function.iterate_succ_apply]

/-- **The pairing of two lists of runs as a fold** of one step over `|as| + |bs|` entries. -/
theorem pairRuns_eq_fold (as bs : List Run) :
    pairRuns as bs = ((as ++ bs).foldl (fun s _ => runPairStep s) (as, bs, [])).2.2 := by
  rw [foldl_const_iterate, iterate_runPairStep, List.length_append, List.nil_append]
  rfl

/-! ## Bounded runs and pieces -/

/-- A run ending at most at `M`. -/
def RunLE (M : ℕ) (r : Run) : Prop := r.1 + r.2.1 ≤ M

/-- A piece with its numbers at most `M`. -/
def PieceLE (M : ℕ) (p : Piece) : Prop := p.1 ≤ M ∧ p.2.1 ≤ M ∧ p.2.2.1 ≤ M

/-- The data of a subrecipe with its numbers at most `M`. -/
def JLE (M : ℕ) (x : JTriple) : Prop :=
  (∀ r ∈ x.1, RunLE M r) ∧ (∀ r ∈ x.2.1, RunLE M r) ∧ ∀ p ∈ x.2.2, PieceLE M p

/-- A run bound holds for every larger bound. -/
theorem RunLE.mono {M M' : ℕ} {r : Run} (h : RunLE M r) (hM : M ≤ M') : RunLE M' r := le_trans h hM

/-- A piece bound holds for every larger bound. -/
theorem PieceLE.mono {M M' : ℕ} {p : Piece} (h : PieceLE M p) (hM : M ≤ M') : PieceLE M' p :=
  ⟨h.1.trans hM, h.2.1.trans hM, h.2.2.trans hM⟩

/-- A join bound holds for every larger bound. -/
theorem JLE.mono {M M' : ℕ} {x : JTriple} (h : JLE M x) (hM : M ≤ M') : JLE M' x :=
  ⟨fun r hr => (h.1 r hr).mono hM, fun r hr => (h.2.1 r hr).mono hM, fun p hp => (h.2.2 p hp).mono hM⟩

/-- The head piece of two bounded runs is bounded. -/
theorem headPiece_le {M : ℕ} {a b : Run} {l : ℕ} (ha : RunLE M a) (hb : RunLE M b) (hla : l ≤ a.2.1)
    (hlb : l ≤ b.2.1) : PieceLE M (headPiece a b l) := by
  obtain ⟨sa, la, ra⟩ := a
  obtain ⟨sb, lb, rb⟩ := b
  unfold RunLE at ha hb
  simp only at ha hb hla hlb
  cases ra <;> cases rb <;> simp only [headPiece, PieceLE] <;> omega

/-- The rest after consuming part of a run keeps the runs bounded. -/
theorem consRest_le {M : ℕ} {a : Run} {l : ℕ} {rs : List Run} (ha : RunLE M a) (hl : l ≤ a.2.1)
    (hrs : ∀ r ∈ rs, RunLE M r) : ∀ r ∈ consRest a l rs, RunLE M r := by
  unfold consRest
  split_ifs
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨s, len, rv⟩ := a
      unfold RunLE at ha ⊢
      simp only at ha hl
      cases rv <;> simp only [dropRun, Bool.false_eq_true, ↓reduceIte] <;> omega
    · exact hrs r hr
  · exact hrs

/-- The rest after consuming part of a run has at most one more run. -/
theorem length_consRest_le (a : Run) (l : ℕ) (rs : List Run) : (consRest a l rs).length ≤ rs.length + 1 := by
  unfold consRest
  split_ifs <;> simp

/-- Pairing bounded runs gives bounded pieces. -/
theorem pairRunsAux_le {M : ℕ} : ∀ (fuel : ℕ) (as bs : List Run), (∀ r ∈ as, RunLE M r) →
    (∀ r ∈ bs, RunLE M r) → ∀ p ∈ pairRunsAux fuel as bs, PieceLE M p
  | 0, _, _, _, _, p, hp => by simp [pairRunsAux] at hp
  | _ + 1, [], _, _, _, p, hp => by simp [pairRunsAux] at hp
  | _ + 1, _ :: _, [], _, _, p, hp => by simp [pairRunsAux] at hp
  | fuel + 1, a :: as, b :: bs, ha, hb, p, hp => by
      rw [pairRunsAux] at hp
      have ha0 := ha a List.mem_cons_self
      have hb0 := hb b List.mem_cons_self
      rcases List.mem_cons.mp hp with rfl | hp
      · exact headPiece_le ha0 hb0 (min_le_left _ _) (min_le_right _ _)
      · exact pairRunsAux_le fuel _ _ (consRest_le ha0 (min_le_left _ _) fun r hr => ha r (List.mem_cons_of_mem _ hr))
          (consRest_le hb0 (min_le_right _ _) fun r hr => hb r (List.mem_cons_of_mem _ hr)) p hp

/-- Pairing runs with fuel `fuel` gives at most `fuel` pieces. -/
alias length_pairRunsAux_le := SymPlGH.Algorithm.Bands.length_pairRunsAux_le

/-- Pairing bounded runs gives bounded pieces. -/
theorem pairRuns_le {M : ℕ} {as bs : List Run} (ha : ∀ r ∈ as, RunLE M r) (hb : ∀ r ∈ bs, RunLE M r) :
    ∀ p ∈ pairRuns as bs, PieceLE M p := pairRunsAux_le _ as bs ha hb

/-- Pairing runs gives at most as many pieces as runs. -/
theorem length_pairRuns_le (as bs : List Run) : (pairRuns as bs).length ≤ as.length + bs.length :=
  length_pairRunsAux_le _ as bs

/-- One step of the pairing keeps the runs bounded and adds at most one bounded piece. -/
theorem runPairStep_inv {M : ℕ} {s : JTriple} (h1 : ∀ r ∈ s.1, RunLE M r) (h2 : ∀ r ∈ s.2.1, RunLE M r) :
    (∀ r ∈ (runPairStep s).1, RunLE M r) ∧ (∀ r ∈ (runPairStep s).2.1, RunLE M r) ∧
      (runPairStep s).1.length ≤ s.1.length ∧ (runPairStep s).2.1.length ≤ s.2.1.length ∧
      ∃ new, (runPairStep s).2.2 = s.2.2 ++ new ∧ new.length ≤ 1 ∧ ∀ p ∈ new, PieceLE M p := by
  obtain ⟨as, bs, acc⟩ := s
  cases as with
  | nil => exact ⟨h1, h2, le_rfl, le_rfl, [], by simp [runPairStep], by simp, by simp⟩
  | cons a as =>
    cases bs with
    | nil => exact ⟨h1, h2, le_rfl, le_rfl, [], by simp [runPairStep], by simp, by simp⟩
    | cons b bs =>
      have ha := h1 a List.mem_cons_self
      have hb := h2 b List.mem_cons_self
      refine ⟨consRest_le ha (min_le_left _ _) (fun r hr => h1 r (List.mem_cons_of_mem _ hr)),
        consRest_le hb (min_le_right _ _) (fun r hr => h2 r (List.mem_cons_of_mem _ hr)),
        length_consRest_le _ _ _, length_consRest_le _ _ _, [headPiece a b (min a.2.1 b.2.1)], rfl, by simp, ?_⟩
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact headPiece_le ha hb (min_le_left _ _) (min_le_right _ _)

/-- Folding the run pair step keeps the runs and pieces bounded. -/
theorem foldl_runPairStep_inv {M : ℕ} : ∀ (es : List Run) (s : JTriple), (∀ r ∈ s.1, RunLE M r) →
    (∀ r ∈ s.2.1, RunLE M r) →
      (es.foldl (fun s _ => runPairStep s) s).1.length ≤ s.1.length ∧
      (es.foldl (fun s _ => runPairStep s) s).2.1.length ≤ s.2.1.length ∧
      (∀ r ∈ (es.foldl (fun s _ => runPairStep s) s).1, RunLE M r) ∧
      (∀ r ∈ (es.foldl (fun s _ => runPairStep s) s).2.1, RunLE M r) ∧
      ∃ new, (es.foldl (fun s _ => runPairStep s) s).2.2 = s.2.2 ++ new ∧ new.length ≤ es.length ∧
        ∀ p ∈ new, PieceLE M p
  | [], s, h1, h2 => ⟨le_rfl, le_rfl, h1, h2, [], by simp, by simp, by simp⟩
  | e :: es, s, h1, h2 => by
      obtain ⟨g1, g2, g3, g4, new, hnew, hlen, hp⟩ := runPairStep_inv h1 h2
      obtain ⟨k1, k2, k3, k4, new', hnew', hlen', hp'⟩ := foldl_runPairStep_inv es (runPairStep s) g1 g2
      rw [List.foldl_cons]
      refine ⟨k1.trans g3, k2.trans g4, k3, k4, new ++ new', by rw [hnew', hnew, List.append_assoc], ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        omega
      · intro p hp0
        rcases List.mem_append.mp hp0 with hp0 | hp0
        · exact hp p hp0
        · exact hp' p hp0

/-! ## The encodings and their sizes -/

/-- The encoding of a run. -/
abbrev runB : BitEncoding Run := prodBitEncoding NB (prodBitEncoding NB BB)
/-- The encoding of a piece. -/
abbrev PieceB : BitEncoding Piece := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB BB))
/-- The encoding of the data of a subrecipe. -/
abbrev jTB : BitEncoding JTriple :=
  prodBitEncoding (listBitEncoding runB) (prodBitEncoding (listBitEncoding runB) (listBitEncoding PieceB))

/-- The bit size of a run is the sum of the sizes of its fields with framing bits. -/
theorem runB_size (r : Run) :
    runB.size r = 2 * natBitEncoding.size r.1 + 1 + (2 * natBitEncoding.size r.2.1 + 1 + 1) := by
  simp only [prodBitEncoding_size, boolBitEncoding_size, NB, BB]

/-- The bit size of a piece is the sum of the sizes of its fields with framing bits. -/
theorem pieceB_size (p : Piece) : PieceB.size p =
    2 * natBitEncoding.size p.1 + 1 + (2 * natBitEncoding.size p.2.1 + 1 + (2 * natBitEncoding.size p.2.2.1 + 1 + 1)) :=
  by simp only [prodBitEncoding_size, boolBitEncoding_size, NB, BB]

/-- The bit size of a join triple is the sum of the sizes of its three lists with framing bits. -/
theorem jtb_size (x : JTriple) : jTB.size x = 2 * (listBitEncoding runB).size x.1 + 1 +
    (2 * (listBitEncoding runB).size x.2.1 + 1 + (listBitEncoding PieceB).size x.2.2) :=
  by simp only [prodBitEncoding_size]

/-- A bounded run has bit size linear in the size of the bound. -/
theorem runB_size_le {M : ℕ} {r : Run} (h : RunLE M r) : runB.size r ≤ 4 * natBitEncoding.size M + 3 := by
  have h1 := natBitEncoding_size_mono (show r.1 ≤ M by unfold RunLE at h; omega)
  have h2 := natBitEncoding_size_mono (show r.2.1 ≤ M by unfold RunLE at h; omega)
  rw [runB_size]
  omega

/-- A bounded piece has bit size linear in the size of the bound. -/
theorem pieceB_size_le {M : ℕ} {p : Piece} (h : PieceLE M p) : PieceB.size p ≤ 6 * natBitEncoding.size M + 4 := by
  have h1 := natBitEncoding_size_mono h.1
  have h2 := natBitEncoding_size_mono h.2.1
  have h3 := natBitEncoding_size_mono h.2.2
  rw [pieceB_size]
  omega

/-- A list of bounded runs has bit size linear in its length. -/
theorem runsB_size_le {M : ℕ} {rs : List Run} (h : ∀ r ∈ rs, RunLE M r) :
    (listBitEncoding runB).size rs ≤ 2 * (rs.length * (4 * natBitEncoding.size M + 3 + 1) + 1) :=
  listBitEncoding_size_le _ _ _ fun r hr => runB_size_le (h r hr)

/-- A list of bounded pieces has bit size linear in its length. -/
theorem piecesB_size_le {M : ℕ} {ps : List Piece} (h : ∀ p ∈ ps, PieceLE M p) :
    (listBitEncoding PieceB).size ps ≤ 2 * (ps.length * (6 * natBitEncoding.size M + 4 + 1) + 1) :=
  listBitEncoding_size_le _ _ _ fun p hp => pieceB_size_le (h p hp)

/-- A run of bit size at most `n` is bounded by `2 ^ (n + 1)`. -/
theorem runLE_of_size {n : ℕ} {r : Run} (h : runB.size r ≤ n) : RunLE (2 ^ (n + 1)) r := by
  rw [runB_size] at h
  have h1 : r.1 < 2 ^ n := lt_two_pow_of_size (by omega)
  have h2 : r.2.1 < 2 ^ n := lt_two_pow_of_size (by omega)
  unfold RunLE
  rw [pow_succ]
  omega

/-- A piece of bit size at most `n` is bounded by `2 ^ (n + 1)`. -/
theorem pieceLE_of_size {n : ℕ} {p : Piece} (h : PieceB.size p ≤ n) : PieceLE (2 ^ (n + 1)) p := by
  rw [pieceB_size] at h
  have h1 : p.1 < 2 ^ n := lt_two_pow_of_size (by omega)
  have h2 : p.2.1 < 2 ^ n := lt_two_pow_of_size (by omega)
  have h3 : p.2.2.1 < 2 ^ n := lt_two_pow_of_size (by omega)
  have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact ⟨by omega, by omega, by omega⟩

/-! ## The pairing of runs as a program -/

section Gen

variable {I : Type} {eI : BitEncoding I}

/-- The start of a run. -/
def runSt (r : Program I Run eI runB) : Program I ℕ eI NB := (projectFirst _ _).comp r
/-- The length of a run. -/
def runLen (r : Program I Run eI runB) : Program I ℕ eI NB := (projectFirst _ _).comp ((projectSecond _ _).comp r)
/-- The direction of a run. -/
def runRev (r : Program I Run eI runB) : Program I Bool eI BB := (projectSecond _ _).comp ((projectSecond _ _).comp r)

/-- Running the program `runSt r` on `i` returns `(r.run i).1`. -/
@[simp] theorem runSt_run (r : Program I Run eI runB) (i : I) : (runSt r).run i = (r.run i).1 := by
  simp [runSt]
/-- Running the program `runLen r` on `i` returns `(r.run i).2.1`. -/
@[simp] theorem runLen_run (r : Program I Run eI runB) (i : I) : (runLen r).run i = (r.run i).2.1 := by
  simp [runLen]
/-- Running the program `runRev r` on `i` returns `(r.run i).2.2`. -/
@[simp] theorem runRev_run (r : Program I Run eI runB) (i : I) : (runRev r).run i = (r.run i).2.2 := by
  simp [runRev]

/-- The head piece of two runs (`headPiece`). -/
def headPieceProgram (a b : Program I Run eI runB) (l : Program I ℕ eI NB) : Program I Piece eI PieceB :=
  (ifProgram (runRev a) (subP (addP (runSt a) (runLen a)) l) (runSt a)).fanout
    ((ifProgram (runRev b) (subP (addP (runSt b) (runLen b)) l) (runSt b)).fanout
      (l.fanout (ifProgram (runRev a) (notP (runRev b)) (runRev b))))

/-- Running the program `headPieceProgram a b l` on `i` returns `headPiece (a.run i) (b.run i) (l.run i)`. -/
@[simp] theorem headPieceProgram_run (a b : Program I Run eI runB) (l : Program I ℕ eI NB) (i : I) :
    (headPieceProgram a b l).run i = headPiece (a.run i) (b.run i) (l.run i) := by
  simp only [headPieceProgram, Program.fanout_run, ifProgram_run, subP_run, addP_run, runSt_run, runLen_run, runRev_run,
    notP_run]
  generalize a.run i = x
  generalize b.run i = y
  obtain ⟨sa, la, ra⟩ := x
  obtain ⟨sb, lb, rb⟩ := y
  cases ra <;> cases rb <;> rfl

/-- A run after its first `l` numbers (`dropRun`). -/
def dropRunProgram (a : Program I Run eI runB) (l : Program I ℕ eI NB) : Program I Run eI runB :=
  (ifProgram (runRev a) (runSt a) (addP (runSt a) l)).fanout ((subP (runLen a) l).fanout (runRev a))

/-- Running the program `dropRunProgram a l` on `i` returns `dropRun (a.run i) (l.run i)`. -/
@[simp] theorem dropRunProgram_run (a : Program I Run eI runB) (l : Program I ℕ eI NB) (i : I) :
    (dropRunProgram a l).run i = dropRun (a.run i) (l.run i) := by
  simp only [dropRunProgram, Program.fanout_run, ifProgram_run, subP_run, addP_run, runSt_run, runLen_run, runRev_run]
  generalize a.run i = x
  obtain ⟨sa, la, ra⟩ := x
  cases ra <;> rfl

/-- The runs after the first `l` numbers of a first run (`consRest`). -/
def consRestProgram (a : Program I Run eI runB) (l : Program I ℕ eI NB)
    (rs : Program I (List Run) eI (listBitEncoding runB)) :
    Program I (List Run) eI (listBitEncoding runB) :=
  ifProgram (ltP l (runLen a)) (consP (dropRunProgram a l) rs) rs

/-- Running the program `consRestProgram a l rs` on `i` returns `consRest (a.run i) (l.run i) (rs.run i)`. -/
@[simp] theorem consRestProgram_run (a : Program I Run eI runB) (l : Program I ℕ eI NB)
    (rs : Program I (List Run) eI (listBitEncoding runB))
    (i : I) : (consRestProgram a l rs).run i = consRest (a.run i) (l.run i) (rs.run i) := by
  simp only [consRestProgram, ifProgram_run, ltP_run, runLen_run, consP_run, dropRunProgram_run, consRest, decide_eq_true_eq]

/-- The runs of the sources of the data of a subrecipe. -/
def jSrc (x : Program I JTriple eI jTB) : Program I (List Run) eI (listBitEncoding runB) := (projectFirst _ _).comp x
/-- The runs of the targets of the data of a subrecipe. -/
def jTgt (x : Program I JTriple eI jTB) : Program I (List Run) eI (listBitEncoding runB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp x)
/-- The pieces of the data of a subrecipe. -/
def jPcs (x : Program I JTriple eI jTB) : Program I (List Piece) eI (listBitEncoding PieceB) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp x)

/-- Running the program `jSrc x` on `i` returns `(x.run i).1`. -/
@[simp] theorem jSrc_run (x : Program I JTriple eI jTB) (i : I) : (jSrc x).run i = (x.run i).1 := by simp [jSrc]
/-- Running the program `jTgt x` on `i` returns `(x.run i).2.1`. -/
@[simp] theorem jTgt_run (x : Program I JTriple eI jTB) (i : I) : (jTgt x).run i = (x.run i).2.1 := by simp [jTgt]
/-- Running the program `jPcs x` on `i` returns `(x.run i).2.2`. -/
@[simp] theorem jPcs_run (x : Program I JTriple eI jTB) (i : I) : (jPcs x).run i = (x.run i).2.2 := by simp [jPcs]

end Gen

/-- **One step of the pairing of runs**, input `(state, entry)`. -/
def pairStep0 : Program (JTriple × Run) JTriple (prodBitEncoding jTB runB) jTB :=
  let I := prodBitEncoding jTB runB
  let s : Program _ JTriple I jTB := projectFirst _ _
  let a : Program _ Run I runB := getDP (natProgram 0) (jSrc s) (0, 0, false)
  let b : Program _ Run I runB := getDP (natProgram 0) (jTgt s) (0, 0, false)
  let l : Program _ ℕ I NB := minP (runLen a) (runLen b)
  ifProgram (ltP (natProgram 0) (lengthProgram (jSrc s))) (ifProgram (ltP (natProgram 0) (lengthProgram (jTgt s)))
    ((consRestProgram a l (dropP (natProgram 1) (jSrc s))).fanout ((consRestProgram b l (dropP (natProgram 1) (jTgt s))).fanout
      (appP (jPcs s) (singleProgram (headPieceProgram a b l))))) s) s

/-- Running the program `pairStep0` on `x` returns `runPairStep x.1`. -/
theorem pairStep0_run (x : JTriple × Run) : pairStep0.run x = runPairStep x.1 := by
  obtain ⟨⟨as, bs, acc⟩, e⟩ := x
  cases as with
  | nil => simp [pairStep0, runPairStep]
  | cons a as =>
    cases bs with
    | nil => simp [pairStep0, runPairStep]
    | cons b bs => simp [pairStep0, runPairStep]

/-- **One step of the pairing of runs**, its run the step. -/
def pairClient : Program (JTriple × Run) JTriple (prodBitEncoding jTB runB) jTB :=
  pairStep0.transport (fun x => runPairStep x.1) pairStep0_run

/-- A quadratic bound used for the pair fold. -/
theorem pair_poly (n : ℕ) : 4 * (2 * (n * (4 * (n + 2) + 3 + 1) + 1)) + 2 + n + 2 * (n * (6 * (n + 2) + 4 + 1) + 1) ≤
    300 * (n + 1) ^ 2 := by nlinarith

/-- The intermediate states of the pair fold are bounded by a monomial in the input size. -/
theorem pairFold_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound jTB runB (fun x => runPairStep x.1) (monomialMajorant 300 2) := by
  intro s entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding jTB runB).size (s, entries) =
      2 * jTB.size s + 1 + (listBitEncoding runB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding jTB runB).size (s, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => runPairStep x.1) s consumed =
      consumed.foldl (fun s _ => runPairStep s) s := rfl
  rw [run]
  obtain ⟨as, bs, acc⟩ := s
  have hs := jtb_size (as, bs, acc)
  simp only at hs
  have h1 : ∀ r ∈ as, RunLE (2 ^ (n + 1)) r := fun r hr =>
    runLE_of_size ((elementSize_le_listBitEncodingSize runB hr).trans (by omega))
  have h2 : ∀ r ∈ bs, RunLE (2 ^ (n + 1)) r := fun r hr =>
    runLE_of_size ((elementSize_le_listBitEncodingSize runB hr).trans (by omega))
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize runB entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have ha : as.length ≤ n := (length_le_listBitEncodingSize runB as).trans (by omega)
  have hb : bs.length ≤ n := (length_le_listBitEncodingSize runB bs).trans (by omega)
  obtain ⟨l1, l2, i1, i2, new, hnew, hlen, hp⟩ := foldl_runPairStep_inv consumed (as, bs, acc) h1 h2
  generalize consumed.foldl (fun s _ => runPairStep s) (as, bs, acc) = fin at l1 l2 i1 i2 hnew ⊢
  obtain ⟨as', bs', acc'⟩ := fin
  simp only at l1 l2 i1 i2 hnew
  subst hnew
  have hM : natBitEncoding.size (2 ^ (n + 1)) ≤ n + 2 :=
    size_le_of_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have r1 := runsB_size_le i1
  have r2 := runsB_size_le i2
  have p1 := piecesB_size_le hp
  have happ := listBitEncoding_size_append PieceB acc new
  have hf := jtb_size (as', bs', acc ++ new)
  simp only at hf
  have k1 : as'.length * (4 * natBitEncoding.size (2 ^ (n + 1)) + 3 + 1) ≤ n * (4 * (n + 2) + 3 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have k2 : bs'.length * (4 * natBitEncoding.size (2 ^ (n + 1)) + 3 + 1) ≤ n * (4 * (n + 2) + 3 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have k3 : new.length * (6 * natBitEncoding.size (2 ^ (n + 1)) + 4 + 1) ≤ n * (6 * (n + 2) + 4 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have poly := pair_poly n
  calc jTB.size (as', bs', acc ++ new) ≤ 300 * (n + 1) ^ 2 := by omega
    _ = (monomialMajorant 300 2).eval n := by rw [monomialMajorant_eval]

/-- **The pairing of two lists of runs as a program** (`pairRuns`). -/
def pairRunsProgram : Program (List Run × List Run) (List Piece)
    (prodBitEncoding (listBitEncoding runB) (listBitEncoding runB)) (listBitEncoding PieceB) :=
  let I := prodBitEncoding (listBitEncoding runB) (listBitEncoding runB)
  let as : Program _ (List Run) I (listBitEncoding runB) := projectFirst _ _
  let bs : Program _ (List Run) I (listBitEncoding runB) := projectSecond _ _
  let init : Program _ JTriple I jTB := as.fanout (bs.fanout (constant I (listBitEncoding PieceB) []))
  jPcs ((threadedListFold jTB runB pairClient 300 2 pairFold_prefixBound).comp (init.fanout (appP as bs)))

/-- Running the program `pairRunsProgram` on `(as, bs)` returns `pairRuns as bs`. -/
@[simp] theorem pairRunsProgram_run (as bs : List Run) : pairRunsProgram.run (as, bs) = pairRuns as bs := by
  simp only [pairRunsProgram, jPcs_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, appP_run]
  rw [pairRuns_eq_fold]
  rfl

/-! ## The combination of two subrecipes and the step of the fold -/

/-- **The combination of two subrecipes as a program**, input `(tag, (f, g))` (`combineT`). -/
def combineTProgram : Program (ℕ × (JTriple × JTriple)) JTriple (prodBitEncoding NB (prodBitEncoding jTB jTB)) jTB :=
  let I := prodBitEncoding NB (prodBitEncoding jTB jTB)
  let tag : Program _ ℕ I NB := projectFirst _ _
  let f : Program _ JTriple I jTB := (projectFirst _ _).comp (projectSecond _ _)
  let g : Program _ JTriple I jTB := (projectSecond _ _).comp (projectSecond _ _)
  ifProgram (isNatProgram tag 4)
    ((jSrc f).fanout ((jTgt g).fanout (appP (appP (appP (jPcs f) (jPcs g))
      (pairRunsProgram.comp ((jTgt f).fanout (jSrc g)))) (pairRunsProgram.comp ((jSrc g).fanout (jTgt f))))))
    ((appP (jSrc f) (jSrc g)).fanout ((appP (jTgt f) (jTgt g)).fanout (appP (jPcs f) (jPcs g))))

/-- Running the program `combineTProgram` on `(tag, (f, g))` returns `combineT tag f g`. -/
@[simp] theorem combineTProgram_run (tag : ℕ) (f g : JTriple) :
    combineTProgram.run (tag, (f, g)) = combineT tag f g := by
  simp only [combineTProgram, ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, jSrc_run, jTgt_run, jPcs_run, appP_run, pairRunsProgram_run]
  unfold combineT
  by_cases h : tag = 4 <;> simp [h]

section Fold

variable {X : Type} {eX : BitEncoding X}

/-- **The step of the fold with the context attached to the token.** -/
def jstepE (leaf : Token × X → JTriple) (st : List JTriple) (e : Token × X) : List JTriple :=
  jstep (fun t => leaf (t, e.2)) st e.1

/-- Folding the join step with its context is folding the join step with the leaf records. -/
theorem foldl_jstepE_map (leaf : Token × X → JTriple) (c : X) : ∀ (ts : List Token) (st : List JTriple),
    (ts.map fun t => (t, c)).foldl (jstepE leaf) st = ts.foldl (jstep fun t => leaf (t, c)) st
  | [], _ => rfl
  | t :: ts, st => by
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, foldl_jstepE_map leaf c ts]
      rfl

variable (leafP : Program (Token × X) JTriple (prodBitEncoding tokenBits eX) jTB)

/-- **One token of the fold as a program**, input `(stack, (token, context))`. -/
def jstep0 : Program (List JTriple × (Token × X)) (List JTriple)
    (prodBitEncoding (listBitEncoding jTB) (prodBitEncoding tokenBits eX))
    (listBitEncoding jTB) :=
  let I := prodBitEncoding (listBitEncoding jTB) (prodBitEncoding tokenBits eX)
  let st : Program _ (List JTriple) I (listBitEncoding jTB) := projectFirst _ _
  let e : Program _ (Token × X) I (prodBitEncoding tokenBits eX) := projectSecond _ _
  let tag : Program _ ℕ I NB := (projectFirst _ _).comp ((projectFirst _ _).comp e)
  let d : JTriple := ([], [], [])
  ifProgram (leP tag (natProgram 3)) (consP (leafP.comp e) st)
    (ifProgram (leP (natProgram 2) (lengthProgram st))
      (consP (combineTProgram.comp (tag.fanout ((getDP (natProgram 1) st d).fanout (getDP (natProgram 0) st d))))
        (dropP (natProgram 2) st)) st)

/-- Running the program `jstep0 leafP` on `x` returns `jstepE leafP.run x.1 x.2`. -/
theorem jstep0_run (x : List JTriple × (Token × X)) : (jstep0 leafP).run x = jstepE leafP.run x.1 x.2 := by
  obtain ⟨st, ⟨k, a, b, d⟩, c⟩ := x
  unfold jstepE jstep
  by_cases h : k ≤ 3
  · simp [jstep0, h]
  · rcases st with _ | ⟨g, _ | ⟨f, rest⟩⟩ <;> simp [jstep0, h]

/-- **One token of the fold**, its run the step. -/
def jstepClient : Program (List JTriple × (Token × X)) (List JTriple)
    (prodBitEncoding (listBitEncoding jTB) (prodBitEncoding tokenBits eX)) (listBitEncoding jTB) :=
  (jstep0 leafP).transport (fun x => jstepE leafP.run x.1 x.2) (jstep0_run leafP)

end Fold

/-! ## The states of the fold -/

/-- The number of runs of the data of a subrecipe. -/
def jnRuns (x : JTriple) : ℕ := x.1.length + x.2.1.length
/-- The number of pieces of the data of a subrecipe. -/
def jnPcs (x : JTriple) : ℕ := x.2.2.length
/-- The number of runs of a stack. -/
def snRuns (st : List JTriple) : ℕ := (st.map jnRuns).sum
/-- The number of pieces of a stack. -/
def snPcs (st : List JTriple) : ℕ := (st.map jnPcs).sum

/-- Combining two bounded join records gives a bounded record with additive counts. -/
theorem combineT_props {M : ℕ} (tag : ℕ) {f g : JTriple} (hf : JLE M f) (hg : JLE M g) :
    JLE M (combineT tag f g) ∧ jnRuns (combineT tag f g) ≤ jnRuns f + jnRuns g ∧
      jnPcs (combineT tag f g) ≤ jnPcs f + jnPcs g + 2 * (jnRuns f + jnRuns g) := by
  unfold combineT
  split_ifs
  · have l1 := length_pairRuns_le f.2.1 g.1
    have l2 := length_pairRuns_le g.1 f.2.1
    refine ⟨⟨hf.1, hg.2.1, fun p hp => ?_⟩, ?_, ?_⟩
    · simp only [List.mem_append] at hp
      rcases hp with ((hp | hp) | hp) | hp
      · exact hf.2.2 p hp
      · exact hg.2.2 p hp
      · exact pairRuns_le hf.2.1 hg.1 p hp
      · exact pairRuns_le hg.1 hf.2.1 p hp
    · simp only [jnRuns]
      omega
    · simp only [jnRuns, jnPcs, List.length_append]
      omega
  · refine ⟨⟨fun r hr => ?_, fun r hr => ?_, fun p hp => ?_⟩, ?_, ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact hf.1 r hr
      · exact hg.1 r hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact hf.2.1 r hr
      · exact hg.2.1 r hr
    · rcases List.mem_append.mp hp with hp | hp
      · exact hf.2.2 p hp
      · exact hg.2.2 p hp
    · simp only [jnRuns, List.length_append]
      omega
    · simp only [jnPcs, List.length_append]
      omega

section Props

variable {X : Type}

/-- A join step with a bounded leaf keeps the stack bounded. -/
theorem jstepE_props {M B : ℕ} (leaf : Token × X → JTriple) (st : List JTriple) (e : Token × X)
    (hl : JLE M (leaf e) ∧ jnRuns (leaf e) ≤ B ∧ jnPcs (leaf e) ≤ B) (hst : ∀ x ∈ st, JLE M x) :
    (∀ x ∈ jstepE leaf st e, JLE M x) ∧ snRuns (jstepE leaf st e) ≤ snRuns st + B ∧
      (jstepE leaf st e).length ≤ st.length + 1 ∧ snPcs (jstepE leaf st e) ≤ snPcs st + B + 2 * snRuns st := by
  obtain ⟨t, c⟩ := e
  unfold jstepE jstep
  simp only
  split_ifs with h
  · refine ⟨fun x hx => ?_, ?_, by simp, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hl.1
      · exact hst x hx
    · simp only [snRuns, List.map_cons, List.sum_cons]
      omega
    · simp only [snPcs, List.map_cons, List.sum_cons]
      omega
  · rcases st with _ | ⟨g, _ | ⟨f, rest⟩⟩
    · simp [snRuns, snPcs]
    · simp [snRuns, snPcs]
      exact ⟨hst g List.mem_cons_self, by omega⟩
    · have hg := hst g List.mem_cons_self
      have hf := hst f (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨c1, c2, c3⟩ := combineT_props t.1 hf hg
      refine ⟨fun x hx => ?_, ?_, by simp, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact c1
        · exact hst x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      · simp only [snRuns, List.map_cons, List.sum_cons]
        omega
      · simp only [snRuns, snPcs, List.map_cons, List.sum_cons]
        omega

/-- **The states of the fold**: bounded numbers, the runs grow by the leaves, the pieces by the leaves and the
pairings. -/
theorem foldl_jstepE_props {M B Rm : ℕ} (leaf : Token × X → JTriple) :
    ∀ (es : List (Token × X)) (st : List JTriple),
      (∀ e ∈ es, JLE M (leaf e) ∧ jnRuns (leaf e) ≤ B ∧ jnPcs (leaf e) ≤ B) →
      (∀ x ∈ st, JLE M x) → snRuns st + es.length * B ≤ Rm →
      (∀ x ∈ es.foldl (jstepE leaf) st, JLE M x) ∧ snRuns (es.foldl (jstepE leaf) st) ≤ snRuns st + es.length * B ∧
        (es.foldl (jstepE leaf) st).length ≤ st.length + es.length ∧
        snPcs (es.foldl (jstepE leaf) st) ≤ snPcs st + es.length * (B + 2 * Rm)
  | [], st, _, hst, _ => ⟨hst, by simp, by simp, by simp⟩
  | e :: es, st, hl, hst, hR => by
      obtain ⟨g1, g2, g3, g4⟩ := jstepE_props leaf st e (hl e List.mem_cons_self) hst
      have e1 : (es.length + 1) * B = es.length * B + B := by ring
      have e2 : (es.length + 1) * (B + 2 * Rm) = es.length * (B + 2 * Rm) + (B + 2 * Rm) := by ring
      rw [List.length_cons] at hR ⊢
      have hR' : snRuns (jstepE leaf st e) + es.length * B ≤ Rm := by omega
      obtain ⟨k1, k2, k3, k4⟩ := foldl_jstepE_props leaf es (jstepE leaf st e)
        (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) g1 hR'
      rw [List.foldl_cons]
      refine ⟨k1, by omega, by omega, ?_⟩
      have : snRuns st ≤ Rm := by omega
      omega

end Props

/-- A join record of bit size at most `B` is bounded with counts at most `B`. -/
theorem jle_of_size {B : ℕ} {x : JTriple} (h : jTB.size x ≤ B) :
    JLE (2 ^ (B + 1)) x ∧ jnRuns x ≤ B ∧ jnPcs x ≤ B := by
  have hs := jtb_size x
  have l1 := length_le_listBitEncodingSize runB x.1
  have l2 := length_le_listBitEncodingSize runB x.2.1
  have l3 := length_le_listBitEncodingSize PieceB x.2.2
  refine ⟨⟨fun r hr => runLE_of_size ((elementSize_le_listBitEncodingSize runB hr).trans (by omega)),
    fun r hr => runLE_of_size ((elementSize_le_listBitEncodingSize runB hr).trans (by omega)),
    fun p hp => pieceLE_of_size ((elementSize_le_listBitEncodingSize PieceB hp).trans (by omega))⟩, ?_, ?_⟩
  · simp only [jnRuns]
    omega
  · simp only [jnPcs]
    omega

/-- The counts of a join record are at most its bit size. -/
theorem jn_le_size (x : JTriple) : jnRuns x + jnPcs x ≤ jTB.size x := by
  have hs := jtb_size x
  have l1 := length_le_listBitEncodingSize runB x.1
  have l2 := length_le_listBitEncodingSize runB x.2.1
  have l3 := length_le_listBitEncodingSize PieceB x.2.2
  simp only [jnRuns, jnPcs]
  omega

/-- A bounded join record has bit size linear in its counts. -/
theorem jtb_size_le {M : ℕ} {x : JTriple} (h : JLE M x) :
    jTB.size x ≤ 16 * (natBitEncoding.size M + 1) * (jnRuns x + jnPcs x) + 12 := by
  have hs := jtb_size x
  have r1 := runsB_size_le h.1
  have r2 := runsB_size_le h.2.1
  have p1 := piecesB_size_le h.2.2
  simp only [jnRuns, jnPcs]
  nlinarith

/-- A bounded stack has bit size linear in its counts. -/
theorem stack_size_le {M : ℕ} {st : List JTriple} (h : ∀ x ∈ st, JLE M x) :
    (listBitEncoding jTB).size st ≤ 32 * (natBitEncoding.size M + 1) * (snRuns st + snPcs st + st.length + 1) := by
  rw [listBitEncoding_size_eq_sum]
  suffices H : (st.map fun x => jTB.size x + 1).sum ≤
      16 * (natBitEncoding.size M + 1) * (snRuns st + snPcs st) + 13 * st.length by nlinarith
  induction st with
  | nil => simp
  | cons x st ih =>
      have hx := jtb_size_le (h x List.mem_cons_self)
      have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, snRuns, snPcs, List.length_cons] at this ⊢
      nlinarith

/-- The counts of a stack are at most its bit size. -/
theorem stack_counts_le (st : List JTriple) : snRuns st + snPcs st + st.length ≤ (listBitEncoding jTB).size st := by
  rw [listBitEncoding_size_eq_sum]
  suffices H : snRuns st + snPcs st + st.length ≤ (st.map fun x => jTB.size x + 1).sum by omega
  induction st with
  | nil => simp [snRuns, snPcs]
  | cons x st ih =>
      have := jn_le_size x
      simp only [List.map_cons, List.sum_cons, snRuns, snPcs, List.length_cons] at ih ⊢
      omega

/-! ## The fold as a program -/

/-- The constant of an output bound of a program. -/
def outConst {I O : Type} {eI : BitEncoding I} {eO : BitEncoding O} (P : Program I O eI eO) : ℕ :=
  P.outputSize.choose

/-- The exponent of an output bound of a program. -/
def outExp {I O : Type} {eI : BitEncoding I} {eO : BitEncoding O} (P : Program I O eI eO) : ℕ :=
  P.outputSize.choose_spec.choose

/-- The output of a program is bounded by its output monomial. -/
theorem out_le {I O : Type} {eI : BitEncoding I} {eO : BitEncoding O} (P : Program I O eI eO) (x : I) :
    eO.size (P.run x) ≤ outConst P * (eI.size x + 1) ^ outExp P :=
  P.outputSize.choose_spec.choose_spec x

/-- A quartic bound used for the join fold. -/
theorem jfold_poly {n B Y : ℕ} (hB : B ≤ Y) (hn : n + 1 ≤ Y) :
    32 * (n + B + 3) * (n + n * B + (n + n * (B + 2 * (n + n * B))) + (n + n) + 1) ≤ 1760 * Y ^ 4 := by
  have a1 : n * B ≤ Y * Y := Nat.mul_le_mul (by omega) hB
  have a2 : n * n ≤ Y * Y := Nat.mul_le_mul (by omega) (by omega)
  have a3 : n * (n * B) ≤ Y * (Y * Y) := Nat.mul_le_mul (by omega) a1
  have a4 : 1 ≤ Y := by omega
  have a5 : Y ≤ Y * Y := Nat.le_mul_of_pos_left Y a4
  have a6 : Y * Y ≤ Y * (Y * Y) := Nat.le_mul_of_pos_left _ a4
  have e1 : n * (B + 2 * (n + n * B)) = n * B + 2 * (n * n) + 2 * (n * (n * B)) := by ring
  have f1 : n + n * B + (n + n * (B + 2 * (n + n * B))) + (n + n) + 1 ≤ 11 * (Y * (Y * Y)) := by
    rw [e1]
    omega
  have f2 : n + B + 3 ≤ 5 * Y := by omega
  calc 32 * (n + B + 3) * (n + n * B + (n + n * (B + 2 * (n + n * B))) + (n + n) + 1)
      ≤ 32 * (5 * Y) * (11 * (Y * (Y * Y))) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl f2) f1
    _ = 1760 * Y ^ 4 := by ring

section FoldProgram

variable {X : Type} {eX : BitEncoding X} (leafP : Program (Token × X) JTriple (prodBitEncoding tokenBits eX) jTB)

/-- The constant of the prefix bound of the fold over the tokens. -/
def jfoldConst : ℕ := 1760 * (outConst leafP + 1) ^ 4

/-- The exponent of the prefix bound of the fold over the tokens. -/
def jfoldExp : ℕ := 4 * outExp leafP + 4

/-- **The states of the fold over the tokens are polynomial in its input**, for every leaf program. -/
theorem jfold_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (listBitEncoding jTB) (prodBitEncoding tokenBits eX)
      (fun x => jstepE leafP.run x.1 x.2) (monomialMajorant (jfoldConst leafP) (jfoldExp leafP)) := by
  intro st entries consumed remaining hsplit
  have hin :
      (TM2ThreadedListFold.inputEncoding (listBitEncoding jTB) (prodBitEncoding tokenBits eX)).size (st, entries) =
      2 * (listBitEncoding jTB).size st + 1 + (listBitEncoding (prodBitEncoding tokenBits eX)).size entries :=
    prodBitEncoding_size _ _ _
  generalize
    (TM2ThreadedListFold.inputEncoding (listBitEncoding jTB) (prodBitEncoding tokenBits eX)).size (st, entries) = n
    at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => jstepE leafP.run x.1 x.2) st consumed =
      consumed.foldl (jstepE leafP.run) st := rfl
  rw [run]
  obtain ⟨B, hBdef⟩ : ∃ B, B = outConst leafP * (n + 1) ^ outExp leafP := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = 2 ^ (n + B + 1) := ⟨_, rfl⟩
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize (prodBitEncoding tokenBits eX) entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hleaf : ∀ e ∈ consumed, JLE M (leafP.run e) ∧ jnRuns (leafP.run e) ≤ B ∧ jnPcs (leafP.run e) ≤ B := by
    intro e he
    have he' : e ∈ entries := by rw [hsplit]; exact List.mem_append_left _ he
    have h1 := elementSize_le_listBitEncodingSize (prodBitEncoding tokenBits eX) he'
    have h2 := out_le leafP e
    have h3 : jTB.size (leafP.run e) ≤ B := by
      rw [hBdef]
      exact h2.trans (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by omega) _))
    obtain ⟨j1, j2, j3⟩ := jle_of_size h3
    exact ⟨j1.mono (by rw [hMdef]; exact Nat.pow_le_pow_right (by norm_num) (by omega)), j2, j3⟩
  have hst : ∀ x ∈ st, JLE M x := by
    intro x hx
    have h1 := elementSize_le_listBitEncodingSize jTB hx
    exact (jle_of_size (B := n) (by omega)).1.mono (by rw [hMdef]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  have hcnt := stack_counts_le st
  have hcB : consumed.length * B ≤ n * B := Nat.mul_le_mul hc le_rfl
  obtain ⟨k1, k2, k3, k4⟩ := foldl_jstepE_props (Rm := n + n * B) leafP.run consumed st hleaf hst (by omega)
  generalize consumed.foldl (jstepE leafP.run) st = fin at k1 k2 k3 k4 ⊢
  have hsz := stack_size_le k1
  have hM : natBitEncoding.size M ≤ n + B + 2 := by
    rw [hMdef]
    exact size_le_of_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hcR : consumed.length * (B + 2 * (n + n * B)) ≤ n * (B + 2 * (n + n * B)) := Nat.mul_le_mul hc le_rfl
  have hY1 : B ≤ (outConst leafP + 1) * (n + 1) ^ (outExp leafP + 1) := by
    rw [hBdef]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  have hY2 : n + 1 ≤ (outConst leafP + 1) * (n + 1) ^ (outExp leafP + 1) :=
    (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hp := jfold_poly hY1 hY2
  have hfin : 32 * (natBitEncoding.size M + 1) * (snRuns fin + snPcs fin + fin.length + 1) ≤
      32 * (n + B + 3) * (n + n * B + (n + n * (B + 2 * (n + n * B))) + (n + n) + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)
  have e : 1760 * ((outConst leafP + 1) * (n + 1) ^ (outExp leafP + 1)) ^ 4 =
      jfoldConst leafP * (n + 1) ^ jfoldExp leafP := by
    rw [jfoldConst, jfoldExp, mul_pow, ← pow_mul]
    ring
  calc (listBitEncoding jTB).size fin ≤ 1760 * ((outConst leafP + 1) * (n + 1) ^ (outExp leafP + 1)) ^ 4 := by omega
    _ = (monomialMajorant (jfoldConst leafP) (jfoldExp leafP)).eval n := by rw [monomialMajorant_eval, e]

/-- **The fold over the tokens with any leaf program**, input `(stack, entries)`. -/
def jfoldProgram : Program (List JTriple × List (Token × X)) (List JTriple)
    (prodBitEncoding (listBitEncoding jTB) (listBitEncoding (prodBitEncoding tokenBits eX))) (listBitEncoding jTB) :=
  threadedListFold (listBitEncoding jTB) (prodBitEncoding tokenBits eX) (jstepClient leafP) (jfoldConst leafP)
    (jfoldExp leafP)
    (jfold_prefixBound leafP)

/-- Running the program `jfoldProgram leafP` on `(st, es)` returns `es.foldl (jstepE leafP.run) st`. -/
theorem jfoldProgram_run (st : List JTriple) (es : List (Token × X)) :
    (jfoldProgram leafP).run (st, es) = es.foldl (jstepE leafP.run) st := rfl

end FoldProgram

end SymPlGH.Record.Direct.JoinProg
