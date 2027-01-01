module

public import SymPlGH.Even.Direct.SortKeyProgram
public import SymPlGH.Even.Direct.JoinLeafProgram
public import SymPlGH.Even.Direct.BandSysProgram

/-!
# The band system of the doubled ends of a recipe as a program

Lemma 14.37 (the interval calculation on the doubled ends). The normalized
pieces are the pieces sorted by start and swept (`normalize`): the sweep is a threaded fold whose states keep their
numbers below a power of two fixed by the input (`sweepPieceStep`, `sweep_prefixBound`, `sweepProgram`). The gaps of
sorted intervals are read in closed form from the ends of the intervals before them (`gapsFrom_eq_zip`). The doubled
system lists the bands of the pieces, of the gaps and of the letters and sorts both lines by start
(`doubledBandsProgram`, `ofIntervalsProgram`). With the pieces of the joins the band system of the doubled ends of a
recipe is a program (`endBandsProgram`, `endBandsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.JoinProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.CompileProg (NB BB LNB WPB ifProgram ifProgram_run sysB bandB lt_two_pow_of_size
  size_le_of_lt_two_pow)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run addP addP_run subP subP_run appP appP_run
  singleProgram singleProgram_run consP consP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run natMulProgram natMulProgram_run lengthProgram lengthProgram_run zipP zipP_run enumProgram
  enumProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Record.Direct.SeedKit (flatMapList flatMapList_run)

/-! ## The sweep -/

/-- **One step of the sweep**: the trimmed piece when it reaches past `cur` and is positive. -/
def sweepPieceStep (s : ℕ × List Piece) (p : Piece) : ℕ × List Piece :=
  if s.1 < p.1 + p.2.2.1 ∧ 0 < p.2.2.1 then (p.1 + p.2.2.1, s.2 ++ [trimFrom s.1 p]) else s

/-- Folding the sweep step appends the sweep of the pieces. -/
theorem foldl_sweepPieceStep : ∀ (l : List Piece) (cur : ℕ) (out : List Piece),
    (l.foldl sweepPieceStep (cur, out)).2 = out ++ sweep cur l
  | [], cur, out => by simp [sweep]
  | p :: rest, cur, out => by
      rw [List.foldl_cons, sweep]
      by_cases h : cur < p.1 + p.2.2.1 ∧ 0 < p.2.2.1
      · rw [ite_eq_left h,
          show sweepPieceStep (cur, out) p = (p.1 + p.2.2.1, out ++ [trimFrom cur p]) from ite_eq_left h,
          foldl_sweepPieceStep rest, List.append_assoc, List.singleton_append]
      · rw [ite_eq_right h, show sweepPieceStep (cur, out) p = (cur, out) from ite_eq_right h,
          foldl_sweepPieceStep rest]

/-- A sweep step keeps the cursor bounded and appends pieces bounded by `V`. -/
theorem sweepPieceStep_inv {V : ℕ} {s : ℕ × List Piece} {p : Piece} (hc : s.1 ≤ V) (hp1 : p.1 + p.2.2.1 ≤ V)
    (hp2 : p.2.1 + p.2.2.1 ≤ V) :
    (sweepPieceStep s p).1 ≤ V ∧
      ∃ new, (sweepPieceStep s p).2 = s.2 ++ new ∧ new.length ≤ 1 ∧ ∀ q ∈ new, PieceLE V q := by
  unfold sweepPieceStep
  split_ifs with h
  · refine ⟨hp1, [trimFrom s.1 p], rfl, by simp, fun q hq => ?_⟩
    rw [List.mem_singleton.mp hq]
    obtain ⟨a, b, L, rv⟩ := p
    simp only at h hp1 hp2
    unfold trimFrom PieceLE
    split_ifs <;> simp only <;> omega
  · exact ⟨hc, [], by simp, by simp, by simp⟩

/-- Folding the sweep step keeps the cursor and the pieces bounded. -/
theorem foldl_sweepPieceStep_inv {V : ℕ} : ∀ (es : List Piece) (s : ℕ × List Piece), s.1 ≤ V →
    (∀ p ∈ es, p.1 + p.2.2.1 ≤ V ∧ p.2.1 + p.2.2.1 ≤ V) →
    (es.foldl sweepPieceStep s).1 ≤ V ∧
      ∃ new, (es.foldl sweepPieceStep s).2 = s.2 ++ new ∧ new.length ≤ es.length ∧ ∀ q ∈ new, PieceLE V q
  | [], s, hc, _ => ⟨hc, [], by simp, by simp, by simp⟩
  | p :: es, s, hc, hes => by
      obtain ⟨hp1, hp2⟩ := hes p List.mem_cons_self
      obtain ⟨g1, new, hnew, hlen, hq⟩ := sweepPieceStep_inv hc hp1 hp2
      obtain ⟨k1, new', hnew', hlen', hq'⟩ :=
        foldl_sweepPieceStep_inv es (sweepPieceStep s p) g1 fun p' hp' => hes p' (List.mem_cons_of_mem _ hp')
      rw [List.foldl_cons]
      refine ⟨k1, new ++ new', by rw [hnew', hnew, List.append_assoc], ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        omega
      · intro q hq0
        rcases List.mem_append.mp hq0 with hq0 | hq0
        · exact hq q hq0
        · exact hq' q hq0

/-- A quadratic bound used for the sweep. -/
theorem sweep_poly (n : ℕ) : 2 * (n + 3) + 1 + n + 2 * (n * (6 * (n + 3) + 4 + 1) + 1) ≤ 100 * (n + 1) ^ 2 := by
  nlinarith

/-- **The states of the sweep are polynomial in its input.** -/
theorem sweep_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (prodBitEncoding NB (listBitEncoding PieceB)) PieceB
      (fun x => sweepPieceStep x.1 x.2) (monomialMajorant 100 2) := by
  intro s entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding (prodBitEncoding NB (listBitEncoding PieceB)) PieceB).size
      (s, entries) = 2 * (prodBitEncoding NB (listBitEncoding PieceB)).size s + 1 +
        (listBitEncoding PieceB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding (prodBitEncoding NB (listBitEncoding PieceB)) PieceB).size
    (s, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => sweepPieceStep x.1 x.2) s consumed =
      consumed.foldl sweepPieceStep s := rfl
  rw [run]
  obtain ⟨cur, out⟩ := s
  have hs : (prodBitEncoding NB (listBitEncoding PieceB)).size (cur, out) =
      2 * natBitEncoding.size cur + 1 + (listBitEncoding PieceB).size out := by simp only [prodBitEncoding_size, NB]
  have h4 : 2 ^ (n + 1) + 2 ^ (n + 1) = 2 ^ (n + 2) := by rw [pow_succ 2 (n + 1)]; ring
  have hc : cur ≤ 2 ^ (n + 2) := by
    have : cur < 2 ^ n := lt_two_pow_of_size (by omega)
    have : 2 ^ n ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hes : ∀ p ∈ consumed, p.1 + p.2.2.1 ≤ 2 ^ (n + 2) ∧ p.2.1 + p.2.2.1 ≤ 2 ^ (n + 2) := by
    intro p hp
    have hp' : p ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hp
    have h1 := elementSize_le_listBitEncodingSize PieceB hp'
    have h2 : PieceLE (2 ^ (n + 1)) p := pieceLE_of_size (by omega)
    obtain ⟨q1, q2, q3⟩ := h2
    exact ⟨by omega, by omega⟩
  have hcl : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize PieceB entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  obtain ⟨g1, new, hnew, hlen, hq⟩ := foldl_sweepPieceStep_inv consumed (cur, out) hc hes
  generalize consumed.foldl sweepPieceStep (cur, out) = fin at g1 hnew ⊢
  obtain ⟨c', out'⟩ := fin
  simp only at g1 hnew
  subst hnew
  have hM : natBitEncoding.size (2 ^ (n + 2)) ≤ n + 3 :=
    size_le_of_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hc' : natBitEncoding.size c' ≤ n + 3 := (natBitEncoding_size_mono g1).trans hM
  have p1 := piecesB_size_le hq
  have happ := listBitEncoding_size_append PieceB out new
  have hf : (prodBitEncoding NB (listBitEncoding PieceB)).size (c', out ++ new) =
      2 * natBitEncoding.size c' + 1 + (listBitEncoding PieceB).size (out ++ new) := by
    simp only [prodBitEncoding_size, NB]
  have k3 : new.length * (6 * natBitEncoding.size (2 ^ (n + 2)) + 4 + 1) ≤ n * (6 * (n + 3) + 4 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have poly := sweep_poly n
  calc (prodBitEncoding NB (listBitEncoding PieceB)).size (c', out ++ new) ≤ 100 * (n + 1) ^ 2 := by omega
    _ = (monomialMajorant 100 2).eval n := by rw [monomialMajorant_eval]

section Gen

variable {I : Type} {eI : BitEncoding I}

/-- The part of a piece from `cur` on (`trimFrom`). -/
def trimFromProgram (cur : Program I ℕ eI NB) (p : Program I Piece eI PieceB) : Program I Piece eI PieceB :=
  ifProgram (ltP (pFst p) cur)
    (mkPieceProgram cur (ifProgram (pRev p) (pSnd p) (addP (pSnd p) (subP cur (pFst p)))) (subP (addP (pFst p) (pLen p)) cur)
      (pRev p)) p

/-- Running the program `trimFromProgram cur p` on `i` returns `trimFrom (cur.run i) (p.run i)`. -/
@[simp] theorem trimFromProgram_run (cur : Program I ℕ eI NB) (p : Program I Piece eI PieceB) (i : I) :
    (trimFromProgram cur p).run i = trimFrom (cur.run i) (p.run i) := by
  simp only [trimFromProgram, ifProgram_run, ltP_run, mkPieceProgram_run, pFst_run, pSnd_run, pLen_run, pRev_run, addP_run, subP_run]
  unfold trimFrom
  by_cases h : (p.run i).1 < cur.run i <;> simp [h]

end Gen

/-- **One step of the sweep**, input `((cur, out), piece)`. -/
def sweepStep0 : Program ((ℕ × List Piece) × Piece) (ℕ × List Piece)
    (prodBitEncoding (prodBitEncoding NB (listBitEncoding PieceB)) PieceB)
    (prodBitEncoding NB (listBitEncoding PieceB)) :=
  let I := prodBitEncoding (prodBitEncoding NB (listBitEncoding PieceB)) PieceB
  let s : Program _ (ℕ × List Piece) I (prodBitEncoding NB (listBitEncoding PieceB)) := projectFirst _ _
  let cur : Program _ ℕ I NB := (projectFirst _ _).comp s
  let out : Program _ (List Piece) I (listBitEncoding PieceB) := (projectSecond _ _).comp s
  let p : Program _ Piece I PieceB := projectSecond _ _
  ifProgram (ltP cur (addP (pFst p) (pLen p)))
    (ifProgram (ltP (natProgram 0) (pLen p)) ((addP (pFst p) (pLen p)).fanout (appP out (singleProgram (trimFromProgram cur p)))) s) s

/-- Running the program `sweepStep0` on `x` returns `sweepPieceStep x.1 x.2`. -/
theorem sweepStep0_run (x : (ℕ × List Piece) × Piece) : sweepStep0.run x = sweepPieceStep x.1 x.2 := by
  obtain ⟨⟨cur, out⟩, p⟩ := x
  unfold sweepPieceStep
  by_cases h1 : cur < p.1 + p.2.2.1 <;> by_cases h2 : 0 < p.2.2.1 <;> simp [sweepStep0, h1, h2]

/-- **One step of the sweep**, its run the step. -/
def sweepClient : Program ((ℕ × List Piece) × Piece) (ℕ × List Piece)
    (prodBitEncoding (prodBitEncoding NB (listBitEncoding PieceB)) PieceB)
    (prodBitEncoding NB (listBitEncoding PieceB)) :=
  sweepStep0.transport (fun x => sweepPieceStep x.1 x.2) sweepStep0_run

/-- **The sweep of pieces from `cur` as a program**, input `(cur, pieces)` (`sweep`). -/
def sweepProgram : Program (ℕ × List Piece) (List Piece) (prodBitEncoding NB (listBitEncoding PieceB))
    (listBitEncoding PieceB) :=
  let I := prodBitEncoding NB (listBitEncoding PieceB)
  let init : Program _ (ℕ × List Piece) I I := (projectFirst _ _).fanout (constant I (listBitEncoding PieceB) [])
  (projectSecond NB (listBitEncoding PieceB)).comp
    ((threadedListFold I PieceB sweepClient 100 2 sweep_prefixBound).comp (init.fanout (projectSecond _ _)))

/-- Running the program `sweepProgram` on `(cur, l)` returns `sweep cur l`. -/
theorem sweepProgram_run (cur : ℕ) (l : List Piece) : sweepProgram.run (cur, l) = sweep cur l := by
  simp only [sweepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run]
  have h := foldl_sweepPieceStep l cur []
  rw [List.nil_append] at h
  exact h

/-- **The normalized pieces as a program** (`normalize`). -/
def normalizeProgram : Program (List Piece) (List Piece) (listBitEncoding PieceB) (listBitEncoding PieceB) :=
  let I := listBitEncoding PieceB
  let sorted : Program _ (List Piece) I (listBitEncoding PieceB) :=
    (sortKeyProgram (pFst (projectFirst PieceB unitBitEncoding))).comp
      ((Program.identity I).fanout (constant I unitBitEncoding ()))
  sweepProgram.comp ((constant I NB 0).fanout sorted)

/-- Running the program `normalizeProgram` on `ps` returns `normalize ps`. -/
theorem normalizeProgram_run (ps : List Piece) : normalizeProgram.run ps = normalize ps := by
  simp only [normalizeProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    sweepProgram_run, sortKeyProgram_run, pFst_run, projectFirst_run]
  rfl

/-! ## The gaps -/

/-- The gap before an interval from a start. -/
def gapBefore (x : ℕ × (ℕ × ℕ)) : List (ℕ × ℕ) := if x.1 < x.2.1 then [(x.1, x.2.1 - x.1)] else []

/-- The last gap of `[cur, N)`. -/
def gapAfter (N cur : ℕ) : List (ℕ × ℕ) := if cur < N then [(cur, N - cur)] else []

/-- **The gaps of intervals in closed form**: the gap before every interval from the end of the interval before it,
and the gap after the last end. -/
theorem gapsFrom_eq_zip (N : ℕ) : ∀ (iv : List (ℕ × ℕ)) (cur : ℕ),
    gapsFrom N cur iv = ((cur :: iv.map fun p => p.1 + p.2).zip iv).flatMap gapBefore ++
      gapAfter N ((cur :: iv.map fun p => p.1 + p.2).getD iv.length 0)
  | [], cur => by simp [gapsFrom, gapAfter]
  | p :: rest, cur => by
      rw [gapsFrom, gapsFrom_eq_zip N rest (p.1 + p.2)]
      simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.length_cons, List.getD_cons_succ,
        gapBefore, List.append_assoc]

/-- The encoding of an interval. -/
abbrev ivB : BitEncoding (ℕ × ℕ) := prodBitEncoding NB NB

/-- The gap before an interval from a start, as a program. -/
def gapBeforeProgram : Program (ℕ × (ℕ × ℕ)) (List (ℕ × ℕ)) (prodBitEncoding NB ivB) (listBitEncoding ivB) :=
  let I := prodBitEncoding NB ivB
  let c : Program _ ℕ I NB := projectFirst _ _
  let s : Program _ ℕ I NB := (projectFirst _ _).comp (projectSecond _ _)
  ifProgram (ltP c s) (singleProgram (c.fanout (subP s c))) (constant I _ [])

/-- Running the program `gapBeforeProgram` on `x` returns `gapBefore x`. -/
theorem gapBeforeProgram_run (x : ℕ × (ℕ × ℕ)) : gapBeforeProgram.run x = gapBefore x := by
  obtain ⟨c, s, l⟩ := x
  by_cases h : c < s <;> simp [gapBeforeProgram, gapBefore, h]

/-- **The gaps of intervals inside `[cur, N)` as a program**, input `(N, (cur, intervals))` (`gapsFrom`). -/
def gapsFromProgram : Program (ℕ × (ℕ × List (ℕ × ℕ))) (List (ℕ × ℕ))
    (prodBitEncoding NB (prodBitEncoding NB (listBitEncoding ivB))) (listBitEncoding ivB) :=
  let I := prodBitEncoding NB (prodBitEncoding NB (listBitEncoding ivB))
  let N : Program _ ℕ I NB := projectFirst _ _
  let cur : Program _ ℕ I NB := (projectFirst _ _).comp (projectSecond _ _)
  let iv : Program _ (List (ℕ × ℕ)) I (listBitEncoding ivB) := (projectSecond _ _).comp (projectSecond _ _)
  let curs : Program _ (List ℕ) I LNB := consP cur ((mapFramedList add).comp iv)
  let last : Program _ ℕ I NB := getDP (lengthProgram iv) curs 0
  appP ((flatMapList gapBeforeProgram).comp (zipP (0, 0) curs iv))
    (ifProgram (ltP last N) (singleProgram (last.fanout (subP N last))) (constant I _ []))

/-- Running the program `gapsFromProgram` on `(N, (cur, iv))` returns `gapsFrom N cur iv`. -/
theorem gapsFromProgram_run (N cur : ℕ) (iv : List (ℕ × ℕ)) :
    gapsFromProgram.run (N, (cur, iv)) = gapsFrom N cur iv := by
  rw [gapsFrom_eq_zip]
  have hb : gapBeforeProgram.run = gapBefore := funext gapBeforeProgram_run
  have ha : add.run = fun p : ℕ × ℕ => p.1 + p.2 := funext fun p => add_run p.1 p.2
  simp only [gapsFromProgram, appP_run, Program.comp_run, flatMapList_run, zipP_run, consP_run, mapFramedList_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, getDP_run, lengthProgram_run, ifProgram_run, ltP_run, singleProgram_run,
    subP_run, constant_run, hb, ha]
  unfold gapAfter
  by_cases h : (cur :: iv.map fun p => p.1 + p.2).getD iv.length 0 < N
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- **The gaps of the domains of pieces inside `[0, N)` as a program**, input `(N, pieces)` (`gapsOf`). -/
def gapsOfProgram : Program (ℕ × List Piece) (List (ℕ × ℕ)) (prodBitEncoding NB (listBitEncoding PieceB))
    (listBitEncoding ivB) :=
  let I := prodBitEncoding NB (listBitEncoding PieceB)
  let ivs : Program _ (List (ℕ × ℕ)) I (listBitEncoding ivB) :=
    (mapFramedList ((pFst (Program.identity PieceB)).fanout (pLen (Program.identity PieceB)))).comp
      (projectSecond _ _)
  let sorted : Program _ (List (ℕ × ℕ)) I (listBitEncoding ivB) :=
    (sortKeyProgram ((projectFirst NB NB).comp (projectFirst ivB unitBitEncoding))).comp
      (ivs.fanout (constant I unitBitEncoding ()))
  gapsFromProgram.comp ((projectFirst _ _).fanout ((constant I NB 0).fanout sorted))

/-- Running the program `gapsOfProgram` on `(N, ps)` returns `gapsOf N ps`. -/
theorem gapsOfProgram_run (N : ℕ) (ps : List Piece) : gapsOfProgram.run (N, ps) = gapsOf N ps := by
  simp only [gapsOfProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    gapsFromProgram_run, sortKeyProgram_run, mapFramedList_run]
  rfl

/-! ## The doubled system -/

/-- The encoding of a band given by its intervals. -/
abbrev iBandB : BitEncoding (IBand Bool) :=
  prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding BB BB)))

/-- **The bands of the doubled system as a program**, input `(n, pieces)` (`doubledBands`). -/
def doubledBandsProgram : Program (ℕ × List Piece) (List (IBand Bool)) (prodBitEncoding NB (listBitEncoding PieceB))
    (listBitEncoding iBandB) :=
  let I := prodBitEncoding NB (listBitEncoding PieceB)
  let n : Program _ ℕ I NB := projectFirst _ _
  let ps : Program _ (List Piece) I (listBitEncoding PieceB) := projectSecond _ _
  let n2 : Program _ ℕ I NB := natMulProgram (natProgram 2) n
  let pieceBand : Program (Piece × (ℕ × List Piece)) (IBand Bool) (prodBitEncoding PieceB I) iBandB :=
    (pFst (entProgram PieceB)).fanout ((addP (inProgram n2) (pSnd (entProgram PieceB))).fanout ((pLen (entProgram PieceB)).fanout
      ((pRev (entProgram PieceB)).fanout (constant _ BB false))))
  let gapBand : Program ((ℕ × ℕ) × (ℕ × List Piece)) (IBand Bool) (prodBitEncoding ivB I) iBandB :=
    ((projectFirst NB NB).comp (entProgram ivB)).fanout ((addP (inProgram n2) ((projectFirst NB NB).comp (entProgram ivB))).fanout
      (((projectSecond NB NB).comp (entProgram ivB)).fanout ((constant _ BB false).fanout (constant _ BB true))))
  let letters : Program _ (List (IBand Bool)) I (listBitEncoding iBandB) :=
    ifProgram (ltP (natProgram 0) n)
      (consP (n2.fanout (n.fanout (n.fanout ((constant I BB false).fanout (constant I BB false)))))
        (singleProgram ((addP n2 n).fanout ((natProgram 0).fanout (n.fanout ((constant I BB false).fanout
          (constant I BB false)))))))
      (constant I _ [])
  appP (appP (mapWithProgram ps pieceBand) (mapWithProgram (gapsOfProgram.comp (n2.fanout ps)) gapBand)) letters

/-- Running the program `doubledBandsProgram` on `(n, ps)` returns `doubledBands n ps`. -/
theorem doubledBandsProgram_run (n : ℕ) (ps : List Piece) :
    doubledBandsProgram.run (n, ps) = doubledBands n ps := by
  simp only [doubledBandsProgram, appP_run, mapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, natMulProgram_run, natProgram_run, addP_run, inProgram_run, entProgram_run, pFst_run, pSnd_run, pLen_run, pRev_run,
    constant_run, gapsOfProgram_run, ifProgram_run, ltP_run, consP_run, singleProgram_run]
  unfold doubledBands
  by_cases h : 0 < n <;> simp [h]

/-- The first components of the indexed list are the range of its length. -/
theorem map_fst_mapIdx_pair {α : Type} (L : List α) : (L.mapIdx fun i x => (i, x)).map Prod.fst = List.range L.length :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp

/-- **The band system of interval bands as a program** (`System.ofIntervals`). -/
def ofIntervalsProgram : Program (List (IBand Bool)) (System Bool) (listBitEncoding iBandB) sysB :=
  let I := listBitEncoding iBandB
  let L : Program _ (List (IBand Bool)) I I := Program.identity I
  let bands : Program _ (List (Band Bool)) I (listBitEncoding bandB) :=
    mapWithProgram L ((projectSecond _ _).comp ((projectSecond NB _).comp (entProgram iBandB)))
  let idx : Program _ (List ℕ) I LNB := mapWithProgram (enumProgram L) ((projectFirst NB iBandB).comp (entProgram _))
  let srcK : Program (ℕ × List (IBand Bool)) ℕ (prodBitEncoding NB I) NB :=
    getDP (projectFirst _ _) (mapWithProgram (projectSecond _ _) ((projectFirst NB _).comp (entProgram iBandB))) 0
  let imgK : Program (ℕ × List (IBand Bool)) ℕ (prodBitEncoding NB I) NB :=
    getDP (projectFirst _ _)
      (mapWithProgram (projectSecond _ _) ((projectFirst NB _).comp ((projectSecond NB _).comp (entProgram iBandB)))) 0
  bands.fanout (((sortKeyProgram srcK).comp (idx.fanout L)).fanout ((sortKeyProgram imgK).comp (idx.fanout L)))

/-- Running the program `ofIntervalsProgram` on `L` returns `System.ofIntervals L`. -/
theorem ofIntervalsProgram_run (L : List (IBand Bool)) : ofIntervalsProgram.run L = System.ofIntervals L := by
  simp only [ofIntervalsProgram, Program.fanout_run, Program.comp_run, mapWithProgram_run, entProgram_run, Program.identity_run,
    enumProgram_run, sortKeyProgram_run, getDP_run, projectFirst_run, projectSecond_run]
  unfold System.ofIntervals sortedBy
  simp only [Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩
  · rw [map_fst_mapIdx_pair]
    congr 1
    funext i
    simp [srcKey, List.getD_eq_getElem?_getD, List.getElem?_map]
  · rw [map_fst_mapIdx_pair]
    congr 1
    funext i
    simp [imgKey, List.getD_eq_getElem?_getD, List.getElem?_map]

/-- **The doubled system of pieces as a program**, input `(n, pieces)` (`doubled`). -/
def doubledProgram : Program (ℕ × List Piece) (System Bool) (prodBitEncoding NB (listBitEncoding PieceB)) sysB :=
  ofIntervalsProgram.comp doubledBandsProgram

/-- Running the program `doubledProgram` on `(n, ps)` returns `doubled n ps`. -/
theorem doubledProgram_run (n : ℕ) (ps : List Piece) : doubledProgram.run (n, ps) = doubled n ps := by
  simp only [doubledProgram, Program.comp_run, doubledBandsProgram_run, ofIntervalsProgram_run]
  rfl

/-! ## The band system of the doubled ends -/

section EndBands

variable (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
  (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB)) (listBitEncoding PieceB))
  (listOneP : Program ℕ Bool NB BB)

/-- **The band system of the doubled ends of a recipe as a program**, input `(word program, recipe)`. -/
def endBandsProgram : Program (WordProgram × Expr) (System Bool) (prodBitEncoding WPB exprBits) sysB :=
  doubledProgram.comp ((cNret (jctxProgram railP)).fanout (normalizeProgram.comp (joinPiecesProgram railP piecesP
    listOneP)))

/-- **The run of the program of the band system of the doubled ends**, the rails closed under the dual and the pieces
of the tables read by `piecesP`. -/
theorem endBandsProgram_run {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
    (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l) (ws : WordProgram) (r0 : Expr) :
    (endBandsProgram railP piecesP listOneP).run (ws, r0) = Expr.endBands ws railP.run TP r0 := by
  simp only [endBandsProgram, Program.comp_run, Program.fanout_run, cNret_run, jctxProgram_run, normalizeProgram_run,
    joinPiecesProgram_run railP piecesP listOneP TP hrail hP hL, doubledProgram_run]
  rw [ctx_nret (ws := ws) r0 hrail]
  rfl

end EndBands

end SymPlGH.Record.Direct.JoinProg
