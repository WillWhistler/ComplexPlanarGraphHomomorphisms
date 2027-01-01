module

public import SymPlGH.Paper.Section14PlusC1BandLook
public import SymPlGH.Paper.Section14PlusC1CupNode
public import SymPlGH.Paper.Section14PlusDiscTextGeometryTraceP

/-!
# The rows of the cups of the bends and of the wraps by one band, as keys (Lemma 14.36)

* `Record.bandRows_add`: the rows of a node standing at the leaf `u + o` are those at `o` with their leaves moved;
* `bandInsK`, `bandInsR_eq_K`: on rows of cups of bends and of wraps by one band, the rows after the cups of the blocks
  are read off the traces of the insertions (`bandMove`, `traceNew`); `bandInsC` is the closed form;
* `bandKeysIns`, `bandKeysInsP`: the keys after the cups of the blocks, from the traces, the keys of the new bends and
  the old keys, as a program; `bandMoveP`, `applyBP`: a path moved by one insertion and by a list of them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Paper.Section14Record (stepBits stepsBits wrapKeyBits linFold linFold_run)
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (takeP takeP_run dropP dropP_run lengthProgram lengthProgram_run
  mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run enumProgram enumProgram_run
  zipP zipP_run revProgram revProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run isNatProgram isNatProgram_run addP addP_run andBP andBP_run)

/-! ## The rows at a moved leaf -/

/-- The rows of a node, their leaves in `D⁺` moved by `u`. -/
def bandShift (u : ℕ) (R : List CupRow × List CupRow) : List CupRow × List CupRow :=
  (cupShiftR u R.1, cupShiftR u R.2)

theorem cupShiftR_bandIns {A : Type} (K : Kinds Letter A) (u : ℕ) : ∀ (d : Disc Letter A) (n : ℕ) (Xs : List Word)
    (kf : ℕ → ℕ × ℕ) (cs : List CupRow),
    cupShiftR u (bandInsR K d n Xs kf cs) = bandInsR K d n Xs (fun j => (u + (kf j).1, (kf j).2)) (cupShiftR u cs)
  | _, _, [], _, _ => rfl
  | d, n, X :: Xs, kf, cs => by
      simp only [bandInsR]
      rw [cupShiftR_bandIns K u (d.insertCup K n X) (n + X.length) Xs]
      congr 1
      simp [cupShiftR, bandRow, Function.comp_def]

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

set_option maxHeartbeats 1600000 in
/-- **The rows of a node standing at the leaf `u + o`** are those at the leaf `o` with their leaves moved by `u`. -/
theorem Record.bandRows_add : ∀ (i u o : ℕ),
    Record.bandRows Cat K r leg cands i (u + o) = bandShift u (Record.bandRows Cat K r leg cands i o) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro u o
  by_cases hi : i < r.exprs.length
  swap
  · rw [Record.bandRows, dif_neg hi, Record.bandRows, dif_neg hi]; rfl
  have hsub : ∀ (a : ℕ) (p : List Step),
      (if h : a < i then Record.bandRows Cat K r leg cands a (Record.childOff Cat K r i p (u + o)) else ([], [])) =
        bandShift u (if h : a < i then Record.bandRows Cat K r leg cands a (Record.childOff Cat K r i p o)
          else ([], [])) := by
    intro a p
    by_cases ha : a < i
    · simp only [dif_pos ha]; rw [Record.childOff_add, ih a ha]
    · simp only [dif_neg ha]; rfl
  rw [Record.bandRows, dif_pos hi, Record.bandRows, dif_pos hi]
  simp only [hsub]
  cases r.exprs[i] with
  | cup p => simp [bandShift, cupShiftR, cupPrefR, bandRow]
  | juxt a b => simp [bandShift, cupShiftR, cupPrefR, Function.comp_def]
  | mtensor a b => simp [bandShift, cupShiftR, cupPrefR, Function.comp_def]
  | placeCup p a n =>
      simp only [bandShift, Record.childOff_add]
      split
      · simp only [cupShiftR_pref, cupShiftR_bandIns]
        rfl
      · rfl
  | apply m a => simp [bandShift, cupShiftR, cupPrefR, Function.comp_def]
  | mcomp a b =>
      simp only [bandShift]
      split
      · split_ifs <;> simp [cupShiftR, cupPrefR, Function.comp_def]
      · simp [cupShiftR, cupPrefR, Function.comp_def]
  | scalar c a => rfl
  | rotate a k =>
      simp only [bandShift]
      split
      · simp [cupShiftR, cupPrefR, bandRow, Function.comp_def, Nat.add_assoc]
      · rfl
  | close a n p => simp only [bandShift]; split <;> simp [cupShiftR, cupPrefR, Function.comp_def]
  | rotMap tR tL j k =>
      simp only [bandShift]
      repeat' split
      all_goals simp [cupShiftR, cupPrefR, Function.comp_def]
  | _ => rfl

/-! ## The rows after the cups of the blocks, from the traces -/

section Ins

variable {A : Type} (KA : Kinds Letter A)

/-- **The rows after the insertions with the traces `ts`**, the new bend of the insertion number `j` with the leaf and
letter `kl[j]`. -/
def bandInsK : List (List Step × ℕ) → List (ℕ × ℕ) → List CupRow → List CupRow
  | [], _, cs => cs
  | t :: ts, kl, cs => bandInsK ts kl.tail
      (bandRow (traceNew t) (kl.headD (0, 0)).1 (kl.headD (0, 0)).2 :: cs.map fun c => (bandMove t c.1, c.2))

/-- **On rows of cups of bends and of wraps by one band, the rows after the cups of the blocks are read off the
traces.** -/
theorem bandInsR_eq_K : ∀ (d : Disc Letter A) (n : ℕ) (Xs : List Word) (kf : ℕ → ℕ × ℕ) (cs : List CupRow),
    (∀ c ∈ cs, ∃ S, BCup d c.1 S) →
    bandInsR KA d n Xs kf cs = bandInsK (cupTraces KA d n Xs) ((List.range Xs.length).map kf) cs
  | _, _, [], _, _, _ => rfl
  | d, n, X :: Xs, kf, cs, h => by
      simp only [bandInsR, cupTraces, bandInsK]
      have hr : (List.range (X :: Xs).length).map kf = kf 0 :: (List.range Xs.length).map fun j => kf (j + 1) := by
        simp [List.range_succ_eq_map, Function.comp_def]
      rw [hr, bandInsR_eq_K (d.insertCup KA n X) (n + X.length) Xs (fun j => kf (j + 1)) _ ?_]
      · have hm : (cs.map fun c => (Disc.insT KA d n X c.1, c.2)) =
            cs.map fun c => (bandMove (Disc.insTrace KA d n) c.1, c.2) :=
          List.map_congr_left fun c hc => by
            obtain ⟨S, hS⟩ := h c hc
            rw [(BCup.insertCup (K := KA) hS n X).2.1]
        simp only [bandInsK, List.headD_cons, List.tail_cons, Disc.insNew_eq_trace, hm]
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨X, BCup.insertCup_new d n X⟩
        · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
          obtain ⟨S, hS⟩ := h c0 hc0
          exact ⟨S, (BCup.insertCup (K := KA) hS n X).1⟩

end Ins

/-- A path of a cup moved by the insertions with the traces `ts`, in order. -/
def applyB (ts : List (List Step × ℕ)) (q : List Step) : List Step := ts.foldl (fun q t => bandMove t q) q

/-- **The keys after the insertions with the traces `ts`, in closed form**: the new bends, the last first, each moved by
the later insertions, then the old keys moved by all of them. -/
def bandKeysIns {κ : Type} (ts : List (List Step × ℕ)) (kl : List κ) (ks : List (List Step × κ)) :
    List (List Step × κ) :=
  (((ts.zip kl).mapIdx fun j p => (j, p)).reverse.map fun e => (applyB (ts.drop (e.1 + 1)) (traceNew e.2.1), e.2.2)) ++
    ks.map fun y => (applyB ts y.1, y.2)

/-- **The key of a row.** -/
def bandKeyOf (kt : ℕ × ℕ) : OccKey := (0, [(0, kt.2)], Nat.pair kt.1 0)

theorem bandInsK_keys : ∀ (ts : List (List Step × ℕ)) (kl : List (ℕ × ℕ)) (cs : List CupRow),
    ts.length ≤ kl.length →
    (bandInsK ts kl cs).map (cupEncR 0) = bandKeysIns ts (kl.map bandKeyOf) (cs.map (cupEncR 0))
  | [], kl, cs, _ => by simp [bandInsK, bandKeysIns, applyB]
  | t :: ts, [], cs, h => by simp at h
  | t :: ts, k :: kl, cs, h => by
      rw [bandInsK]
      have ih := bandInsK_keys ts kl (bandRow (traceNew t) k.1 k.2 :: cs.map fun c => (bandMove t c.1, c.2))
        (by simpa using h)
      simp only [List.tail_cons, List.headD_cons]
      rw [ih]
      simp only [bandKeysIns, List.map_cons, List.zip_cons_cons, List.mapIdx_cons, List.reverse_cons, List.map_append,
        List.map_map, List.append_assoc, List.cons_append, List.map_reverse]
      congr 1
      · congr 1
        rw [List.mapIdx_eq_zipIdx_map, List.mapIdx_eq_zipIdx_map]
        simp only [List.map_map]
        apply List.map_congr_left
        intro e _
        simp [List.drop_succ_cons]

/-! ## The programs -/

variable {I : Type} {eI : BitEncoding I}

/-- **A path of a cup moved by one insertion**, as a program. -/
def bandMoveP : Program ((List Step × ℕ) × List Step) (List Step) (prodBitEncoding traceBits stepsBits) stepsBits :=
  let t1 := (projectFirst stepsBits NB).comp (projectFirst traceBits stepsBits)
  let c := (projectSecond stepsBits NB).comp (projectFirst traceBits stepsBits)
  let q := projectSecond traceBits stepsBits
  ifProgram (andBP (isNatProgram c 2) ((equalFramedLists stepBits).comp (t1.fanout q)))
    (appP q (constant _ stepsBits [Step.compL, Step.tens_r])) traceApplyP

theorem bandMoveP_run (t : List Step × ℕ) (q : List Step) : bandMoveP.run (t, q) = bandMove t q := by
  simp only [bandMoveP, ifProgram_run, andBP_run, isNatProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, equalFramedLists_run, appP_run, constant_run, traceApplyP_run, bandMove]
  by_cases h1 : t.2 = 2 <;> by_cases h2 : t.1 = q <;> simp [h1, h2]

/-- The bound on the growth of a path by one insertion. -/
def bandBound : ℕ := actBound + (listBitEncoding stepBits).size [Step.compL, Step.tens_r]

theorem size_bandMove_le (t : List Step × ℕ) (q : List Step) :
    (listBitEncoding stepBits).size (bandMove t q) ≤ (listBitEncoding stepBits).size q + bandBound := by
  unfold bandMove bandBound
  split_ifs
  · have := size_app_le q [Step.compL, Step.tens_r]; omega
  · have := size_traceApply_le t q; omega

/-- **A path of a cup moved by a list of insertions**, as a fold. -/
def applyBP : Program (List Step × List (List Step × ℕ)) (List Step)
    (prodBitEncoding stepsBits (listBitEncoding traceBits)) stepsBits :=
  linFold stepsBits traceBits
    (bandMoveP.comp ((projectSecond stepsBits traceBits).fanout (projectFirst stepsBits traceBits))) 0 bandBound
    (by
      intro s x
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, bandMoveP_run,
        zero_mul, Nat.add_zero]
      exact size_bandMove_le x s)

theorem applyBP_run (q : List Step) (ts : List (List Step × ℕ)) : applyBP.run (q, ts) = applyB ts q := by
  simp only [applyBP, linFold_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    bandMoveP_run, applyB]

/-- **The keys after the cups of the blocks**, from the traces, the keys of the new bends and the old keys. -/
def bandKeysInsP : Program (List (List Step × ℕ) × List OccKey × List (List Step × OccKey)) (List (List Step × OccKey))
    insInB keysBits :=
  let ts := projectFirst (listBitEncoding traceBits) (prodBitEncoding (listBitEncoding wrapKeyBits) keysBits)
  let kl := (projectFirst (listBitEncoding wrapKeyBits) keysBits).comp
    (projectSecond (listBitEncoding traceBits) (prodBitEncoding (listBitEncoding wrapKeyBits) keysBits))
  let ks := (projectSecond (listBitEncoding wrapKeyBits) keysBits).comp
    (projectSecond (listBitEncoding traceBits) (prodBitEncoding (listBitEncoding wrapKeyBits) keysBits))
  let entB := prodBitEncoding NB (prodBitEncoding traceBits wrapKeyBits)
  let e := entProgram (eI := insInB) entB
  let j := (projectFirst NB _).comp e
  let t := (projectFirst traceBits wrapKeyBits).comp ((projectSecond NB _).comp e)
  let k := (projectSecond traceBits wrapKeyBits).comp ((projectSecond NB _).comp e)
  let blocks := mapWithProgram (revProgram (enumProgram (zipP (0, [], 0) ts kl)))
    ((applyBP.comp ((traceNewP t).fanout (dropP (addP j (natProgram 1)) (inProgram ts)))).fanout k)
  let ye := entProgram (eI := insInB) (prodBitEncoding stepsBits wrapKeyBits)
  let old := mapWithProgram ks
    ((applyBP.comp (((projectFirst stepsBits wrapKeyBits).comp ye).fanout (inProgram ts))).fanout
      ((projectSecond stepsBits wrapKeyBits).comp ye))
  appP blocks old

theorem bandKeysInsP_run (ts : List (List Step × ℕ)) (kl : List OccKey) (ks : List (List Step × OccKey)) :
    bandKeysInsP.run (ts, kl, ks) = bandKeysIns ts kl ks := by
  simp only [bandKeysInsP, bandKeysIns, appP_run, mapWithProgram_run, revProgram_run, enumProgram_run, zipP_run,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run,
    applyBP_run, traceNewP_run, dropP_run, addP_run, natProgram_run]

end SymPlGH.Paper.Section14Composite
