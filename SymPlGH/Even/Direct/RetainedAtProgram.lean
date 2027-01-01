module

public import SymPlGH.Even.Direct.EndBandsProgram
public import SymPlGH.Complexity.Structured.GeometricPowerFromFrames
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Even.Direct.CircleCutsProgram

/-!
# The letters off the rails from their numbers, and the cap blocks, as programs

Lemma 14.34 (the interval calculation reads the first read cap letters of the
identifiers back from their numbers). The `m`-th letter off the rails of a word is the largest place with at most `m`
letters off the rails before it, found by a descent over the powers of two below the length of the word
(`foldl_descStep`, `selOff_eq`); each test counts the letters off the rails of a prefix. The word of a number is found
by one pass over the addresses with the counts of their words (`addrStep`, `retainedAtC_eq`). Both passes are threaded
folds whose states keep the numbers of their input (`desc_prefixBound`, `addr_prefixBound`), so the letter off the rails
with a number is a program on the context of the recipe (`retainedAtCProgram`). The cap blocks are read off the same
context (`capBlocksCProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.JoinProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.CompileProg (NB BB LNB ifProgram ifProgram_run optCase optCase_run prefOffProgram prefOffProgram_run
  lt_two_pow_of_size size_le_of_lt_two_pow capAddrsProgram capAddrsProgram_run SlB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run leP leP_run addP addP_run subP subP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run natMulProgram natMulProgram_run enumProgram enumProgram_run mapWithProgram mapWithProgram_run entProgram
  entProgram_run inProgram inProgram_run revProgram revProgram_run)

/-! ## The descent over the powers of two -/

/-- **One step of the descent**: add a power when the predicate holds there. -/
def descStep (P : ℕ → Bool) (j p : ℕ) : ℕ := if P (j + p) = true then j + p else j

/-- **The descent over the powers of two below `2 ^ b` finds the largest number satisfying a downward closed
predicate**, from any start below it with the number below the start plus `2 ^ b`. -/
theorem foldl_descStep {P : ℕ → Bool} (hdown : ∀ a b, a ≤ b → P b = true → P a = true) {J : ℕ}
    (hJ : P J = true) (hJ1 : P (J + 1) = false) :
    ∀ (b j : ℕ), j ≤ J → J < j + 2 ^ b → ((List.range b).reverse.map (2 ^ ·)).foldl (descStep P) j = J
  | 0, j, h1, h2 => by
      simp only [pow_zero] at h2
      simp only [List.range_zero, List.reverse_nil, List.map_nil, List.foldl_nil]
      omega
  | b + 1, j, h1, h2 => by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
        List.foldl_cons]
      have hb : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; ring
      by_cases hP : P (j + 2 ^ b) = true
      · have e : descStep P j (2 ^ b) = j + 2 ^ b := by simp [descStep, hP]
        rw [e]
        refine foldl_descStep hdown hJ hJ1 b (j + 2 ^ b) ?_ (by omega)
        by_contra hc
        have := hdown (J + 1) (j + 2 ^ b) (by omega) hP
        rw [hJ1] at this
        exact Bool.false_ne_true this
      · have e : descStep P j (2 ^ b) = j := by simp [descStep, hP]
        rw [e]
        refine foldl_descStep hdown hJ hJ1 b j h1 ?_
        by_contra hc
        exact hP (hdown (j + 2 ^ b) J (by omega) hJ)

/-- **The place of the `m`-th letter labelled off the rails of a word** of length `len`, by the descent over the powers
of two below its length. -/
def selOff (dp : DecoProgram) (w len m : ℕ) : ℕ :=
  ((List.range (Nat.size len)).reverse.map (2 ^ ·)).foldl (descStep fun t => decide (t ≤ len ∧ prefOff dp w t ≤ m)) 0

/-- **The descent finds the `m`-th letter off the rails of a word**, the rails closed under the dual. -/
theorem selOff_eq {ws : WordProgram} {rail : Letter → Bool} (hrail : ∀ a, rail (dualLetter a) = rail a) {w m : ℕ}
    (hm : m < (ws.word w).countP fun c => !rail c) :
    (w, selOff (railDeco rail ws) w (ws.word w).length m) = (Expr.offLetters ws rail w).getD m (0, 0) := by
  have hm' : m < (Expr.offLetters ws rail w).length := by rw [Expr.length_offLetters]; exact hm
  have hmem := List.getElem_mem hm'
  rw [Expr.mem_offLetters] at hmem
  obtain ⟨hw, hJlen, hJoff⟩ := hmem
  have hJx : (Expr.offLetters ws rail w)[m] = (w, (Expr.offLetters ws rail w)[m].2) := Prod.ext hw rfl
  rw [hJx] at hJoff
  generalize (Expr.offLetters ws rail w)[m].2 = J at hJx hJlen hJoff
  have hcount : ((ws.word w).take J).countP (fun c => !rail c) = m := by
    rw [← Expr.idxOf_offLetters hJlen hJoff, ← hJx, idxOf_getElem_of_nodup (Expr.nodup_offLetters w) hm']
  have hpref : ∀ t, prefOff (railDeco rail ws) w t = ((ws.word w).take t).countP fun c => !rail c :=
    fun t => prefOff_eq hrail ws w t
  have hdown : ∀ a b, a ≤ b → decide (b ≤ (ws.word w).length ∧ prefOff (railDeco rail ws) w b ≤ m) = true →
      decide (a ≤ (ws.word w).length ∧ prefOff (railDeco rail ws) w a ≤ m) = true := by
    intro a b hab hb
    simp only [decide_eq_true_eq, hpref] at hb ⊢
    exact ⟨by omega, (countProgram_take_mono _ _ hab).trans hb.2⟩
  have hPJ : decide (J ≤ (ws.word w).length ∧ prefOff (railDeco rail ws) w J ≤ m) = true := by
    simp only [decide_eq_true_eq, hpref]
    exact ⟨by omega, by omega⟩
  have hoff : (fun c => !rail c) (ws.word w)[J] = true := by
    rw [← Expr.letterOf_eq hJlen]
    simp [hJoff]
  have hPJ1 : decide (J + 1 ≤ (ws.word w).length ∧ prefOff (railDeco rail ws) w (J + 1) ≤ m) = false := by
    simp only [decide_eq_false_iff_not, not_and, not_le, hpref]
    intro _
    rw [countProgram_take_succ_of_lt _ _ hJlen, hcount]
    simp only [hoff, ↓reduceIte]
    omega
  have hJK : J < 0 + 2 ^ Nat.size (ws.word w).length := by
    have := Nat.lt_size_self (ws.word w).length
    omega
  have hsel := foldl_descStep hdown hPJ hPJ1 (Nat.size (ws.word w).length) 0 (Nat.zero_le _) hJK
  unfold selOff
  rw [hsel, List.getD_eq_getElem _ _ hm', hJx]

/-! ## The descent as a program -/

/-- The context of a descent: the program, the address, the length of its word and the count. -/
abbrev SelCtx := DecoProgram × (ℕ × (ℕ × ℕ))

/-- The encoding of the context of a descent. -/
abbrev selCtxB : BitEncoding SelCtx := prodBitEncoding decoProgramBits (prodBitEncoding NB (prodBitEncoding NB NB))

/-- The predicate of the descent. -/
def selPred (x : SelCtx) (t : ℕ) : Bool := decide (t ≤ x.2.2.1 ∧ prefOff x.1 x.2.1 t ≤ x.2.2.2)

/-- **One step of the descent**, input `(j, (power, context))`. -/
def descStep0 : Program (ℕ × (ℕ × SelCtx)) ℕ (prodBitEncoding NB (prodBitEncoding NB selCtxB)) NB :=
  let I := prodBitEncoding NB (prodBitEncoding NB selCtxB)
  let j : Program _ ℕ I NB := projectFirst _ _
  let p : Program _ ℕ I NB := (projectFirst _ _).comp (projectSecond _ _)
  let x : Program _ SelCtx I selCtxB := (projectSecond _ _).comp (projectSecond _ _)
  let dp : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp x
  let w : Program _ ℕ I NB := (projectFirst _ _).comp ((projectSecond _ _).comp x)
  let len : Program _ ℕ I NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp x))
  let m : Program _ ℕ I NB := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp x))
  let t : Program _ ℕ I NB := addP j p
  ifProgram (ifProgram (leP t len) (leP (prefOffProgram.comp (dp.fanout (w.fanout t))) m) (constant I BB false)) t j

/-- Running the program `descStep0` on `y` returns `descStep (selPred y.2.2) y.1 y.2.1`. -/
theorem descStep0_run (y : ℕ × (ℕ × SelCtx)) : descStep0.run y = descStep (selPred y.2.2) y.1 y.2.1 := by
  obtain ⟨j, p, dp, w, len, m⟩ := y
  unfold descStep selPred
  by_cases h1 : j + p ≤ len <;> by_cases h2 : prefOff dp w (j + p) ≤ m <;>
    simp [descStep0, h1, h2, prefOffProgram_run]

/-- **One step of the descent**, its run the step. -/
def descClient : Program (ℕ × (ℕ × SelCtx)) ℕ (prodBitEncoding NB (prodBitEncoding NB selCtxB)) NB :=
  descStep0.transport (fun y => descStep (selPred y.2.2) y.1 y.2.1) descStep0_run

/-- A descent step is at most the maximum of its inputs. -/
theorem descStep_le (x : SelCtx) (j p : ℕ) : descStep (selPred x) j p ≤ max j x.2.2.1 := by
  unfold descStep selPred
  split_ifs with h
  · simp only [decide_eq_true_eq] at h
    omega
  · omega

/-- Folding the descent step stays below `B`. -/
theorem foldl_descStep_lt {B : ℕ} : ∀ (es : List (ℕ × SelCtx)) (j : ℕ), j < B → (∀ e ∈ es, e.2.2.2.1 < B) →
    es.foldl (fun j e => descStep (selPred e.2) j e.1) j < B
  | [], _, h, _ => h
  | e :: es, j, h, he => by
      rw [List.foldl_cons]
      refine foldl_descStep_lt es _ ?_ (fun e' h' => he e' (List.mem_cons_of_mem _ h'))
      have h1 := descStep_le e.2 j e.1
      have h2 := he e List.mem_cons_self
      omega

/-- **The states of the descent keep the numbers of its input.** -/
theorem desc_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound NB (prodBitEncoding NB selCtxB)
      (fun y => descStep (selPred y.2.2) y.1 y.2.1) (monomialMajorant 1 1) := by
  intro j entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding NB (prodBitEncoding NB selCtxB)).size (j, entries) =
      2 * natBitEncoding.size j + 1 + (listBitEncoding (prodBitEncoding NB selCtxB)).size entries :=
    prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding NB (prodBitEncoding NB selCtxB)).size (j, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun y => descStep (selPred y.2.2) y.1 y.2.1) j consumed =
      consumed.foldl (fun j e => descStep (selPred e.2) j e.1) j := rfl
  rw [run, monomialMajorant_eval, pow_one, one_mul]
  have hj : j < 2 ^ n := lt_two_pow_of_size (by omega)
  have he : ∀ e ∈ consumed, e.2.2.2.1 < 2 ^ n := by
    intro e hec
    have he' : e ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hec
    have h1 := elementSize_le_listBitEncodingSize (prodBitEncoding NB selCtxB) he'
    have h2 : (prodBitEncoding NB selCtxB).size e = 2 * natBitEncoding.size e.1 + 1 +
        (2 * decoProgramBits.size e.2.1 + 1 + (2 * natBitEncoding.size e.2.2.1 + 1 +
          (2 * natBitEncoding.size e.2.2.2.1 + 1 + natBitEncoding.size e.2.2.2.2))) := by
      simp only [prodBitEncoding_size, NB]
    exact lt_two_pow_of_size (by omega)
  have h := size_le_of_lt_two_pow (foldl_descStep_lt consumed j hj he)
  simp only [NB]
  omega

/-- **The powers of two below the bit length of a number**, from the largest. -/
def powersProgram : Program ℕ (List ℕ) NB LNB :=
  let bits : Program ℕ (List Bool) NB (listBitEncoding BB) := naturalBitsProgram
  let idx : Program ℕ (List ℕ) NB LNB := mapWithProgram (enumProgram bits) ((projectFirst NB BB).comp (entProgram _))
  mapWithProgram (revProgram idx) (geometricPowerAtFramedIndex.comp ((inProgram idx).fanout (entProgram NB)))

/-- Running the program `powersProgram` on `len` returns `(List.range (Nat.size len)).reverse.map (2
^ ·)`. -/
theorem powersProgram_run (len : ℕ) : powersProgram.run len = (List.range (Nat.size len)).reverse.map (2 ^ ·) := by
  have hlen : (natBitEncoding.encode len).length = Nat.size len := natBitEncoding_size_eq_natSize len
  simp only [powersProgram, mapWithProgram_run, revProgram_run, enumProgram_run, Program.comp_run, Program.fanout_run, entProgram_run,
    inProgram_run, projectFirst_run, naturalBitsProgram_run, geometricPowerAtFramedIndex_run]
  rw [map_fst_mapIdx_pair, hlen, List.length_range]
  refine List.map_congr_left fun b hb => ?_
  rw [List.mem_reverse, List.mem_range] at hb
  rw [min_eq_left (by omega)]

/-- **The place of the `m`-th letter labelled off the rails as a program**, input `(program, (address, (length, m)))`
(`selOff`). -/
def selOffProgram : Program SelCtx ℕ selCtxB NB :=
  let len : Program SelCtx ℕ selCtxB NB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  (threadedListFold NB (prodBitEncoding NB selCtxB) descClient 1 1 desc_prefixBound).comp
    ((constant selCtxB NB 0).fanout ((attachRetainedToFramedList NB selCtxB).comp
      ((powersProgram.comp len).fanout (Program.identity selCtxB))))

/-- Running the program `selOffProgram` on `(dp, (w, (len, m)))` returns `selOff dp w len m`. -/
theorem selOffProgram_run (dp : DecoProgram) (w len m : ℕ) :
    selOffProgram.run (dp, (w, (len, m))) = selOff dp w len m := by
  simp only [selOffProgram, Program.comp_run, Program.fanout_run, constant_run, attachRetainedToFramedList_run,
    powersProgram_run, projectFirst_run, projectSecond_run, Program.identity_run]
  show (((List.range (Nat.size len)).reverse.map (2 ^ ·)).map fun e => (e, (dp, (w, (len, m))))).foldl
    (fun j e => descStep (selPred e.2) j e.1) 0 = _
  rw [List.foldl_map]
  rfl

/-! ## The word of a number -/

/-- **One address of the search for a number among the letters off the rails**: the address and the number within its
word once the number falls in the word, else the number less the count of the word. -/
def addrStep (s : ℕ × Option (ℕ × ℕ)) (e : ℕ × List ℕ) : ℕ × Option (ℕ × ℕ) :=
  match s.2 with
  | some _ => s
  | none => if s.1 < e.2.getD e.1 0 then (s.1, some (e.1, s.1)) else (s.1 - e.2.getD e.1 0, none)

/-- Folding the address step on a found entry leaves it unchanged. -/
theorem foldl_addrStep_some (c : ℕ) (x : ℕ × ℕ) : ∀ es : List (ℕ × List ℕ), es.foldl addrStep (c, some x) = (c, some x)
  | [] => rfl
  | _ :: es => foldl_addrStep_some c x es

/-- **The letter off the rails with a number, from a context.** -/
def retainedAtC (c : JCtx) (x : ℕ) : ℕ × ℕ :=
  match ((c.2.2.2.1.map fun a => (a, c.2.2.1)).foldl addrStep
      (if x < 2 * c.nret then x else x - 2 * c.nret, none)).2 with
  | some am => (am.1, selOff c.1 am.1 (c.len am.1) am.2)
  | none => (0, 0)

/-- Folding the address step finds the retained letter at a coordinate. -/
theorem addr_fold {ws : WordProgram} {rail : Letter → Bool} (hrail : ∀ a, rail (dualLetter a) = rail a) :
    ∀ (as : List ℕ) (c : ℕ),
      (match ((as.map fun a => (a, countsOf (railDeco rail ws))).foldl addrStep (c, none)).2 with
        | some am => (am.1, selOff (railDeco rail ws) am.1 (ws.word am.1).length am.2)
        | none => (0, 0)) = (as.flatMap (Expr.offLetters ws rail)).getD c (0, 0)
  | [], c => by simp
  | a :: as, c => by
      rw [List.map_cons, List.foldl_cons, List.flatMap_cons]
      have hk : (countsOf (railDeco rail ws)).getD a 0 = (Expr.offLetters ws rail a).length := by
        rw [countsOf_railDeco hrail, Expr.length_offLetters]
      by_cases h : c < (countsOf (railDeco rail ws)).getD a 0
      · have e : addrStep (c, none) (a, countsOf (railDeco rail ws)) = (c, some (a, c)) := by
          simp only [addrStep, h, ↓reduceIte]
        rw [e, foldl_addrStep_some]
        rw [hk] at h
        simp only
        rw [List.getD_append _ _ _ _ h]
        exact selOff_eq hrail (by rw [← Expr.length_offLetters]; exact h)
      · have e : addrStep (c, none) (a, countsOf (railDeco rail ws)) =
            (c - (countsOf (railDeco rail ws)).getD a 0, none) := by
          simp only [addrStep, h, ↓reduceIte]
        rw [e, addr_fold hrail as, hk, List.getD_append_right]
        rw [hk] at h
        omega

/-- **The letter off the rails with a number from the context of the recipe** is the letter off the rails with the
number, the rails closed under the dual. -/
theorem retainedAtC_eq {ws : WordProgram} {rail : Letter → Bool} (hrail : ∀ a, rail (dualLetter a) = rail a)
    (r : Expr) (x : ℕ) : retainedAtC (ctxOf rail ws r) x = Expr.retainedAt ws rail r x := by
  unfold retainedAtC Expr.retainedAt
  rw [ctx_nret (ws := ws) r hrail, Expr.retained_eq, ← addr_fold hrail]
  have hl : ∀ a, (ctxOf rail ws r).len a = (ws.word a).length := ctx_len (ws := ws) (rail := rail) r
  simp only [hl]
  rfl

/-- The encoding of the state of the search for the word of a number. -/
abbrev aStB : BitEncoding (ℕ × Option (ℕ × ℕ)) := prodBitEncoding NB (optionBitEncoding (prodBitEncoding NB NB))

/-- **One address of the search**, input `((number, found), (address, counts))`. -/
def addrStep0 : Program ((ℕ × Option (ℕ × ℕ)) × (ℕ × List ℕ)) (ℕ × Option (ℕ × ℕ))
    (prodBitEncoding aStB (prodBitEncoding NB LNB)) aStB :=
  let I := prodBitEncoding aStB (prodBitEncoding NB LNB)
  let s : Program _ (ℕ × Option (ℕ × ℕ)) I aStB := projectFirst _ _
  let c : Program _ ℕ I NB := (projectFirst _ _).comp s
  let res : Program _ (Option (ℕ × ℕ)) I (optionBitEncoding (prodBitEncoding NB NB)) := (projectSecond _ _).comp s
  let a : Program _ ℕ I NB := (projectFirst _ _).comp (projectSecond _ _)
  let k : Program _ ℕ I NB := getDP a ((projectSecond _ _).comp (projectSecond _ _)) 0
  ifProgram ((optionIsSome _).comp res) s
    (ifProgram (ltP c k) (c.fanout ((optionSome _).comp (a.fanout c))) ((subP c k).fanout (constant I _ none)))

/-- Running the program `addrStep0` on `y` returns `addrStep y.1 y.2`. -/
theorem addrStep0_run (y : (ℕ × Option (ℕ × ℕ)) × (ℕ × List ℕ)) : addrStep0.run y = addrStep y.1 y.2 := by
  obtain ⟨⟨c, res⟩, a, cnts⟩ := y
  cases res with
  | some x => simp [addrStep0, addrStep]
  | none => simp [addrStep0, addrStep]

/-- **One address of the search**, its run the step. -/
def addrClient : Program ((ℕ × Option (ℕ × ℕ)) × (ℕ × List ℕ)) (ℕ × Option (ℕ × ℕ))
    (prodBitEncoding aStB (prodBitEncoding NB LNB)) aStB :=
  addrStep0.transport (fun y => addrStep y.1 y.2) addrStep0_run

/-- Folding the address step keeps the state bounded. -/
theorem foldl_addrStep_inv {B : ℕ} : ∀ (es : List (ℕ × List ℕ)) (s : ℕ × Option (ℕ × ℕ)),
    (∀ e ∈ es, natBitEncoding.size e.1 ≤ B) →
    (es.foldl addrStep s).1 ≤ s.1 ∧ ((es.foldl addrStep s).2 = s.2 ∨
      ∃ a m, (es.foldl addrStep s).2 = some (a, m) ∧ natBitEncoding.size a ≤ B ∧ m ≤ s.1)
  | [], s, _ => ⟨le_rfl, Or.inl rfl⟩
  | e :: es, s, he => by
      rw [List.foldl_cons]
      have hstep : (addrStep s e).1 ≤ s.1 ∧ ((addrStep s e).2 = s.2 ∨
          ∃ a m, (addrStep s e).2 = some (a, m) ∧ natBitEncoding.size a ≤ B ∧ m ≤ s.1) := by
        obtain ⟨c, res⟩ := s
        cases res with
        | some x => exact ⟨le_rfl, Or.inl rfl⟩
        | none =>
          unfold addrStep
          simp only
          split_ifs
          · exact ⟨le_rfl, Or.inr ⟨e.1, c, rfl, he e List.mem_cons_self, le_rfl⟩⟩
          · exact ⟨Nat.sub_le _ _, Or.inl rfl⟩
      obtain ⟨k1, k2⟩ := foldl_addrStep_inv es (addrStep s e) fun e' h' => he e' (List.mem_cons_of_mem _ h')
      refine ⟨k1.trans hstep.1, ?_⟩
      rcases k2 with k2 | ⟨a, m, h1, h2, h3⟩
      · rcases hstep.2 with h | ⟨a, m, h1, h2, h3⟩
        · exact Or.inl (k2.trans h)
        · exact Or.inr ⟨a, m, k2.trans h1, h2, h3⟩
      · exact Or.inr ⟨a, m, h1, h2, h3.trans hstep.1⟩

/-- **The states of the search keep the numbers of its input.** -/
theorem addr_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound aStB (prodBitEncoding NB LNB) (fun y => addrStep y.1 y.2)
      (monomialMajorant 6 1) := by
  intro s entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding aStB (prodBitEncoding NB LNB)).size (s, entries) =
      2 * aStB.size s + 1 + (listBitEncoding (prodBitEncoding NB LNB)).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding aStB (prodBitEncoding NB LNB)).size (s, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun y => addrStep y.1 y.2) s consumed = consumed.foldl addrStep s := rfl
  rw [run, monomialMajorant_eval, pow_one]
  have he : ∀ e ∈ consumed, natBitEncoding.size e.1 ≤ n := by
    intro e hec
    have he' : e ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hec
    have h1 := elementSize_le_listBitEncodingSize (prodBitEncoding NB LNB) he'
    have h2 : (prodBitEncoding NB LNB).size e = 2 * natBitEncoding.size e.1 + 1 + LNB.size e.2 := by
      simp only [prodBitEncoding_size, NB]
    omega
  obtain ⟨k1, k2⟩ := foldl_addrStep_inv consumed s he
  obtain ⟨c, res⟩ := s
  have hs : aStB.size (c, res) = 2 * natBitEncoding.size c + 1 + (optionBitEncoding (prodBitEncoding NB NB)).size res :=
    by simp only [prodBitEncoding_size, NB]
  generalize consumed.foldl addrStep (c, res) = fin at k1 k2 ⊢
  obtain ⟨c', res'⟩ := fin
  simp only at k1 k2
  have hc' := natBitEncoding_size_mono k1
  have hf : aStB.size (c', res') =
      2 * natBitEncoding.size c' + 1 + (optionBitEncoding (prodBitEncoding NB NB)).size res' := by
    simp only [prodBitEncoding_size, NB]
  rcases k2 with k2 | ⟨a, m, h1, h2, h3⟩
  · subst k2
    omega
  · subst h1
    have hm := natBitEncoding_size_mono h3
    have ho : (optionBitEncoding (prodBitEncoding NB NB)).size (some (a, m)) =
        2 * natBitEncoding.size a + 1 + natBitEncoding.size m + 1 := by
      rw [optionBitEncoding_size_some]
      simp only [prodBitEncoding_size, NB]
    omega

/-- **The letter off the rails with a number as a program**, input `(number, context)` (`retainedAtC`). -/
def retainedAtCProgram : Program (ℕ × JCtx) (ℕ × ℕ) (prodBitEncoding NB jCtxB) (prodBitEncoding NB NB) :=
  let I := prodBitEncoding NB jCtxB
  let x : Program _ ℕ I NB := projectFirst _ _
  let c : Program _ JCtx I jCtxB := projectSecond _ _
  let N2 : Program _ ℕ I NB := natMulProgram (natProgram 2) (cNret c)
  let x' : Program _ ℕ I NB := ifProgram (ltP x N2) x (subP x N2)
  let es : Program _ (List (ℕ × List ℕ)) I (listBitEncoding (prodBitEncoding NB LNB)) :=
    (attachRetainedToFramedList NB LNB).comp ((cAddrs c).fanout (cCnts c))
  let res : Program _ (Option (ℕ × ℕ)) I (optionBitEncoding (prodBitEncoding NB NB)) :=
    (projectSecond _ _).comp ((threadedListFold aStB (prodBitEncoding NB LNB) addrClient 6 1 addr_prefixBound).comp
      ((x'.fanout (constant I _ none)).fanout es))
  let a : Program ((ℕ × ℕ) × (ℕ × JCtx)) ℕ (prodBitEncoding (prodBitEncoding NB NB) I) NB :=
    (projectFirst NB NB).comp (entProgram _)
  let m : Program ((ℕ × ℕ) × (ℕ × JCtx)) ℕ (prodBitEncoding (prodBitEncoding NB NB) I) NB :=
    (projectSecond NB NB).comp (entProgram _)
  optCase res (0, 0) (a.fanout (selOffProgram.comp ((cDeco (inProgram c)).fanout (a.fanout ((cLenProgram (inProgram c) a).fanout m)))))
    (constant I _ (0, 0))

/-- Running the address fold is folding the address step. -/
theorem addrFold_run (s : ℕ × Option (ℕ × ℕ)) (es : List (ℕ × List ℕ)) :
    (threadedListFold aStB (prodBitEncoding NB LNB) addrClient 6 1 addr_prefixBound).run (s, es) =
      es.foldl addrStep s := rfl

/-- Running the program `retainedAtCProgram` on `(x, c)` returns `retainedAtC c x`. -/
theorem retainedAtCProgram_run (x : ℕ) (c : JCtx) : retainedAtCProgram.run (x, c) = retainedAtC c x := by
  simp only [retainedAtCProgram, optCase_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run, attachRetainedToFramedList_run, cAddrs_run, cCnts_run, cNret_run, ifProgram_run,
    ltP_run, natMulProgram_run, natProgram_run, subP_run, addrFold_run]
  unfold retainedAtC
  have hx : (if decide (x < 2 * c.nret) = true then x else x - 2 * c.nret) =
      (if x < 2 * c.nret then x else x - 2 * c.nret) := by
    by_cases h : x < 2 * c.nret <;> simp [h]
  rw [hx]
  cases (List.foldl addrStep (if x < 2 * c.nret then x else x - 2 * c.nret, none)
    (c.2.2.2.1.map fun a => (a, c.2.2.1))).2 with
  | none => rfl
  | some am => simp [selOffProgram_run]

/-! ## The cap blocks -/

/-- **The cap blocks of the states of a kind, from a context**, input `(context, recipe)` (`capBlocks`). -/
def capBlocksCProgram (u : Bool) : Program (JCtx × Expr) (List (ℕ × ℕ × Bool)) (prodBitEncoding jCtxB exprBits)
    (listBitEncoding SlB) :=
  let I := prodBitEncoding jCtxB exprBits
  let c : Program _ JCtx I jCtxB := projectFirst _ _
  let r : Program _ Expr I exprBits := projectSecond _ _
  let off : Program _ ℕ I NB := if u then natMulProgram (natProgram 2) (cNret c) else natProgram 0
  mapWithProgram (capAddrsProgram.comp r)
    ((addP (inProgram off) (cBaseProgram (inProgram c) (entProgram NB))).fanout ((cCntProgram (inProgram c) (entProgram NB)).fanout (constant _ BB true)))

/-- Under `hrail`, running the program `capBlocksCProgram u` on `(ctxOf rail ws r, r)` returns
`Expr.capBlocks (ws := ws) (rail := rail) r u`. -/
theorem capBlocksCProgram_run {ws : WordProgram} {rail : Letter → Bool} (hrail : ∀ a, rail (dualLetter a) = rail a)
    (r : Expr) (u : Bool) :
    (capBlocksCProgram u).run (ctxOf rail ws r, r) = Expr.capBlocks (ws := ws) (rail := rail) r u := by
  unfold Expr.capBlocks
  have hb : ∀ w, (ctxOf rail ws r).base w = Expr.baseOf ws rail r.addresses w := by
    intro w
    rw [baseOf_eq_sum, JCtx.base]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    exact countsOf_railDeco hrail ws a
  have hc : ∀ w, (ctxOf rail ws r).cnt w = (ws.word w).countP fun c => !rail c := ctx_cnt (ws := ws) r hrail
  cases u <;> simp [capBlocksCProgram, capAddrsProgram_run, hb, hc, ctx_nret (ws := ws) r hrail]

end SymPlGH.Record.Direct.JoinProg
