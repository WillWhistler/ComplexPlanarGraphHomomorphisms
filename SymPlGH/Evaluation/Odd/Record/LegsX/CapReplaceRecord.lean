module

public import SymPlGH.Evaluation.Odd.Record.LegsX.CapReplace
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.FramedListSplitLengths
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# The record compilation with the expanded caps replaced by nested caps

See Section 15.

For a leg map `M : R.LegMapTo R'` with genuine duals and a record compilation over `R` read at every letter whose caps
are caps of letters, the compilation with the expanded caps replaced (`ReadRecordCompilationProgram.capReplaceTo`) has
the expressions `readAll (expandT M.sig t) ; c'`, `c'` the nested caps of the expanded words, a cap system of caps of
letters of `R'` (`ReadRecordCompilationProgram.capReplaceTo_expr`). Its values are those of the compilation
(`LegsX.value_capReplacedRecord`, from the genuine duals), and its token words are printed from those of the
compilation after the leg expansion (`LegsX.capRecordTokensProgram`): the part after the last reader step is the cap
system, and every cap step of it is replaced by the nested cap steps of the word of its letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Record.Bend SymPlGH.Evaluation.Odd.Record.BentFold
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted

namespace LegsX

section ReadEnd

variable {n : ℕ} {S : CouponSignature n}

/-- **The reader steps of a read tree state end its token word.** -/
theorem readEnd_readAll {W : List (Fin n)} (T : Expr S [] W) (hW : W ≠ []) (Q : List ExprToken)
    (hQ : ∀ t ∈ Q, Legs.Safe t) : Legs.readEnd ((readAll T).tokens ++ Q) = (readAll T).tokens.length := by
  obtain ⟨q, hq⟩ : ∃ q, W.length = q + 1 := ⟨W.length - 1, by have := List.length_pos_of_ne_nil hW; omega⟩
  have hqlt : q < W.length := by omega
  have hR : readAllTokens W = (List.range q).flatMap (readStepTokens W) ++
      [(1, (W.take q).map Fin.val), (2, [W[q].val]), (4, []), (1, (W.drop (q + 1)).map Fin.val), (4, []),
        (3, [])] := by
    unfold readAllTokens
    rw [hq, List.range_succ, List.flatMap_append]
    simp [readStepTokens, hqlt]
  have e : (readAll T).tokens ++ Q = (T.tokens ++ (List.range q).flatMap (readStepTokens W)) ++
      [(1, (W.take q).map Fin.val), (2, [W[q].val]), (4, []), (1, (W.drop (q + 1)).map Fin.val), (4, []),
        (3, [])] ++ Q := by
    rw [tokens_readAll, hR]
    simp only [List.append_assoc]
  rw [e, (Legs.readStep_last _ Q _ _ _ hQ).1, tokens_readAll, hR]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem readIdx_ne_of_readAll {W : List (Fin n)} (T : Expr S [] W) (hW : W ≠ []) (Q : List ExprToken)
    (hQ : ∀ t ∈ Q, Legs.Safe t) : (Legs.readIdx ((readAll T).tokens ++ Q)).length ≠ 0 := by
  intro h0
  have hre := readEnd_readAll T hW Q hQ
  have h1 : Legs.readEnd ((readAll T).tokens ++ Q) = 0 := by simp [Legs.readEnd, h0]
  rw [h1, tokens_readAll, List.length_append, Legs.length_readAllTokens] at hre
  have := List.length_pos_of_ne_nil hW
  omega

theorem locTok_safe (wordT : List (List ℕ)) {t : ExprToken} (h : Legs.Safe t) : Legs.Safe (Legs.locTok wordT t) := by
  unfold Legs.locTok Legs.tokMap Legs.Safe at *
  split_ifs <;> simp_all

end ReadEnd

section TokensN

variable (templT : List (List (List ℕ × ℕ × List ℕ)))

/-- The position after the last reader step, or before the last two tokens with no reader. -/
def capStart (toks : List ExprToken) : ℕ :=
  if (Legs.readIdx toks).length = 0 then toks.length - 2 else Legs.readEnd toks

/-- **The token word of the record expression with the caps replaced**, from that of the record expression after the
leg expansion: the part after the last reader step is the cap system followed by a composition, and it is replaced. -/
def capRecordTokensN (toks : List ExprToken) : List ExprToken :=
  toks.take (capStart toks) ++ capTokensN templT (toks.drop (capStart toks))

end TokensN

section Programs

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "TPB" => prodBitEncoding (listBitEncoding natBitEncoding)
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "LRB" => prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)
local notation "IT" => prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

variable (templT : List (List (List ℕ × ℕ × List ℕ)))

/-- A coupon token, as a program. -/
def isCouponProgram : Program ExprToken Bool TKB boolBitEncoding :=
  equal.comp ((projectFirst NB NL).fanout (constant TKB NB 0))

theorem isCouponProgram_run (t : ExprToken) : isCouponProgram.run t = decide (t.1 = 0) := by
  simp [isCouponProgram, Program.comp_run, Program.fanout_run, projectFirst_run, constant_run, equal_run]

/-- The cap step of a template between two words, as a program. -/
def headerProgram : Program ((List ℕ × ℕ × List ℕ) × (List ℕ × List ℕ)) (List ExprToken)
    (prodBitEncoding TPB LRB) TKL := by
  let tp := projectFirst TPB LRB
  let lr := projectSecond TPB LRB
  let l := (projectFirst NL NL).comp lr
  let r := (projectSecond NL NL).comp lr
  let t1 := (projectFirst NL TKB).comp tp
  let tk := (projectFirst NB NL).comp ((projectSecond NL TKB).comp tp)
  let t2 := (projectSecond NB NL).comp ((projectSecond NL TKB).comp tp)
  let tokL := (constant (prodBitEncoding TPB LRB) NB 1).fanout ((appendFramedList NB).comp (l.fanout t1))
  let tokK := (constant (prodBitEncoding TPB LRB) NB 0).fanout ((singletonFramedList NB).comp tk)
  let tokR := (constant (prodBitEncoding TPB LRB) NB 1).fanout ((appendFramedList NB).comp (t2.fanout r))
  let tok4 := constant (prodBitEncoding TPB LRB) TKB (4, [])
  let cons := fun (x : Program ((List ℕ × ℕ × List ℕ) × (List ℕ × List ℕ)) ExprToken (prodBitEncoding TPB LRB) TKB)
    (y : Program ((List ℕ × ℕ × List ℕ) × (List ℕ × List ℕ)) (List ExprToken) (prodBitEncoding TPB LRB) TKL) =>
      (consFramedList TKB).comp (x.fanout y)
  exact cons tokL (cons tokK (cons tok4 (cons tokR (cons tok4 (constant (prodBitEncoding TPB LRB) TKL [])))))

/-- The nested cap steps of a cap step, as a program. -/
def expandChunkProgram : Program (List ExprToken) (List ExprToken) TKL TKL := by
  let tokAt := fun (i : ℕ) => (selectFramedListGetD TKB Legs.dTok).comp
    ((constant TKL NB i).fanout (Program.identity TKL))
  let l := (projectSecond NB NL).comp (tokAt 0)
  let k := (selectFramedListGetD NB 0).comp ((constant TKL NB 0).fanout ((projectSecond NB NL).comp (tokAt 1)))
  let r := (projectSecond NB NL).comp (tokAt 3)
  let T := (selectFramedListGetD (listBitEncoding TPB) []).comp (k.fanout (constant TKL (listBitEncoding
    (listBitEncoding TPB)) templT))
  let attached := (attachRetainedToFramedList TPB LRB).comp (T.fanout (l.fanout r))
  exact (flattenFramedList TKB).comp ((mapFramedList headerProgram).comp attached)

theorem expandChunkProgram_run (ch : List ExprToken) : (expandChunkProgram templT).run ch = expandChunk templT ch := by
  simp (config := { zetaDelta := true }) only [expandChunkProgram, Program.comp_run, Program.fanout_run,
    projectSecond_run, constant_run, selectFramedListGetD_run, Program.identity_run,
    attachRetainedToFramedList_run, mapFramedList_run, flattenFramedList_run, List.map_map]
  unfold expandChunk nestedHeaders
  rw [List.flatMap_def]
  congr 1

/-- **The replaced token word of a cap system**, as a program. -/
def capTokensProgram : Program (List ExprToken) (List ExprToken) TKL TKL := by
  let coupons := filterFramedList isCouponProgram
  let cnt := (lengthFramedList TKB).comp coupons
  let markers := (mapFramedList (constant TKB unitBitEncoding ())).comp coupons
  let lengths := (repeatFramedListByMarkers NB).comp ((constant TKL NL [5]).fanout markers)
  let five := add.comp (cnt.fanout (add.comp (cnt.fanout (add.comp (cnt.fanout (add.comp (cnt.fanout cnt)))))))
  let taken := (takeFramedList TKB).comp (five.fanout (Program.identity TKL))
  let chunks := (splitLengthsFramedList TKB).comp (lengths.fanout taken)
  let heads := (flattenFramedList TKB).comp ((mapFramedList (expandChunkProgram templT)).comp chunks)
  let hmarkers := (mapFramedList (constant TKB unitBitEncoding ())).comp ((filterFramedList isCouponProgram).comp heads)
  let comps := (repeatFramedListByMarkers TKB).comp ((constant TKL TKL [(3, [])]).fanout
    ((consFramedList unitBitEncoding).comp ((constant TKL unitBitEncoding ()).fanout hmarkers)))
  exact (appendFramedList TKB).comp (((appendFramedList TKB).comp (heads.fanout (constant TKL TKL [(1, [])]))).fanout
    comps)

theorem capTokensProgram_run (toks : List ExprToken) : (capTokensProgram templT).run toks = capTokensN templT toks := by
  have hc : isCouponProgram.run = fun t => decide (t.1 = 0) := funext isCouponProgram_run
  have he : (expandChunkProgram templT).run = expandChunk templT := funext (expandChunkProgram_run templT)
  have h5 : ∀ n : ℕ, n + (n + (n + (n + n))) = 5 * n := fun n => by ring
  simp (config := { zetaDelta := true }) only [capTokensProgram, Program.comp_run, Program.fanout_run,
    constant_run, filterFramedList_run, lengthFramedList_run, mapFramedList_run, repeatFramedListByMarkers_run,
    add_run, takeFramedList_run, Program.identity_run, splitLengthsFramedList_run, flattenFramedList_run,
    consFramedList_run, appendFramedList_run, hc, he, h5]
  unfold capTokensN couponTokenCount
  simp [List.flatMap_def, List.replicate_succ', Function.comp_def]

/-- **The token word of the record expression with the caps replaced**, as a program. -/
def capRecordTokensProgram : Program (List ExprToken) (List ExprToken) TKL TKL := by
  let rs := Legs.readIdxProgram
  let len := (lengthFramedList IT).comp rs
  let p := (projectFirst NB TKB).comp ((selectFramedListGetD IT (0, Legs.dTok)).comp
    ((subtract.comp (len.fanout (constant TKL NB 1))).fanout rs))
  let none := equal.comp (len.fanout (constant TKL NB 0))
  let tlen := lengthFramedList TKB
  let b := (selectByBool NB).comp (none.fanout ((subtract.comp (tlen.fanout (constant TKL NB 2))).fanout
    (add.comp (p.fanout (constant TKL NB 5)))))
  let front := (takeFramedList TKB).comp (b.fanout (Program.identity TKL))
  let back := (capTokensProgram templT).comp ((dropVariableFramedList TKB).comp (b.fanout (Program.identity TKL)))
  exact (appendFramedList TKB).comp (front.fanout back)

theorem capRecordTokensProgram_run (toks : List ExprToken) :
    (capRecordTokensProgram templT).run toks = capRecordTokensN templT toks := by
  simp (config := { zetaDelta := true }) only [capRecordTokensProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, constant_run, selectFramedListGetD_run, equal_run, selectByBool_run, lengthFramedList_run,
    subtract_run, add_run, Program.identity_run, takeFramedList_run, dropVariableFramedList_run,
    Legs.readIdxProgram_run, capTokensProgram_run, appendFramedList_run]
  unfold capRecordTokensN capStart Legs.readEnd Legs.lastReadPos
  by_cases h : (Legs.readIdx toks).length = 0
  · simp [h]
  · simp [h, List.getD_eq_getElem?_getD]

end Programs

section Compile

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} (M : R.LegMapTo R')
  (hword : ∀ a, M.word (R.dual a) = R'.revDual (M.word a))

open Classical in
/-- The cap replacement of a cap system, when there is one. -/
def capRepl {u : List (Fin R.letters)} (c : Expr R.signature u []) : Expr R'.signature (flatWord M.word u) [] :=
  if h : ∃ c', CapReplace M hword c c' then Classical.choose h else expandT M.sig c

theorem capReplace_capRepl {u : List (Fin R.letters)} {c : Expr R.signature u []}
    (h : ∃ c', CapReplace M hword c c') : CapReplace M hword c (capRepl M hword c) := by
  have e : capRepl M hword c = Classical.choose h := dite_eq_left h
  rw [e]
  exact Classical.choose_spec h

theorem isCapSystem_of_capReplace : ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []}
    {c' : Expr R'.signature (flatWord M.word u) []}, CapReplace M hword c c' → IsCapSystem c := by
  intro u c c' h
  induction h with
  | done => exact IsCapSystem.done
  | step k hk _ _ _ _ ih => exact IsCapSystem.cap k hk _ ih

theorem tokens_capReplace_nil : ∀ {u : List (Fin R.letters)} {c : Expr R.signature u []}
    {c' : Expr R'.signature (flatWord M.word u) []}, CapReplace M hword c c' → u = [] →
      c.tokens = [(1, [])] ∧ c'.tokens = [(1, [])] := by
  intro u c c' h
  cases h with
  | done => intro _; exact ⟨rfl, rfl⟩
  | step k hk a ha hmat _ =>
    intro hu
    have := congrArg List.length hu
    simp [ha] at this

/-- **The record expression with the caps replaced** (for Lemma 15.23): `A ; c` goes to `readAll (A') ; c'`,
`A'` the leg expansion of `A` and `c'` the cap replacement of `c`. -/
def capReplacedRecord : Expr R.signature [] [] → Expr R'.signature [] []
  | .comp A c => .comp (readAll (expandT M.sig A)) (capRepl M hword c)
  | e => expandT M.sig e

theorem capReplacedRecord_comp {w : List (Fin R.letters)} (A : Expr R.signature [] w) (c : Expr R.signature w []) :
    capReplacedRecord M hword (.comp A c) = .comp (readAll (expandT M.sig A)) (capRepl M hword c) := rfl

/-- **The record expression with the caps replaced has the value of the record expression**
(Lemmas 15.17 and 15.18). -/
theorem value_capReplacedRecord (hgen : GenuineDual M hword) {w : List (Fin R.letters)} (t : Expr R.signature [] w)
    (c : Expr R.signature w []) (hc : ∃ c', CapReplace M hword c c') :
    Expr.value R'.letterDim R'.signatureMat (capReplacedRecord M hword (Expr.comp (readAll t) c)) () () =
      Expr.value R.letterDim R.signatureMat (Expr.comp (readAll t) c) () () := by
  have h1 : Expr.value R'.letterDim R'.signatureMat (expandT M.sig (readAll t)) =
      wordIso R'.letterDim R.letterDim M.word M.iso w * Expr.value R.letterDim R.signatureMat (readAll t) := by
    rw [← value_expandT M.word M.iso M.sig R.conj M.isometric R.signatureMat R'.signatureMat M.coupon_eq (readAll t)]
    exact (Matrix.mul_one _).symm
  have h2 : Expr.value R'.letterDim R'.signatureMat (readAll (expandT M.sig (readAll t))) =
      wordIso R'.letterDim R.letterDim M.word M.iso w * Expr.value R.letterDim R.signatureMat (readAll t) :=
    (value_readAll R'.letterDim R'.signatureMat (expandT M.sig (readAll t))).trans h1
  rw [capReplacedRecord_comp]
  show (Expr.value R'.letterDim R'.signatureMat (capRepl M hword c) *
      Expr.value R'.letterDim R'.signatureMat (readAll (expandT M.sig (readAll t)))) () () =
    (Expr.value R.letterDim R.signatureMat c * Expr.value R.letterDim R.signatureMat (readAll t)) () ()
  rw [h2, ← Matrix.mul_assoc, value_capReplace M hword hgen (capReplace_capRepl M hword hc)]

theorem safe_expandT_readAll_nil (wordT : List (List ℕ)) (htab : WordTable (word := M.word) wordT)
    {t : Expr R.signature [] []} (ht : IsFlatTreeState t) :
    ∀ x ∈ (readAll (expandT M.sig (readAll t))).tokens, Legs.Safe x := by
  have hd0 : Legs.Safe Legs.dTok := by simp [Legs.Safe, Legs.dTok]
  have hs : ∀ x ∈ (readAll t).tokens, Legs.Safe x := by
    intro x hx
    rw [tokens_readAll] at hx
    simp only [readAllTokens, List.length_nil, List.range_zero, List.flatMap_nil, List.append_nil] at hx
    exact Legs.flat_nil_safe ht rfl x hx
  obtain ⟨e, -, -⟩ := ptc_flat wordT M.sig htab M.emb_val M.word_ne_nil (readAll_flat ht) hd0 hd0
  obtain ⟨e2, -, -⟩ := Legs.ptc_local wordT _ _ _ hd0 hd0 hs
  intro x hx
  have h : (readAll (expandT M.sig (readAll t))).tokens = (expandT M.sig (readAll t)).tokens :=
    (tokens_readAll (expandT M.sig (readAll t))).trans (List.append_nil _)
  rw [h, ← e, e2] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact locTok_safe wordT (hs y hy)

/-- **The printed token word of the record expression with the caps replaced.** -/
theorem capRecordTokensN_eq (wordT : List (List ℕ)) (htab : WordTable (word := M.word) wordT)
    (templT : List (List (List ℕ × ℕ × List ℕ)))
    (htempl : ∀ (k : Fin R.signature.coupons) (a : Fin R.letters), R.signature.input k = [R.dual a, a] →
      templT.getD k.val [] = R'.nestedTemplates (M.word a))
    {w : List (Fin R.letters)} (t : Expr R.signature [] w) (ht : IsFlatTreeState t) (c : Expr R.signature w [])
    (hc : ∃ c', CapReplace M hword c c') :
    capRecordTokensN templT (expandedRecord M (Expr.comp (readAll t) c)).tokens =
      (capReplacedRecord M hword (Expr.comp (readAll t) c)).tokens := by
  have hcr := capReplace_capRepl M hword hc
  obtain ⟨hs, h1, h2⟩ := tokens_capReplace M wordT templT hword htab htempl hcr
  have hcs : IsCapSystem c := isCapSystem_of_capReplace M hword hcr
  have hexpc : (expandT M.sig c).tokens = c.tokens.map (Legs.locTok wordT) :=
    tokens_expandT_noRead wordT M.sig htab M.emb_val c (Legs.noRead_capSystem hcs)
  have hQ : ∀ x ∈ (expandT M.sig c).tokens ++ [(3, [])], Legs.Safe x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [hexpc] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact locTok_safe wordT (Legs.noRead_safe (Legs.noRead_capSystem hcs) y hy)
    · simp at hx
      subst hx
      simp [Legs.Safe]
  have hexp : (expandedRecord M (Expr.comp (readAll t) c)).tokens =
      (readAll (expandT M.sig (readAll t))).tokens ++ ((expandT M.sig c).tokens ++ [(3, [])]) := by
    rw [expandedRecord_comp]
    simp only [Expr.tokens, List.append_assoc]
    rfl
  have hres : (capReplacedRecord M hword (Expr.comp (readAll t) c)).tokens =
      (readAll (expandT M.sig (readAll t))).tokens ++ ((capRepl M hword c).tokens ++ [(3, [])]) := by
    rw [capReplacedRecord_comp]
    simp only [Expr.tokens, List.append_assoc]
  have hcap : capTokensN templT ((expandT M.sig c).tokens ++ [(3, [])]) =
      (capRepl M hword c).tokens ++ [(3, [])] := by
    have hB : (expandT M.sig c).tokens ++ [(3, [])] =
        (hs.map fun h => (Legs.flatN wordT h.1, h.2.1, Legs.flatN wordT h.2.2)).flatMap
          (fun h => capHeader h.1 h.2.1 h.2.2) ++ [(1, [])] ++
          List.replicate ((hs.map fun h => (Legs.flatN wordT h.1, h.2.1, Legs.flatN wordT h.2.2)).length + 1)
            (3, []) := by
      have hfn : Legs.flatN wordT [] = [] := rfl
      rw [hexpc, h1]
      simp [List.map_flatMap, List.flatMap_map, capHeader, Legs.locTok, Legs.tokMap, Legs.dTok,
        List.replicate_succ', List.map_replicate, hfn]
    rw [hB, capTokensN_capHeaders, h2]
    simp [List.flatMap_map, List.map_map, Function.comp_def, List.replicate_succ']
  rw [hexp, hres]
  by_cases hw : w = []
  · subst hw
    obtain ⟨hc1, hc2⟩ := tokens_capReplace_nil M hword hcr rfl
    have hcB : (expandT M.sig c).tokens ++ [(3, [])] = [(1, []), (3, [])] := by
      rw [hexpc, hc1]
      rfl
    have hsafe : ∀ x ∈ (readAll (expandT M.sig (readAll t))).tokens ++ [(1, []), (3, [])], Legs.Safe x := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact safe_expandT_readAll_nil M wordT htab ht x hx
      · simp at hx
        rcases hx with rfl | rfl <;> simp [Legs.Safe]
    have h0 : (Legs.readIdx ((readAll (expandT M.sig (readAll t))).tokens ++ [(1, []), (3, [])])).length = 0 := by
      rw [Legs.readIdx_eq, Legs.readIdxFrom_safe _ _ hsafe]
      rfl
    have hlen : ((readAll (expandT M.sig (readAll t))).tokens ++ [(1, []), (3, [])]).length - 2 =
        (readAll (expandT M.sig (readAll t))).tokens.length := by
      simp
    rw [hcB, hc2]
    unfold capRecordTokensN capStart
    simp only [h0, ↓reduceIte, hlen, List.take_left, List.drop_left]
    rfl
  · have hW : flatWord M.word w ≠ [] := by
      obtain ⟨a, w', rfl⟩ := List.exists_cons_of_ne_nil hw
      simp [flatWord_cons, M.word_ne_nil a]
    have hre := readEnd_readAll (expandT M.sig (readAll t)) hW _ hQ
    have hnz := readIdx_ne_of_readAll (expandT M.sig (readAll t)) hW _ hQ
    unfold capRecordTokensN capStart
    simp only [hnz, ↓reduceIte]
    rw [hre, List.take_left, List.drop_left, hcap]

theorem readShape_capReplacedRecord {w : List (Fin R.letters)} (t : Expr R.signature [] w)
    (ht : IsFlatTreeState t) (c : Expr R.signature w []) (hc : ∃ c', CapReplace M hword c c') :
    ReadRecordShape (capReplacedRecord M hword (Expr.comp (readAll t) c)) := by
  rw [capReplacedRecord_comp]
  exact ⟨_, _, _, rfl, expandT_flat M.sig M.word_ne_nil (readAll_flat ht),
    (RecordDatum.capsUse_of_capsWith (capsWith_capReplace M hword (capReplace_capRepl M hword hc))).is_cap_system⟩

end Compile

end LegsX

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A letter cap is the cap of its letter**: its input word is `[a^v, a]` and its matrix is the cap of `a`. -/
theorem isLetterCap_cap (k : Fin R.signature.coupons) (hk : R.IsLetterCap k) :
    ∃ a, ∃ _ : R.signature.input k = [R.dual a, a], HEq (R.signatureMat k) (R.cap a) :=
  ⟨R.capLetterOf k hk, signature_cap_input k (not_lt_coupons_of_isLetterCap hk) (not_lt_cups_of_isLetterCap hk),
    R.signatureMat_heq_cap k (not_lt_coupons_of_isLetterCap hk) (not_lt_cups_of_isLetterCap hk)⟩

/-- **The letter caps are natural** (for Lemma 15.23): a letter cap is the cap coupon of its letter. -/
theorem naturalCoupon_of_isLetterCap (laws : R.Laws) (k : Fin R.signature.coupons) (hk : R.IsLetterCap k) :
    R.NaturalCoupon laws k := by
  have e : k = SymPlGH.Record.Direct.datumCap R (R.capLetterOf k hk) := by
    apply Fin.ext
    show k.val = R.coupons + R.letters + (k.val - R.coupons - R.letters)
    unfold IsLetterCap at hk
    omega
  rw [e]
  exact SymPlGH.Record.Direct.naturalCoupon_datumCap laws _

end RecordDatum

namespace LegsX

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} (M : R.LegMapTo R')

/-- The templates of the nested caps of the expanded words: at a coupon of the signature of `R` with input `[b, a]`,
those of the word of `a`. -/
def capTemplates : List (List (List ℕ × ℕ × List ℕ)) :=
  List.ofFn fun k : Fin R.signature.coupons => match R.signature.input k with
    | [_, a] => R'.nestedTemplates (M.word a)
    | _ => []

/-- **The cap templates at a cap of a letter** are the templates of the nested caps of its word. -/
theorem capTemplates_spec (k : Fin R.signature.coupons) (a : Fin R.letters)
    (ha : R.signature.input k = [R.dual a, a]) : (capTemplates M).getD k.val [] = R'.nestedTemplates (M.word a) := by
  have hk : k.val < R.signature.coupons := k.2
  simp only [capTemplates, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk, dite_true, Option.getD_some, Fin.eta]
  rw [ha]

end LegsX

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  {L : ExactFieldPresentation} {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R R' : RecordDatum L} {root : L.K}

/-- A read record compilation whose caps satisfy `P'`, with the tree states read at every letter without grows. -/
theorem ReadRecordCompilationProgram.readShape_capsUse (C : ReadRecordCompilationProgram (period := period) ι R root)
    {P' : Fin R.signature.coupons → Prop}
    (hC : ∀ x, ∃ (w : List (Fin R.letters)) (t : Expr R.signature [] w) (c : Expr R.signature w []),
      C.expr x = Expr.comp (readAll t) c ∧ R.CapsUse P' c) (x : OddContext D period ι) :
    ∃ (w : List (Fin R.letters)) (t : Expr R.signature [] w) (c : Expr R.signature w []),
      C.expr x = Expr.comp (readAll t) c ∧ IsFlatTreeState t ∧ R.CapsUse P' c := by
  obtain ⟨w, t, c, he, ht, -⟩ := C.readShape x
  obtain ⟨w₂, t₂, c₂, he₂, hc₂⟩ := hC x
  rw [he] at he₂
  simp only [Expr.comp.injEq] at he₂
  obtain ⟨rfl, -, hg⟩ := he₂
  obtain rfl := eq_of_heq hg
  exact ⟨w, t, c, he, ht, hc₂⟩

/-- **The compilation with the expanded caps replaced by the nested caps of the expanded words** (for Lemma 15.23). -/
def ReadRecordCompilationProgram.capReplaceTo (C : ReadRecordCompilationProgram (period := period) ι R root)
    (M : R.LegMapTo R') (hword : ∀ a, M.word (R.dual a) = R'.revDual (M.word a)) (hgen : LegsX.GenuineDual M hword)
    (wordT : List (List ℕ)) (htab : LegsX.WordTable (word := M.word) wordT)
    (templT : List (List (List ℕ × ℕ × List ℕ)))
    (htempl : ∀ (k : Fin R.signature.coupons) (a : Fin R.letters), R.signature.input k = [R.dual a, a] →
      templT.getD k.val [] = R'.nestedTemplates (M.word a))
    {P' : Fin R.signature.coupons → Prop}
    (hP : ∀ k, P' k → ∃ a, ∃ _ : R.signature.input k = [R.dual a, a], HEq (R.signatureMat k) (R.cap a))
    (hC : ∀ x, ∃ (w : List (Fin R.letters)) (t : Expr R.signature [] w) (c : Expr R.signature w []),
      C.expr x = Expr.comp (readAll t) c ∧ R.CapsUse P' c) :
    ReadRecordCompilationProgram (period := period) ι R' root where
  expr x := LegsX.capReplacedRecord M hword (C.expr x)
  value_eq x := by
    obtain ⟨w, t, c, he, -, hc⟩ := C.readShape_capsUse hC x
    rw [C.value_eq x, he, LegsX.value_capReplacedRecord M hword hgen t c (LegsX.exists_capReplace M hword hP hc)]
  exprProgram := (LegsX.capRecordTokensProgram templT).comp ((Legs.expandRecordTokensProgram wordT).comp C.exprProgram)
  exprProgram_eq x := by
    obtain ⟨w, t, c, he, ht, hc⟩ := C.readShape_capsUse hC x
    show (LegsX.capRecordTokensProgram templT).run ((Legs.expandRecordTokensProgram wordT).run
      (C.exprProgram.run x)) = _
    rw [C.exprProgram_eq, Legs.expandRecordTokensProgram_run, LegsX.capRecordTokensProgram_run,
      LegsX.expandRecordTokensN_eq M wordT htab (C.readShape x), he,
      LegsX.capRecordTokensN_eq M hword wordT htab templT htempl t ht c (LegsX.exists_capReplace M hword hP hc)]
  shape x := by
    obtain ⟨w, t, c, he, ht, hc⟩ := C.readShape_capsUse hC x
    show FlatRecordShape (LegsX.capReplacedRecord M hword (C.expr x))
    rw [he]
    exact (LegsX.readShape_capReplacedRecord M hword t ht c (LegsX.exists_capReplace M hword hP hc)).flat
  readShape x := by
    obtain ⟨w, t, c, he, ht, hc⟩ := C.readShape_capsUse hC x
    show ReadRecordShape (LegsX.capReplacedRecord M hword (C.expr x))
    rw [he]
    exact LegsX.readShape_capReplacedRecord M hword t ht c (LegsX.exists_capReplace M hword hP hc)

/-- **The expressions of the compilation with the caps replaced** (the shape used for the cap tests): a read tree state
expanded along `M`, followed by a cap system of caps of letters of `R'`. -/
theorem ReadRecordCompilationProgram.capReplaceTo_expr (C : ReadRecordCompilationProgram (period := period) ι R root)
    (M : R.LegMapTo R') (hword : ∀ a, M.word (R.dual a) = R'.revDual (M.word a)) (hgen : LegsX.GenuineDual M hword)
    (wordT : List (List ℕ)) (htab : LegsX.WordTable (word := M.word) wordT)
    (templT : List (List (List ℕ × ℕ × List ℕ)))
    (htempl : ∀ (k : Fin R.signature.coupons) (a : Fin R.letters), R.signature.input k = [R.dual a, a] →
      templT.getD k.val [] = R'.nestedTemplates (M.word a))
    {P' : Fin R.signature.coupons → Prop}
    (hP : ∀ k, P' k → ∃ a, ∃ _ : R.signature.input k = [R.dual a, a], HEq (R.signatureMat k) (R.cap a))
    (hC : ∀ x, ∃ (w : List (Fin R.letters)) (t : Expr R.signature [] w) (c : Expr R.signature w []),
      C.expr x = Expr.comp (readAll t) c ∧ R.CapsUse P' c) (x : OddContext D period ι) :
    ∃ (w : List (Fin R.letters)) (t : Expr R.signature [] w) (c : Expr R'.signature (LegsX.flatWord M.word w) []),
      (C.capReplaceTo M hword hgen wordT htab templT htempl hP hC).expr x =
        Expr.comp (readAll (LegsX.expandT M.sig t)) c ∧ R'.CapsUse R'.IsLetterCap c := by
  obtain ⟨w, t, c, he, -, hc⟩ := C.readShape_capsUse hC x
  refine ⟨w, readAll t, LegsX.capRepl M hword c, ?_, RecordDatum.capsUse_of_capsWith
    (LegsX.capsWith_capReplace M hword (LegsX.capReplace_capRepl M hword (LegsX.exists_capReplace M hword hP hc)))⟩
  show LegsX.capReplacedRecord M hword (C.expr x) = _
  rw [he, LegsX.capReplacedRecord_comp]

/-- **The compilation with its letter caps replaced** (for Lemma 15.23): a compilation over `R`
whose caps are letter caps, with every cap replaced by the nested caps of the expanded word of its letter along a leg
map with genuine duals. -/
def ReadRecordCompilationProgram.capReplaceLetterCaps
    (C : ReadRecordCompilationProgram (period := period) ι R root) (M : R.LegMapTo R')
    (hword : ∀ a, M.word (R.dual a) = R'.revDual (M.word a)) (hgen : LegsX.GenuineDual M hword)
    (wordT : List (List ℕ)) (htab : LegsX.WordTable (word := M.word) wordT)
    (hC : ∀ x, ∃ (w : List (Fin R.letters)) (t : Expr R.signature [] w) (c : Expr R.signature w []),
      C.expr x = Expr.comp (readAll t) c ∧ R.CapsUse R.IsLetterCap c) :
    ReadRecordCompilationProgram (period := period) ι R' root :=
  C.capReplaceTo M hword hgen wordT htab (LegsX.capTemplates M) (LegsX.capTemplates_spec M)
    RecordDatum.isLetterCap_cap hC

/-- **The expressions of the compilation with its letter caps replaced**: a read tree state expanded along `M`,
followed by a cap system of letter caps of `R'`. -/
theorem ReadRecordCompilationProgram.capReplaceLetterCaps_expr
    (C : ReadRecordCompilationProgram (period := period) ι R root) (M : R.LegMapTo R')
    (hword : ∀ a, M.word (R.dual a) = R'.revDual (M.word a)) (hgen : LegsX.GenuineDual M hword)
    (wordT : List (List ℕ)) (htab : LegsX.WordTable (word := M.word) wordT)
    (hC : ∀ x, ∃ (w : List (Fin R.letters)) (t : Expr R.signature [] w) (c : Expr R.signature w []),
      C.expr x = Expr.comp (readAll t) c ∧ R.CapsUse R.IsLetterCap c) (x : OddContext D period ι) :
    ∃ (w : List (Fin R.letters)) (t : Expr R.signature [] w) (c : Expr R'.signature (LegsX.flatWord M.word w) []),
      (C.capReplaceLetterCaps M hword hgen wordT htab hC).expr x =
        Expr.comp (readAll (LegsX.expandT M.sig t)) c ∧ R'.CapsUse R'.IsLetterCap c :=
  C.capReplaceTo_expr M hword hgen wordT htab _ _ _ hC x

/-- **The caps of the compilation with its letter caps replaced are natural** (for Lemma 15.23): they are letter
caps of `R'`. -/
theorem ReadRecordCompilationProgram.capReplaceLetterCaps_natural
    (C : ReadRecordCompilationProgram (period := period) ι R root) (M : R.LegMapTo R')
    (hword : ∀ a, M.word (R.dual a) = R'.revDual (M.word a)) (hgen : LegsX.GenuineDual M hword)
    (wordT : List (List ℕ)) (htab : LegsX.WordTable (word := M.word) wordT)
    (hC : ∀ x, ∃ (w : List (Fin R.letters)) (t : Expr R.signature [] w) (c : Expr R.signature w []),
      C.expr x = Expr.comp (readAll t) c ∧ R.CapsUse R.IsLetterCap c) (laws' : R'.Laws) (x : OddContext D period ι) :
    ∃ (w : List (Fin R'.letters)) (t : Expr R'.signature [] w) (c : Expr R'.signature w []),
      (C.capReplaceLetterCaps M hword hgen wordT htab hC).expr x = Expr.comp (readAll t) c ∧
        R'.CapsUse (R'.NaturalCoupon laws') c := by
  obtain ⟨w, t, c, he, hc⟩ := C.capReplaceLetterCaps_expr M hword hgen wordT htab hC x
  exact ⟨_, _, c, he, hc.mono (RecordDatum.naturalCoupon_of_isLetterCap laws')⟩

end SymPlGH.Evaluation.Odd.Record
