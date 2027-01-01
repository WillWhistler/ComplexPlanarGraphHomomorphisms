module

public import SymPlGH.Evaluation.Odd.Record.LegsX.Tokens
public import SymPlGH.Evaluation.Odd.Record.Legs.RecordProgram

/-!
# Compile, then expand the legs into another datum

See Section 15.

A leg expansion of the letters of a record datum `R` into words of letters of a record datum `R'`
(`RecordDatum.LegMapTo`): an isometric map of every letter into its word, and the coupons of the signature of `R`
sent to coupons of `R'` whose matrices are `iso_out ∘ k ∘ iso_in^*`. A record expression `A ; c` over `R` goes to
`readAll (A') ; c'` over `R'` (`LegsX.expandedRecord`), with the same value, the same shape and a token word printed
by `Legs.expandRecordTokensProgram`. A record compilation read at every letter over `R` therefore gives one over `R'`
(`ReadRecordCompilationProgram.expandTo`). In the application `R'` is the datum with the rotations of the fused
leg-expanded datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Record.Bend SymPlGH.Evaluation.Odd.Record.BentFold
open SymPlGH.Evaluation.Odd.Record.LegsX
open SymPlGH.Evaluation.Odd.Record.Legs (dTok flatN ptc ptN ptN_eq ptc_append length_ptc Safe locTok tokMap ptc_local
  noRead_safe noRead_capSystem readLayerOf readIdx_eq readIdxFrom_safe readEnd readWordN readStep_last
  length_readAllTokens flat_nil_safe expandRecordTokensN expandRecordTokensProgram expandRecordTokensProgram_run)
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted

namespace RecordDatum

variable {L : ExactFieldPresentation}

/-- **A leg expansion of the letters of `R` into words of letters of `R'`, carrying the coupons** (Lemma 15.17). -/
structure LegMapTo (R R' : RecordDatum L) where
  /-- The word of letters of `R'` replacing a letter of `R`. -/
  word : Fin R.letters → List (Fin R'.letters)
  /-- The map of a letter into its word. -/
  iso : ∀ a, Matrix (WordIdx R'.letterDim (word a)) (Fin (R.letterDim a)) L.K
  /-- The coupons of the signature of `R` as coupons of `R'` on the expanded words. -/
  sig : LegsX.ExpandSig R.signature R'.signature word
  /-- The maps of the letters are isometries. -/
  isometric : ∀ a, (iso a)ᵀ.map R.conj * iso a = 1
  /-- The coupon of `R'` at the image of `k` is `iso_out ∘ k ∘ iso_in^*`. -/
  coupon_eq : ∀ k y x, R'.signatureMat (sig.emb k) y x =
    (LegsX.wordIso R'.letterDim R.letterDim word iso (R.signature.output k) * R.signatureMat k *
        (LegsX.wordIso R'.letterDim R.letterDim word iso (R.signature.input k))ᵀ.map R.conj)
      (cast (congrArg (WordIdx R'.letterDim) (sig.emb_output k)) y)
      (cast (congrArg (WordIdx R'.letterDim) (sig.emb_input k)) x)
  /-- The coupons keep their numbers. -/
  emb_val : ∀ k, (sig.emb k).val = k.val
  /-- No word is empty. -/
  word_ne_nil : ∀ a, word a ≠ []

end RecordDatum

namespace LegsX

variable {L : ExactFieldPresentation} {R R' : RecordDatum L}

/-- **The record expression after the leg expansion into `R'`**: `A ; c` goes to `readAll (A') ; c'`. -/
def expandedRecord (M : R.LegMapTo R') : Expr R.signature [] [] → Expr R'.signature [] []
  | .comp A c => .comp (readAll (expandT M.sig A)) (expandT M.sig c)
  | e => expandT M.sig e

theorem expandedRecord_comp (M : R.LegMapTo R') {w : List (Fin R.letters)} (A : Expr R.signature [] w)
    (c : Expr R.signature w []) :
    expandedRecord M (.comp A c) = .comp (readAll (expandT M.sig A)) (expandT M.sig c) := rfl

theorem readLayerOf_closed' {n : ℕ} {S : CouponSignature n} {v : List (Fin n)} (c : Expr S v []) :
    readLayerOf c = none := by
  cases h : readLayerOf c with
  | none => rfl
  | some L => exact absurd L.hw (by simp)

theorem expandT_comp_of_none {n m : ℕ} {S : CouponSignature n} {S' : CouponSignature m}
    {word : Fin n → List (Fin m)} (B : ExpandSig S S' word) {u v w : List (Fin n)} (f : Expr S u v)
    (g : Expr S v w) (hg : readLayerOf g = none) : expandT B (.comp f g) = .comp (expandT B f) (expandT B g) := by
  rw [expandT, hg]

/-- **The record expression after the leg expansion has the value of the record expression** (for Lemma 15.17). -/
theorem value_expandedRecord (M : R.LegMapTo R') {e : Expr R.signature [] []} (he : ReadRecordShape e) :
    Expr.value R'.letterDim R'.signatureMat (expandedRecord M e) () () =
      Expr.value R.letterDim R.signatureMat e () () := by
  have key : Expr.value R'.letterDim R'.signatureMat (expandT M.sig e) () () =
      Expr.value R.letterDim R.signatureMat e () () := by
    have h := congrFun (congrFun (value_expandT M.word M.iso M.sig R.conj M.isometric R.signatureMat
      R'.signatureMat M.coupon_eq e) ()) ()
    have e1 : (Expr.value R'.letterDim R'.signatureMat (expandT M.sig e) *
        wordIso R'.letterDim R.letterDim M.word M.iso []) () () =
        Expr.value R'.letterDim R'.signatureMat (expandT M.sig e) () () := by
      show ∑ x : Unit, _ * (1 : Matrix Unit Unit L.K) x () = _
      rw [Fintype.sum_unique, Matrix.one_apply_eq, mul_one]
    have e2 : (wordIso R'.letterDim R.letterDim M.word M.iso [] * Expr.value R.letterDim R.signatureMat e) () () =
        Expr.value R.letterDim R.signatureMat e () () := by
      show ∑ x : Unit, (1 : Matrix Unit Unit L.K) () x * _ = _
      rw [Fintype.sum_unique, Matrix.one_apply_eq, one_mul]
    rw [← e1, h, e2]
  obtain ⟨w, t, c, rfl, -, -⟩ := he
  rw [← key, expandedRecord_comp, expandT_comp_of_none _ _ _ (readLayerOf_closed' c)]
  change (Expr.value R'.letterDim R'.signatureMat (expandT M.sig c) *
      Expr.value R'.letterDim R'.signatureMat (readAll (expandT M.sig (readAll t)))) () () =
    (Expr.value R'.letterDim R'.signatureMat (expandT M.sig c) *
      Expr.value R'.letterDim R'.signatureMat (expandT M.sig (readAll t))) () ()
  erw [value_readAll]
  rfl

/-- **The record expression after the leg expansion keeps the shape** of Lemma 15.18. -/
theorem readRecordShape_expandedRecord (M : R.LegMapTo R') {e : Expr R.signature [] []}
    (he : ReadRecordShape e) : ReadRecordShape (expandedRecord M e) := by
  obtain ⟨w, t, c, rfl, ht, hc⟩ := he
  exact ⟨_, _, _, rfl, expandT_flat M.sig M.word_ne_nil (readAll_flat ht), expandT_capSystem M.sig hc⟩

/-- **The token word of the record expression after the leg expansion** (for Lemma 15.17). -/
theorem expandRecordTokensN_eq (M : R.LegMapTo R') (wordT : List (List ℕ))
    (htab : WordTable (word := M.word) wordT) {e : Expr R.signature [] []} (he : ReadRecordShape e) :
    expandRecordTokensN wordT e.tokens = (expandedRecord M e).tokens := by
  obtain ⟨w, t, c, rfl, ht, hc⟩ := he
  have hemb := M.emb_val
  have hd0 : Safe dTok := by simp [Safe, dTok]
  obtain ⟨eA, sA, lA⟩ := ptc_flat wordT M.sig htab hemb M.word_ne_nil (readAll_flat ht) hd0 hd0
  have hcs := noRead_capSystem hc
  have hQ : ∀ x ∈ c.tokens ++ [(3, [])], Safe x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact noRead_safe hcs x hx
    · simp at hx; subst hx; simp [Safe]
  obtain ⟨eQ, -, -⟩ := ptc_local wordT _ _ _ sA lA hQ
  have hPT : ptN wordT (Expr.comp (readAll t) c).tokens =
      (expandT M.sig (readAll t)).tokens ++ (c.tokens ++ [(3, [])]).map (locTok wordT) := by
    rw [ptN_eq]
    show ptc wordT dTok dTok ((readAll t).tokens ++ c.tokens ++ [(3, [])]) = _
    rw [List.append_assoc, ptc_append, eA, eQ]
  have hE : (expandedRecord M (Expr.comp (readAll t) c)).tokens =
      (expandT M.sig (readAll t)).tokens ++ readAllTokens (flatWord M.word w) ++
        (c.tokens ++ [(3, [])]).map (locTok wordT) := by
    rw [expandedRecord_comp]
    show (readAll (expandT M.sig (readAll t))).tokens ++ (expandT M.sig c).tokens ++ [(3, [])] = _
    erw [tokens_readAll, tokens_expandT_noRead wordT _ htab hemb c hcs]
    simp [locTok, tokMap]
  have hlen : (expandT M.sig (readAll t)).tokens.length = (readAll t).tokens.length := by
    rw [← eA, length_ptc]
  have htokA : (readAll t).tokens = t.tokens ++ readAllTokens w := tokens_readAll t
  unfold expandRecordTokensN
  rw [hPT, hE]
  by_cases hw : w = []
  · subst hw
    have hsafe : ∀ x ∈ (Expr.comp (readAll t) c).tokens, Safe x := by
      intro x hx
      change x ∈ (readAll t).tokens ++ c.tokens ++ [(3, [])] at hx
      rw [htokA, List.append_assoc] at hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact flat_nil_safe ht rfl x hx
        · simp [readAllTokens] at hx
      · exact hQ x hx
    have h0 : (Legs.readIdx (Expr.comp (readAll t) c).tokens).length = 0 := by
      rw [readIdx_eq, readIdxFrom_safe _ _ hsafe]; rfl
    simp only [readEnd, readWordN, h0, ite_true, List.take_zero, List.drop_zero, List.nil_append]
    simp [flatN, readAllTokensN, readAllTokens]
  · obtain ⟨q, hq⟩ : ∃ q, w.length = q + 1 := ⟨w.length - 1, by
      have := List.length_pos_of_ne_nil hw; omega⟩
    have hqlt : q < w.length := by omega
    have hR : readAllTokens w = (List.range q).flatMap (readStepTokens w) ++
        [(1, (w.take q).map Fin.val), (2, [w[q].val]), (4, []), (1, (w.drop (q + 1)).map Fin.val), (4, []),
          (3, [])] := by
      unfold readAllTokens
      rw [hq, List.range_succ, List.flatMap_append]
      simp [readStepTokens, hqlt]
    have hT : (Expr.comp (readAll t) c).tokens =
        (t.tokens ++ (List.range q).flatMap (readStepTokens w)) ++
          [(1, (w.take q).map Fin.val), (2, [w[q].val]), (4, []), (1, (w.drop (q + 1)).map Fin.val), (4, []),
            (3, [])] ++ (c.tokens ++ [(3, [])]) := by
      change (readAll t).tokens ++ c.tokens ++ [(3, [])] = _
      rw [htokA, hR]
      simp only [List.append_assoc]
    obtain ⟨hend, hword'⟩ := readStep_last (t.tokens ++ (List.range q).flatMap (readStepTokens w))
      (c.tokens ++ [(3, [])]) ((w.take q).map Fin.val) ((w.drop (q + 1)).map Fin.val) (w[q].val) hQ
    rw [hT, hend, hword']
    have hb : (t.tokens ++ (List.range q).flatMap (readStepTokens w)).length + 6 =
        (expandT M.sig (readAll t)).tokens.length := by
      have h6 := congrArg List.length hR
      rw [length_readAllTokens, List.length_append] at h6
      simp only [List.length_cons, List.length_nil] at h6
      rw [hlen, htokA, List.length_append, List.length_append, length_readAllTokens]
      omega
    have hw' : (w.take q).map Fin.val ++ [w[q].val] ++ (w.drop (q + 1)).map Fin.val = w.map Fin.val := by
      rw [← List.map_singleton (f := Fin.val), ← List.map_append, ← List.map_append]
      congr 1
      rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ, List.take_append_drop]
    rw [hb, List.take_left' rfl, List.drop_left' rfl, hw', flatN_map wordT htab, readAllTokensN_map]

end LegsX

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  {L : ExactFieldPresentation} {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R R' : RecordDatum L} {root : L.K}

/-- **Compile, then expand the legs into `R'`** (for Lemma 15.17). -/
def ReadRecordCompilationProgram.expandTo (C : ReadRecordCompilationProgram (period := period) ι R root)
    (M : R.LegMapTo R') (wordT : List (List ℕ)) (htab : WordTable (word := M.word) wordT) :
    ReadRecordCompilationProgram (period := period) ι R' root where
  expr x := LegsX.expandedRecord M (C.expr x)
  value_eq x := by
    rw [C.value_eq x]
    congr 1
    exact (LegsX.value_expandedRecord M (C.readShape x)).symm
  exprProgram := (expandRecordTokensProgram wordT).comp C.exprProgram
  exprProgram_eq x := by
    show (expandRecordTokensProgram wordT).run (C.exprProgram.run x) = _
    rw [C.exprProgram_eq, expandRecordTokensProgram_run]
    exact LegsX.expandRecordTokensN_eq M wordT htab (C.readShape x)
  shape x := (LegsX.readRecordShape_expandedRecord M (C.readShape x)).flat
  readShape x := LegsX.readRecordShape_expandedRecord M (C.readShape x)

end SymPlGH.Evaluation.Odd.Record
