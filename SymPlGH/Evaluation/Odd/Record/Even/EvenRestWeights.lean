module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestTrEq

/-!
# The weights of the cells of the line-key pass

See Section 14. A prefix or a suffix of a term keeps the explicit words of its tokens at most as long
as those of the term (`termTakeProgram_words`, `termDropProgram_words`) and has at most twice as many tokens and four per node of
the program more (`termTakeProgram_length_le`, `termDropProgram_length_le`). The identity along tokens with explicit words of at
most one letter weighs at most the tables, a constant, and two per token (`cw_idFold_le`). So a cell of the pass of
the other line keys weighs at most six more than the entries of the tables it reads, or a base linear in its context
(`ew_cupRaw`, `ew_capRaw`, `ew_trTRaw`, `ew_trHRaw`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram DecoNode Letter decoProgramBits)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The descents along a term keep short explicit words -/

section Words

/-- Every token of a list has an explicit word of at most one letter. -/
def ShortWords (ts : List (Tok R)) : Prop := ∀ t ∈ ts, t.2.1.length ≤ 1

/-- The concatenation of two terms with short explicit words has short explicit words. -/
theorem shortWords_append {a b : List (Tok R)} (ha : ShortWords a) (hb : ShortWords b) : ShortWords (a ++ b) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact ha t h
  · exact hb t h

/-- The concatenation token has short explicit words. -/
theorem shortWords_catTok : ShortWords [catTok (R := R)] := by
  intro t ht
  simp only [List.mem_singleton] at ht
  subst ht
  simp [catTok]

/-- The words of the state of a descent. -/
def StWords (st : TState R) : Prop := ShortWords (st.2.1 ++ st.2.2.2.1 ++ st.2.2.2.2.1 ++ st.2.2.2.2.2)

/-- The prefix of a reference has short explicit words. -/
theorem refTake_words (C : DCtx R) (i : ℕ) (g : R.Perms) (b : Bool) (c : ℕ) :
    ShortWords ((refTakeProgram R).run (C, (i, g, b, c))) := by
  intro t ht
  have := (refTakeProgram_small C (M := decoProgramBits.size C.1 + natBitEncoding.size i) (by omega) i (by omega) g b
    c).1 t ht
  rw [this.2.1]
  simp

/-- The suffix of a reference has short explicit words. -/
theorem refDrop_words (C : DCtx R) (i : ℕ) (g : R.Perms) (b : Bool) (c : ℕ) :
    ShortWords ((refDropProgram R).run (C, (i, g, b, c))) := by
  intro t ht
  have := (refDropProgram_small C (M := decoProgramBits.size C.1 + natBitEncoding.size i) (by omega) i (by omega) g b
    c).1 t ht
  rw [this.2.1]
  simp

/-- The first token of a term with short explicit words has a word of at most one letter. -/
theorem head_short {σ : List (Tok R)} (hσ : ShortWords σ) : (σ.headD default).2.1.length ≤ 1 := by
  cases σ with
  | nil =>
      rw [List.headD_nil, show (default : Tok R).2.1 = [] from rfl]
      simp
  | cons a σ => exact hσ a List.mem_cons_self

/-- The prefix of a token with a short word has short explicit words. -/
theorem leafTake_words (C : DCtx R) (c : ℕ) (t : Tok R) (ht : t.2.1.length ≤ 1) : ShortWords (leafTake C c t) := by
  unfold leafTake
  split_ifs
  · intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    simp only [litTok, List.length_take]
    omega
  · exact refTake_words C _ _ _ _
  · intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    simp [litTok]

/-- The suffix of a token with a short word has short explicit words. -/
theorem leafDrop_words (C : DCtx R) (c : ℕ) (t : Tok R) (ht : t.2.1.length ≤ 1) : ShortWords (leafDrop C c t) := by
  unfold leafDrop
  split_ifs
  · intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    simp only [litTok, List.length_drop]
    omega
  · exact refDrop_words C _ _ _ _
  · intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    simp [litTok]

/-- A step of the prefix computation keeps the explicit words of its state short. -/
theorem termTakeStep_words (C : DCtx R) (st : TState R) (h : StWords st) : StWords (termTakeStep C st) := by
  obtain ⟨dn, σ, c, acc, cats, fin⟩ := st
  have hσ : ShortWords σ := fun t ht => h t (by simp [ht])
  have hacc : ShortWords acc := fun t ht => h t (by simp [ht])
  have hcats : ShortWords cats := fun t ht => h t (by simp [ht])
  have hfin : ShortWords fin := fun t ht => h t (by simp [ht])
  unfold StWords termTakeStep
  cases dn
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hcat hle
    · obtain ⟨hl, -, -⟩ := leftToks_sub σ hcat
      exact shortWords_append (shortWords_append (shortWords_append (fun t ht => hσ t (hl t ht)) hacc) hcats) hfin
    · obtain ⟨hl, hr, -⟩ := leftToks_sub σ hcat
      refine shortWords_append (shortWords_append (shortWords_append (fun t ht => hσ t (hr t ht))
        (shortWords_append hacc fun t ht => hσ t (hl t ht))) ?_) hfin
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · simp [catTok]
      · exact hcats t ht
    · exact shortWords_append (shortWords_append (shortWords_append hσ hacc) hcats)
        (leafTake_words C c _ (head_short hσ))
  · simpa [StWords] using h

/-- A step of the suffix computation keeps the explicit words of its state short. -/
theorem termDropStep_words (C : DCtx R) (st : TState R) (h : StWords st) : StWords (termDropStep C st) := by
  obtain ⟨dn, σ, c, acc, cats, fin⟩ := st
  have hσ : ShortWords σ := fun t ht => h t (by simp [ht])
  have hacc : ShortWords acc := fun t ht => h t (by simp [ht])
  have hcats : ShortWords cats := fun t ht => h t (by simp [ht])
  have hfin : ShortWords fin := fun t ht => h t (by simp [ht])
  unfold StWords termDropStep
  cases dn
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hcat hle
    · obtain ⟨-, hr, -⟩ := leftToks_sub σ hcat
      exact shortWords_append (shortWords_append (shortWords_append (fun t ht => hσ t (hr t ht)) hacc) hcats) hfin
    · obtain ⟨hl, hr, -⟩ := leftToks_sub σ hcat
      refine shortWords_append (shortWords_append (shortWords_append (fun t ht => hσ t (hl t ht)) ?_) hcats) hfin
      refine shortWords_append (fun t ht => hσ t (hr t ht)) ?_
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · simp [catTok]
      · exact hacc t ht
    · exact shortWords_append (shortWords_append (shortWords_append hσ hacc) hcats)
        (leafDrop_words C c _ (head_short hσ))
  · simpa [StWords] using h

/-- Iterating a step that keeps the explicit words short keeps them short. -/
theorem iterate_words (F : TState R → TState R) (hF : ∀ st, StWords st → StWords (F st)) :
    ∀ (k : ℕ) (st : TState R), StWords st → StWords (F^[k] st)
  | 0, _, h => h
  | k + 1, st, h => by
      rw [Function.iterate_succ_apply]
      exact iterate_words F hF k _ (hF st h)

/-- A term satisfies the bounds of the descent at its size plus a constant and the size of the program. -/
theorem tBounds_exists (C : DCtx R) (ts : List (Tok R)) :
    TBounds C ts ((termBits R).size ts + 2 * permsSize R + 20 + decoProgramBits.size C.1)
      ((termBits R).size ts + 2 * permsSize R + 20) :=
  ⟨by omega, fun t ht => le_trans (elementSize_le_listBitEncodingSize (tokBits R) ht)
    (show (termBits R).size ts ≤ (termBits R).size ts + 2 * permsSize R + 20 by omega), by omega,
    default_tok_size.trans (by omega), catTok_size.trans (by omega)⟩

/-- **The prefix of a term keeps short explicit words.** -/
theorem termTakeProgram_words (C : DCtx R) (ts : List (Tok R)) (c : ℕ) (hts : ShortWords ts) :
    ShortWords ((termTakeProgram R).run (C, (ts, c))) := by
  have h := tDescentProgram_run (stepP := termTakeStepProgram R) (F := termTakeStep) (fun C st => termTakeStepProgram_run C st)
    (fun C τ₀ M S c₀ k hb st h => termTakeStep_ok C τ₀ hb st h) C ts c
  simp only [termTakeProgram, Program.comp_run, h, termTakeOutProgram_run]
  have hw := iterate_words (termTakeStep C) (termTakeStep_words C) ts.length (false, ts, c, [], [], [])
    (by simpa [StWords] using hts)
  generalize (termTakeStep C)^[ts.length] (false, ts, c, [], [], []) = st at hw
  intro t ht
  simp only [termTakeOut, List.mem_append] at ht
  exact hw t (by simp only [List.mem_append]; tauto)

/-- **The suffix of a term keeps short explicit words.** -/
theorem termDropProgram_words (C : DCtx R) (ts : List (Tok R)) (c : ℕ) (hts : ShortWords ts) :
    ShortWords ((termDropProgram R).run (C, (ts, c))) := by
  have h := tDescentProgram_run (stepP := termDropStepProgram R) (F := termDropStep) (fun C st => termDropStepProgram_run C st)
    (fun C τ₀ M S c₀ k hb st h => termDropStep_ok C τ₀ hb st h) C ts c
  simp only [termDropProgram, Program.comp_run, h, termDropOutProgram_run]
  have hw := iterate_words (termDropStep C) (termDropStep_words C) ts.length (false, ts, c, [], [], [])
    (by simpa [StWords] using hts)
  generalize (termDropStep C)^[ts.length] (false, ts, c, [], [], []) = st at hw
  intro t ht
  simp only [termDropOut, List.mem_append] at ht
  exact hw t (by simp only [List.mem_append]; tauto)

/-- Iterating a step that preserves the bounds of the descent state gives a state within the bounds after every number
of steps. -/
theorem iterate_ok_term (F : DCtx R → TState R → TState R)
    (hok : ∀ (C : DCtx R) (τ₀ : List (Tok R)) (M S c₀ k : ℕ), TBounds C τ₀ M S → ∀ st,
      TStateOK τ₀ (leafBound R M S) (4 * (C.1.length + 1) + 1) c₀ k st →
        TStateOK τ₀ (leafBound R M S) (4 * (C.1.length + 1) + 1) c₀ (k + 1) (F C st))
    (C : DCtx R) (ts : List (Tok R)) (c : ℕ) {M S : ℕ} (hb : TBounds C ts M S) :
    ∀ k, TStateOK ts (leafBound R M S) (4 * (C.1.length + 1) + 1) c k ((F C)^[k] (false, ts, c, [], [], []))
  | 0 => ⟨fun t ht => Or.inl (by simpa using ht), by simp, le_rfl, by simp, by simp, by simp⟩
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact hok C ts M S c k hb _ (iterate_ok_term F hok C ts c hb k)

/-- **The prefix of a term has at most twice as many tokens and four per node of the program more.** -/
theorem termTakeProgram_length_le (C : DCtx R) (ts : List (Tok R)) (c : ℕ) :
    ((termTakeProgram R).run (C, (ts, c))).length ≤ 2 * ts.length + 4 * (C.1.length + 1) + 1 := by
  have h := tDescentProgram_run (stepP := termTakeStepProgram R) (F := termTakeStep) (fun C st => termTakeStepProgram_run C st)
    (fun C τ₀ M S c₀ k hb st h => termTakeStep_ok C τ₀ hb st h) C ts c
  simp only [termTakeProgram, Program.comp_run, h, termTakeOutProgram_run]
  have inv := iterate_ok_term termTakeStep (fun C τ₀ M S c₀ k hb st h => termTakeStep_ok C τ₀ hb st h) C ts c
    (tBounds_exists C ts) ts.length
  obtain ⟨-, hl, -, hk, -, hf⟩ := inv
  simp only [termTakeOut, List.length_append]
  omega

/-- **The suffix of a term has at most twice as many tokens and four per node of the program more.** -/
theorem termDropProgram_length_le (C : DCtx R) (ts : List (Tok R)) (c : ℕ) :
    ((termDropProgram R).run (C, (ts, c))).length ≤ 2 * ts.length + 4 * (C.1.length + 1) + 1 := by
  have h := tDescentProgram_run (stepP := termDropStepProgram R) (F := termDropStep) (fun C st => termDropStepProgram_run C st)
    (fun C τ₀ M S c₀ k hb st h => termDropStep_ok C τ₀ hb st h) C ts c
  simp only [termDropProgram, Program.comp_run, h, termDropOutProgram_run]
  have inv := iterate_ok_term termDropStep (fun C τ₀ M S c₀ k hb st h => termDropStep_ok C τ₀ hb st h) C ts c
    (tBounds_exists C ts) ts.length
  obtain ⟨-, hl, -, hk, -, hf⟩ := inv
  simp only [termDropOut, List.length_append]
  omega

end Words

/-! ## The identity along tokens with short words -/

section IdWeights

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* L.Kˣ} (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)
  {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry} {LK : ℕ}

/-- A selected word of length at most one has encoding size at most `2 * slotK R + 4`. -/
theorem sw_short {s : SelWord R} (hs : s.length ≤ 1) : (swBits (R := R)).size s ≤ 2 * slotK R + 4 := by
  have := sw_size_le (R := R) (K := 1) hs
  omega

/-- A step of the identity fold on a token with a short word keeps the weight invariant, with one more step counted.
-/
theorem idStep_inv_w (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    {tabs : List (IdTab T)} {h : R.Perms} {W m : ℕ} (htabs : (tabsBits T LB).size tabs ≤ W)
    (hleafn : LK * (2 * slotK R + 5) ≤ W) (htensW : tensW T LB ≤ W) {st : List (Fin M.blocks → T.Entry)}
    (hst : IdInv T LB W m st) {t : Tok R} (ht : t.2.1.length ≤ 1) :
    IdInv T LB W (m + 1) (idStep T leafCol tabs h st t) := by
  obtain ⟨hlen, hw⟩ := hst
  have hleaf : ∀ s : SelWord R, s.length ≤ 1 → cw T LB (leafCol h s) ≤ W := by
    intro s hs
    have h1 := hleafW h s
    have h2 : LK * ((swBits (R := R)).size s + 1) ≤ LK * (2 * slotK R + 5) :=
      Nat.mul_le_mul_left _ (by have := sw_short hs; omega)
    omega
  have hnil : cw T LB (leafCol h []) ≤ W := hleaf [] (by simp)
  have hget : ∀ i, cw T LB (st.getD i (noneCol T)) ≤ W + 2 * m := by
    intro i
    by_cases hi : i < st.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hw _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega), cw_noneCol]
      omega
  unfold idStep
  split_ifs with h2 h1 hj h0
  · refine ⟨by simp only [List.length_cons, List.length_drop]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · have := cw_tensCol T LB (st.getD 1 (noneCol T)) (st.getD 0 (noneCol T))
      have := hget 1
      have := hget 0
      omega
    · have := hw c (List.mem_of_mem_drop hc)
      omega
  · refine ⟨by simp only [List.length_cons]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · have := cw_lookCol_le T LB tabs t.2.2.1 t.2.2.2.1 t.2.2.2.2 h
      omega
    · have := hw c hc
      omega
  · refine ⟨by simp only [List.length_cons]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · have := hw c hc
      omega
  · refine ⟨by simp only [List.length_cons]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · have := hleaf t.2.1 ht
      omega
    · have := hw c hc
      omega
  · refine ⟨by simp only [List.length_cons]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · have := hw c hc
      omega

/-- The identity fold over a term with short explicit words keeps the weight invariant, counting one step per token.
-/
theorem idFold_inv_w (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (tabs : List (IdTab T)) (h : R.Perms) {W : ℕ} (htabs : (tabsBits T LB).size tabs ≤ W)
    (hleafn : LK * (2 * slotK R + 5) ≤ W) (htensW : tensW T LB ≤ W) :
    ∀ (ts : List (Tok R)), ShortWords ts → ∀ (m : ℕ) (st : List (Fin M.blocks → T.Entry)),
      IdInv T LB W m st → IdInv T LB W (m + ts.length) (ts.foldl (idStep T leafCol tabs h) st)
  | [], _, m, st, hst => hst
  | t :: ts, hts, m, st, hst => by
      rw [List.foldl_cons, List.length_cons, show m + (ts.length + 1) = m + 1 + ts.length by omega]
      exact idFold_inv_w hleafW tabs h htabs hleafn htensW ts (fun t' ht' => hts t' (List.mem_cons_of_mem t ht'))
        (m + 1) _ (idStep_inv_w T LB hleafW htabs hleafn htensW hst (hts t List.mem_cons_self))

/-- **The identity along tokens with short words weighs at most the tables, a constant and two per token.** -/
theorem cw_idFold_le (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (tabs : List (IdTab T)) (h : R.Perms) (ts : List (Tok R)) (hts : ShortWords ts) :
    cw T LB (idFold T leafCol tabs h ts) ≤
      (tabsBits T LB).size tabs + LK * (2 * slotK R + 5) + tensW T LB + 2 * ts.length := by
  have inv := idFold_inv_w T LB hleafW tabs h (W := (tabsBits T LB).size tabs + LK * (2 * slotK R + 5) + tensW T LB)
    (by omega) (by omega) (by omega) ts hts 0 [] ⟨by simp, by simp⟩
  obtain ⟨-, hw⟩ := inv
  unfold idFold
  generalize ts.foldl (idStep T leafCol tabs h) [] = stk at hw
  cases stk with
  | nil => simp [cw_noneCol]
  | cons c rest =>
      have := hw c List.mem_cons_self
      simp only [List.headD_cons]
      omega

/-- The bound of the identities along the terms of a cell: the tables of the identities, the identity leaves of
words of at most one letter, the tensor table, and two per token of terms of at most `40 n + 100` tokens. -/
def idBound (C : DCtx R) (idTabs : List (IdTab T)) : ℕ :=
  (tabsBits T LB).size idTabs + LK * (2 * slotK R + 5) + tensW T LB + 2 * (40 * C.1.length + 100)

/-- The identity fold of a short term with short explicit words has column weight at most the identity bound. -/
theorem cw_idFold_bound (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (C : DCtx R) (idTabs : List (IdTab T)) (h : R.Perms) (ts : List (Tok R)) (hts : ShortWords ts)
    (hlen : ts.length ≤ 40 * C.1.length + 100) :
    cw T LB (idFold T leafCol idTabs h ts) ≤ idBound T LB (LK := LK) C idTabs := by
  have := cw_idFold_le T LB hleafW idTabs h ts hts
  unfold idBound
  omega

/-- Moving every token of a term keeps its explicit words short. -/
theorem shortWords_map_move (h : R.Perms) {ts : List (Tok R)} (hts : ShortWords ts) : ShortWords (ts.map (moveTok h)) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  have := hts u hu
  simp only [moveTok]
  split_ifs <;> simp [selWord_move_eq, this]

end IdWeights

/-! ## The weights of the split steps -/

section SplitWeights

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* L.Kˣ} (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)
  {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry} {LK : ℕ}
  (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))

include hleafW

/-- The split of a read cup has weight at most the larger of `W` and the identity bound plus the composition weight,
plus `6`. -/
theorem ew_splitCupE (C : DCtx R) (idTabs : List (IdTab T)) (nx ny : ℕ) (ts : List (Tok R)) (hts : ShortWords ts)
    (hl : ts.length ≤ 3) (rowX rowY : Fin M.blocks → T.Entry) {W : ℕ} (hX : cw T LB rowX ≤ W) (hY : cw T LB rowY ≤ W)
    (col : Fin M.blocks) :
    ew T LB (splitCupE T C leafCol idTabs nx ny ts rowX rowY col) ≤
      max W (idBound T LB (LK := LK) C idTabs + compW T LB) + 6 := by
  unfold splitCupE
  dsimp only
  set F := 4 * (C.1.length + 1) + 1
  have l1 := termTakeProgram_length_le C ts nx
  have l2 := termDropProgram_length_le C ts (nx + (ny + ny))
  have w1 := termTakeProgram_words C ts nx hts
  have w2 := termDropProgram_words C ts (nx + (ny + ny)) hts
  set tsa := (termTakeProgram R).run (C, (ts, nx)) ++ (termDropProgram R).run (C, (ts, nx + (ny + ny))) ++ [catTok]
  have wa : ShortWords tsa := shortWords_append (shortWords_append w1 w2) shortWords_catTok
  have la : tsa.length ≤ 2 * (2 * 3 + F) + 1 := by simp only [tsa, List.length_append, List.length_singleton]; omega
  have lb := termTakeProgram_length_le C tsa nx
  have ld := termDropProgram_length_le C tsa nx
  have cb := cw_idFold_bound T LB hleafW C idTabs 1 _ (termTakeProgram_words C tsa nx wa) (by omega)
  have cd := cw_idFold_bound T LB hleafW C idTabs 1 _ (termDropProgram_words C tsa nx wa) (by omega)
  have e1 := ew_compE T LB (rowX col) (tensCol T (tensCol T (idFold T leafCol idTabs 1 ((termTakeProgram R).run (C, (tsa, nx))))
    rowY) (idFold T leafCol idTabs 1 ((termDropProgram R).run (C, (tsa, nx)))))
  have e2 := cw_tensCol T LB (tensCol T (idFold T leafCol idTabs 1 ((termTakeProgram R).run (C, (tsa, nx)))) rowY)
    (idFold T leafCol idTabs 1 ((termDropProgram R).run (C, (tsa, nx))))
  have e3 := cw_tensCol T LB (idFold T leafCol idTabs 1 ((termTakeProgram R).run (C, (tsa, nx)))) rowY
  have hx := (ew_le_cw T LB rowX col).trans hX
  have ht : tensW T LB ≤ idBound T LB (LK := LK) C idTabs := by unfold idBound; omega
  omega

/-- The split of a read cap has weight at most the larger of `W` and the identity bound plus the composition weight,
plus `6`. -/
theorem ew_splitCapE (C : DCtx R) (idTabs : List (IdTab T)) (nx ny : ℕ) (ts : List (Tok R)) (hts : ShortWords ts)
    (hl : ts.length ≤ 3) (h : R.Perms) (rowX rowY : Fin M.blocks → T.Entry) {W : ℕ} (hX : cw T LB rowX ≤ W)
    (hY : cw T LB rowY ≤ W) (col : Fin M.blocks) :
    ew T LB (splitCapE T C leafCol idTabs nx ny ts h rowX rowY col) ≤
      max W (idBound T LB (LK := LK) C idTabs + compW T LB) + 6 := by
  unfold splitCapE
  dsimp only
  set F := 4 * (C.1.length + 1) + 1
  have l2 := termTakeProgram_length_le C ts (ny + (nx + nx))
  have w2 := termTakeProgram_words C ts (ny + (nx + nx)) hts
  set ts2 := (termTakeProgram R).run (C, (ts, ny + (nx + nx)))
  have l1 := termTakeProgram_length_le C ts2 ny
  have l3 := termDropProgram_length_le C ts (ny + (nx + nx))
  have c1 := cw_idFold_bound T LB hleafW C idTabs h _ (termTakeProgram_words C ts2 ny w2) (by omega)
  have c3 := cw_idFold_bound T LB hleafW C idTabs h _ (termDropProgram_words C ts (ny + (nx + nx)) hts) (by omega)
  have e1 := ew_compE T LB (T.tensE (tensCol T (idFold T leafCol idTabs h ((termTakeProgram R).run (C, (ts2, ny)))) rowX)
    (idFold T leafCol idTabs h ((termDropProgram R).run (C, (ts, ny + (nx + nx)))) col)) rowY
  have e2 := ew_tensE T LB (tensCol T (idFold T leafCol idTabs h ((termTakeProgram R).run (C, (ts2, ny)))) rowX)
    (idFold T leafCol idTabs h ((termDropProgram R).run (C, (ts, ny + (nx + nx)))) col)
  have e3 := cw_tensCol T LB (idFold T leafCol idTabs h ((termTakeProgram R).run (C, (ts2, ny)))) rowX
  have e4 := ew_le_cw T LB (idFold T leafCol idTabs h ((termDropProgram R).run (C, (ts, ny + (nx + nx))))) col
  have ht : tensW T LB ≤ idBound T LB (LK := LK) C idTabs := by unfold idBound; omega
  omega

/-- The split of a transport has weight at most the larger of `W` and the identity bound plus the composition weight,
plus `6`. -/
theorem ew_splitTrE (C : DCtx R) (sl : List (NodeSlots R)) (idTabs : List (IdTab T)) (nx ny : ℕ)
    (c : Fin R.letters) (ts : List (Tok R)) (hts : ShortWords ts) (hl : ts.length ≤ 3) (h : R.Perms)
    (rowX rowY : Fin M.blocks → T.Entry) {W : ℕ} (hX : cw T LB rowX ≤ W) (hY : cw T LB rowY ≤ W)
    (col : Fin M.blocks) :
    ew T LB (splitTrE T C sl leafCol idTabs nx ny c ts h rowX rowY col) ≤
      max W (idBound T LB (LK := LK) C idTabs + compW T LB) + 6 := by
  unfold splitTrE
  dsimp only
  set F := 4 * (C.1.length + 1) + 1
  set tm := ts.map (moveTok h)
  have wm : ShortWords tm := shortWords_map_move h hts
  have lm : tm.length ≤ 3 := by simp only [tm, List.length_map]; exact hl
  set tD := (termDropProgram R).run (C, (tm, nx))
  have lD : tD.length ≤ 2 * tm.length + 4 * (C.1.length + 1) + 1 := termDropProgram_length_le C tm nx
  have wD := termDropProgram_words C tm nx wm
  have lA := termTakeProgram_length_le C ts nx
  have wA := termTakeProgram_words C ts nx hts
  have lT := termTakeProgram_length_le C tD ny
  have wT := termTakeProgram_words C tD ny wD
  have lM := termTakeProgram_length_le C tm nx
  have wM := termTakeProgram_words C tm nx wm
  set lit := litTok (((denToks sl ((termDropProgram R).run (C, (tD, ny)))).take 1).map (curSel c))
  have wl : ShortWords [lit] := by
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    simp [lit, litTok]
  set tS := (termTakeProgram R).run (C, (tm, nx)) ++ ([lit] ++ (termTakeProgram R).run (C, (tD, ny)) ++ [catTok]) ++ [catTok]
  have wS : ShortWords tS :=
    shortWords_append (shortWords_append wM (shortWords_append (shortWords_append wl wT) shortWords_catTok))
      shortWords_catTok
  have lS : tS.length ≤ (2 * 3 + F) + (1 + (2 * (2 * 3 + F) + F) + 1) + 1 := by
    simp only [tS, List.length_append, List.length_singleton]
    omega
  have lB := termDropProgram_length_le C tS (nx + 1)
  have cA := cw_idFold_bound T LB hleafW C idTabs h _ wA (by omega)
  have cB := cw_idFold_bound T LB hleafW C idTabs 1 _ (termDropProgram_words C tS (nx + 1) wS) (by omega)
  have e1 := ew_compE T LB (T.tensE (idFold T leafCol idTabs h ((termTakeProgram R).run (C, (ts, nx)))) (rowY col))
    (tensCol T rowX (idFold T leafCol idTabs 1 ((termDropProgram R).run (C, (tS, nx + 1)))))
  have e2 := ew_tensE T LB (idFold T leafCol idTabs h ((termTakeProgram R).run (C, (ts, nx)))) (rowY col)
  have e3 := cw_tensCol T LB rowX (idFold T leafCol idTabs 1 ((termDropProgram R).run (C, (tS, nx + 1))))
  have hy := (ew_le_cw T LB rowY col).trans hY
  have ht : tensW T LB ≤ idBound T LB (LK := LK) C idTabs := by unfold idBound; omega
  omega

end SplitWeights

end SymPlGH.Evaluation.Odd.Record.EvenProg
