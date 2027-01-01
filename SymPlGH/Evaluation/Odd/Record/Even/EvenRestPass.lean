module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestWeights

/-!
# The pass of the other line keys of the memo table

See Section 14. After the identities of the nodes, one pass over the nodes adds at every
node the table of its read cups, read caps and transports by the transport coupons (`restCellProgram`, `restPassProgram`): the
table pass of the identities with cells weighing at most six more than the entries they read (`tablePassProgram_run_d`).
The pass gives the tables of the other line keys (`restPassP_run`), so the tables read at the line keys are the
keyed handles (`restTabsUpTo_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr Letter Word dualLetter DecoProgram
  DecoNode DecoLetter eraseDecorated trW decoNodeBits decoNodeCode decoProgramBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The table pass with a larger step -/

section PassD

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)
  {C E : Type} (eC : BitEncoding C) (eE : BitEncoding E) (K : ℕ)
  (cellP : Fin K → Fin M.blocks → Program (CellIn C E T K) T.Entry (cellInBits T LB eC eE K) (eBits T LB))
  {A d : ℕ}

/-- Weight growth of the table pass: if every cell adds at most `d` to the larger of the weight of the tables and `A`
times the input size, then folding over the nodes adds at most `d` per node to the weight bound `A * (2 * n + 1) + d *
m`. -/
theorem passModel_Wd (hW : ∀ (c : C) (tabs : List (Tab T K)) (e : E) (W : ℕ), TabsW T LB K W tabs →
      ∀ k col, ew T LB ((cellP k col).run ((c, tabs), e)) ≤ max W (A * (eC.size c + eE.size e + 1)) + d)
    (c : C) {n : ℕ} (hc : eC.size c ≤ n) :
    ∀ (es : List E), (∀ e ∈ es, eE.size e ≤ n) → ∀ (tabs : List (Tab T K)) (m : ℕ),
      TabsW T LB K (A * (2 * n + 1) + d * m) tabs →
        TabsW T LB K (A * (2 * n + 1) + d * (m + es.length)) (es.foldl (passModel T LB eC eE K cellP c) tabs)
  | [], _, tabs, m, h => by simpa using h
  | e :: es, hes, tabs, m, h => by
      rw [List.foldl_cons, List.length_cons, show m + (es.length + 1) = (m + 1) + es.length by omega]
      refine passModel_Wd hW c hc es (fun e' he' => hes e' (List.mem_cons_of_mem e he')) _ (m + 1) ?_
      intro t ht k col
      simp only [passModel, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · have := h t ht k col
        have : d * m ≤ d * (m + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      · have h1 := hW c tabs e _ h k col
        have h2 : A * (eC.size c + eE.size e + 1) ≤ A * (2 * n + 1) :=
          Nat.mul_le_mul_left _ (by have := hes e List.mem_cons_self; omega)
        have e3 : d * (m + 1) = d * m + d := by ring
        show ew T LB ((cellP k col).run ((c, tabs), e)) ≤ _
        omega

/-- **The table pass is the fold of its step** on every input, when every entry weighs at most `d` more than the
entries it reads or than `A` times its input (the cap taken with `A + d`). -/
theorem tablePassProgram_run_d (c₀ : C)
    (hW : ∀ (c : C) (tabs : List (Tab T K)) (e : E) (W : ℕ), TabsW T LB K W tabs →
      ∀ k col, ew T LB ((cellP k col).run ((c, tabs), e)) ≤ max W (A * (eC.size c + eE.size e + 1)) + d)
    (c : C) (es : List E) :
    (tablePassProgram T LB eC eE K cellP c₀ (A + d)).run (c, es) = es.foldl (passModel T LB eC eE K cellP c) [] := by
  have e1 : (tablePassProgram T LB eC eE K cellP c₀ (A + d)).run (c, es) =
      ((boundedFold (prodBitEncoding eC (listBitEncoding (tabBits T LB K))) eE (passStepP T LB eC eE K cellP)
        (c₀, []) (passCap T LB K (A + d)) 2).run ((c, []), es)).2 := rfl
  rw [e1, boundedFold_run, passStepProgram_foldl]
  intro consumed remaining hsplit
  set n := (prodBitEncoding (prodBitEncoding eC (listBitEncoding (tabBits T LB K))) (listBitEncoding eE)).size
    ((c, []), es)
  have hst : stateAfter (passStepP T LB eC eE K cellP).run (c, []) consumed =
      (c, consumed.foldl (passModel T LB eC eE K cellP c) []) := passStepProgram_foldl T LB eC eE K cellP c consumed []
  rw [hst]
  have en : n = 2 * (2 * eC.size c + 1 + (listBitEncoding (tabBits T LB K)).size []) + 1 +
      (listBitEncoding eE).size es := by
    simp only [n, prodBitEncoding_size]
  have hc : eC.size c ≤ n := by omega
  have hes : ∀ e ∈ es, eE.size e ≤ n := fun e he =>
    (elementSize_le_listBitEncodingSize eE he).trans (by omega)
  have hlen : consumed.length ≤ n := by
    have h1 := congrArg List.length hsplit
    simp only [List.length_append] at h1
    have h2 := length_le_listBitEncodingSize eE es
    omega
  have hW' := passModel_Wd T LB eC eE K cellP hW c hc consumed
    (fun e he => hes e (by rw [hsplit]; exact List.mem_append_left _ he)) [] 0 (by intro t ht; simp at ht)
  have hl := length_passModel_foldl T LB eC eE K cellP c consumed []
  simp only [List.length_nil, Nat.zero_add] at hW' hl
  generalize consumed.foldl (passModel T LB eC eE K cellP c) [] = tabs at hW' hl
  have hW'' : TabsW T LB K ((A + d) * (2 * n + 1) + 2 * n) tabs := by
    intro t ht k col
    have := hW' t ht k col
    have e2 : (A + d) * (2 * n + 1) = A * (2 * n + 1) + d * (2 * n + 1) := by ring
    have e3 : d * consumed.length ≤ d * (2 * n + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have htabs := listBitEncoding_size_le (tabBits T LB K) tabs _ fun t ht => tab_size_le T LB K t (hW'' t ht)
  have esz : (prodBitEncoding eC (listBitEncoding (tabBits T LB K))).size (c, tabs) =
      2 * eC.size c + 1 + (listBitEncoding (tabBits T LB K)).size tabs := prodBitEncoding_size _ _ _
  rw [esz]
  exact passCap_arith (m := tabs.length) (by omega) le_rfl hc htabs

end PassD

/-! ## The weights of the cells -/

section CellWeights

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)
  {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry} {LK : ℕ}

/-- Every entry looked up in tables of weight at most `W` has weight at most `W`. -/
theorem ew_restAt_le {W : ℕ} {rtabs : List (RestTab T Gl)} (h : TabsW T LB (restKeyCard R Gl.length) W rtabs)
    (i : ℕ) (key : RestKey R Gl.length) (col : Fin M.blocks) : ew T LB (restAt T Gl rtabs i key col) ≤ W := by
  unfold restAt
  by_cases hi : i < rtabs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi) _ _
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [noneCol, ew]

/-- Every column looked up in tables of weight at most `W` has weight at most `W`. -/
theorem cw_restAt_le {W : ℕ} {rtabs : List (RestTab T Gl)} (h : TabsW T LB (restKeyCard R Gl.length) W rtabs)
    (i : ℕ) (key : RestKey R Gl.length) : cw T LB (restAt T Gl rtabs i key) ≤ W :=
  cw_le T LB fun col => ew_restAt_le T LB Gl h i key col

/-- The column of a transport through a port, looked up in tables of weight at most `W`, has weight at most `W`. -/
theorem cw_trHCol_le {W : ℕ} {rtabs : List (RestTab T Gl)} (h : TabsW T LB (restKeyCard R Gl.length) W rtabs)
    (i : ℕ) (b : Bool) (N : ℕ) (g : R.Perms) (cs : Slot R) (hh : R.Perms) :
    cw T LB (trHCol T Gl rtabs i b N g cs hh) ≤ W :=
  cw_le T LB fun col => by
    unfold trHCol
    split_ifs
    · exact ew_restAt_le T LB Gl h _ _ col
    · simp [ew]

/-- The cup tokens have short explicit words. -/
theorem shortWords_cupToks (j : ℕ) (g : R.Perms) (b : Bool) : ShortWords (cupToks j g b) := by
  intro t ht
  simp only [cupToks, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> simp [refTok, catTok]

/-- The cap tokens have short explicit words. -/
theorem shortWords_capToks (j : ℕ) (g : R.Perms) (b : Bool) : ShortWords (capToks j g b) := by
  intro t ht
  simp only [capToks, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> simp [refTok, catTok]

/-- A reference token has short explicit words. -/
theorem shortWords_ref (j : ℕ) (g : R.Perms) (b : Bool) : ShortWords [refTok (R := R) j g b] := by
  intro t ht
  simp only [List.mem_singleton] at ht
  subst ht
  simp [refTok]

/-- The input tokens of a transport through a port have short explicit words. -/
theorem shortWords_trIn (j : ℕ) (b : Bool) (g : R.Perms) (cs : Slot R) : ShortWords (trInToks j b g cs) := by
  intro t ht
  simp only [trInToks, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> simp [refTok, catTok, litTok]

variable (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))

include hleafW

/-- The raw cup cell has weight at most the larger of the tables weight, the identity bound and the fallback weight,
plus a constant. -/
theorem ew_cupRaw (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
    {FbW : ℕ} (hfbW : ∀ k, ew T LB (cupFbP.run k) ≤ FbW) (x : RIn T Gl) {W : ℕ}
    (htabs : TabsW T LB (restKeyCard R Gl.length) W x.1.2) (b : Bool) (g h : R.Perms) (col : Fin M.blocks) :
    ew T LB (cupRaw T LB Gl cupFbP leafCol x b g h col) ≤
      max W (max (idBound T LB (LK := LK) x.1.1.1 x.1.1.2.2.2 + compW T LB) FbW) + 6 := by
  rcases x with ⟨⟨ctx, rtabs⟩, n⟩
  simp only at htabs
  have hr := ew_restAt_le T LB Gl htabs
  have hc := cw_restAt_le T LB Gl htabs
  have hf := hfbW
  unfold cupRaw
  cases n with
  | cat l r =>
      dsimp only
      split_ifs
      · exact (ew_splitCupE T LB hleafW ctx.1 ctx.2.2.2 _ _ _ (shortWords_cupToks rtabs.length g true)
          (by simp [cupToks]) _ _ (hc r _) (hc l _) col).trans (by omega)
      · exact (ew_splitCupE T LB hleafW ctx.1 ctx.2.2.2 _ _ _ (shortWords_cupToks rtabs.length g false)
          (by simp [cupToks]) _ _ (hc l _) (hc r _) col).trans (by omega)
      · have := hr l (.inl (0, (b, g, h))) col; omega
      · have := hr r (.inl (0, (b, g, h))) col; omega
      · have := hf (pwOf (DecoNode.cat l r) b, h, denToks ctx.2.1 (cupToks rtabs.length g b), col); omega
  | dual i =>
      dsimp only
      split_ifs
      · have := hr i (.inl (0, (!b, g, h))) col; omega
      · have := hf (pwOf (DecoNode.dual i) b, h, denToks ctx.2.1 (cupToks rtabs.length g b), col); omega
  | deco k i =>
      dsimp only
      split_ifs
      · have := hr i (.inl (0, (b, g * ctx.1.2.2.getD k 1, h))) col; omega
      · have := hf (pwOf (DecoNode.deco k i) b, h, denToks ctx.2.1 (cupToks rtabs.length g b), col); omega
  | empty => have := hf (pwOf DecoNode.empty b, h, denToks ctx.2.1 (cupToks rtabs.length g b), col); dsimp only; omega
  | letter p => have := hf (pwOf (DecoNode.letter p) b, h, denToks ctx.2.1 (cupToks rtabs.length g b), col); dsimp only; omega

/-- The raw cap cell has weight at most the larger of the tables weight, the identity bound and the fallback weight,
plus a constant. -/
theorem ew_capRaw (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
    {FbW : ℕ} (hfbW : ∀ k, ew T LB (capFbP.run k) ≤ FbW) (x : RIn T Gl) {W : ℕ}
    (htabs : TabsW T LB (restKeyCard R Gl.length) W x.1.2) (b : Bool) (g h : R.Perms) (col : Fin M.blocks) :
    ew T LB (capRaw T LB Gl capFbP leafCol x b g h col) ≤
      max W (max (idBound T LB (LK := LK) x.1.1.1 x.1.1.2.2.2 + compW T LB) FbW) + 6 := by
  rcases x with ⟨⟨ctx, rtabs⟩, n⟩
  simp only at htabs
  have hr := ew_restAt_le T LB Gl htabs
  have hc := cw_restAt_le T LB Gl htabs
  unfold capRaw
  cases n with
  | cat l r =>
      dsimp only
      split_ifs
      · exact (ew_splitCapE T LB hleafW ctx.1 ctx.2.2.2 _ _ _ (shortWords_capToks rtabs.length (h⁻¹ * g) true)
          (by simp [capToks]) h _ _ (hc r _) (hc l _) col).trans (by omega)
      · exact (ew_splitCapE T LB hleafW ctx.1 ctx.2.2.2 _ _ _ (shortWords_capToks rtabs.length (h⁻¹ * g) false)
          (by simp [capToks]) h _ _ (hc l _) (hc r _) col).trans (by omega)
      · have := hr l (.inl (1, (b, g, h))) col; omega
      · have := hr r (.inl (1, (b, g, h))) col; omega
      · have := hfbW (pwOf (DecoNode.cat l r) b, h, denToks ctx.2.1 (capToks rtabs.length (h⁻¹ * g) b),
          denToks ctx.2.1 (capToks rtabs.length g b), col); omega
  | dual i =>
      dsimp only
      split_ifs
      · have := hr i (.inl (1, (!b, g, h))) col; omega
      · have := hfbW (pwOf (DecoNode.dual i) b, h, denToks ctx.2.1 (capToks rtabs.length (h⁻¹ * g) b),
          denToks ctx.2.1 (capToks rtabs.length g b), col); omega
  | deco k i =>
      dsimp only
      split_ifs
      · have := hr i (.inl (1, (b, g * ctx.1.2.2.getD k 1, h))) col; omega
      · have := hfbW (pwOf (DecoNode.deco k i) b, h, denToks ctx.2.1 (capToks rtabs.length (h⁻¹ * g) b),
          denToks ctx.2.1 (capToks rtabs.length g b), col); omega
  | empty =>
      have := hfbW (pwOf DecoNode.empty b, h, denToks ctx.2.1 (capToks rtabs.length (h⁻¹ * g) b),
        denToks ctx.2.1 (capToks rtabs.length g b), col)
      dsimp only; omega
  | letter p =>
      have := hfbW (pwOf (DecoNode.letter p) b, h, denToks ctx.2.1 (capToks rtabs.length (h⁻¹ * g) b),
        denToks ctx.2.1 (capToks rtabs.length g b), col)
      dsimp only; omega

variable (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))
  (trFbP : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits T LB))

/-- The raw cell of a transport at a turn has weight at most the larger of `W`, the identity bound plus the
composition weight, and the fallback weight, plus `6`. -/
theorem ew_trTRaw {FbW : ℕ} (hfbW : ∀ k, ew T LB (trFbP.run k) ≤ FbW) (x : RIn T Gl) {W : ℕ}
    (htabs : TabsW T LB (restKeyCard R Gl.length) W x.1.2) (b : Bool) (g h : R.Perms) (col : Fin M.blocks) :
    ew T LB (trTRaw T LB Gl clP trFbP leafCol x b g h col) ≤
      max W (max (idBound T LB (LK := LK) x.1.1.1 x.1.1.2.2.2 + compW T LB) FbW) + 6 := by
  rcases x with ⟨⟨ctx, rtabs⟩, n⟩
  simp only at htabs
  have hr := ew_restAt_le T LB Gl htabs
  have hc := cw_restAt_le T LB Gl htabs
  have hH := cw_trHCol_le T LB Gl htabs
  unfold trTRaw
  cases n with
  | cat l r =>
      dsimp only
      split_ifs
      · have := hr r (.inl (2, (true, g, h))) col; omega
      · split
        · exact (ew_splitTrE T LB hleafW ctx.1 ctx.2.1 ctx.2.2.2 _ _ _ _ (shortWords_ref rtabs.length g false)
            (by simp) h _ _ (hH _ _ _ _ _ _) (hc l _) col).trans (by omega)
        · simp [ew]
      · have := hr l (.inl (2, (false, g, h))) col; omega
      · split
        · exact (ew_splitTrE T LB hleafW ctx.1 ctx.2.1 ctx.2.2.2 _ _ _ _ (shortWords_ref rtabs.length g true)
            (by simp) h _ _ (hH _ _ _ _ _ _) (hc r _) col).trans (by omega)
        · simp [ew]
      · have := hr l (.inl (2, (b, g, h))) col; omega
      · have := hr r (.inl (2, (b, g, h))) col; omega
      · have := hfbW ([], lastCurOfNode (DecoNode.cat l r), h, denToks ctx.2.1 [refTok rtabs.length g (!b)], col); omega
  | dual i =>
      dsimp only
      split_ifs
      · have := hr i (.inl (2, (!b, g, h))) col; omega
      · have := hfbW ([], lastCurOfNode (DecoNode.dual i), h, denToks ctx.2.1 [refTok rtabs.length g (!b)], col); omega
  | deco k i =>
      dsimp only
      split_ifs
      · have := hr i (.inl (2, (b, g * ctx.1.2.2.getD k 1, h))) col; omega
      · have := hfbW ([], lastCurOfNode (DecoNode.deco k i), h, denToks ctx.2.1 [refTok rtabs.length g (!b)], col); omega
  | empty =>
      have := hfbW ([], lastCurOfNode DecoNode.empty, h, denToks ctx.2.1 [refTok rtabs.length g (!b)], col)
      dsimp only; omega
  | letter p =>
      have := hfbW ([], lastCurOfNode (DecoNode.letter p), h, denToks ctx.2.1 [refTok rtabs.length g (!b)], col)
      dsimp only; omega

/-- The raw cell of a transport through a port has weight at most the larger of `W`, the identity bound plus the
composition weight, and the fallback weight, plus `6`. -/
theorem ew_trHRaw {FbW : ℕ} (hfbW : ∀ k, ew T LB (trFbP.run k) ≤ FbW) (x : RIn T Gl) {W : ℕ}
    (htabs : TabsW T LB (restKeyCard R Gl.length) W x.1.2) (b : Bool) (N : ℕ) (g : R.Perms) (cs : Slot R)
    (h : R.Perms) (col : Fin M.blocks) :
    ew T LB (trHRaw T LB Gl clP trFbP leafCol x b N g cs h col) ≤
      max W (max (idBound T LB (LK := LK) x.1.1.1 x.1.1.2.2.2 + compW T LB) FbW) + 6 := by
  rcases x with ⟨⟨ctx, rtabs⟩, n⟩
  simp only at htabs
  have hH := cw_trHCol_le T LB Gl htabs
  have hHe : ∀ i b N g cs h col, ew T LB (trHCol T Gl rtabs i b N g cs h col) ≤ W := fun i b N g cs h col =>
    (ew_le_cw T LB _ col).trans (hH i b N g cs h)
  unfold trHRaw
  cases n with
  | cat l r =>
      dsimp only
      split_ifs
      · exact (ew_splitTrE T LB hleafW ctx.1 ctx.2.1 ctx.2.2.2 _ _ _ _ (shortWords_trIn rtabs.length true g cs)
          (by simp [trInToks]) h _ _ (hH _ _ _ _ _ _) (hH _ _ _ _ _ _) col).trans (by omega)
      · exact (ew_splitTrE T LB hleafW ctx.1 ctx.2.1 ctx.2.2.2 _ _ _ _ (shortWords_trIn rtabs.length false g cs)
          (by simp [trInToks]) h _ _ (hH _ _ _ _ _ _) (hH _ _ _ _ _ _) col).trans (by omega)
      · have := hHe l b N g cs h col; omega
      · have := hHe r b N g cs h col; omega
      · have := hfbW (pwOf (DecoNode.cat l r) b, N, h, denToks ctx.2.1 (trInToks rtabs.length b g cs), col); omega
  | dual i =>
      dsimp only
      split_ifs
      · have := hHe i (!b) N g cs h col; omega
      · have := hfbW (pwOf (DecoNode.dual i) b, N, h, denToks ctx.2.1 (trInToks rtabs.length b g cs), col); omega
  | deco k i =>
      dsimp only
      split_ifs
      · have := hHe i b N (g * ctx.1.2.2.getD k 1) cs h col; omega
      · have := hfbW (pwOf (DecoNode.deco k i) b, N, h, denToks ctx.2.1 (trInToks rtabs.length b g cs), col); omega
  | empty =>
      have := hfbW (pwOf DecoNode.empty b, N, h, denToks ctx.2.1 (trInToks rtabs.length b g cs), col)
      dsimp only; omega
  | letter p =>
      have := hfbW (pwOf (DecoNode.letter p) b, N, h, denToks ctx.2.1 (trInToks rtabs.length b g cs), col)
      dsimp only; omega

end CellWeights

/-! ## The pass -/

section Pass

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits) (colBits T LB))
  (LK : ℕ)
  (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))
  (trFbP : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits T LB))

/-- **The cell of the pass at a key and a block**: a read cup, a read cap, a transport of the last letter or a
transport of a current. -/
def restCellProgram (k : Fin (restKeyCard R Gl.length)) (col : Fin M.blocks) :
    Program (RIn T Gl) T.Entry (rinBits T LB Gl) (eBits T LB) :=
  match (restKeyEquiv Gl.length).symm k with
  | .inl (t, (b, g, h)) =>
      if t.val = 0 then cupCellProgram T LB Gl leafP LK cupFbP b g h col
      else if t.val = 1 then capCellProgram T LB Gl leafP LK capFbP b g h col
      else trTCellProgram T LB Gl leafP LK clP trFbP b g h col
  | .inr (b, Ni, g, cs, h) => trHCellProgram T LB Gl leafP LK clP trFbP b (Gl.get Ni) g cs h col

/-- The model of the cell of the pass. -/
def restRaw (leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry) (x : RIn T Gl) (k : Fin (restKeyCard R Gl.length))
    (col : Fin M.blocks) : T.Entry :=
  match (restKeyEquiv Gl.length).symm k with
  | .inl (t, (b, g, h)) =>
      if t.val = 0 then cupRaw T LB Gl cupFbP leafCol x b g h col
      else if t.val = 1 then capRaw T LB Gl capFbP leafCol x b g h col
      else trTRaw T LB Gl clP trFbP leafCol x b g h col
  | .inr (b, Ni, g, cs, h) => trHRaw T LB Gl clP trFbP leafCol x b (Gl.get Ni) g cs h col

variable {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry}

/-- The cell program of the pass of the other line keys computes the raw cell at every key and column. -/
theorem restCellProgram_run (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (k : Fin (restKeyCard R Gl.length)) (col : Fin M.blocks) (x : RIn T Gl) :
    (restCellProgram T LB Gl leafP LK cupFbP capFbP clP trFbP k col).run x =
      restRaw T LB Gl cupFbP capFbP clP trFbP leafCol x k col := by
  unfold restCellProgram restRaw
  rcases (restKeyEquiv Gl.length).symm k with ⟨t, b, g, h⟩ | ⟨b, Ni, g, cs, h⟩
  · dsimp only
    split_ifs
    · exact cupCellProgram_run T LB Gl leafP LK cupFbP hleafP hleafW b g h col x
    · exact capCellProgram_run T LB Gl leafP LK capFbP hleafP hleafW b g h col x
    · exact trTCellProgram_run T LB Gl leafP LK clP trFbP hleafP hleafW b g h col x
  · exact trHCellProgram_run T LB Gl leafP LK clP trFbP hleafP hleafW b (Gl.get Ni) g cs h col x

/-- The constant of the weights of the cells of the pass. -/
def restA (FbW : ℕ) : ℕ := LK * (2 * slotK R + 5) + tensW T LB + compW T LB + FbW + 281

/-- The identity bound plus the composition weight, and the fallback weight, are at most `restA` times the size of the
context plus one. -/
theorem idBound_le (FbW : ℕ) (c : RCtx T) :
    max (idBound T LB (LK := LK) c.1 c.2.2.2 + compW T LB) FbW ≤
      restA T LB LK FbW * ((rctxBits T LB).size c + 1) := by
  obtain ⟨C, sl, nt, ids⟩ := c
  have h1 : (listBitEncoding (tabBits T LB (idKeyCard R))).size ids ≤ (rctxBits T LB).size (C, sl, nt, ids) := by
    simp only [rctxBits, prodBitEncoding_size]; omega
  have h2 : C.1.length ≤ (rctxBits T LB).size (C, sl, nt, ids) := by
    have a := length_le_listBitEncodingSize decoNodeBits C.1
    have b : decoProgramBits.size C.1 ≤ (dctxBits R).size C := by simp only [dctxBits, prodBitEncoding_size]; omega
    have e : decoProgramBits.size C.1 = (listBitEncoding decoNodeBits).size C.1 := rfl
    simp only [rctxBits, prodBitEncoding_size]
    omega
  set s := (rctxBits T LB).size (C, sl, nt, ids)
  have e : restA T LB LK FbW * (s + 1) = restA T LB LK FbW * s + restA T LB LK FbW := by ring
  have h3 : 281 * s ≤ restA T LB LK FbW * s := Nat.mul_le_mul_right _ (by unfold restA; omega)
  unfold idBound
  have : max ((listBitEncoding (tabBits T LB (idKeyCard R))).size ids + LK * (2 * slotK R + 5) + tensW T LB +
      2 * (40 * C.1.length + 100) + compW T LB) FbW ≤ restA T LB LK FbW * s + restA T LB LK FbW := by
    have hA : restA T LB LK FbW = LK * (2 * slotK R + 5) + tensW T LB + compW T LB + FbW + 281 := rfl
    omega
  rw [e]
  exact this

/-- **The pass of the other line keys as a program.** -/
def restPassProgram (FbW : ℕ) : Program (RCtx T × List DecoNode) (List (RestTab T Gl))
    (prodBitEncoding (rctxBits T LB) (listBitEncoding decoNodeBits))
    (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))) :=
  tablePassProgram T LB (rctxBits T LB) decoNodeBits (restKeyCard R Gl.length)
    (restCellProgram T LB Gl leafP LK cupFbP capFbP clP trFbP) (([], [], []), [], [], []) (restA T LB LK FbW + 6)

/-- **The pass of the other line keys as a program is the fold of its cells** on every input. -/
theorem restPassProgram_foldl (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1)) {FbW : ℕ}
    (hcupW : ∀ k, ew T LB (cupFbP.run k) ≤ FbW) (hcapW : ∀ k, ew T LB (capFbP.run k) ≤ FbW)
    (htrW : ∀ k, ew T LB (trFbP.run k) ≤ FbW) (c : RCtx T) (es : List DecoNode) :
    (restPassProgram T LB Gl leafP LK cupFbP capFbP clP trFbP FbW).run (c, es) =
      es.foldl (passModel T LB (rctxBits T LB) decoNodeBits (restKeyCard R Gl.length)
        (restCellProgram T LB Gl leafP LK cupFbP capFbP clP trFbP) c) [] := by
  unfold restPassProgram
  refine tablePassProgram_run_d T LB _ _ _ _ _ (fun c tabs e W htabs k col => ?_) c es
  rw [restCellProgram_run T LB Gl leafP LK cupFbP capFbP clP trFbP hleafP hleafW]
  have hb := idBound_le T LB LK FbW c
  have hA : restA T LB LK FbW * ((rctxBits T LB).size c + 1) ≤
      restA T LB LK FbW * ((rctxBits T LB).size c + decoNodeBits.size e + 1) := Nat.mul_le_mul_left _ (by omega)
  unfold restRaw
  rcases (restKeyEquiv Gl.length).symm k with ⟨t, b, g, h⟩ | ⟨b, Ni, g, cs, h⟩
  · dsimp only
    split_ifs
    · have := ew_cupRaw T LB Gl hleafW cupFbP hcupW ((c, tabs), e) htabs b g h col
      dsimp only at this
      omega
    · have := ew_capRaw T LB Gl hleafW capFbP hcapW ((c, tabs), e) htabs b g h col
      dsimp only at this
      omega
    · have := ew_trTRaw T LB Gl hleafW clP trFbP htrW ((c, tabs), e) htabs b g h col
      dsimp only at this
      omega
  · dsimp only
    have := ew_trHRaw T LB Gl hleafW clP trFbP htrW ((c, tabs), e) htabs b (Gl.get Ni) g cs h col
    dsimp only at this
    omega

end Pass

/-! ## The pass gives the tables of the other line keys -/

section Spec

variable (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (rr : Fin R.letters) (kc : Letter → Fin R.signature.coupons)
  (tinS : ∀ x M, R.signature.input ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr])
  (toutS : ∀ x M, R.signature.output ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [rr, X.letterOf x])
  (LB : LedgerOps Λ) (Gl : List ℕ)
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits) (colBits T LB))
  (LK : ℕ)
  (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))
  (trFbP : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits T LB))

variable {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry}

/-- **The fallbacks of the word nodes are read in their tables**: the read cup, the read cap and the two transports
through the expansion at the nodes read through their expansions. -/
structure FbOK : Prop where
  cup : ∀ j b g h col, Late P j → cupFbP.run (pw (eraseDecorated P) j b, h, DecoSel.den P D (cupSel (j, b) g), col) =
    readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
      (cupSel (j, b) g) col
  cap : ∀ j b g h col, Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
      DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
    capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
      (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col
  trT : ∀ i b g h col, i < P.length → Late P i →
    trFbP.run ((pw (eraseDecorated P) i b).dropLast, lastCur (pw (eraseDecorated P) i b),
      h, DecoSel.den P D (.ref i g (!b)), col) =
    trFallback laws X.letterOf cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
      (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
  trH : ∀ i b N g cs h col, N ∈ Gl → Late P i →
    trFbP.run (pw (eraseDecorated P) i b, N, h, DecoSel.den P D (trIn i b g cs), col) =
    trFallback laws X.letterOf cl tr tp tin tout (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) i b) N h
      (trIn i b g cs) col

end Spec

end SymPlGH.Evaluation.Odd.Record.EvenProg
