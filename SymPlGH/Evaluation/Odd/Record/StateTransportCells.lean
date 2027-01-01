module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestTables
public import SymPlGH.Evaluation.Odd.Record.StateTransportMemoTable

/-!
# The pass of the memo table with the transports read relative to the current

See Section 14.

The cells of the pass of `EvenRestPass` read the letters of the word program only through the fallback program of the
transports at the nodes read through their expansions (`trFbP`): the running currents come from the tables of the data
of the nodes and the identities from the identity tables. So the same cells, with a fallback program computing the
transport whose letters are read relative to the state (`trFallbackS`), compute the steps of the memo table of
`StateTransportMemoTable`:

* `trTRaw_eqS`, `trHRaw_eqS`: the models of the cells of the transports are the steps `memoStepS` at the node after the
  tables;
* `cupRaw_eqS`, `capRaw_eqS`: the models of the cells of the read cups and caps are the steps `memoStepS`, whatever the
  two state transports (the transport coupons and the rail coupons of the strips);
* `restTabsUpToS`, `restTabsUpToS_spec`: the tables of the other line keys node by node, with `memoStepS`, are the keyed
  handles (`memoStepS_congr_line`);
* `FbOKS`, `restPassP_runS`: the pass `restPassProgram` with such fallbacks gives these tables;
* `trTablePS`, `fbOKS_tables`: the fallbacks of the transports are a fixed finite table over the states (`trFbValS`);
* at letter maps ignoring the current, with the rail transport of `EvenMemoCost`, these are `restTabsUpTo` and
  `trTableP` (`restTabsUpToS_const`, `trTablePS_const`).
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
open SymPlGH.Record.Direct.CompileProg (NB BB lensOf lensOf_getD)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The fallback of the transports read on explicit selected words -/

/-- The density of the fallback transport table is the density of the leaf output. -/
theorem trFallbackS_den (T : EvenTables M hsize Λ val)
    (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (carries : Fin R.signature.coupons → Bool)
    (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
      R.Perms → SelWord R → Fin M.blocks → T.Entry)
    (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
    (tp : Letter → ℕ → Fin R.signature.coupons)
    (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
    (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
    {A A' : SelAlg R} (X : Word) (N : ℕ) (h : R.Perms) (σ : A.Sel) (σ' : A'.Sel) (col : Fin M.blocks)
    (hσ : A.den σ = A'.den σ') :
    trFallbackS laws lo cl tr tp tin tout A T couponOut carries leaf X N h σ col =
      trFallbackS laws lo cl tr tp tin tout A' T couponOut carries leaf X N h σ' col := by
  unfold trFallbackS
  rw [hσ]

/-! ## The cells of the transports are the steps -/

section Eq

variable (X : CompressedExpansion R.signature) (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters)
  (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (lr : ℕ → Letter → Fin R.letters) (clr : ℕ → Fin R.letters) (trr : Letter → ℕ → ℕ)
  (tpr : Letter → ℕ → Fin R.signature.coupons)
  (tinr : ∀ x M, R.signature.input (tpr x M) = [lr M x, clr M])
  (toutr : ∀ x M, R.signature.output (tpr x M) = [clr (trr x M), lr M x])
  (LB : LedgerOps Λ) (Gl : List ℕ)
  (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))
  (trFbP : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits
      (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))

variable {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry}

/-- **The model of the cell of a transport of a state is the step of the memo table** at the node after the tables
(Lemmas 14.13 and 14.34), when the fallback program computes the transport read relative to the state. -/
theorem trHRaw_eqS
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    {K : ℕ} (hK : 1 ≤ K) (lens : List ℕ) (vals : List R.Perms) (hC : DCtx.Fits (P, lens, vals) D)
    (sl : List (NodeSlots R)) (hsl : ∀ j, sl.getD j emptySlots = wordSlots K D (P.word j)) (nt : List (NodeTab R))
    (hnt : ∀ i, i < P.length → ntAt nt i = sumTab Gl (wordSum tr D (P.word i)))
    (idTabs : List (IdTab T)) (hidlen : idTabs.length = P.length) (rtabs : List (RestTab T Gl))
    (hj : rtabs.length < P.length) (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hcl : ∀ N ∈ Gl, clP.run N = cl N)
    (hfb : ∀ i b N g cs h col, N ∈ Gl → Late P i →
      trFbP.run (pw (eraseDecorated P) i b, N, h, DecoSel.den P D (trIn i b g cs), col) =
      trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) i b) N h
        (trIn i b g cs) col)
    (b : Bool) (N : ℕ) (hN : N ∈ Gl) (g : R.Perms) (cs : Slot R) (h : R.Perms) (col : Fin M.blocks) :
    trHRaw T LB Gl clP trFbP leafCol ((((P, lens, vals), sl, nt, idTabs), rtabs), P.node rtabs.length) b N g cs h col =
      memoStepS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
        tinr toutr P.length (.trH false rtabs.length b N g cs h col) (lineLook T Gl idTabs rtabs) := by
  have hlen : ∀ i, lens.getD i 0 = P.len i := fun i => by
    rw [show lens = lensOf P from hC.1]; exact lensOf_getD P i
  have hT : ∀ (v : Word), ∀ N ∈ Gl, trW tr v N ∈ Gl := fun v N hN => trW_mem_list tr hG v N hN
  have hfb' : Late P rtabs.length →
      trFbP.run (pwOf (P.node rtabs.length) b, N, h, denToks sl (trInToks rtabs.length b g cs), col) =
        trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
          (pw (eraseDecorated P) rtabs.length b) N h (trIn rtabs.length b g cs) col := by
    intro hl
    have hshort := (len_le_one_of_late P rtabs.length hl).trans hK
    have hsr : ShortRefs P K (trIn rtabs.length b g cs : DecoSel R R.Perms) := by
      simp only [trIn, ShortRefs]
      exact ⟨hshort, trivial⟩
    rw [← pw_late P hl, ← trIn_tokens, denToks_tokens K P D sl hsl _ hsr]
    exact hfb rtabs.length b N g cs h col hN hl
  unfold trHRaw memoStepS trHStepLS
  simp only
  generalize hn : P.node rtabs.length = n at hfb'
  cases n with
  | cat l r =>
      dsimp only
      by_cases h1 : l < rtabs.length <;> by_cases h2 : r < rtabs.length
      · have hlr : DecoSel.len P (trIn rtabs.length b g cs) = P.len l + P.len r + 1 := by
          simp only [trIn, DecoSel.len, List.length_singleton]
          rw [len_cat_node P hn h1 h2]
        cases b
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, hlen]
          have hc := tabApply_trW tr P D Gl nt hnt hG (show r < P.length by omega) false hN
          simp only [Bool.false_eq_true, ↓reduceIte] at hc
          rw [hc, hcl _ (hT _ N hN)]
          refine (trStep_eq cl P D T leaf Gl hleafCol hK lens vals hC sl hsl idTabs hidlen rtabs (P.len l) (P.len r)
            (trW tr (pw (eraseDecorated P) r false) N) (trIn rtabs.length false g cs)
            (⟨trivial, trivial⟩) (by omega) _ _ _ _ h ?_ ?_ col).symm
          · intro _ _
            simp only [mul_one]
            try rfl
          · intro _ _
            rfl
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, hlen]
          have hc := tabApply_trW tr P D Gl nt hnt hG (show l < P.length by omega) true hN
          simp only [↓reduceIte] at hc
          rw [hc, hcl _ (hT _ N hN)]
          refine (trStep_eq cl P D T leaf Gl hleafCol hK lens vals hC sl hsl idTabs hidlen rtabs (P.len r) (P.len l)
            (trW tr (pw (eraseDecorated P) l true) N) (trIn rtabs.length true g cs)
            (⟨trivial, trivial⟩) (by omega) _ _ _ _ h ?_ ?_ col).symm
          · intro _ _
            simp only [mul_one]
            try rfl
          · intro _ _
            rfl
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        rfl
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        rfl
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact hfb' (late_of_node hn ⟨h1, h2⟩)
  | dual i =>
      dsimp only
      by_cases h1 : i < rtabs.length
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        rfl
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        exact hfb' (late_of_node hn h1)
  | deco k i =>
      dsimp only
      by_cases h1 : i < rtabs.length
      · simp only [h1, ↓reduceIte, ↓reduceDIte, ← hC.2]
        rfl
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        exact hfb' (late_of_node hn h1)
  | empty => exact hfb' (late_of_node hn trivial)
  | letter p => exact hfb' (late_of_node hn trivial)

/-- **The model of the cell of a transport of the last letter is the step of the memo table** at the node after the
tables (Lemmas 14.13 and 14.34), when the fallback program computes the transport read relative to the state. -/
theorem trTRaw_eqS
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    {K : ℕ} (hK : 1 ≤ K) (lens : List ℕ) (vals : List R.Perms) (hC : DCtx.Fits (P, lens, vals) D)
    (sl : List (NodeSlots R)) (hsl : ∀ j, sl.getD j emptySlots = wordSlots K D (P.word j)) (nt : List (NodeTab R))
    (hnt : ∀ i, i < P.length → ntAt nt i = sumTab Gl (wordSum tr D (P.word i)))
    (idTabs : List (IdTab T)) (hidlen : idTabs.length = P.length) (rtabs : List (RestTab T Gl))
    (hj : rtabs.length < P.length) (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl)
    (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl) (hcl : ∀ N ∈ Gl, clP.run N = cl N)
    (hfb : ∀ i b g h col, i < P.length → Late P i →
      trFbP.run ((pw (eraseDecorated P) i b).dropLast, lastCur (pw (eraseDecorated P) i b),
        h, DecoSel.den P D (.ref i g (!b)), col) =
      trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col)
    (b : Bool) (g h : R.Perms) (col : Fin M.blocks) :
    trTRaw T LB Gl clP trFbP leafCol ((((P, lens, vals), sl, nt, idTabs), rtabs), P.node rtabs.length) b g h col =
      memoStepS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
        tinr toutr P.length (.trT false rtabs.length b g h col) (lineLook T Gl idTabs rtabs) := by
  have hlen : ∀ i, lens.getD i 0 = P.len i := fun i => by
    rw [show lens = lensOf P from hC.1]; exact lensOf_getD P i
  have hT : ∀ (v : Word), ∀ N ∈ Gl, trW tr v N ∈ Gl := fun v N hN => trW_mem_list tr hG v N hN
  have hfb' : Late P rtabs.length →
      trFbP.run ([], lastCurOfNode (P.node rtabs.length), h, denToks sl [refTok rtabs.length g (!b)], col) =
        trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
          (pw (eraseDecorated P) rtabs.length b).dropLast (lastCur (pw (eraseDecorated P) rtabs.length b)) h
          (.ref rtabs.length g (!b)) col := by
    intro hl
    have hshort := (len_le_one_of_late P rtabs.length hl).trans hK
    rw [← pw_late_dropLast P hl b, ← lastCur_late P hl b,
      show [refTok rtabs.length g (!b)] = (DecoSel.ref rtabs.length g (!b) : DecoSel R R.Perms).tokens from rfl,
      denToks_tokens K P D sl hsl (DecoSel.ref rtabs.length g (!b)) hshort]
    exact hfb rtabs.length b g h col hj hl
  unfold trTRaw memoStepS trTStepLS
  simp only
  generalize hn : P.node rtabs.length = n at hfb'
  cases n with
  | cat l r =>
      dsimp only
      by_cases h1 : l < rtabs.length <;> by_cases h2 : r < rtabs.length
      · have hji : P.len rtabs.length = P.len l + P.len r := len_cat_node P hn h1 h2
        cases b
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, hlen]
          by_cases hz : P.len r = 0
          · simp only [hz, ↓reduceIte]
            rfl
          · simp only [hz, ↓reduceIte, lastSel_slots P D sl hsl r g true]
            rcases ((sl.getD r emptySlots).2.1.map (DecoSel.moveSlot g)) with _ | cs
            · rfl
            · dsimp only
              have hc := tabApply_trW_dropLast tr P D Gl nt hnt hG hlast (show r < P.length by omega) false
              simp only [Bool.false_eq_true, ↓reduceIte] at hc
              rw [hc, hcl _ (hT _ _ (hlast r (by omega) false)), List.length_dropLast, length_pw_erase]
              refine (trStep_eq cl P D T leaf Gl hleafCol hK lens vals hC sl hsl idTabs hidlen rtabs (P.len l)
                (P.len r - 1)
                (trW tr (pw (eraseDecorated P) r false).dropLast (lastCur (pw (eraseDecorated P) r false)))
                (.ref rtabs.length g true) trivial
                (by simp only [DecoSel.len]; omega) _ _ _ _ h ?_ ?_ col).symm
              · intro _ _
                simp only [mul_one]
                try rfl
              · intro _ _
                rfl
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, hlen]
          by_cases hz : P.len l = 0
          · simp only [hz, ↓reduceIte]
            rfl
          · simp only [hz, ↓reduceIte, lastSel_slots P D sl hsl l g false, Bool.false_eq_true]
            rcases ((sl.getD l emptySlots).2.2.map (DecoSel.moveSlot g)) with _ | cs
            · rfl
            · dsimp only
              have hc := tabApply_trW_dropLast tr P D Gl nt hnt hG hlast (show l < P.length by omega) true
              simp only [↓reduceIte] at hc
              rw [hc, hcl _ (hT _ _ (hlast l (by omega) true)), List.length_dropLast, length_pw_erase]
              refine (trStep_eq cl P D T leaf Gl hleafCol hK lens vals hC sl hsl idTabs hidlen rtabs (P.len r)
                (P.len l - 1) (trW tr (pw (eraseDecorated P) l true).dropLast (lastCur (pw (eraseDecorated P) l true)))
                (.ref rtabs.length g false) trivial
                (by simp only [DecoSel.len]; omega) _ _ _ _ h ?_ ?_ col).symm
              · intro _ _
                simp only [mul_one]
                try rfl
              · intro _ _
                rfl
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        rfl
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        rfl
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact hfb' (late_of_node hn ⟨h1, h2⟩)
  | dual i =>
      dsimp only
      by_cases h1 : i < rtabs.length
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        rfl
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        exact hfb' (late_of_node hn h1)
  | deco k i =>
      dsimp only
      by_cases h1 : i < rtabs.length
      · simp only [h1, ↓reduceIte, ↓reduceDIte, ← hC.2]
        rfl
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        exact hfb' (late_of_node hn h1)
  | empty => exact hfb' (late_of_node hn trivial)
  | letter p => exact hfb' (late_of_node hn trivial)

variable (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))

/-- **The model of the cell of a read cup is the step of the memo table** at the read cup of the node after the tables,
reading the tables at the line keys (Lemma 14.37), the transports read relative to the state. -/
theorem cupRaw_eqS
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    {K : ℕ} (hK : 1 ≤ K) (lens : List ℕ) (vals : List R.Perms) (hC : DCtx.Fits (P, lens, vals) D)
    (sl : List (NodeSlots R)) (hsl : ∀ j, sl.getD j emptySlots = wordSlots K D (P.word j)) (nt : List (NodeTab R))
    (idTabs : List (IdTab T)) (hidlen : idTabs.length = P.length) (rtabs : List (RestTab T Gl))
    (hfb : ∀ j b g h col, Late P j → cupFbP.run (pw (eraseDecorated P) j b, h, DecoSel.den P D (cupSel (j, b) g), col) =
      readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col)
    (b : Bool) (g h : R.Perms) (col : Fin M.blocks) :
    cupRaw T LB Gl cupFbP leafCol ((((P, lens, vals), sl, nt, idTabs), rtabs), P.node rtabs.length) b g h col =
      memoStepS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
        tinr toutr P.length (.cup rtabs.length b g h col) (lineLook T Gl idTabs rtabs) := by
  have hlen : ∀ i, lens.getD i 0 = P.len i := fun i => by
    rw [show lens = lensOf P from hC.1]; exact lensOf_getD P i
  have hfb' : Late P rtabs.length →
      cupFbP.run (pwOf (P.node rtabs.length) b, h, denToks sl (cupToks rtabs.length g b), col) =
        readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH
          (pw (eraseDecorated P) rtabs.length b) h (cupSel (rtabs.length, b) g) col := by
    intro hl
    have hshort := (len_le_one_of_late P rtabs.length hl).trans hK
    have hsr : ShortRefs P K (cupSel (rtabs.length, b) g : DecoSel R R.Perms) := by
      simp only [cupSel, ShortRefs]
      exact ⟨hshort, hshort⟩
    rw [← pw_late P hl, ← cupSel_tokens, denToks_tokens K P D sl hsl _ hsr]
    exact hfb rtabs.length b g h col hl
  unfold cupRaw memoStepS
  simp only
  generalize hn : P.node rtabs.length = n at hfb'
  cases n with
  | cat l r =>
      dsimp only
      by_cases h1 : l < rtabs.length <;> by_cases h2 : r < rtabs.length
      · cases b
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, hlen]
          exact (readCupStep_eq P D T leaf Gl hleafCol lens vals hC idTabs hidlen rtabs (P.len l) (P.len r)
            (cupSel (rtabs.length, false) g) (noDupRef_cupSel _ _)
            (fun h' _ c' => lineLook T Gl idTabs rtabs (.cup l false g h' c'))
            (fun h' _ c' => lineLook T Gl idTabs rtabs (.cup r false g h' c'))
            (restAt T Gl rtabs l (.inl (0, (false, g, h)))) (restAt T Gl rtabs r (.inl (0, (false, g, 1)))) h
            (fun _ _ => rfl) (fun _ _ => rfl) col).symm
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, hlen]
          exact (readCupStep_eq P D T leaf Gl hleafCol lens vals hC idTabs hidlen rtabs (P.len r) (P.len l)
            (cupSel (rtabs.length, true) g) (noDupRef_cupSel _ _)
            (fun h' _ c' => lineLook T Gl idTabs rtabs (.cup r true g h' c'))
            (fun h' _ c' => lineLook T Gl idTabs rtabs (.cup l true g h' c'))
            (restAt T Gl rtabs r (.inl (0, (true, g, h)))) (restAt T Gl rtabs l (.inl (0, (true, g, 1)))) h
            (fun _ _ => rfl) (fun _ _ => rfl) col).symm
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        rfl
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        rfl
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact hfb' (late_of_node hn ⟨h1, h2⟩)
  | dual i =>
      dsimp only
      by_cases h1 : i < rtabs.length
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        rfl
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        exact hfb' (late_of_node hn h1)
  | deco k i =>
      dsimp only
      by_cases h1 : i < rtabs.length
      · simp only [h1, ↓reduceIte, ↓reduceDIte, ← hC.2]
        rfl
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        exact hfb' (late_of_node hn h1)
  | empty => exact hfb' (late_of_node hn trivial)
  | letter p => exact hfb' (late_of_node hn trivial)

/-- **The model of the cell of a read cap is the step of the memo table** at the read cap of the node after the tables,
reading the tables at the line keys (Lemma 14.37), the transports read relative to the state. -/
theorem capRaw_eqS
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    {K : ℕ} (hK : 1 ≤ K) (lens : List ℕ) (vals : List R.Perms) (hC : DCtx.Fits (P, lens, vals) D)
    (sl : List (NodeSlots R)) (hsl : ∀ j, sl.getD j emptySlots = wordSlots K D (P.word j)) (nt : List (NodeTab R))
    (idTabs : List (IdTab T)) (hidlen : idTabs.length = P.length) (rtabs : List (RestTab T Gl))
    (hfb : ∀ j b g h col, Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (b : Bool) (g h : R.Perms) (col : Fin M.blocks) :
    capRaw T LB Gl capFbP leafCol ((((P, lens, vals), sl, nt, idTabs), rtabs), P.node rtabs.length) b g h col =
      memoStepS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
        tinr toutr P.length (.cap rtabs.length b g h col) (lineLook T Gl idTabs rtabs) := by
  have hlen : ∀ i, lens.getD i 0 = P.len i := fun i => by
    rw [show lens = lensOf P from hC.1]; exact lensOf_getD P i
  have hfb' : Late P rtabs.length →
      capFbP.run (pwOf (P.node rtabs.length) b, h, denToks sl (capToks rtabs.length (h⁻¹ * g) b),
        denToks sl (capToks rtabs.length g b), col) =
        capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf
          (pw (eraseDecorated P) rtabs.length b) h (capSel (rtabs.length, b) (h⁻¹ * g)) (capSel (rtabs.length, b) g)
          col := by
    intro hl
    have hshort := (len_le_one_of_late P rtabs.length hl).trans hK
    have hsr : ∀ g' : R.Perms, ShortRefs P K (capSel (rtabs.length, b) g' : DecoSel R R.Perms) := by
      intro g'
      simp only [capSel, ShortRefs]
      exact ⟨hshort, hshort⟩
    rw [← pw_late P hl, ← capSel_tokens, ← capSel_tokens, denToks_tokens K P D sl hsl _ (hsr _),
      denToks_tokens K P D sl hsl _ (hsr _)]
    exact hfb rtabs.length b g h col hl
  unfold capRaw memoStepS
  simp only
  generalize hn : P.node rtabs.length = n at hfb'
  cases n with
  | cat l r =>
      dsimp only
      by_cases h1 : l < rtabs.length <;> by_cases h2 : r < rtabs.length
      · cases b
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, hlen]
          exact (readCapStep_eq P D T leaf Gl hleafCol lens vals hC idTabs hidlen rtabs (P.len l) (P.len r)
            (capSel (rtabs.length, false) (h⁻¹ * g)) (capSel (rtabs.length, false) g) (noDupRef_capSel _ _)
            (fun h' _ _ c' => lineLook T Gl idTabs rtabs (.cap l false g h' c'))
            (fun h' _ _ c' => lineLook T Gl idTabs rtabs (.cap r false g h' c'))
            (restAt T Gl rtabs l (.inl (1, (false, g, h)))) (restAt T Gl rtabs r (.inl (1, (false, g, 1)))) h
            (fun _ _ _ => rfl) (fun _ _ _ => rfl) col).symm
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, hlen]
          exact (readCapStep_eq P D T leaf Gl hleafCol lens vals hC idTabs hidlen rtabs (P.len r) (P.len l)
            (capSel (rtabs.length, true) (h⁻¹ * g)) (capSel (rtabs.length, true) g) (noDupRef_capSel _ _)
            (fun h' _ _ c' => lineLook T Gl idTabs rtabs (.cap r true g h' c'))
            (fun h' _ _ c' => lineLook T Gl idTabs rtabs (.cap l true g h' c'))
            (restAt T Gl rtabs r (.inl (1, (true, g, h)))) (restAt T Gl rtabs l (.inl (1, (true, g, 1)))) h
            (fun _ _ _ => rfl) (fun _ _ _ => rfl) col).symm
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        rfl
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        rfl
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact hfb' (late_of_node hn ⟨h1, h2⟩)
  | dual i =>
      dsimp only
      by_cases h1 : i < rtabs.length
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        rfl
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        exact hfb' (late_of_node hn h1)
  | deco k i =>
      dsimp only
      by_cases h1 : i < rtabs.length
      · simp only [h1, ↓reduceIte, ↓reduceDIte, ← hC.2]
        rfl
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        exact hfb' (late_of_node hn h1)
  | empty => exact hfb' (late_of_node hn trivial)
  | letter p => exact hfb' (late_of_node hn trivial)

end Eq

/-! ## The tables of the other line keys -/

section Model

variable (X : CompressedExpansion R.signature) (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters)
  (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (lr : ℕ → Letter → Fin R.letters) (clr : ℕ → Fin R.letters) (trr : Letter → ℕ → ℕ)
  (tpr : Letter → ℕ → Fin R.signature.coupons)
  (tinr : ∀ x M, R.signature.input (tpr x M) = [lr M x, clr M])
  (toutr : ∀ x M, R.signature.output (tpr x M) = [clr (trr x M), lr M x])

set_option linter.unusedSimpArgs false in
/-- **The step at a line key reads the table only at line keys of smaller rank** (Lemma 14.37). -/
theorem memoStepS_congr_line (n : ℕ) (G : Finset ℕ) (hG : ∀ x N, N ∈ G → tr x N ∈ G)
    (hlast : ∀ x, x < n → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ G)
    (k : MemoKey R M.blocks) (hk : k.Good n G) (hl : IsLine k) (f f' : MemoKey R M.blocks → T.Entry)
    (hag : ∀ k' : MemoKey R M.blocks, k'.Good n G → IsLine k' → k'.rank n < k.rank n → f k' = f' k') :
    memoStepS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
        tinr toutr n k f =
      memoStepS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
        tinr toutr n k f' := by
  cases k with
  | idRef j g b h col =>
      have hj : j < n := hk
      have hrec : ∀ x, x < j → ∀ g' b' h' c', f (.idRef x g' b' h' c') = f' (.idRef x g' b' h' c') :=
        fun x hx g' b' h' c' => hag _ (show x < n by omega) trivial (show x < j from hx)
      unfold memoStepS
      cases P.node j <;> dsimp only <;> (try split_ifs) <;> (try simp (disch := assumption) only [hrec])
  | cup j b g h col =>
      have hj : j < n := hk
      have hrec : ∀ x, x < j → ∀ b' g' h' c', f (.cup x b' g' h' c') = f' (.cup x b' g' h' c') :=
        fun x hx b' g' h' c' => hag _ (show x < n by omega) trivial (show n + x < n + j by omega)
      have hid : ∀ x g' b' h' c', x < n → f (.idRef x g' b' h' c') = f' (.idRef x g' b' h' c') :=
        fun x g' b' h' c' hx => hag _ hx trivial (show x < n + j by omega)
      unfold memoStepS
      rw [idSelF_congr P D T leaf hid]
      cases P.node j <;> dsimp only <;> (try split_ifs) <;> (try simp (disch := assumption) only [hrec])
  | cap j b g h col =>
      have hj : j < n := hk
      have hrec : ∀ x, x < j → ∀ b' g' h' c', f (.cap x b' g' h' c') = f' (.cap x b' g' h' c') :=
        fun x hx b' g' h' c' => hag _ (show x < n by omega) trivial (show n + x < n + j by omega)
      have hid : ∀ x g' b' h' c', x < n → f (.idRef x g' b' h' c') = f' (.idRef x g' b' h' c') :=
        fun x g' b' h' c' hx => hag _ hx trivial (show x < n + j by omega)
      unfold memoStepS
      rw [idSelF_congr P D T leaf hid]
      cases P.node j <;> dsimp only <;> (try split_ifs) <;> (try simp (disch := assumption) only [hrec])
  | trT rail i b g h col =>
      cases rail with
      | true => exact absurd hl id
      | false =>
          have hi : i < n := hk
          have hrecT : ∀ x, x < i → ∀ b' g' h' c', f (.trT false x b' g' h' c') = f' (.trT false x b' g' h' c') :=
            fun x hx b' g' h' c' => hag _ (show x < n by omega) trivial (show n + x < n + i by omega)
          have hrecH : ∀ x, x < i → ∀ b' N', N' ∈ G → ∀ g' cs' h' c',
              f (.trH false x b' N' g' cs' h' c') = f' (.trH false x b' N' g' cs' h' c') :=
            fun x hx b' N' hN g' cs' h' c' => hag _ ⟨show x < n by omega, hN⟩ trivial (show n + x < n + i by omega)
          have hid : ∀ x g' b' h' c', x < n → f (.idRef x g' b' h' c') = f' (.idRef x g' b' h' c') :=
            fun x g' b' h' c' hx => hag _ hx trivial (show x < n + i by omega)
          exact trTStepLS_congr lo cl tr tp tin tout P D T couponOut carries leaf n G hG false i b g h col
            (fun x hx b => hlast x (by omega) b) hrecT hrecH hid
  | trH rail i b N g cs h col =>
      cases rail with
      | true => exact absurd hl id
      | false =>
          obtain ⟨hi, hN⟩ := hk
          have hrecH : ∀ x, x < i → ∀ b' N', N' ∈ G → ∀ g' cs' h' c',
              f (.trH false x b' N' g' cs' h' c') = f' (.trH false x b' N' g' cs' h' c') :=
            fun x hx b' N' hN g' cs' h' c' => hag _ ⟨show x < n by omega, hN⟩ trivial (show n + x < n + i by omega)
          have hid : ∀ x g' b' h' c', x < n → f (.idRef x g' b' h' c') = f' (.idRef x g' b' h' c') :=
            fun x g' b' h' c' hx => hag _ hx trivial (show x < n + i by omega)
          exact trHStepLS_congr lo cl tr tp tin tout P D T couponOut carries leaf n G hG false i b N g cs h col hN
            hrecH hid

variable (Gl : List ℕ) (idTabs : List (IdTab T))

/-- The table of the other line keys of the node `j` from the tables before it: the step at every key. -/
def restTabOfS (rtabs : List (RestTab T Gl)) (j : ℕ) : RestTab T Gl := fun k col =>
  memoStepS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr tinr
    toutr P.length (keyOf Gl j ((restKeyEquiv Gl.length).symm k) col) (lineLook T Gl idTabs rtabs)

/-- **The tables of the other line keys of the first `m` nodes**, with the transports read relative to the state. -/
def restTabsUpToS : ℕ → List (RestTab T Gl)
  | 0 => []
  | m + 1 => restTabsUpToS m ++
      [restTabOfS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr tinr
        toutr Gl idTabs (restTabsUpToS m) m]

/-- The rest tables up to `m` have length `m`. -/
theorem length_restTabsUpToS : ∀ m, (restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut
    carries leaf letterH lr clr trr tpr tinr toutr Gl idTabs m).length = m
  | 0 => rfl
  | m + 1 => by simp [restTabsUpToS, length_restTabsUpToS m]

/-- Extending the rest tables keeps the earlier entries. -/
theorem restTabsUpToS_succ_at (m i : ℕ) (hi : i < m) :
    restAt T Gl (restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr
      trr tpr tinr toutr Gl idTabs (m + 1)) i =
    restAt T Gl (restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr
      trr tpr tinr toutr Gl idTabs m) i := by
  simp only [restTabsUpToS]
  exact restAt_append T Gl _ _ (by rw [length_restTabsUpToS]; exact hi)

/-- The last of the extended rest tables is the table at the new key. -/
theorem restTabsUpToS_succ_last (m : ℕ) (key : RestKey R Gl.length) (col : Fin M.blocks) :
    restAt T Gl (restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr
      trr tpr tinr toutr Gl idTabs (m + 1)) m key col =
    restTabOfS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr tinr
      toutr Gl idTabs (restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH
        lr clr trr tpr tinr toutr Gl idTabs m) m (restKeyEquiv Gl.length key) col := by
  simp only [restTabsUpToS]
  have := restAt_last T Gl (restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf
    letterH lr clr trr tpr tinr toutr Gl idTabs m) (restTabOfS X lo cl tr tp tin tout P D letterCup letterCap hF T
    couponOut carries leaf letterH lr clr trr tpr tinr toutr Gl idTabs (restTabsUpToS X lo cl tr tp tin tout P D
    letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr tinr toutr Gl idTabs m) m) key col
  rwa [length_restTabsUpToS] at this

/-- The value of a line key, with the transports read relative to the state. -/
abbrev evalKS := evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr
  trr tpr tinr toutr

/-- **The tables of the other line keys are the keyed handles** (Lemma 14.37), with the transports read relative to the
state: after the pass over the first `m` nodes, the tables read at every line key of the program whose state is listed
and whose node, for the other keys, comes before `m` give its value. -/
theorem restTabsUpToS_spec (hid : ∀ i, i < P.length → ∀ g b h, lookCol T idTabs i g b h =
      fun col => idRefD P D T leaf i g b h col)
    (hG : ∀ x N, N ∈ Gl.toFinset → tr x N ∈ Gl.toFinset)
    (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl.toFinset) :
    ∀ m : ℕ, ∀ k : MemoKey R M.blocks, k.Good P.length Gl.toFinset → IsLine k → (∀ i, restNode k = some i → i < m) →
      lineLook T Gl idTabs (restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf
        letterH lr clr trr tpr tinr toutr Gl idTabs m) k =
      evalKS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr tinr
        toutr k := by
  intro m
  induction m with
  | zero =>
      intro k hk hl hn
      cases k with
      | idRef j g b h col =>
          exact congrFun (hid j hk g b h) col
      | cup j b g h col => exact absurd (hn j rfl) (Nat.not_lt_zero j)
      | cap j b g h col => exact absurd (hn j rfl) (Nat.not_lt_zero j)
      | trT rail i b g h col => exact absurd (hn i rfl) (Nat.not_lt_zero i)
      | trH rail i b N g cs h col => exact absurd (hn i rfl) (Nat.not_lt_zero i)
  | succ m ih =>
      intro k hk hl hn
      have hold : ∀ k' : MemoKey R M.blocks, k'.Good P.length Gl.toFinset → IsLine k' →
          (∀ i, restNode k' = some i → i < m) →
          lineLook T Gl idTabs (restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf
            letterH lr clr trr tpr tinr toutr Gl idTabs (m + 1)) k' =
            evalKS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
              tinr toutr k' := by
        intro k' hk' hl' hn'
        rw [← ih k' hk' hl' hn']
        cases k' with
        | idRef j g b h col => rfl
        | cup j b g h col =>
            simp only [lineLook]
            rw [restTabsUpToS_succ_at X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH
              lr clr trr tpr tinr toutr Gl idTabs m j (hn' j rfl)]
        | cap j b g h col =>
            simp only [lineLook]
            rw [restTabsUpToS_succ_at X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH
              lr clr trr tpr tinr toutr Gl idTabs m j (hn' j rfl)]
        | trT rail i b g h col =>
            cases rail
            · simp only [lineLook]
              rw [restTabsUpToS_succ_at X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf
                letterH lr clr trr tpr tinr toutr Gl idTabs m i (hn' i rfl)]
            · rfl
        | trH rail i b N g cs h col =>
            cases rail
            · simp only [lineLook]
              rw [restTabsUpToS_succ_at X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf
                letterH lr clr trr tpr tinr toutr Gl idTabs m i (hn' i rfl)]
            · rfl
      have hnew : ∀ (key : RestKey R Gl.length) (col : Fin M.blocks), (keyOf Gl m key col).Good P.length Gl.toFinset →
          restAt T Gl (restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH
            lr clr trr tpr tinr toutr Gl idTabs (m + 1)) m key col =
          evalKS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr tinr
            toutr (keyOf Gl m key col) := by
        intro key col hgood
        rw [restTabsUpToS_succ_last]
        have hline : IsLine (keyOf Gl m key col) := by
          rcases key with ⟨t, b, g, h⟩ | ⟨b, Ni, g, cs, h⟩
          · simp only [keyOf]; split_ifs <;> trivial
          · trivial
        have hrank : (keyOf Gl m key col).rank P.length = P.length + m := by
          rcases key with ⟨t, b, g, h⟩ | ⟨b, Ni, g, cs, h⟩
          · simp only [keyOf]; split_ifs <;> rfl
          · rfl
        simp only [restTabOfS, Equiv.symm_apply_apply]
        rw [memoStepS_congr_line X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr
          clr trr tpr tinr toutr P.length Gl.toFinset hG hlast _ hgood hline _
          (evalKS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr tinr
            toutr)
          (fun k' hk' hl' hr => ih k' hk' hl' fun i hi => ?_)]
        · exact memoStepS_evalKey X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr
            clr trr tpr tinr toutr P.length _
        · rw [hrank] at hr
          cases k' with
          | idRef j g b h col => simp [restNode] at hi
          | cup j b g h col =>
              simp only [restNode, Option.some.injEq] at hi
              subst hi
              simp only [MemoKey.rank, MemoKey.node] at hr ⊢
              omega
          | cap j b g h col =>
              simp only [restNode, Option.some.injEq] at hi
              subst hi
              simp only [MemoKey.rank, MemoKey.node] at hr ⊢
              omega
          | trT rail i' b g h col =>
              simp only [restNode, Option.some.injEq] at hi
              subst hi
              simp only [MemoKey.rank, MemoKey.node] at hr ⊢
              omega
          | trH rail i' b N g cs h col =>
              simp only [restNode, Option.some.injEq] at hi
              subst hi
              simp only [MemoKey.rank, MemoKey.node] at hr ⊢
              omega
      cases k with
      | idRef j g b h col => exact hold _ hk hl (by simp [restNode])
      | cup j b g h col =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp (hn j rfl) with hj | rfl
          · exact hold _ hk hl (by intro i hi; simp only [restNode, Option.some.injEq] at hi; subst hi; exact hj)
          · exact hnew (.inl (0, (b, g, h))) col hk
      | cap j b g h col =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp (hn j rfl) with hj | rfl
          · exact hold _ hk hl (by intro i hi; simp only [restNode, Option.some.injEq] at hi; subst hi; exact hj)
          · exact hnew (.inl (1, (b, g, h))) col hk
      | trT rail i b g h col =>
          cases rail with
          | true => exact absurd hl id
          | false =>
              rcases Nat.lt_succ_iff_lt_or_eq.mp (hn i rfl) with hi | rfl
              · exact hold _ hk hl
                  (by intro i' hi'; simp only [restNode, Option.some.injEq] at hi'; subst hi'; exact hi)
              · exact hnew (.inl (2, (b, g, h))) col hk
      | trH rail i b N g cs h col =>
          cases rail with
          | true => exact absurd hl id
          | false =>
              rcases Nat.lt_succ_iff_lt_or_eq.mp (hn i rfl) with hi | rfl
              · exact hold _ hk hl
                  (by intro i' hi'; simp only [restNode, Option.some.injEq] at hi'; subst hi'; exact hi)
              · have hN : N ∈ Gl := List.mem_toFinset.mp hk.2
                have hidx : Gl.idxOf N < Gl.length := List.idxOf_lt_length_of_mem hN
                have hkey : keyOf Gl i (.inr (b, ⟨Gl.idxOf N, hidx⟩, g, cs, h)) col = .trH false i b N g cs h col := by
                  simp only [keyOf, List.get_eq_getElem, List.getElem_idxOf hidx]
                have := hnew (.inr (b, ⟨Gl.idxOf N, hidx⟩, g, cs, h)) col (by rw [hkey]; exact hk)
                rw [hkey] at this
                simp only [lineLook, hidx, ↓reduceDIte]
                exact this

end Model

/-! ## The pass gives the tables -/

section Spec

variable (X : CompressedExpansion R.signature) (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters)
  (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (lr : ℕ → Letter → Fin R.letters) (clr : ℕ → Fin R.letters) (trr : Letter → ℕ → ℕ)
  (tpr : Letter → ℕ → Fin R.signature.coupons)
  (tinr : ∀ x M, R.signature.input (tpr x M) = [lr M x, clr M])
  (toutr : ∀ x M, R.signature.output (tpr x M) = [clr (trr x M), lr M x])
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
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits
      (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))

variable {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry}

/-- **The fallbacks of the word nodes are read in their tables**, the transports read relative to the state: the read
cup, the read cap and the two transports through the expansion at the nodes read through their expansions. -/
structure FbOKS : Prop where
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
    trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
      (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
  trH : ∀ i b N g cs h col, N ∈ Gl → Late P i →
    trFbP.run (pw (eraseDecorated P) i b, N, h, DecoSel.den P D (trIn i b g cs), col) =
    trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) i b) N h
      (trIn i b g cs) col

/-- The rest passage of the first `m` keys is the rest tables up to `m`. -/
theorem restPass_takeS (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    {K : ℕ} (hK : 1 ≤ K) (lens : List ℕ) (vals : List R.Perms) (hC : DCtx.Fits (P, lens, vals) D)
    (sl : List (NodeSlots R)) (hsl : ∀ j, sl.getD j emptySlots = wordSlots K D (P.word j)) (nt : List (NodeTab R))
    (hnt : ∀ i, i < P.length → ntAt nt i = sumTab Gl (wordSum tr D (P.word i)))
    (idTabs : List (IdTab T)) (hidlen : idTabs.length = P.length)
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hcl : ∀ N ∈ Gl, clP.run N = cl N)
    (hfb : FbOKS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH LB Gl cupFbP capFbP
      trFbP) :
    ∀ m, m ≤ P.length → (List.take m P).foldl (passModel T LB (rctxBits T LB) decoNodeBits (restKeyCard R Gl.length)
      (restCellProgram T LB Gl leafP LK cupFbP capFbP clP trFbP) ((P, lens, vals), sl, nt, idTabs)) [] =
      restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
        tinr toutr Gl idTabs m
  | 0, _ => rfl
  | m + 1, hm => by
      rw [List.take_add_one, List.foldl_append, restPass_takeS hleafP hleafW hleafCol hK lens vals hC sl hsl nt hnt
        idTabs hidlen hG hlast hcl hfb m (by omega), List.getElem?_eq_getElem (by omega)]
      simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, passModel, restTabsUpToS]
      congr 1
      refine congrArg (fun x => [x]) ?_
      have hlen := length_restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf
        letterH lr clr trr tpr tinr toutr Gl idTabs m
      set rt := restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr
        trr tpr tinr toutr Gl idTabs m
      have hnode : P[m]'(by omega) = P.node rt.length := by
        rw [hlen]
        simp [DecoProgram.node, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m < P.length by omega)]
      have hj : rt.length < P.length := by omega
      funext k col
      rw [hnode, restCellProgram_run T LB Gl leafP LK cupFbP capFbP clP trFbP hleafP hleafW]
      simp only [restTabOfS]
      rw [← hlen]
      unfold restRaw keyOf
      rcases (restKeyEquiv Gl.length).symm k with ⟨t, b, g, h⟩ | ⟨b, Ni, g, cs, h⟩
      · dsimp only
        split_ifs
        · exact cupRaw_eqS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr
            tpr tinr toutr LB Gl cupFbP hleafCol hK lens vals hC sl hsl nt idTabs hidlen rt hfb.cup b g h col
        · exact capRaw_eqS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr
            tpr tinr toutr LB Gl capFbP hleafCol hK lens vals hC sl hsl nt idTabs hidlen rt hfb.cap b g h col
        · exact trTRaw_eqS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr
            tpr tinr toutr LB Gl clP trFbP hleafCol hK lens vals hC sl hsl nt hnt idTabs hidlen rt hj hG hlast hcl
            hfb.trT b g h col
      · exact trHRaw_eqS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr
          tpr tinr toutr LB Gl clP trFbP hleafCol hK lens vals hC sl hsl nt hnt idTabs hidlen rt hj hG hcl hfb.trH b
          (Gl.get Ni) (List.get_mem Gl Ni) g cs h col

/-- **The pass of the other line keys as a program gives their tables** (Lemma 14.37), with a fallback program computing
the transports read relative to the state. -/
theorem restPassP_runS (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    {FbW : ℕ} (hcupW : ∀ k, ew T LB (cupFbP.run k) ≤ FbW) (hcapW : ∀ k, ew T LB (capFbP.run k) ≤ FbW)
    (htrW : ∀ k, ew T LB (trFbP.run k) ≤ FbW)
    {K : ℕ} (hK : 1 ≤ K) (lens : List ℕ) (vals : List R.Perms) (hC : DCtx.Fits (P, lens, vals) D)
    (sl : List (NodeSlots R)) (hsl : ∀ j, sl.getD j emptySlots = wordSlots K D (P.word j)) (nt : List (NodeTab R))
    (hnt : ∀ i, i < P.length → ntAt nt i = sumTab Gl (wordSum tr D (P.word i)))
    (idTabs : List (IdTab T)) (hidlen : idTabs.length = P.length)
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hcl : ∀ N ∈ Gl, clP.run N = cl N)
    (hfb : FbOKS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH LB Gl cupFbP capFbP
      trFbP) :
    (restPassProgram T LB Gl leafP LK cupFbP capFbP clP trFbP FbW).run (((P, lens, vals), sl, nt, idTabs), P) =
      restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
        tinr toutr Gl idTabs P.length := by
  rw [restPassProgram_foldl T LB Gl leafP LK cupFbP capFbP clP trFbP hleafP hleafW hcupW hcapW htrW]
  have := restPass_takeS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr
    tpr tinr toutr LB Gl leafP LK cupFbP capFbP clP trFbP hleafP hleafW hleafCol hK lens vals hC sl hsl nt hnt idTabs
    hidlen hG hlast hcl hfb P.length le_rfl
  rwa [List.take_length] at this

end Spec

/-! ## The table of the fallbacks of the transports -/

section Tables

variable (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (LB : LedgerOps Λ) (alpha : List Letter) (Gl : List ℕ)

variable (laws) in
/-- The transport read relative to the state through the expansion on explicit selected words. -/
def trFbValS (k : Word × ℕ × R.Perms × SelWord R × Fin M.blocks) : T.Entry :=
  trFallbackS laws lo cl tr tp tin tout (SelAlg.explicit R) T couponOut carries leaf k.1 k.2.1 k.2.2.1 k.2.2.2.1
    k.2.2.2.2

/-- **The table of the transports read relative to the state through the expansion.** -/
def trTablePS : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits T LB) :=
  fixedFiniteValueTableProgram _ (eBits T LB) (trKeys alpha Gl M.blocks)
    (trFbValS laws lo cl tr tp tin tout T couponOut carries leaf) none

variable (X : CompressedExpansion R.signature) (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a))
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (letterHE : Letter → R.Perms → (SelAlg.explicit R).Sel → Fin M.blocks → T.Entry)

/-- **The tables give the fallbacks of the pass** at the nodes read through their expansions, the transports read
relative to the state, when the letters of the letter nodes are in the alphabet, the read cup of a letter reads its
selected word through its expansion, and the last letters of the port words are listed states. -/
theorem fbOKS_tables (hα : ∀ j p, P.node j = .letter p → p.1 ∈ alpha)
    (hlet : ∀ a h σ col, letterH a h σ col = letterHE a h (DecoSel.den P D σ) col)
    (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl) :
    FbOKS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH LB Gl
      (cupTableProgram X letterCup T couponOut carries leaf letterHE LB alpha)
      (capTableProgram X letterCap hF T couponOut carries leaf LB alpha)
      (trTablePS lo cl tr tp tin tout T couponOut carries leaf LB alpha Gl) where
  cup := by
    intro j b g h col hl
    have h1 := len_den_late P D hl g (!b)
    have h2 := len_den_late P D hl g b
    unfold cupTableProgram
    rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_cupKeys alpha M.blocks (mem_fbWords alpha P hα hl b) h
      (show (DecoSel.den P D (cupSel (j, b) g)).length ≤ 2 by
        show (DecoSel.den P D (.ref j g (!b)) ++ DecoSel.den P D (.ref j g b)).length ≤ 2
        simp only [List.length_append]; omega)
      col)]
    exact (readCupL_den T couponOut carries leaf X.letterOf letterCup (A := decoAlg P D) (A' := SelAlg.explicit R)
      (letterH := letterH) (letterH' := letterHE)
      (fun a h σ σ' col hσ => by rw [hlet]; exact congrArg (fun s => letterHE a h s col) hσ)
      (pw (eraseDecorated P) j b) h (cupSel (j, b) g) (DecoSel.den P D (cupSel (j, b) g)) col rfl).symm
  cap := by
    intro j b g h col hl
    have h1 := len_den_late P D hl (h⁻¹ * g) (!b)
    have h2 := len_den_late P D hl (h⁻¹ * g) b
    have h3 := len_den_late P D hl g (!b)
    have h4 := len_den_late P D hl g b
    unfold capTableProgram
    rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_capKeys alpha M.blocks (mem_fbWords alpha P hα hl b) h
      (show (DecoSel.den P D (capSel (j, b) (h⁻¹ * g))).length ≤ 2 by
        show (DecoSel.den P D (.ref j (h⁻¹ * g) b) ++ DecoSel.den P D (.ref j (h⁻¹ * g) (!b))).length ≤ 2
        simp only [List.length_append]; omega)
      (show (DecoSel.den P D (capSel (j, b) g)).length ≤ 2 by
        show (DecoSel.den P D (.ref j g b) ++ DecoSel.den P D (.ref j g (!b))).length ≤ 2
        simp only [List.length_append]; omega) col)]
    exact (capFallback_den T couponOut carries leaf X.letterOf letterCap hF (A := decoAlg P D)
      (A' := SelAlg.explicit R) (pw (eraseDecorated P) j b) h (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g)
      (DecoSel.den P D (capSel (j, b) (h⁻¹ * g))) (DecoSel.den P D (capSel (j, b) g)) col rfl rfl).symm
  trT := by
    intro i b g h col hi hl
    have h1 := len_den_late P D hl g (!b)
    unfold trTablePS
    rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_trKeys alpha Gl M.blocks
      (by rw [pw_late_dropLast P hl b]; simp [fbWords]) (List.mem_cons_of_mem 0 (hlast i hi b)) h (by omega) col)]
    exact (trFallbackS_den T couponOut carries leaf lo cl tr tp tin tout (A := decoAlg P D)
      (A' := SelAlg.explicit R) (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h
      (.ref i g (!b)) (DecoSel.den P D (.ref i g (!b))) col rfl).symm
  trH := by
    intro i b N g cs h col hN hl
    have h1 := len_den_late P D hl g (!b)
    unfold trTablePS
    rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_trKeys alpha Gl M.blocks (mem_fbWords alpha P hα hl b)
      (List.mem_cons_of_mem 0 hN) h
      (show (DecoSel.den P D (trIn i b g cs)).length ≤ 2 by
        show (DecoSel.den P D (.ref i g (!b)) ++ [cs]).length ≤ 2
        simp only [List.length_append, List.length_singleton]; omega) col)]
    exact (trFallbackS_den T couponOut carries leaf lo cl tr tp tin tout (A := decoAlg P D)
      (A' := SelAlg.explicit R) (pw (eraseDecorated P) i b) N h (trIn i b g cs) (DecoSel.den P D (trIn i b g cs))
      col rfl).symm

end Tables

/-! ## At a letter map ignoring the current -/

section Const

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
  (tinS : ∀ x M, R.signature.input ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) =
    [X.letterOf x, rr])
  (toutS : ∀ x M, R.signature.output ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) =
    [rr, X.letterOf x])
  (LB : LedgerOps Λ) (alpha : List Letter) (Gl : List ℕ) (idTabs : List (IdTab T))

end Const

end SymPlGH.Evaluation.Odd.Record.EvenProg
