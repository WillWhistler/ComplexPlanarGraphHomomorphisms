module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSegs

/-!
# The loops over the keys read the read cups and read caps of the segments

Lemma 14.37. On the context of
the decorated program with its lengths and values, the tables of its identities, a reading `lk` of the keys giving the
keyed handles at the identity, read cup and read cap keys, and tables of its other line keys whose entries at the read
cup and read cap keys of the nodes are read by `lk` (`SegCtx`; the tables `restTabsUpTo` read by the values of the
keys are such tables, `SegCtx.of_restTabsUpTo`, and the keys read in them and in the fallbacks are read by `lk`,
`cupLook_ctx`, `capLook_ctx`), a step of the loop over the keys of a read cup returns the reading of its key and the
identities along the two parts of its slots (`cupLeafProgram_seg`), and the loop is the read cup of the segments reading
their keys by `lk` (`cupsP_run`); the same holds for a read cap (`capLeafProgram_seg`, `capsP_run`). The expansions of the
empty word start the loops (`cupFb_nil`, `capFb_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CompressedExpansion DecoProgram DecoNode Letter Word OExpr Forced dualLetter
  eraseDecorated)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Sem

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

/-- **The context of the loops**: the decorated program with its lengths and the values of its decorations, fitting
the reading, the tables of its identities, a reading `lk` of the keys giving the keyed handles at the identity, read
cup and read cap keys, and tables of its other line keys, one per node, whose entries at the keys of the read cups and
read caps of the nodes are read by `lk`. -/
structure SegCtx (lk : MemoKey R M.blocks → T.Entry) (ri : RIn T Gl) (lens : List ℕ) (vals : List R.Perms) :
    Prop where
  ctx : ri.1.1.1 = (P, lens, vals)
  fits : DCtx.Fits (P, lens, vals) D
  idlen : ri.1.1.2.2.2.length = P.length
  ids : ∀ i, i < P.length → ∀ g b h, lookCol T ri.1.1.2.2.2 i g b h = fun col => idRefD P D T leaf i g b h col
  lkId : ∀ j g b h col, lk (.idRef j g b h col) = idRefD P D T leaf j g b h col
  lkCup : ∀ j b g h col, lk (.cup j b g h col) = readCupM X.letterOf letterCup P D T couponOut carries leaf letterH
    (fun h' σ' c' => idSelD P D T leaf σ' h' c') j b g h col
  lkCap : ∀ j b g h col, lk (.cap j b g h col) = readCapM X.letterOf letterCap hF P D T couponOut carries leaf
    (fun h' σ' c' => idSelD P D T leaf σ' h' c') j b g h col
  rest_len : ri.1.2.length = P.length
  cups : ∀ j, j < P.length → ∀ b g h col, restAt T Gl ri.1.2 j (.inl (0, (b, g, h))) col = lk (.cup j b g h col)
  caps : ∀ j, j < P.length → ∀ b g h col, restAt T Gl ri.1.2 j (.inl (1, (b, g, h))) col = lk (.cap j b g h col)

/-- The slots of the read cup of a key with the slots of the keys after it cut out: the slots of the key and those of
its dual. -/
def cupMid (k : ℕ × Bool × R.Perms) (sfx : List (ℕ × Bool × R.Perms)) : DecoSel R R.Perms :=
  DecoSel.cat (DecoSel.take P D (P.len k.1) (cupSegs (k :: sfx)))
    (DecoSel.drop P D (P.len k.1 + ((segWord P sfx).length + (segWord P sfx).length)) (cupSegs (k :: sfx)))

local notation "EK" => evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc
  tinS toutS

variable {X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS LB Gl}
  {ri : RIn T Gl} {lens : List ℕ} {vals : List R.Perms} {lk : MemoKey R M.blocks → T.Entry}

/-- **The tables of the other line keys of the nodes give the values of the read cup and read cap keys** of the nodes:
the context of the loops on the tables `restTabsUpTo`, read by the values of the keys. -/
theorem SegCtx.of_restTabsUpTo (hctx : ri.1.1.1 = (P, lens, vals)) (hfits : DCtx.Fits (P, lens, vals) D)
    (hidlen : ri.1.1.2.2.2.length = P.length)
    (hids : ∀ i, i < P.length → ∀ g b h, lookCol T ri.1.1.2.2.2 i g b h = fun col => idRefD P D T leaf i g b h col)
    (hG : ∀ x N, N ∈ Gl.toFinset → tr x N ∈ Gl.toFinset)
    (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl.toFinset)
    (hrests : ri.1.2 = restTabsUpTo X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr
      kc tinS toutS Gl ri.1.1.2.2.2 P.length) :
    SegCtx X P D letterCup letterCap hF T couponOut carries leaf letterH Gl EK ri lens vals where
  ctx := hctx
  fits := hfits
  idlen := hidlen
  ids := hids
  lkId _ _ _ _ _ := rfl
  lkCup _ _ _ _ _ := rfl
  lkCap _ _ _ _ _ := rfl
  rest_len := by rw [hrests, length_restTabsUpTo]
  cups j hj b g h col := by
    rw [hrests]
    exact restTabsUpTo_spec X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc
      tinS toutS Gl ri.1.1.2.2.2 hids hG hlast P.length (.cup j b g h col) hj trivial
      (fun i hi => by simp only [restNode, Option.some.injEq] at hi; subst hi; exact hj)
  caps j hj b g h col := by
    rw [hrests]
    exact restTabsUpTo_spec X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc
      tinS toutS Gl ri.1.1.2.2.2 hids hG hlast P.length (.cap j b g h col) hj trivial
      (fun i hi => by simp only [restNode, Option.some.injEq] at hi; subst hi; exact hj)

/-- In a segment context, the recorded lengths are the lengths of the nodes. -/
theorem SegCtx.lens_getD
    (hri : SegCtx X P D letterCup letterCap hF T couponOut carries leaf letterH Gl lk ri lens vals) (j : ℕ) :
    lens.getD j 0 = P.len j := by
  rw [show lens = SymPlGH.Record.Direct.CompileProg.lensOf P from hri.fits.1, List.getD_eq_getElem?_getD]
  exact lensOf_getElem P j

variable (hri : SegCtx X P D letterCup letterCap hF T couponOut carries leaf letterH Gl lk ri lens vals)
include hri

/-- **The read cup keys read in the tables of the context and their fallbacks are read by `lk`.** -/
theorem cupLook_ctx {cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB)}
    (hfb : ∀ j b g h col, Late P j → cupFbP.run (pw (eraseDecorated P) j b, h, DecoSel.den P D (cupSel (j, b) g), col) =
      readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col)
    (j : ℕ) (b : Bool) (g h : R.Perms) (col : Fin M.blocks) :
    cupLook T LB Gl cupFbP ri.1.2 P.length j b g h col = lk (.cup j b g h col) := by
  unfold cupLook
  split_ifs with hj
  · exact hri.cups j hj b g h col
  · have hj' : P.length ≤ j := by omega
    have e := hfb j b g h col (late_beyond P hj')
    rw [pw_beyond P hj'] at e
    rw [show DecoSel.den P D (cupSel (j, b) g) = [] by
      simp only [cupSel, DecoSel.den_cat, den_ref_beyond P D hj', List.append_nil]] at e
    rw [e, hri.lkCup, readCupM, node_beyond P hj', pw_beyond P hj']

/-- **The read cap keys read in the tables of the context and their fallbacks are read by `lk`.** -/
theorem capLook_ctx {capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB)}
    (hfb : ∀ j b g h col, Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (j : ℕ) (b : Bool) (g h : R.Perms) (col : Fin M.blocks) :
    capLook T LB Gl capFbP ri.1.2 P.length j b g h col = lk (.cap j b g h col) := by
  unfold capLook
  split_ifs with hj
  · exact hri.caps j hj b g h col
  · have hj' : P.length ≤ j := by omega
    have e := hfb j b g h col (late_beyond P hj')
    rw [pw_beyond P hj'] at e
    rw [show DecoSel.den P D (capSel (j, b) (h⁻¹ * g)) = [] by
      simp only [capSel, DecoSel.den_cat, den_ref_beyond P D hj', List.append_nil],
      show DecoSel.den P D (capSel (j, b) g) = [] by
      simp only [capSel, DecoSel.den_cat, den_ref_beyond P D hj', List.append_nil]] at e
    rw [e, hri.lkCap, readCapM, node_beyond P hj', pw_beyond P hj']

/-- In a segment context, the program of the length of the key returns the length of its node. -/
theorem sgNxProgram_seg (k : ℕ × Bool × R.Perms) (h : R.Perms) (sfx : List (ℕ × Bool × R.Perms)) :
    (sgNxProgram T LB Gl).run ((k, h), (sfx, ri)) = P.len k.1 := by
  rw [sgNxProgram_run]
  show ri.1.1.1.2.1.getD k.1 0 = _
  rw [hri.ctx]
  exact hri.lens_getD k.1

/-- In a segment context, the program of the length of the suffix returns the length of the word of the suffix. -/
theorem sgNyProgram_seg (k : ℕ × Bool × R.Perms) (h : R.Perms) (sfx : List (ℕ × Bool × R.Perms)) :
    (sgNyProgram T LB Gl).run ((k, h), (sfx, ri)) = (segWord P sfx).length := by
  rw [sgNyProgram_run, length_segWord]
  show (sfx.map fun k => ri.1.1.1.2.1.getD k.1 0).sum = _
  rw [hri.ctx]
  simp only [hri.lens_getD]

/-- In a segment context, the program of the middle term of a cup returns the tokens of `cupMid`. -/
theorem cupMidProgram_seg (k : ℕ × Bool × R.Perms) (h : R.Perms) (sfx : List (ℕ × Bool × R.Perms)) :
    (cupMidProgram T LB Gl).run ((k, h), (sfx, ri)) = (cupMid P D k sfx).tokens := by
  simp only [cupMidProgram, appP_run, singleProgram_run, constant_run, Program.comp_run, Program.fanout_run, cupTauProgram_run,
    sgC_run, addP_run, sgNxProgram_seg hri, sgNyProgram_seg hri]
  rw [show ri.1.1.1 = (P, lens, vals) from hri.ctx, ← tokens_cupSegs,
    termTakeProgram_run D (P, lens, vals) hri.fits _ (noDupRef_cupSegs _),
    termDropProgram_run D (P, lens, vals) hri.fits _ (noDupRef_cupSegs _)]
  rfl

omit hri in
/-- In a segment context, the program of the cap term returns the tokens of the read caps of the key and suffix moved
by `h⁻¹`. -/
theorem capSigProgram_seg (k : ℕ × Bool × R.Perms) (h : R.Perms) (sfx : List (ℕ × Bool × R.Perms)) :
    (capSigProgram T LB Gl).run ((k, h), (sfx, ri)) = (DecoSel.move h⁻¹ (capSegs (k :: sfx))).tokens := by
  simp only [capSigProgram, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, sgH_run, capTauProgram_run,
    termMoveProgram_run, tokens_move, tokens_capSegs]

/-- In a segment context, the program of the cap length returns the length of the suffix word plus twice the length of
the node of the key. -/
theorem capN2Program_seg (k : ℕ × Bool × R.Perms) (h : R.Perms) (sfx : List (ℕ × Bool × R.Perms)) :
    (capN2Program T LB Gl).run ((k, h), (sfx, ri)) = (segWord P sfx).length + (P.len k.1 + P.len k.1) := by
  simp only [capN2Program, addP_run, sgNxProgram_seg hri, sgNyProgram_seg hri]

variable (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
    (colBits T LB)) (LK : ℕ) {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry}
  (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
  (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
  (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
include hleafP hleafW hleafCol

/-- **The identity fold of a step is the identity along a term** reading the keys by `lk`. -/
theorem idFoldProgram_seg (h' : R.Perms) (S : DecoSel R R.Perms) (hS : NoDupRef S) :
    (idFoldProgram T LB leafP LK).run ((ri.1.1.2.2.2, h'), S.tokens) = fun col => idSelF P D T leaf P.length lk h' S col := by
  rw [idFoldProgram_run T LB leafP hleafP hleafW, idFold_tokens T P D leaf leafCol hleafCol _ hri.idlen h' S hS, hri.idlen]
  have e := idSelF_congr P D T leaf (n := P.length) (f := idLook T ri.1.1.2.2.2) (f' := lk)
    (fun x g b h'' c' hx => by
      simp only [idLook]
      rw [hri.ids x hx g b h'', hri.lkId])
  funext col
  exact congrFun (congrFun (congrFun e h') S) col

variable (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))

/-- **The columns of a step of the read cup of a list of segments**: the reading of the key at the twist, and the
identities at the twist `1` along the two parts of the slots of the key beside the slots of its dual. -/
theorem cupLeafProgram_seg
    (hfbC : ∀ j b g h col, Late P j → cupFbP.run (pw (eraseDecorated P) j b, h, DecoSel.den P D (cupSel (j, b) g), col) =
      readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col)
    (k : ℕ × Bool × R.Perms) (h : R.Perms) (sfx : List (ℕ × Bool × R.Perms)) :
    (cupLeafP T LB Gl cupFbP leafP LK).run ((k, h), (sfx, ri)) =
      (fun col => lk (.cup k.1 k.2.1 k.2.2 h col),
       fun col => idSelF P D T leaf P.length lk 1 ((decoAlg P D).take (P.len k.1) (cupMid P D k sfx)) col,
       fun col => idSelF P D T leaf P.length lk 1 ((decoAlg P D).drop (P.len k.1) (cupMid P D k sfx)) col) := by
  have hmid : NoDupRef (cupMid P D k sfx) :=
    ⟨noDupRef_take P D _ _ (noDupRef_cupSegs _), noDupRef_drop P D _ _ (noDupRef_cupSegs _)⟩
  simp only [cupLeafP, sgIdProgram, Program.fanout_run, Program.comp_run, cupLookG_run, sgId_run, constant_run, sgC_run,
    cupMidProgram_seg hri, sgNxProgram_seg hri, sgRt_run, sgJ_run, sgB_run, sgG_run, sgH_run]
  rw [show ri.1.1.1 = (P, lens, vals) from hri.ctx, termTakeProgram_run D (P, lens, vals) hri.fits _ hmid,
    termDropProgram_run D (P, lens, vals) hri.fits _ hmid]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext col
    dsimp only
    rw [hri.rest_len]
    exact cupLook_ctx hri hfbC k.1 k.2.1 k.2.2 h col
  · exact idFoldProgram_seg hri leafP LK hleafP hleafW hleafCol 1 _ (noDupRef_take P D _ _ hmid)
  · exact idFoldProgram_seg hri leafP LK hleafP hleafW hleafCol 1 _ (noDupRef_drop P D _ _ hmid)

/-- **The columns of a step of the read cap of a list of segments**: the reading of the key at the twist, and the
identities at the twist along the two parts of the input, the slots of the keys after it and those after the key and
its dual. -/
theorem capLeafProgram_seg
    (hfbA : ∀ j b g h col, Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (k : ℕ × Bool × R.Perms) (h : R.Perms) (sfx : List (ℕ × Bool × R.Perms)) :
    (capLeafProgram T LB Gl capFbP leafP LK).run ((k, h), (sfx, ri)) =
      (fun col => lk (.cap k.1 k.2.1 k.2.2 h col),
       fun col => idSelF P D T leaf P.length lk h ((decoAlg P D).take (segWord P sfx).length
         ((decoAlg P D).take ((segWord P sfx).length + (P.len k.1 + P.len k.1))
           (DecoSel.move h⁻¹ (capSegs (k :: sfx))))) col,
       fun col => idSelF P D T leaf P.length lk h ((decoAlg P D).drop ((segWord P sfx).length + (P.len k.1 + P.len k.1))
         (DecoSel.move h⁻¹ (capSegs (k :: sfx)))) col) := by
  have hσ : NoDupRef (DecoSel.move h⁻¹ (capSegs (R := R) (k :: sfx))) := noDupRef_move h⁻¹ _ (noDupRef_capSegs _)
  simp only [capLeafProgram, sgIdProgram, Program.fanout_run, Program.comp_run, capLookG_run, sgId_run, sgC_run,
    capSigProgram_seg, capN2Program_seg hri, sgNyProgram_seg hri, sgRt_run, sgJ_run, sgB_run, sgG_run, sgH_run]
  rw [show ri.1.1.1 = (P, lens, vals) from hri.ctx, termTakeProgram_run D (P, lens, vals) hri.fits _ hσ,
    termTakeProgram_run D (P, lens, vals) hri.fits _ (noDupRef_take P D _ _ hσ),
    termDropProgram_run D (P, lens, vals) hri.fits _ hσ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext col
    dsimp only
    rw [hri.rest_len]
    exact capLook_ctx hri hfbA k.1 k.2.1 k.2.2 h col
  · exact idFoldProgram_seg hri leafP LK hleafP hleafW hleafCol h _ (noDupRef_take P D _ _ (noDupRef_take P D _ _ hσ))
  · exact idFoldProgram_seg hri leafP LK hleafP hleafW hleafCol h _ (noDupRef_drop P D _ _ hσ)

omit hri hleafP hleafW hleafCol in
/-- **The expansion of the read cup of the empty word starts the loop of a read cup.** -/
theorem cupFb_nil
    (hfbC : ∀ j b g h col, Late P j → cupFbP.run (pw (eraseDecorated P) j b, h, DecoSel.den P D (cupSel (j, b) g), col) =
      readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col) (h : R.Perms) (col : Fin M.blocks) :
    cupFbP.run ([], h, [], col) =
      readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH [] h (cupSegs []) col := by
  have e := hfbC P.length false 1 h col (late_beyond P le_rfl)
  rw [pw_beyond P le_rfl, show DecoSel.den P D (cupSel (P.length, false) (1 : R.Perms)) = [] by
    simp only [cupSel, DecoSel.den_cat, den_ref_beyond P D le_rfl, List.append_nil]] at e
  rw [e]
  rfl

omit hri hleafP hleafW hleafCol in
/-- **The expansion of the read cap of the empty word starts the loop of a read cap.** -/
theorem capFb_nil
    (hfbA : ∀ j b g h col, Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col) (h : R.Perms) (col : Fin M.blocks) :
    capFbP.run ([], h, [], [], col) =
      capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf [] h
        (DecoSel.move h⁻¹ (capSegs [])) (capSegs []) col := by
  have hnil : ∀ g : R.Perms, DecoSel.den P D (capSel (P.length, false) g) = [] := fun g => by
    simp only [capSel, DecoSel.den_cat, den_ref_beyond P D le_rfl, List.append_nil]
  have e := hfbA P.length false 1 h col (late_beyond P le_rfl)
  rw [pw_beyond P le_rfl, hnil, hnil] at e
  rw [e]
  exact capFallback_den T couponOut carries leaf X.letterOf letterCap hF (A := decoAlg P D) (A' := decoAlg P D) [] h
    _ _ _ _ col ((hnil _).trans rfl) ((hnil _).trans rfl)

/-- **The loop of a read cup is the read cup of the segments reading their keys by `lk`** (Lemma 14.37). -/
theorem cupsP_run
    (hfbC : ∀ j b g h col, Late P j → cupFbP.run (pw (eraseDecorated P) j b, h, DecoSel.den P D (cupSel (j, b) g), col) =
      readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col) (ks : List (ℕ × Bool × R.Perms)) (h : R.Perms) :
    (cupsProgram T LB Gl cupFbP leafP LK).run (ks, (h, ri)) =
      fun col => cupsL X P D letterCup T couponOut carries leaf letterH P.length lk ks h col := by
  rw [cupsProgram_fold]
  have step : ∀ (k : ℕ × Bool × R.Perms) (ks : List (ℕ × Bool × R.Perms)) (h : R.Perms) (c : Fin M.blocks → T.Entry),
      (segEntries T Gl (k :: ks, (h, ri))).foldl (fun s e => (cupStepProgram T LB Gl cupFbP leafP LK).run (s, e)) c =
        fun col => cupsL X P D letterCup T couponOut carries leaf letterH P.length lk (k :: ks) h col := by
    intro k ks
    induction ks generalizing k with
    | nil =>
        intro h c
        simp only [segEntries_cons, segEntries_nil, List.nil_append, List.foldl_cons, List.foldl_nil]
        rw [cupStepProgram_run, cupLeafProgram_seg hri leafP LK hleafP hleafW hleafCol cupFbP hfbC]
        simp only [cupStepF, List.length_nil, ↓reduceIte]
        rfl
    | cons k' ks ih =>
        intro h c
        rw [segEntries_cons, List.foldl_append, ih k' 1 c]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [cupStepProgram_run, cupLeafProgram_seg hri leafP LK hleafP hleafW hleafCol cupFbP hfbC]
        simp only [cupStepF, List.length_cons, Nat.add_one_ne_zero, ↓reduceIte]
        funext col
        rfl
  cases ks with
  | nil =>
      funext col
      exact cupFb_nil cupFbP hfbC h col
  | cons k ks => exact step k ks h _

/-- **The loop of a read cap is the read cap of the segments reading their keys by `lk`** (Lemma 14.37). -/
theorem capsP_run
    (hfbA : ∀ j b g h col, Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col) (ks : List (ℕ × Bool × R.Perms)) (h : R.Perms) :
    (capsProgram T LB Gl capFbP leafP LK).run (ks, (h, ri)) =
      fun col => capsL X P D letterCap hF T couponOut carries leaf P.length lk ks h col := by
  rw [capsProgram_fold]
  have step : ∀ (k : ℕ × Bool × R.Perms) (ks : List (ℕ × Bool × R.Perms)) (h : R.Perms) (c : Fin M.blocks → T.Entry),
      (segEntries T Gl (k :: ks, (h, ri))).foldl (fun s e => (capStepP T LB Gl capFbP leafP LK).run (s, e)) c =
        fun col => capsL X P D letterCap hF T couponOut carries leaf P.length lk (k :: ks) h col := by
    intro k ks
    induction ks generalizing k with
    | nil =>
        intro h c
        simp only [segEntries_cons, segEntries_nil, List.nil_append, List.foldl_cons, List.foldl_nil]
        rw [capStepP_run, capLeafProgram_seg hri leafP LK hleafP hleafW hleafCol capFbP hfbA]
        simp only [capStepF, List.length_nil, ↓reduceIte]
        rfl
    | cons k' ks ih =>
        intro h c
        rw [segEntries_cons, List.foldl_append, ih k' 1 c]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [capStepP_run, capLeafProgram_seg hri leafP LK hleafP hleafW hleafCol capFbP hfbA]
        simp only [capStepF, List.length_cons, Nat.add_one_ne_zero, ↓reduceIte]
        funext col
        rfl
  cases ks with
  | nil =>
      funext col
      exact capFb_nil capFbP hfbA h col
  | cons k ks => exact step k ks h _

end Sem

end SymPlGH.Evaluation.Odd.Record.EvenProg
