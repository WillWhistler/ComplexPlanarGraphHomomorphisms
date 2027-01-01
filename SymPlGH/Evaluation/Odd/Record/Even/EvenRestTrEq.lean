module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestTr
public import SymPlGH.Evaluation.Odd.Record.Even.EvenSelMove

/-!
# The cells of the transports are the steps of the memo table

Lemma 14.37. The models of the cells of the transports (`trTRaw`, `trHRaw`) are the steps of
the memo table (`trTStepL`, `trHStepL` with the transport coupons) at the node after the tables, reading the tables at
the line keys: the transport step through a concatenation is the split step on the tokens (`trStep_eq`), the running
currents are read in the tables of the data of the nodes, and the last selected letters in the slot data
(`trTRaw_eq`, `trHRaw_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr Letter Word dualLetter DecoProgram
  DecoNode DecoLetter eraseDecorated trW decoNodeBits decoNodeCode)
open SymPlGH.Record.Direct.CompileProg (NB BB lensOf lensOf_getD)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Facts

variable (P : DecoProgram) (D : DecoReading R)

/-- The length of a concatenation node with earlier arguments is the sum of their lengths. -/
theorem len_cat_node {i l r : ℕ} (hn : P.node i = .cat l r) (hl : l < i) (hr : r < i) :
    P.len i = P.len l + P.len r := by
  unfold DecoProgram.len
  rw [DecoProgram.word_eq_node, hn]
  simp [DecoNode.read, hl, hr]

/-- Dropping `n` letters of a decorated selection shortens it by `n`, truncated at zero. -/
theorem len_drop (n : ℕ) (σ : DecoSel R R.Perms) : DecoSel.len P (DecoSel.drop P D n σ) = DecoSel.len P σ - n := by
  rw [DecoSel.len_eq P D, DecoSel.len_eq P D, DecoSel.den_drop, List.length_drop]

/-- The last selected letter of a node from the slot data. -/
theorem lastSel_slots {K : ℕ} (sl : List (NodeSlots R)) (hsl : ∀ j, sl.getD j emptySlots = wordSlots K D (P.word j))
    (l : ℕ) (g : R.Perms) (b : Bool) :
    lastSel P D l g b = (if b then (sl.getD l emptySlots).2.1 else (sl.getD l emptySlots).2.2).map (DecoSel.moveSlot g) := by
  unfold lastSel
  rw [den_ref_moveSlot P D l g b, List.getLast?_map, hsl]
  cases b <;> rfl

/-- The word of a late node has at most one letter. -/
theorem pw_late_dropLast {j : ℕ} (hj : Late P j) (b : Bool) : (pw (eraseDecorated P) j b).dropLast = [] := by
  rw [pw_late P hj]
  unfold pwOf
  split
  · split <;> rfl
  · rfl

/-- The last current of the word of a late node is the last current of its node. -/
theorem lastCur_late {j : ℕ} (hj : Late P j) (b : Bool) : lastCur (pw (eraseDecorated P) j b) = lastCurOfNode (P.node j) := by
  rw [pw_late P hj]
  rcases P.node j with _ | p | _ | _ | _
  · rfl
  · cases b <;> rfl
  · rfl
  · rfl
  · rfl

end Facts

section Eq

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

variable {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry}

/-- **The transport step through a concatenation is the split step on the tokens.** -/
theorem trStep_eq (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    {K : ℕ} (hK : 1 ≤ K) (lens : List ℕ) (vals : List R.Perms) (hC : DCtx.Fits (P, lens, vals) D)
    (sl : List (NodeSlots R)) (hsl : ∀ j, sl.getD j emptySlots = wordSlots K D (P.word j))
    (idTabs : List (IdTab T)) (hidlen : idTabs.length = P.length) (rtabs : List (RestTab T Gl))
    (nx ny cur : ℕ) (σ : DecoSel R R.Perms) (hσ : NoDupRef σ) (hlen : DecoSel.len P σ = nx + ny + 1)
    (trX trY : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry) (rowX rowY : Fin M.blocks → T.Entry)
    (h : R.Perms) (hX : ∀ σ' c', trX (1 * 1) σ' c' = rowX c') (hY : ∀ σ' c', trY h σ' c' = rowY c')
    (col : Fin M.blocks) :
    trStep cl (decoAlg P D) T nx ny cur (idSelF P D T leaf P.length (lineLook T Gl idTabs rtabs))
        (idSelF P D T leaf P.length (lineLook T Gl idTabs rtabs)) trX trY h σ col =
      splitTrE T (P, lens, vals) sl leafCol idTabs nx ny (cl cur) σ.tokens h rowX rowY col := by
  have hm : NoDupRef (DecoSel.move h σ) := noDupRef_move h σ hσ
  have hd : NoDupRef (DecoSel.drop P D nx (DecoSel.move h σ)) := noDupRef_drop P D _ _ hm
  have hdd : NoDupRef (DecoSel.drop P D ny (DecoSel.drop P D nx (DecoSel.move h σ))) := noDupRef_drop P D _ _ hd
  have hshort : ShortRefs P K (DecoSel.drop P D ny (DecoSel.drop P D nx (DecoSel.move h σ))) :=
    shortRefs_of_len P K _ hdd (by rw [len_drop P D, len_drop P D, DecoSel.len_move P, hlen]; omega)
  set σ' : DecoSel R R.Perms := DecoSel.cat (DecoSel.take P D nx (DecoSel.move h σ))
    (DecoSel.cat (DecoSel.lit ((DecoSel.den P D (DecoSel.drop P D ny (DecoSel.drop P D nx (DecoSel.move h σ)))).map
      (curSel (cl cur)))) (DecoSel.take P D ny (DecoSel.drop P D nx (DecoSel.move h σ)))) with hσ'
  have hσ'n : NoDupRef σ' := ⟨noDupRef_take P D _ _ hm, trivial, noDupRef_take P D _ _ hd⟩
  have etm : (DecoSel.move h σ).tokens = σ.tokens.map (moveTok h) := tokens_move h σ
  have h1 : (DecoSel.den P D (DecoSel.drop P D ny (DecoSel.drop P D nx (DecoSel.move h σ)))).length ≤ 1 := by
    rw [← DecoSel.len_eq P D, len_drop P D, len_drop P D, DecoSel.len_move P, hlen]
    omega
  have hden : denToks sl ((termDropProgram R).run ((P, lens, vals), ((termDropProgram R).run ((P, lens, vals),
      (σ.tokens.map (moveTok h), nx)), ny))) =
      DecoSel.den P D (DecoSel.drop P D ny (DecoSel.drop P D nx (DecoSel.move h σ))) := by
    rw [← etm, ← drop_tokens P D lens vals hC _ _ hm, ← drop_tokens P D lens vals hC _ _ hd,
      denToks_tokens K P D sl hsl _ hshort]
  have etok : σ'.tokens = (termTakeProgram R).run ((P, lens, vals), (σ.tokens.map (moveTok h), nx)) ++
      ([litTok (((denToks sl ((termDropProgram R).run ((P, lens, vals), ((termDropProgram R).run ((P, lens, vals),
        (σ.tokens.map (moveTok h), nx)), ny)))).take 1).map (curSel (cl cur)))] ++
        (termTakeProgram R).run ((P, lens, vals), ((termDropProgram R).run ((P, lens, vals), (σ.tokens.map (moveTok h), nx)), ny))
          ++ [catTok]) ++ [catTok] := by
    rw [hden, List.take_of_length_le h1, hσ', DecoSel.tokens, DecoSel.tokens, take_tokens P D lens vals hC _ _ hm, etm,
      take_tokens P D lens vals hC _ _ hd, drop_tokens P D lens vals hC _ _ hm, etm]
    rfl
  unfold trStep splitTrE trOutA tensCol
  simp only [hX, hY]
  simp only [decoAlg_take, decoAlg_drop, decoAlg_cat, decoAlg_move, decoAlg_lit, decoAlg_den, one_mul, ← hσ']
  rw [idSelF_lineLook P D T leaf Gl hleafCol idTabs hidlen rtabs h _ (noDupRef_take P D _ _ hσ),
    take_tokens P D lens vals hC _ _ hσ,
    idSelF_lineLook P D T leaf Gl hleafCol idTabs hidlen rtabs 1 _ (noDupRef_drop P D _ _ hσ'n),
    drop_tokens P D lens vals hC _ _ hσ'n, etok]

variable (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))
  (trFbP : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits T LB))

/-- The current after a transport through a port word, from the table of the data of the node. -/
theorem tabApply_trW (nt : List (NodeTab R)) (hnt : ∀ i, i < P.length → ntAt nt i = sumTab Gl (wordSum tr D (P.word i)))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) {i : ℕ} (hi : i < P.length) (b : Bool) {N : ℕ} (hN : N ∈ Gl) :
    tabApply Gl (if b then (ntAt nt i).2.2.2.1 else (ntAt nt i).2.2.1) N = trW tr (pw (eraseDecorated P) i b) N := by
  have hT : ∀ (v : Word), ∀ N ∈ Gl, trW tr v N ∈ Gl := fun v N hN => trW_mem_list tr hG v N hN
  rw [hnt i hi, trW_pw tr D P i b N]
  cases b
  · exact tabApply_tabOf Gl (fun N hN => by simpa [wordSum] using hT _ N hN) hN
  · exact tabApply_tabOf Gl (fun N hN => by simpa [wordSum] using hT _ N hN) hN

/-- The current after a transport through all but the last letter of a port word, from the last current, both read in
the table of the data of the node. -/
theorem tabApply_trW_dropLast (nt : List (NodeTab R))
    (hnt : ∀ i, i < P.length → ntAt nt i = sumTab Gl (wordSum tr D (P.word i)))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl)
    (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl) {i : ℕ} (hi : i < P.length) (b : Bool) :
    tabApply Gl (if b then (ntAt nt i).2.2.2.2.2 else (ntAt nt i).2.2.2.2.1) (lastCurOfTab (ntAt nt i) b) =
      trW tr (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) := by
  have hT : ∀ (v : Word), ∀ N ∈ Gl, trW tr v N ∈ Gl := fun v N hN => trW_mem_list tr hG v N hN
  have hl : lastCurOfTab (ntAt nt i) b = lastCur (pw (eraseDecorated P) i b) := by
    rw [lastCur_pw tr D P i b, hnt i hi]
    cases b <;> rfl
  rw [hl, hnt i hi, trW_pw_dropLast tr D P i b]
  cases b
  · exact tabApply_tabOf Gl (fun N hN => by simpa [wordSum] using hT _ N hN) (hlast i hi false)
  · exact tabApply_tabOf Gl (fun N hN => by simpa [wordSum] using hT _ N hN) (hlast i hi true)

end Eq

end SymPlGH.Evaluation.Odd.Record.EvenProg
