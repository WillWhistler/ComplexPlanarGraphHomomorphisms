module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestBasics

/-!
# The read cups of the memo table as programs

See Section 14. The step of the memo table at a read cup (`memoStep` at `.cup`): at a
concatenation whose children come before it, the split step of the read cups of the two children and the identities
along the prefix and suffix of the selected word of the read cup (`splitCupE`); at a concatenation with one child before
it, a dual or a decoration, the read cup of the child; at a word node, or a node whose references are not before it
(`Late`), the read cup through the expansion, read in a table (`cupFbP`). The program of a cell (`cupCellProgram`) computes
this from the tables, the identities along the tokens of the terms and the expansions of short terms
(`cupCellProgram_run`, `cupRaw_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr Letter Word dualLetter DecoProgram
  DecoNode DecoLetter eraseDecorated trW decoNodeBits decoNodeCode)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Word nodes and nodes whose references are not before them -/

section Late

variable (P : DecoProgram)

/-- **A node read through its expansion**: a word node, or a node whose references are not before it. -/
def Late (j : ℕ) : Prop :=
  match P.node j with
  | .cat l r => ¬ l < j ∧ ¬ r < j
  | .dual i => ¬ i < j
  | .deco _ i => ¬ i < j
  | _ => True

/-- The port word of a node read through its expansion, from the node. -/
def pwOf : DecoNode → Bool → Word
  | .letter p, b => if b then [(p.1.1, !p.1.2)] else [p.1]
  | _, _ => []

/-- The word of a late node is the one-letter word of its letter for a letter node and empty otherwise. -/
theorem word_late {j : ℕ} (hj : Late P j) : P.word j = match P.node j with
    | .letter p => [(p.1, p.2, [])]
    | _ => [] := by
  rw [DecoProgram.word_eq_node]
  unfold Late at hj
  revert hj
  cases P.node j with
  | empty => intro _; rfl
  | letter p => intro _; rfl
  | cat l r => intro h; simp [DecoNode.read, h.1, h.2]
  | dual i => intro h; simp [DecoNode.read, h]
  | deco k i => intro h; simp [DecoNode.read, h]

/-- **The port word of a node read through its expansion.** -/
theorem pw_late {j : ℕ} (hj : Late P j) (b : Bool) : pw (eraseDecorated P) j b = pwOf (P.node j) b := by
  rw [pw_erase]
  have hw := word_late P hj
  unfold decoWordAt
  revert hw
  cases P.node j with
  | letter p =>
      intro hw
      cases b <;> simp [hw, pwOf, DecoLetter.dual]
  | empty => intro hw; cases b <;> simp [hw, pwOf]
  | cat l r => intro hw; cases b <;> simp [hw, pwOf]
  | dual i => intro hw; cases b <;> simp [hw, pwOf]
  | deco k i => intro hw; cases b <;> simp [hw, pwOf]

end Late

/-! ## The read cup of a concatenation -/

section Split

variable (T : EvenTables M hsize Λ val)

/-- The tokens of the selected word of a read cup. -/
def cupToks (j : ℕ) (g : R.Perms) (b : Bool) : List (Tok R) := [refTok j g (!b), refTok j g b, catTok]

/-- The tokens of the selection of a read cup are `cupToks`. -/
theorem cupSel_tokens (j : ℕ) (g : R.Perms) (b : Bool) : (cupSel (j, b) g : DecoSel R R.Perms).tokens = cupToks j g b :=
  rfl

/-- **The split step of the read cup of a concatenation**, from the columns of the read cups of the children and the
identities along the tokens of the prefix and the suffix of the selected word. -/
def splitCupE (C : DCtx R) (leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry) (idTabs : List (IdTab T))
    (nx ny : ℕ) (ts : List (Tok R)) (rowX rowY : Fin M.blocks → T.Entry) (col : Fin M.blocks) : T.Entry :=
  let tsa := (termTakeProgram R).run (C, (ts, nx)) ++ (termDropProgram R).run (C, (ts, nx + (ny + ny))) ++ [catTok]
  T.compE (rowX col) (tensCol T (tensCol T (idFold T leafCol idTabs 1 ((termTakeProgram R).run (C, (tsa, nx)))) rowY)
    (idFold T leafCol idTabs 1 ((termDropProgram R).run (C, (tsa, nx)))))

end Split

/-! ## The cell -/

section Cell

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits) (colBits T LB))
  (LK : ℕ)
  (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks)))) (eBits T LB))

/-- The model of the cell of a read cup at the key `(b, g, h)` and the block `col`. -/
def cupRaw (leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry) (x : RIn T Gl) (b : Bool) (g h : R.Perms)
    (col : Fin M.blocks) : T.Entry :=
  let C := x.1.1.1
  let sl := x.1.1.2.1
  let idTabs := x.1.1.2.2.2
  let rtabs := x.1.2
  let j := rtabs.length
  let lenOf := fun i => C.2.1.getD i 0
  let fb := cupFbP.run (pwOf x.2 b, h, denToks sl (cupToks j g b), col)
  match x.2 with
  | .cat l r =>
      if l < j then
        if r < j then
          if b then splitCupE T C leafCol idTabs (lenOf r) (lenOf l) (cupToks j g true)
            (restAt T Gl rtabs r (.inl (0, (true, g, h)))) (restAt T Gl rtabs l (.inl (0, (true, g, 1)))) col
          else splitCupE T C leafCol idTabs (lenOf l) (lenOf r) (cupToks j g false)
            (restAt T Gl rtabs l (.inl (0, (false, g, h)))) (restAt T Gl rtabs r (.inl (0, (false, g, 1)))) col
        else restAt T Gl rtabs l (.inl (0, (b, g, h))) col
      else if r < j then restAt T Gl rtabs r (.inl (0, (b, g, h))) col else fb
  | .dual i => if i < j then restAt T Gl rtabs i (.inl (0, (!b, g, h))) col else fb
  | .deco k i => if i < j then restAt T Gl rtabs i (.inl (0, (b, g * C.2.2.getD k 1, h))) col else fb
  | _ => fb

/-- The tokens of the selected word of a read cup at the node of the cell. -/
def cupToksProgram (g : R.Perms) (b : Bool) : Program (RIn T Gl) (List (Tok R)) (rinBits T LB Gl) (termBits R) :=
  appP (appP (refTP T LB Gl (xJ T LB Gl) (constant _ _ g) (constant _ BB (!b)))
    (refTP T LB Gl (xJ T LB Gl) (constant _ _ g) (constant _ BB b))) (singleProgram (constant _ _ catTok))

/-- The cup token program returns the cup tokens at the current node index. -/
@[simp] theorem cupToksProgram_run (g : R.Perms) (b : Bool) (x : RIn T Gl) :
    (cupToksProgram T LB Gl g b).run x = cupToks x.1.2.length g b := by
  simp [cupToksProgram, cupToks]

/-- The port word of the node of the cell read through its expansion. -/
def pwProgram (b : Bool) : Program (RIn T Gl) Word (rinBits T LB Gl) (listBitEncoding letterBits) :=
  let o : Program (RIn T Gl) Bool (rinBits T LB Gl) BB :=
    (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
      (decoCodeProgram.comp (xNode T LB Gl)))))
  ifProgram (isNatProgram (xTag T LB Gl) 1) (singleProgram ((xA1 T LB Gl).fanout (if b then notP o else o))) (constant _ _ [])

/-- The program of the word of the current node returns its word on the given side. -/
@[simp] theorem pwProgram_run (b : Bool) (x : RIn T Gl) : (pwProgram T LB Gl b).run x = pwOf x.2 b := by
  rcases x with ⟨c, n⟩
  cases n with
  | letter p =>
      obtain ⟨⟨u, o⟩, ⟨y, z⟩⟩ := p
      cases b <;> simp [pwProgram, pwOf, decoNodeCode]
  | empty => simp [pwProgram, pwOf, decoNodeCode]
  | cat l r => simp [pwProgram, pwOf, decoNodeCode]
  | dual i => simp [pwProgram, pwOf, decoNodeCode]
  | deco k i => simp [pwProgram, pwOf, decoNodeCode]

/-- The split step of the read cup of a concatenation, as a program. -/
def splitCupProgram (nx ny : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB)
    (ts : Program (RIn T Gl) (List (Tok R)) (rinBits T LB Gl) (termBits R))
    (rowX rowY : Program (RIn T Gl) (Fin M.blocks → T.Entry) (rinBits T LB Gl) (colBits T LB)) (col : Fin M.blocks) :
    Program (RIn T Gl) T.Entry (rinBits T LB Gl) (eBits T LB) :=
  let tsa := catTP T LB Gl (takeTP T LB Gl ts nx) (dropTP T LB Gl ts (addP nx (addP ny ny)))
  let one : Program (RIn T Gl) R.Perms (rinBits T LB Gl) permsBits := constant _ _ 1
  (compEP T LB).comp (((finitePiGet (fun _ => eBits T LB) col).comp rowX).fanout ((tensColProgram T LB).comp
    (((tensColProgram T LB).comp ((idColProgram T LB Gl leafP LK (takeTP T LB Gl tsa nx) one).fanout rowY)).fanout
      (idColProgram T LB Gl leafP LK (dropTP T LB Gl tsa nx) one))))

/-- **The cell of a read cup** at the key `(b, g, h)` and the block `col`, as a program. -/
def cupCellProgram (b : Bool) (g h : R.Perms) (col : Fin M.blocks) : Program (RIn T Gl) T.Entry (rinBits T LB Gl) (eBits T LB) :=
  let jj := xJ T LB Gl
  let a1 := xA1 T LB Gl
  let a2 := xA2 T LB Gl
  let gC : Program (RIn T Gl) R.Perms (rinBits T LB Gl) permsBits := constant _ _ g
  let key (bb : Bool) (gg : Program (RIn T Gl) R.Perms (rinBits T LB Gl) permsBits) (hh : R.Perms) :
      Program (RIn T Gl) (Fin 3 × (Bool × R.Perms × R.Perms)) (rinBits T LB Gl) keyLBits :=
    (constant _ (finBitEncoding 3) 0).fanout ((constant _ BB bb).fanout (gg.fanout (constant _ permsBits hh)))
  let at_ (i : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB) (bb : Bool)
      (gg : Program (RIn T Gl) R.Perms (rinBits T LB Gl) permsBits) : Program (RIn T Gl) T.Entry (rinBits T LB Gl) (eBits T LB) :=
    (finitePiGet (fun _ => eBits T LB) col).comp (restColL T LB Gl i (key bb gg h))
  let fb : Program (RIn T Gl) T.Entry (rinBits T LB Gl) (eBits T LB) :=
    cupFbP.comp ((pwProgram T LB Gl b).fanout ((constant _ permsBits h).fanout ((denProgram T LB Gl (cupToksProgram T LB Gl g b)).fanout
      (constant _ (finBitEncoding M.blocks) col))))
  let catBoth : Program (RIn T Gl) T.Entry (rinBits T LB Gl) (eBits T LB) :=
    if b then splitCupProgram T LB Gl leafP LK (xLen T LB Gl a2) (xLen T LB Gl a1) (cupToksProgram T LB Gl g true)
      (restColL T LB Gl a2 (key true gC h)) (restColL T LB Gl a1 (key true gC 1)) col
    else splitCupProgram T LB Gl leafP LK (xLen T LB Gl a1) (xLen T LB Gl a2) (cupToksProgram T LB Gl g false)
      (restColL T LB Gl a1 (key false gC h)) (restColL T LB Gl a2 (key false gC 1)) col
  ifProgram (isNatProgram (xTag T LB Gl) 2)
    (ifProgram (ltP a1 jj) (ifProgram (ltP a2 jj) catBoth (at_ a1 b gC)) (ifProgram (ltP a2 jj) (at_ a2 b gC) fb))
    (ifProgram (isNatProgram (xTag T LB Gl) 3) (ifProgram (ltP a1 jj) (at_ a1 (!b) gC) fb)
      (ifProgram (isNatProgram (xTag T LB Gl) 4) (ifProgram (ltP a2 jj) (at_ a2 b (permMulProgram.comp (gC.fanout (xVal T LB Gl a1)))) fb) fb))

variable {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry}

/-- The cell program of a read cup computes the raw cup cell. -/
theorem cupCellProgram_run (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1)) (b : Bool) (g h : R.Perms)
    (col : Fin M.blocks) (x : RIn T Gl) :
    (cupCellProgram T LB Gl leafP LK cupFbP b g h col).run x = cupRaw T LB Gl cupFbP leafCol x b g h col := by
  rcases x with ⟨⟨ctx, rtabs⟩, n⟩
  have hid := idColProgram_run T LB Gl leafP LK hleafP hleafW
  cases n with
  | cat l r =>
      simp only [cupCellProgram, cupRaw, ifProgram_run, isNatProgram_run, xTag_run, xA1_run, xA2_run, xJ_run, ltP_run, decoNodeCode,
        decide_true, ↓reduceIte]
      by_cases h1 : l < rtabs.length <;> by_cases h2 : r < rtabs.length <;> cases b <;>
        simp [h1, h2, splitCupProgram, splitCupE, hid, restColL_run, Program.comp_run, Program.fanout_run, decoNodeCode]
  | dual i =>
      simp only [cupCellProgram, cupRaw, ifProgram_run, isNatProgram_run, xTag_run, xA1_run, xJ_run, ltP_run, decoNodeCode]
      by_cases h1 : i < rtabs.length <;> simp [h1, decoNodeCode]
  | deco k i =>
      simp only [cupCellProgram, cupRaw, ifProgram_run, isNatProgram_run, xTag_run, xA1_run, xA2_run, xJ_run, ltP_run, decoNodeCode]
      by_cases h1 : i < rtabs.length <;> simp [h1, decoNodeCode]
  | empty => simp [cupCellProgram, cupRaw, decoNodeCode]
  | letter p => simp [cupCellProgram, cupRaw, decoNodeCode]

end Cell

/-! ## The cell is the step of the memo table -/

section Eq

open SymPlGH.Record.Direct.CompileProg (lensOf lensOf_getD)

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

/-- **The identity handle reading the tables is the identity along the tokens**, on terms without duplications. -/
theorem idSelF_lineLook (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    (idTabs : List (IdTab T)) (hidlen : idTabs.length = P.length) (rtabs : List (RestTab T Gl)) (h : R.Perms)
    (σ : DecoSel R R.Perms) (hσ : NoDupRef σ) :
    idSelF P D T leaf P.length (lineLook T Gl idTabs rtabs) h σ = idFold T leafCol idTabs h σ.tokens := by
  have e : idSelF P D T leaf P.length (lineLook T Gl idTabs rtabs) = idSelF P D T leaf P.length (idLook T idTabs) :=
    idSelF_congr P D T leaf fun _ _ _ _ _ _ => rfl
  rw [e, idFold_tokens T P D leaf leafCol hleafCol idTabs hidlen h σ hσ, hidlen]
  rfl

/-- The prefix and the suffix of a term on its tokens. -/
theorem take_tokens (lens : List ℕ) (vals : List R.Perms) (hC : DCtx.Fits (P, lens, vals) D) (c : ℕ)
    (σ : DecoSel R R.Perms) (hσ : NoDupRef σ) :
    (DecoSel.take P D c σ).tokens = (termTakeProgram R).run ((P, lens, vals), (σ.tokens, c)) :=
  (termTakeProgram_run D (P, lens, vals) hC σ hσ c).symm

/-- For a selection without duplicated references in a fitting context, the tokens of its suffix are the suffix of its
tokens computed by the term program. -/
theorem drop_tokens (lens : List ℕ) (vals : List R.Perms) (hC : DCtx.Fits (P, lens, vals) D) (c : ℕ)
    (σ : DecoSel R R.Perms) (hσ : NoDupRef σ) :
    (DecoSel.drop P D c σ).tokens = (termDropProgram R).run ((P, lens, vals), (σ.tokens, c)) :=
  (termDropProgram_run D (P, lens, vals) hC σ hσ c).symm

/-- The prefix operation of the decorated selection algebra is `DecoSel.take`. -/
theorem decoAlg_take : (decoAlg P D).take = DecoSel.take P D := rfl
/-- The suffix operation of the decorated selection algebra is `DecoSel.drop`. -/
theorem decoAlg_drop : (decoAlg P D).drop = DecoSel.drop P D := rfl
/-- The concatenation of the decorated selection algebra is `DecoSel.cat`. -/
theorem decoAlg_cat : (decoAlg P D).cat = DecoSel.cat := rfl
/-- The move operation of the decorated selection algebra is `DecoSel.move`. -/
theorem decoAlg_move : (decoAlg P D).move = DecoSel.move := rfl
/-- The literals of the decorated selection algebra are `DecoSel.lit`. -/
theorem decoAlg_lit : (decoAlg P D).lit = DecoSel.lit := rfl
/-- The denotation of the decorated selection algebra is `DecoSel.den`. -/
theorem decoAlg_den : (decoAlg P D).den = DecoSel.den P D := rfl

/-- **The split step of the read cup of a concatenation is the model of the cell.** -/
theorem readCupStep_eq (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    (lens : List ℕ) (vals : List R.Perms) (hC : DCtx.Fits (P, lens, vals) D)
    (idTabs : List (IdTab T)) (hidlen : idTabs.length = P.length) (rtabs : List (RestTab T Gl))
    (nx ny : ℕ) (τ : DecoSel R R.Perms) (hτ : NoDupRef τ)
    (FX FY : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry) (rowX rowY : Fin M.blocks → T.Entry) (h : R.Perms)
    (hX' : ∀ σ' c', FX h σ' c' = rowX c') (hY : ∀ σ' c', FY 1 σ' c' = rowY c') (col : Fin M.blocks) :
    readCupStep (decoAlg P D) T nx ny FX FY (idSelF P D T leaf P.length (lineLook T Gl idTabs rtabs))
        (idSelF P D T leaf P.length (lineLook T Gl idTabs rtabs)) h τ col =
      splitCupE T (P, lens, vals) leafCol idTabs nx ny τ.tokens rowX rowY col := by
  set τa : DecoSel R R.Perms := DecoSel.cat (DecoSel.take P D nx τ) (DecoSel.drop P D (nx + (ny + ny)) τ) with hτa
  have hta : NoDupRef τa := ⟨noDupRef_take P D _ τ hτ, noDupRef_drop P D _ τ hτ⟩
  have etok : τa.tokens = (termTakeProgram R).run ((P, lens, vals), (τ.tokens, nx)) ++
      (termDropProgram R).run ((P, lens, vals), (τ.tokens, nx + (ny + ny))) ++ [catTok] := by
    rw [hτa, DecoSel.tokens, take_tokens P D lens vals hC nx τ hτ, drop_tokens P D lens vals hC _ τ hτ]
    rfl
  unfold readCupStep splitCupE tensCol
  simp only [hX', hY]
  simp only [decoAlg_take, decoAlg_drop, decoAlg_cat, ← hτa]
  rw [idSelF_lineLook P D T leaf Gl hleafCol idTabs hidlen rtabs 1 _ (noDupRef_take P D _ _ hta),
    idSelF_lineLook P D T leaf Gl hleafCol idTabs hidlen rtabs 1 _ (noDupRef_drop P D _ _ hta),
    take_tokens P D lens vals hC nx _ hta, drop_tokens P D lens vals hC nx _ hta, etok]

/-- A node whose arguments are not below its index is late. -/
theorem late_of_node {P : DecoProgram} {j : ℕ} : ∀ {n : DecoNode}, P.node j = n →
    (match n with
      | .cat l r => ¬ l < j ∧ ¬ r < j
      | .dual i => ¬ i < j
      | .deco _ i => ¬ i < j
      | _ => True) → Late P j := by
  intro n hn h
  unfold Late
  rw [hn]
  exact h

variable (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks)))) (eBits T LB))

end Eq

end SymPlGH.Evaluation.Odd.Record.EvenProg
