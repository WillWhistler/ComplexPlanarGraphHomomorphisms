module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestCup

/-!
# The read caps of the memo table as programs

See Section 14. The step of the memo table at a read cap (`memoStep` at `.cap`): at a
concatenation whose children come before it, the split step of the read caps of the two children with the identities
along the prefix and suffix of the input selected word (`splitCapE`); at a concatenation with one child before it, a
dual or a decoration, the read cap of the child; at a node read through its expansion (`Late`), the read cap through
the expansion, read in a table (`capFbP`). The program of a cell (`capCellProgram`) computes this (`capCellProgram_run`,
`capRaw_eq`).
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

section Split

variable (T : EvenTables M hsize Λ val)

/-- The tokens of the selected word of a read cap. -/
def capToks (j : ℕ) (g : R.Perms) (b : Bool) : List (Tok R) := [refTok j g b, refTok j g (!b), catTok]

/-- The tokens of the selection of a read cap are `capToks`. -/
theorem capSel_tokens (j : ℕ) (g : R.Perms) (b : Bool) : (capSel (j, b) g : DecoSel R R.Perms).tokens = capToks j g b :=
  rfl

/-- **The split step of the read cap of a concatenation**, from the columns of the read caps of the children and the
identities along the tokens of two pieces of the input selected word, at the twist `h`. -/
def splitCapE (C : DCtx R) (leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry) (idTabs : List (IdTab T))
    (nx ny : ℕ) (ts : List (Tok R)) (h : R.Perms) (rowX rowY : Fin M.blocks → T.Entry) (col : Fin M.blocks) :
    T.Entry :=
  let ts2 := (termTakeProgram R).run (C, (ts, ny + (nx + nx)))
  T.compE (T.tensE (tensCol T (idFold T leafCol idTabs h ((termTakeProgram R).run (C, (ts2, ny)))) rowX)
    (idFold T leafCol idTabs h ((termDropProgram R).run (C, (ts, ny + (nx + nx)))) col)) rowY

end Split

section Cell

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits) (colBits T LB))
  (LK : ℕ)
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))

/-- The model of the cell of a read cap at the key `(b, g, h)` and the block `col`. -/
def capRaw (leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry) (x : RIn T Gl) (b : Bool) (g h : R.Perms)
    (col : Fin M.blocks) : T.Entry :=
  let C := x.1.1.1
  let sl := x.1.1.2.1
  let idTabs := x.1.1.2.2.2
  let rtabs := x.1.2
  let j := rtabs.length
  let lenOf := fun i => C.2.1.getD i 0
  let fb := capFbP.run (pwOf x.2 b, h, denToks sl (capToks j (h⁻¹ * g) b), denToks sl (capToks j g b), col)
  match x.2 with
  | .cat l r =>
      if l < j then
        if r < j then
          if b then splitCapE T C leafCol idTabs (lenOf r) (lenOf l) (capToks j (h⁻¹ * g) true) h
            (restAt T Gl rtabs r (.inl (1, (true, g, h)))) (restAt T Gl rtabs l (.inl (1, (true, g, 1)))) col
          else splitCapE T C leafCol idTabs (lenOf l) (lenOf r) (capToks j (h⁻¹ * g) false) h
            (restAt T Gl rtabs l (.inl (1, (false, g, h)))) (restAt T Gl rtabs r (.inl (1, (false, g, 1)))) col
        else restAt T Gl rtabs l (.inl (1, (b, g, h))) col
      else if r < j then restAt T Gl rtabs r (.inl (1, (b, g, h))) col else fb
  | .dual i => if i < j then restAt T Gl rtabs i (.inl (1, (!b, g, h))) col else fb
  | .deco k i => if i < j then restAt T Gl rtabs i (.inl (1, (b, g * C.2.2.getD k 1, h))) col else fb
  | _ => fb

/-- The tokens of the selected word of a read cap at the node of the cell. -/
def capToksProgram (g : R.Perms) (b : Bool) : Program (RIn T Gl) (List (Tok R)) (rinBits T LB Gl) (termBits R) :=
  appP (appP (refTP T LB Gl (xJ T LB Gl) (constant _ _ g) (constant _ BB b))
    (refTP T LB Gl (xJ T LB Gl) (constant _ _ g) (constant _ BB (!b)))) (singleProgram (constant _ _ catTok))

/-- The cap token program returns the cap tokens at the current node index. -/
@[simp] theorem capToksProgram_run (g : R.Perms) (b : Bool) (x : RIn T Gl) :
    (capToksProgram T LB Gl g b).run x = capToks x.1.2.length g b := by
  simp [capToksProgram, capToks]

/-- The split step of the read cap of a concatenation, as a program. -/
def splitCapProgram (nx ny : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB)
    (ts : Program (RIn T Gl) (List (Tok R)) (rinBits T LB Gl) (termBits R)) (h : R.Perms)
    (rowX rowY : Program (RIn T Gl) (Fin M.blocks → T.Entry) (rinBits T LB Gl) (colBits T LB)) (col : Fin M.blocks) :
    Program (RIn T Gl) T.Entry (rinBits T LB Gl) (eBits T LB) :=
  let n2 := addP ny (addP nx nx)
  let hC : Program (RIn T Gl) R.Perms (rinBits T LB Gl) permsBits := constant _ _ h
  (compEP T LB).comp (((tensEP T LB).comp (((tensColProgram T LB).comp
      ((idColProgram T LB Gl leafP LK (takeTP T LB Gl (takeTP T LB Gl ts n2) ny) hC).fanout rowX)).fanout
    ((finitePiGet (fun _ => eBits T LB) col).comp (idColProgram T LB Gl leafP LK (dropTP T LB Gl ts n2) hC)))).fanout rowY)

/-- **The cell of a read cap** at the key `(b, g, h)` and the block `col`, as a program. -/
def capCellProgram (b : Bool) (g h : R.Perms) (col : Fin M.blocks) : Program (RIn T Gl) T.Entry (rinBits T LB Gl) (eBits T LB) :=
  let jj := xJ T LB Gl
  let a1 := xA1 T LB Gl
  let a2 := xA2 T LB Gl
  let gC : Program (RIn T Gl) R.Perms (rinBits T LB Gl) permsBits := constant _ _ g
  let key (bb : Bool) (gg : Program (RIn T Gl) R.Perms (rinBits T LB Gl) permsBits) (hh : R.Perms) :
      Program (RIn T Gl) (Fin 3 × (Bool × R.Perms × R.Perms)) (rinBits T LB Gl) keyLBits :=
    (constant _ (finBitEncoding 3) 1).fanout ((constant _ BB bb).fanout (gg.fanout (constant _ permsBits hh)))
  let at_ (i : Program (RIn T Gl) ℕ (rinBits T LB Gl) NB) (bb : Bool)
      (gg : Program (RIn T Gl) R.Perms (rinBits T LB Gl) permsBits) : Program (RIn T Gl) T.Entry (rinBits T LB Gl) (eBits T LB) :=
    (finitePiGet (fun _ => eBits T LB) col).comp (restColL T LB Gl i (key bb gg h))
  let fb : Program (RIn T Gl) T.Entry (rinBits T LB Gl) (eBits T LB) :=
    capFbP.comp ((pwProgram T LB Gl b).fanout ((constant _ permsBits h).fanout ((denProgram T LB Gl (capToksProgram T LB Gl (h⁻¹ * g) b)).fanout
      ((denProgram T LB Gl (capToksProgram T LB Gl g b)).fanout (constant _ (finBitEncoding M.blocks) col)))))
  let catBoth : Program (RIn T Gl) T.Entry (rinBits T LB Gl) (eBits T LB) :=
    if b then splitCapProgram T LB Gl leafP LK (xLen T LB Gl a2) (xLen T LB Gl a1) (capToksProgram T LB Gl (h⁻¹ * g) true) h
      (restColL T LB Gl a2 (key true gC h)) (restColL T LB Gl a1 (key true gC 1)) col
    else splitCapProgram T LB Gl leafP LK (xLen T LB Gl a1) (xLen T LB Gl a2) (capToksProgram T LB Gl (h⁻¹ * g) false) h
      (restColL T LB Gl a1 (key false gC h)) (restColL T LB Gl a2 (key false gC 1)) col
  ifProgram (isNatProgram (xTag T LB Gl) 2)
    (ifProgram (ltP a1 jj) (ifProgram (ltP a2 jj) catBoth (at_ a1 b gC)) (ifProgram (ltP a2 jj) (at_ a2 b gC) fb))
    (ifProgram (isNatProgram (xTag T LB Gl) 3) (ifProgram (ltP a1 jj) (at_ a1 (!b) gC) fb)
      (ifProgram (isNatProgram (xTag T LB Gl) 4) (ifProgram (ltP a2 jj) (at_ a2 b (permMulProgram.comp (gC.fanout (xVal T LB Gl a1)))) fb) fb))

variable {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry}

/-- The cell program of a read cap computes the raw cap cell. -/
theorem capCellProgram_run (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1)) (b : Bool) (g h : R.Perms)
    (col : Fin M.blocks) (x : RIn T Gl) :
    (capCellProgram T LB Gl leafP LK capFbP b g h col).run x = capRaw T LB Gl capFbP leafCol x b g h col := by
  rcases x with ⟨⟨ctx, rtabs⟩, n⟩
  have hid := idColProgram_run T LB Gl leafP LK hleafP hleafW
  cases n with
  | cat l r =>
      simp only [capCellProgram, capRaw, ifProgram_run, isNatProgram_run, xTag_run, xA1_run, xA2_run, xJ_run, ltP_run, decoNodeCode,
        decide_true, ↓reduceIte]
      by_cases h1 : l < rtabs.length <;> by_cases h2 : r < rtabs.length <;> cases b <;>
        simp [h1, h2, splitCapProgram, splitCapE, hid, restColL_run, Program.comp_run, Program.fanout_run, decoNodeCode]
  | dual i =>
      simp only [capCellProgram, capRaw, ifProgram_run, isNatProgram_run, xTag_run, xA1_run, xJ_run, ltP_run, decoNodeCode]
      by_cases h1 : i < rtabs.length <;> simp [h1, decoNodeCode]
  | deco k i =>
      simp only [capCellProgram, capRaw, ifProgram_run, isNatProgram_run, xTag_run, xA1_run, xA2_run, xJ_run, ltP_run, decoNodeCode]
      by_cases h1 : i < rtabs.length <;> simp [h1, decoNodeCode]
  | empty => simp [capCellProgram, capRaw, decoNodeCode]
  | letter p => simp [capCellProgram, capRaw, decoNodeCode]

end Cell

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

/-- **The split step of the read cap of a concatenation is the model of the cell.** -/
theorem readCapStep_eq (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    (lens : List ℕ) (vals : List R.Perms) (hC : DCtx.Fits (P, lens, vals) D)
    (idTabs : List (IdTab T)) (hidlen : idTabs.length = P.length) (rtabs : List (RestTab T Gl))
    (nx ny : ℕ) (σ τ : DecoSel R R.Perms) (hσ : NoDupRef σ)
    (FX FY : R.Perms → (decoAlg P D).Sel → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
    (rowX rowY : Fin M.blocks → T.Entry) (h : R.Perms)
    (hX' : ∀ σ' τ' c', FX h σ' τ' c' = rowX c') (hY : ∀ σ' τ' c', FY 1 σ' τ' c' = rowY c') (col : Fin M.blocks) :
    readCapStep (decoAlg P D) T nx ny FX FY (idSelF P D T leaf P.length (lineLook T Gl idTabs rtabs))
        (idSelF P D T leaf P.length (lineLook T Gl idTabs rtabs)) h σ τ col =
      splitCapE T (P, lens, vals) leafCol idTabs nx ny σ.tokens h rowX rowY col := by
  have h2 : NoDupRef (DecoSel.take P D (ny + (nx + nx)) σ) := noDupRef_take P D _ σ hσ
  unfold readCapStep splitCapE tensCol
  simp only [hX', hY]
  simp only [decoAlg_take, decoAlg_drop]
  rw [idSelF_lineLook P D T leaf Gl hleafCol idTabs hidlen rtabs h _ (noDupRef_take P D _ _ h2),
    idSelF_lineLook P D T leaf Gl hleafCol idTabs hidlen rtabs h _ (noDupRef_drop P D _ _ hσ),
    take_tokens P D lens vals hC ny _ h2, take_tokens P D lens vals hC _ σ hσ, drop_tokens P D lens vals hC _ σ hσ]

variable (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))

end Eq

end SymPlGH.Evaluation.Odd.Record.EvenProg
