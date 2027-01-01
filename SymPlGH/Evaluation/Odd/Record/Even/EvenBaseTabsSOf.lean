module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenBaseTabsS
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIdPass
public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoNodesProgram

/-!
# The tables of a base from the facts of the passes

Lemma 14.37, at the typed datum (Lemmas 13.25, 14.24 and 14.37)Lemmas The base program gives a base with
the tables of the program, the transports read relative to the state (`BaseTabsS`), when the transports of a transport
family are read by the program of the transitions on a list of currents closed under them and holding the last
current of every port word, the currents by the program of the currents, the leaves by the program of the leaves, the
slots of the nodes by the pass of the slots, and the fallbacks by their tables (`baseTabsS_envBaseP_of`): the pass of
the node tables (`nodeTabsProgram_run`), the pass of the identities (`idPassP_run`) and the pass of the other line keys
(`restPassP_runS`) give the tables that `baseTabsS_envBaseP` asks for.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion DecoNode DecoProgram Letter Word OExpr Forced dualLetter
  eraseDecorated)
open SymPlGH.Record.Direct.CompileProg (NB lensOf windowsOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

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
  (Or Ir : ℕ → DecoSel R R.Perms) (Gl : List ℕ) (K : ℕ) {d : ℕ} (LB : LedgerOps Λ) (code : R.Perms ↪ Fin d)
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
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
      (finBitEncoding M.blocks))))) (eBits T LB)) (FbW Ks : ℕ)

/-- **The base program gives a base with the tables of the program from the facts of its passes** (Lemma 14.37): the
transports of the family read by `trProgram` on a list `Gl` of currents closed under them and holding the last current of
every port word, the currents read by `clP` on `Gl`, the leaves read by `leafP`, the slots of the nodes given by the
pass of the slots, the fallbacks read by their tables, and the oracle values read off the two tables. -/
theorem baseTabsS_envBaseP_of {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry}
    (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    (hcupW : ∀ k, ew T LB (cupFbP.run k) ≤ FbW) (hcapW : ∀ k, ew T LB (capFbP.run k) ≤ FbW)
    (htrW : ∀ k, ew T LB (trFbP.run k) ≤ FbW) (hKs : 1 ≤ Ks) (c₀ : CExpr R.signature) (y₀ : List (Fin d))
    (vals : List R.Perms) (hvals : ∀ k, D.decoVal k = vals.getD k 1) (hC : DCtx.Fits (P, lensOf P, vals) D)
    (xs : List (DecoNode × Option (Slot R × Slot R)))
    (hsl : ∀ j, ((slotPassProgram (R := R)).run (Ks, vals, xs)).getD j emptySlots = wordSlots Ks D (P.word j))
    (o i : OTab R) (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (htrP : ∀ x N, trProgram.run (x, N) = tr x N)
    (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hcl : ∀ N ∈ Gl, clP.run N = cl N)
    (hfb : FbOKS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH LB Gl cupFbP
      capFbP trFbP)
    (hor : ∀ off, otAt o off = (Or off).tokens) (hir : ∀ off, otAt i off = (Ir off).tokens) :
    BaseTabsS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lo cl tr tp tin tout
      Or Ir Gl K ((envBaseProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K).run
        (((c₀, P), y₀), (vals, (xs, (o, i))))) := by
  have hnt := nodeTabsProgram_run hG htrP D vals hvals P
  have hid := idPassP_run T LB leafP P D leaf hleafP hleafCol hleafW hKs vals hvals _ hsl
  refine baseTabsS_envBaseP X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lo cl tr
    tp tin tout Or Ir Gl K LB code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks c₀ y₀ vals xs o i hG hnt hid ?_ hor hir
  have hnt' : ∀ j, j < P.length → ntAt ((nodeTabsProgram Gl trProgram).run (vals, P)) j =
      sumTab Gl (wordSum tr D (P.word j)) := fun j hj => by
    rw [hnt]
    unfold ntAt
    have hl : j < (nodeTabs tr D Gl P).length := by
      unfold nodeTabs
      rw [length_sumOf]
      exact hj
    rw [List.getD_eq_getElem _ _ hl, ← List.getD_eq_getElem _ (sumTab Gl (wordSum tr D [])) hl]
    exact nodeTabs_getD tr D Gl hG P j
  rw [hid]
  exact restPassP_runS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lo cl tr tp
    tin tout LB Gl leafP LK cupFbP capFbP clP trFbP hleafP hleafW hleafCol hcupW hcapW htrW hKs (lensOf P) vals hC _
    hsl _ hnt' _ (idTabsUpTo_spec T P D leaf P.length).1 hG hlast hcl hfb

end SymPlGH.Evaluation.Odd.Record.EvenProg
