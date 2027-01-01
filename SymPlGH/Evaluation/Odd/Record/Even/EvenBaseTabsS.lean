module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvBase
public import SymPlGH.Evaluation.Odd.Record.StateTransportCells

/-!
# The tables of a base with the transports read relative to the state

Lemma 14.37, at the typed datum (Lemmas 13.25, 14.24 and 14.37). A base of an environment
(`TDBase`) holds the context of the program with the tables of the data of its nodes and of its identities, the tables
of its other line keys, the windows of its port words and the oracle values. At the typed datum the transports are read
relative to the state, so the tables of the other line keys are those of the memo table with such transports
(`restTabsUpToS`). `BaseTabsS` says that a base holds these tables, the windows and the oracle values. The base program
(`envBaseProgram`) gives a base with these tables when the passes over the program give them (`baseTabsS_envBaseP`); the pass
of the other line keys gives them with fallbacks reading the transports relative to the state (`restPassP_runS`).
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

section Tabs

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
  (Or Ir : ℕ → DecoSel R R.Perms) (Gl : List ℕ) (K : ℕ)

/-- **The tables of a base with the transports read relative to the state**: the tables of the data of the nodes and
of the identities of the program, the tables of its other line keys with these transports, the windows of its port
words of length at most `K`, and the oracle values of the turn slots and of the inputs. -/
structure BaseTabsS (b : TDBase T Gl) : Prop where
  nodes : ∀ i, i < P.length → ntAt b.1.1.2.2.1 i = sumTab Gl (wordSum tr D (P.word i))
  idlen : b.1.1.2.2.2.length = P.length
  ids : ∀ i, i < P.length → ∀ g bb h, lookCol T b.1.1.2.2.2 i g bb h = fun col => idRefD P D T leaf i g bb h col
  rests : b.1.2 = restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr
    clr trr tpr tinr toutr Gl b.1.1.2.2.2 P.length
  wins : b.2.1 = windowsOf K (eraseDecorated P)
  turns : ∀ off, otAt b.2.2.1 off = (Or off).tokens
  inputs : ∀ off, otAt b.2.2.2 off = (Ir off).tokens

variable {d : ℕ} (LB : LedgerOps Λ) (code : R.Perms ↪ Fin d)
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

/-- **The base program gives a base with the tables of the program**, the transports read relative to the state,
from the runs of the passes over the program and the oracle tables. -/
theorem baseTabsS_envBaseP (c₀ : CExpr R.signature) (y₀ : List (Fin d)) (vals : List R.Perms)
    (xs : List (DecoNode × Option (Slot R × Slot R))) (o i : OTab R) (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl)
    (hnt : (nodeTabsProgram Gl trProgram).run (vals, P) = nodeTabs tr D Gl P)
    (hid : (idPassProgram T LB leafP LK).run ((vals, (slotPassProgram (R := R)).run (Ks, vals, xs)), P) =
      idTabsUpTo T P D leaf P.length)
    (hrest : (restPassProgram T LB Gl leafP LK cupFbP capFbP clP trFbP FbW).run
        (((P, lensOf P, vals), (slotPassProgram (R := R)).run (Ks, vals, xs), (nodeTabsProgram Gl trProgram).run (vals, P),
          (idPassProgram T LB leafP LK).run ((vals, (slotPassProgram (R := R)).run (Ks, vals, xs)), P)), P) =
      restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
        tinr toutr Gl (idTabsUpTo T P D leaf P.length) P.length)
    (hor : ∀ off, otAt o off = (Or off).tokens) (hir : ∀ off, otAt i off = (Ir off).tokens) :
    BaseTabsS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr tinr
      toutr Or Ir Gl K ((envBaseProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K).run
        (((c₀, P), y₀), (vals, (xs, (o, i))))) where
  nodes j hj := by
    simp only [envBaseProgram, Program.comp_run, projectSecond_run, envProgram_run]
    show ntAt ((nodeTabsProgram Gl trProgram).run (vals, P)) j = _
    rw [hnt]
    unfold ntAt
    have hl : j < (nodeTabs tr D Gl P).length := by
      unfold nodeTabs
      rw [length_sumOf]
      exact hj
    rw [List.getD_eq_getElem _ _ hl, ← List.getD_eq_getElem _ (sumTab Gl (wordSum tr D [])) hl]
    exact nodeTabs_getD tr D Gl hG P j
  idlen := by
    simp only [envBaseProgram, Program.comp_run, projectSecond_run, envProgram_run]
    show ((idPassProgram T LB leafP LK).run ((vals, (slotPassProgram (R := R)).run (Ks, vals, xs)), P)).length = P.length
    rw [hid]
    exact (idTabsUpTo_spec T P D leaf P.length).1
  ids j hj g bb h := by
    simp only [envBaseProgram, Program.comp_run, projectSecond_run, envProgram_run]
    show lookCol T ((idPassProgram T LB leafP LK).run ((vals, (slotPassProgram (R := R)).run (Ks, vals, xs)), P)) j g bb h = _
    rw [hid]
    exact (idTabsUpTo_spec T P D leaf P.length).2 j hj g bb h
  rests := by
    simp only [envBaseProgram, Program.comp_run, projectSecond_run, envProgram_run]
    show (restPassProgram T LB Gl leafP LK cupFbP capFbP clP trFbP FbW).run _ =
      restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
        tinr toutr Gl ((idPassProgram T LB leafP LK).run ((vals, (slotPassProgram (R := R)).run (Ks, vals, xs)), P)) P.length
    rw [hrest, hid]
  wins := by simp only [envBaseProgram, Program.comp_run, projectSecond_run, envProgram_run]
  turns off := by
    simp only [envBaseProgram, Program.comp_run, projectSecond_run, envProgram_run]
    exact hor off
  inputs off := by
    simp only [envBaseProgram, Program.comp_run, projectSecond_run, envProgram_run]
    exact hir off

end Tabs

end SymPlGH.Evaluation.Odd.Record.EvenProg
