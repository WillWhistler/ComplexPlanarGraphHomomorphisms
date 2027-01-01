module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvBase
public import SymPlGH.Even.Direct.Route.RouteUntypedWindows
public import SymPlGH.Even.Direct.Typed.TypedCoreTokens

/-!
# The untyped windows at the tokens of the local maps and the leaves

Lemma 14.37, at the typed datum (Lemma 14.24). The base program puts in
the base the windows of the erased program of its context (`envBaseProgram_wins`); at the route this is the typed program of
the compressed program, whose erased words are the typed words of the erased program (`word_eraseDecorated_typed`).
The windows decoded from these typed windows then agree with the windows of the erased program at every token whose
letters carry names of the datum (`portsAgree_typedBase`), in particular at the tokens of the local maps and of the
leaves of the expression (`portsAgree_local_envL`, `portsAgree_leaf_envL`: the facts `hagL`, `hagF` of the readings
of the island cores).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr DecoNode DecoProgram Letter Word eraseDecorated)
open SymPlGH.Record.Direct.CompileProg (NB windowsOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Wins

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ} (code : R.Perms ↪ Fin d)
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
    (colBits T LB)) (LK : ℕ)
  (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))
  (trFbP : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits T LB)) (FbW Ks K : ℕ)

/-- **The windows of the base are the windows of the erased program of its context.** -/
theorem envBaseProgram_wins (c₀ : CExpr R.signature) (P : DecoProgram) (y₀ : List (Fin d)) (vals : List R.Perms)
    (xs : List (DecoNode × Option (Slot R × Slot R))) (o i : OTab R) :
    ((envBaseProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K).run
      (((c₀, P), y₀), (vals, (xs, (o, i))))).2.1 = windowsOf K (eraseDecorated P) := by
  simp [envBaseProgram, envProgram_run]

end Wins

end SymPlGH.Evaluation.Odd.Record.EvenProg

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB PB windowsOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL PortsAgree)

section Agree

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  (LB : LedgerOps Λ) {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {K : ℕ}

/-- **The decoded windows of a base holding the windows of a typed program agree with the windows of the erased
program** at every token whose letters carry names of the datum (`portsAgree_routeUWin` with the words of
`word_eraseDecorated_typed`). -/
theorem portsAgree_typedBase {n : ℕ} (T : LiftedLetters RT n H) (lo : Letter → Fin n) (tl : Letter → H → Letter)
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {P₀ : DecoProgram}
    {e : WEnvL Tb Gl R₀ H d} (hwins : e.2.2.2.1 = windowsOf K (eraseDecorated (typedDecoProgram T lo tl P₀)))
    (hlen : e.2.1.2.length = (eraseDecorated P₀).length) {names : List ℕ}
    (hdec : ∀ x l, routeDecProgram.run (tl x l) = canonLetter names x) (t : CToken)
    (ht : TokNamed names (eraseDecorated P₀) t) :
    PortsAgree K ((uWinLP Tb LB Gl R₀ H d routeDecProgram K).run e) (windowsOf K (eraseDecorated P₀)) t :=
  portsAgree_routeUWin LB T lo tl hmate hdual hwins (word_eraseDecorated_typed hmate hdual P₀) hlen hdec t ht

variable (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  {tl : Letter → H → Letter}

/-- **The decoded windows agree on the environment of the walk at the lifts at every named token**, when the base holds
the windows of the typed program of the compressed program. -/
theorem portsAgree_envL (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l)) {c : CExpr R₀.signature}
    {P₀ : DecoProgram} {y : List (Fin d)} {b : EvenProg.TDBase Tb Gl}
    (hwins : b.2.1 = windowsOf K (eraseDecorated (typedDecoProgram T X.letterOf tl P₀))) {names : List ℕ}
    (hdec : ∀ x l, routeDecProgram.run (tl x l) = canonLetter names x) (t : CToken)
    (ht : TokNamed names (eraseDecorated P₀) t) :
    PortsAgree K ((uWinLP Tb LB Gl R₀ H d routeDecProgram K).run
        ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b)))
      (windowsOf K (eraseDecorated P₀)) t := by
  refine portsAgree_typedBase LB T X.letterOf tl hmate hdual ?_ ?_ hdec t ht
  · rw [EvenProg.envLP_run]
    exact hwins
  · rw [EvenProg.envLP_run]
    exact length_wordPermTable T X _

end Agree

end SymPlGH.Record.Direct
