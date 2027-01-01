module

public import SymPlGH.Even.Direct.Route.RouteReachedFits
public import SymPlGH.Even.Direct.OracleFitsMapSig
public import SymPlGH.Even.Direct.StripTurnsDiag

/-!
# The turns of the strip coupons of the reached visits of a core

See Lemmas 13.25, 14.32, 14.36 and 14.37.

An oracle fitting the expression under the strip condition (`StripPairW`) fits it with its coupons mapped into the
datum with mirrors (`oracleFits_mapSig`), and so every reached visit of a core of the expression with mirrors
(`coreReached_oracleFits`). At a reached word subdivision whose outer words have equal lengths, the turns `k` and
`2m - 1 - k` of its strip coupon then exist and agree (`stripTurnsDiag_of_fits`), at every tuple of the domain
(`coreReached_stripTurnsDiag`): the pairing of the turns at the strip gates, which gives the diagonal of the word
subdivisions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken StripPairW portWordAt stripTurnsDiag_of_fits)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
  {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature}
  {letterP : Program (ℕ × Bool) ℕ SymPlGH.Record.Direct.CompileProg.PB SymPlGH.Record.Direct.CompileProg.NB}
  {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
  {code₀ : R₀.Perms ↪ Fin d₀} {P₀ : SymPlGH.Record.Direct.DecoProgram}
  {y : List (Fin d)} {b : TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
  {R' : RecordDatum L} {laws' : R'.Laws} {M' : MoritaLines R' laws'} {hsize' : ∀ b, 0 < M'.size b}
  {Λ' : Type} [CommGroup Λ'] {val' : Λ' →* L.Kˣ} {readers : Fin R₀.letters → ℕ} {d' : ℕ}
  {mv : R'.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {N qz : ℕ} {Wk : CoreWalk R' R₀.signature H d' mv (Fin N → Fin qz)} {Ev : CoreEval Wk M' hsize' Λ' val'}
  {leafL : ℕ → Bool} {nC : ℕ} {carries : Fin R₀.signature.coupons → Bool}

/-- **The turns of the strip coupons of the reached visits of a core are paired**
(Lemmas 14.32, 14.36 and 14.37): when an
oracle fits the expression under the strip condition at every tuple of the domain and the outer words of every reached
word subdivision have equal lengths, at every reached word subdivision and tuple of the
domain the turns `k` and `2m - 1 - k` of its strip coupon exist and agree. -/
theorem coreReached_stripTurnsDiag {c : CExpr R₀.signature}
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {p₀ : CoreVisit.Of Wk × ℕ × ℕ} (h₀ : ∃ vv, SubAt c 0 0 p₀.1.row.node p₀.2.1 vv)
    (hoff₀ : p₀.1.row.off = (envOffProgram Tb LB Gl R₀ H d).run (e, p₀.2.1)) {R'' : RecordDatum L} {dh : ℕ}
    (hr : ∀ a, R''.readerCount a ≤ dh) [R''.PrincipalReaders]
    (A : (Fin N → Fin qz) → SelAlg R'') (O : ∀ z, ℕ → (A z).Sel)
    (Dz : (Fin N → Fin qz) → Prop) (wp : CExpr R₀.signature → List ℕ) (ws : SymPlGH.Record.Direct.WordProgram)
    (stripL : ℕ → Bool)
    (hfit : ∀ z, Dz z → OracleFits wp (A z) (O z) (fun J σ => StripPairW ws stripL J ((A z).den σ)) c 0)
    (hsw : ∀ w, (∃ tv st, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st)) → ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool)
      (Cc : CExpr R₀.signature),
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      StripWords ws w.row.node) :
    ∀ w, (∃ tv st, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st)) → ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool)
      (Cc : CExpr R₀.signature),
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      ∀ z, Dz z → ∀ k < (portWordAt ws w₂).length, ∃ t,
        (selTurns hr ((A z).den (O z w.row.off)))[k]? = some t ∧
        (selTurns hr ((A z).den (O z w.row.off)))[2 * (portWordAt ws w₂).length - 1 - k]? = some t :=
  stripTurnsDiag_of_fits hr A O Dz (fun w => ∃ tv st, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st))
    (fun w => w.row.node) (fun w => w.row.off) ws stripL wp
    (fun _ ⟨_, _, hR⟩ z hz => coreReached_oracleFits he hR h₀ hoff₀ (hfit z hz)) hsw

end SymPlGH.Evaluation.Odd.Record.EvenProg
