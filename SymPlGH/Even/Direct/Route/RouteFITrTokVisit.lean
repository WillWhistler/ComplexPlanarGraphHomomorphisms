module

public import SymPlGH.Even.Direct.Route.RouteFIPrograms
public import SymPlGH.Evaluation.Odd.Record.TokenSitesTables

/-!
# The transport tokens of the environment of the walk are the roots of transport visits

For Lemmas 14.36 and 14.37, at the lifts of the letters (Lemma 14.24).

On the environment of the walk at the lifts of an expression `c`, a token passing the transport test (`fiTrP`) is the
token `(2, trL, a, b)` of a table of the label `trL` of the transports. When no table of that label occurs inside an
island core or an occurrence read at its output of `c` (at the route, `routeEntry_coreTab` and `eq_of_occReadNode`),
the token has a site (`tokenSite_of_tableTok`); so it is the root token of a table of the label `trL` reached by the
walk from the root at `c`, and the frame of the token carries the right lift of that node (`fiFrameP_trTok`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits)

/-- **A node whose last token is the token of a table is that table.** -/
theorem eq_table_of_getLast? {n : ℕ} {S : CouponSignature n} {s : CExpr S} {l : ℕ} {a b : ℕ × Bool}
    (h : s.tokens.getLast? = some (2, l, a, b)) : s = .table l a b := by
  cases s with
  | comp f g => simp [CExpr.tokens, compTok] at h
  | tensor f g => simp [CExpr.tokens, tensTok] at h
  | table l' a' b' =>
      simp only [CExpr.tokens, List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl, rfl⟩ := h
      rfl
  | occ k => simp [CExpr.tokens] at h
  | read k => simp [CExpr.tokens] at h
  | identity w => simp [CExpr.tokens, idTok] at h
  | cup w => simp [CExpr.tokens, cupTok] at h
  | cap w => simp [CExpr.tokens, capTok] at h
  | select ls =>
      simp only [CExpr.tokens] at h
      cases ls using List.reverseRecOn with
      | nil => simp at h
      | append_singleton ls a' _ =>
          rw [List.map_append, List.map_singleton, ← List.cons_append, List.getLast?_append_of_ne_nil _
            (by simp)] at h
          simp [CExpr.letterTok] at h

section TrTok

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms} {X : CompressedExpansion R₀.signature}
  {letterP : Program (ℕ × Bool) ℕ PB NB} {letter_run : ∀ x, letterP.run x = (X.letterOf x).val}
  {code : RT.Perms ↪ Fin d} {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀}
  {c : CExpr R₀.signature} {P₀ : DecoProgram} {y : List (Fin d)} {b : EvenProg.TDBase Tb Gl}
  {e : WEnvL Tb Gl R₀ H d}

variable {R : RecordDatum L} {readers : Fin R₀.letters → ℕ} {d' : ℕ} {code' : R.Perms ↪ Fin d'}
  {act' : H → R.Perms → R.Perms} {ws : WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg R₀.letters readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d') → ℕ → H → (AL z).Sel → (AL z).Sel}

/-- **A transport token of the environment of the walk is the root token of a transport table reached by the walk,
whose right lift the frame of the token carries** (Lemma 14.36): the token is the token of a table of the label
`trL` (`fiTrProgram_run`, `routeTok_toks`); no such table lies inside an island core or an occurrence read at its output
(`hI`), so the token has a site (`tokenSite_of_tableTok`, `fiTokSitesProgram_run`), it is the root token of a node reached by
the walk with the right lift of the site (`rowVisitsAt_of_tokenSite`), that node is the table (`EvenProg.tokAt_root`),
and the frame carries the site (`fiFrameProgram_site`). -/
theorem fiFrameP_trTok
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (carriesC : Fin R₀.signature.coupons → Bool) (ρ₀ σ₀ : H) (trL : ℕ)
    (hI : ∀ f g, COccurs (.comp f g) c → (isIslandC (.comp f g) || occReadNode carriesC f g) = true →
      ∀ l a b, COccurs (.table l a b) (.comp f g) → l ≠ trL)
    (v₀ : RowVisit R₀.signature H Z (fun z => (AL z).Sel) d') (hroot : v₀.node = c) (hρ : v₀.ρ = ρ₀) (t : ℕ)
    (ht : (fiTrP Tb LB Gl R₀ H d trL).run (e, t) = true) :
    ∃ (w : RowVisit R₀.signature H Z (fun z => (AL z).Sel) d') (q : ℕ) (a b : ℕ × Bool),
      RowVisitsAt code' act' (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) ws
        AL HoutL carriesC isIslandC v₀ w q ∧ EvenProg.rootAt q w.node = t ∧ w.node = .table trL a b ∧
      ((fiFrameP Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀).run (e, t)).2.2.1 = w.ρ := by
  rw [fiTrProgram_run, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ht
  set tk := EvenProg.tokAt e.1.1.1 t with htk
  have hc : e.1.1.1 = c.tokens := (EvenProg.elToks_run _ _ _ _ _ _ e).symm.trans (routeTok_toks he)
  have htok : c.tokens.getD t dfltTok = (2, trL, tk.2.2.1, tk.2.2.2) := by
    have : tk = c.tokens.getD t dfltTok := by rw [htk, EvenProg.tokAt, hc]
    rw [← this, ← ht.1, ← ht.2]
  obtain ⟨ρ', s', hs⟩ := tokenSite_of_tableTok (EvenProg.inPC T X (eraseDecorated P₀))
    (EvenProg.outPC T X (eraseDecorated P₀)) carriesC isIslandC trL c hI ρ₀ σ₀ t _ _ htok
  have hs₀ : (tokenSitesOf (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) carriesC
      isIslandC c v₀.ρ σ₀).getD t none = some (ρ', s') := by rw [hρ]; exact hs
  obtain ⟨w, q, hw, hr, hwρ⟩ := rowVisitsAt_of_tokenSite (code := code') (act := act') (ws := ws) (AL := AL)
    (HoutL := HoutL) c v₀ 0 σ₀ RowVisitsAt.root hroot t ρ' s' hs₀
  rw [Nat.zero_add] at hr
  obtain ⟨vb, hsub⟩ := hw.subAt
  rw [hroot] at hsub
  have hlast := EvenProg.tokAt_root (c := c) hsub
  rw [hr] at hlast
  have hget : c.tokens[t]? = some (2, trL, tk.2.2.1, tk.2.2.2) := by
    rw [List.getD_eq_getElem?_getD] at htok
    cases hct : c.tokens[t]? with
    | none => rw [hct] at htok; simp at htok
    | some v => rw [hct] at htok; simpa using htok
  rw [hget] at hlast
  refine ⟨w, q, tk.2.2.1, tk.2.2.2, hw, hr, eq_table_of_getLast? hlast.symm, ?_⟩
  have hfs : ((fiTokSitesProgram Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀).run e).getD t none = some (ρ', s') := by
    rw [fiTokSitesProgram_run he islandTokProgram isIslandC hisl carriesC ρ₀ σ₀]
    exact hs
  rw [fiFrameProgram_site Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀ e t hfs, hwρ]

end TrTok

end SymPlGH.Record.Direct
