module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripRootsInj

/-!
# The tokens of the kind `2` are the root tokens of the word subdivisions

See Lemma 14.37 (the postfix tokens and the offsets of the word nodes) and Lemma 14.36 (the word table at the left
outer identity, read off the key of the word subdivision).

On the environment of the walk at the lifts of an expression, a token of the kind `2` is a composite token whose first
factor is a table: it is the root token of a word subdivision (`routeKind_two_strip`). So no other token of the kind
`2` has its offset (`routeKind_two_inj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken eraseDecorated DecoProgram)
open SymPlGH.Record.Direct.CompileProg (NB BB)

section RouteKind

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Fintype H] [DecidableEq H] {d : ℕ}
  {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀} {locLP stripLP leafLP : Program ℕ Bool NB BB}

/-- **A token of the kind `2` is the root token of a word subdivision** on the environment of the walk at the lifts
of an expression (Section 12). -/
theorem routeKind_two_strip {localL stripL leafL : ℕ → Bool} (hlocL : ∀ l, locLP.run l = localL l)
    (hstripL : ∀ l, stripLP.run l = stripL l) (hleafL : ∀ l, leafLP.run l = leafL l) (e : WEnvL Tb Gl R₀ H d)
    {c : CExpr R₀.signature} {P₀ : DecoProgram} (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0) {t : ℕ} (ht : t < e.1.1.1.length)
    (hk : (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (e, t) = 2) :
    ∃ (l : ℕ) (a b : ℕ × Bool) (G : CExpr R₀.signature) (q v : ℕ),
      SubAt c 0 0 (.comp (.table l a b) G) q v ∧ rootAt q (.comp (.table l a b) G) = t := by
  have hk' := hk
  rw [routeKindP_run, kindTokProgram_run code₀ locLP stripLP leafLP hlocL hstripL hleafL] at hk'
  have h8 := sliceAt_last ht (kindTest_two hk')
  rw [htoks] at ht h8
  obtain ⟨f, g, q', v', hs', hr⟩ := tokAt_comp_root (q := 0) (v := 0) ht h8
  rw [Nat.zero_add] at hr
  have hk2 : coreNodeKindCode (coreKind localL stripL leafL (.comp f g)) = 2 := by
    rw [← hk, routeKindP_run]
    dsimp only
    rw [← hr, htoks, hrecs, sliceAt_root code₀ (eraseDecorated P₀) [] c hs']
    exact (kindTokProgram_tokens code₀ locLP stripLP leafLP hlocL hstripL hleafL _).symm
  obtain ⟨l', a', b', rfl⟩ : ∃ l' a' b', f = .table l' a' b' := by
    cases f
    case table l' a' b' => exact ⟨l', a', b', rfl⟩
    all_goals
      exfalso
      simp only [coreKind] at hk2
      split_ifs at hk2 <;> simp [coreNodeKindCode] at hk2
  exact ⟨l', a', b', g, q', v', hs', hr⟩

/-- **No other token of the kind `2` has the offset of a token of the kind `2`** on the environment of the walk at the
lifts of an expression (Section 12). -/
theorem routeKind_two_inj {localL stripL leafL : ℕ → Bool} (hlocL : ∀ l, locLP.run l = localL l)
    (hstripL : ∀ l, stripLP.run l = stripL l) (hleafL : ∀ l, leafLP.run l = leafL l) (e : WEnvL Tb Gl R₀ H d)
    {c : CExpr R₀.signature} {P₀ : DecoProgram} (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0) (offAt : ℕ → ℕ)
    (hoff : ∀ t, offAt t = ((e.1.1.1.take (recAt e.1.1.2 t).1).map wordInd).sum) {t : ℕ} (ht : t < e.1.1.1.length)
    (hk : (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (e, t) = 2) :
    ∀ t' < e.1.1.1.length, (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (e, t') = 2 →
      offAt t' = offAt t → t' = t := by
  obtain ⟨l, a, b, G, q, v, hs, hr⟩ := routeKind_two_strip hlocL hstripL hleafL e htoks hrecs ht hk
  subst hr
  exact routeKind_strip_root_inj hlocL hstripL hleafL e htoks hrecs offAt hoff hs

end RouteKind

end SymPlGH.Evaluation.Odd.Record.EvenProg
