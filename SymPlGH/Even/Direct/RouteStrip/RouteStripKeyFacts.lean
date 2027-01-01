module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripArmInput
public import SymPlGH.Even.Direct.RouteStrip.RouteStripJb
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleKey
public import SymPlGH.Even.Direct.Route.RouteFISitesJ

/-!
# The key of a reached word subdivision: its orientation and the input of its right arm

See Lemmas 14.36 and 14.37, in the labelled frame of Lemma 13.25.

Along the walk of a core, when every strip table below the root lists one node `n` forward and then as its dual, the
oracle table holds there the typed oracle over the split table, `n` is a node of the program, and the strip entry
has the enlarged leg, of trivial permutation, as source and `F`, the leg and `Fᵛ` as target with `n` reading the
letters of `F`, then at the root token of a reached word subdivision `f ∘ (i₁ ⊗ (C ⊗ i₂))` whose source lies between
its outer words the word read at its key is `(n, false)`, and the right arm `C ⊗ i₂` has the input permutation
`s(n)⁻¹` (`coreReached_stripKeyFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (envLP envOffProgram otAt TDBase WEnvL LedgerOps SubAt)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}

/-- **At a reached word subdivision the word of its key is in the orientation `false` and its right arm has the
inverse permutation of the key node** (Lemmas 13.25, 14.36 and 14.37). -/
theorem coreReached_stripKeyFacts (LB : LedgerOps Λ) {T : LiftedLetters RT R₀.letters H}
    {act : H → RT.Perms → RT.Perms} {X : CompressedExpansion R₀.signature}
    {letterP : Program (ℕ × Bool) ℕ CompileProg.PB NB}
    {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
    {code₀ : R₀.Perms ↪ Fin d₀} {c : CExpr R₀.signature} {P₀ : DecoProgram}
    {y : List (Fin d)} {b : TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {R' : RecordDatum L} {laws' : R'.Laws} {M' : MoritaLines R' laws'} {hsize' : ∀ b, 0 < M'.size b}
    {Λ' : Type} [CommGroup Λ'] {val' : Λ' →* L.Kˣ} {readers : Fin R₀.letters → ℕ} {d' : ℕ}
    {mv : R'.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    {N qz : ℕ} (Wk : CoreWalk R' R₀.signature H d' mv (Fin N → Fin qz)) (Ev : CoreEval Wk M' hsize' Λ' val')
    (leafL : ℕ → Bool) (nC : ℕ) (carries : Fin R₀.signature.coupons → Bool)
    (TL : LiftedLetters RT R₀.letters H) (X' : CompressedExpansion R₀.signature) (ws : WordProgram)
    (lo : Letter → Fin R₀.letters) (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = R₀.readerCount a)
    (Pd : DecoProgram) (Tm : List (ℕ × DecoSel R₀ ℕ)) (kinds : List ℕ) (vals : ℕ → RT.Perms)
    (lifts : List (List H)) (stripL : ℕ → Bool) {I : Type} (eI : BitEncoding I) (lenP : Program I ℕ eI NB) (xI : I)
    (P : DecoProgram) {p₀ : CoreVisit.Of Wk × ℕ × ℕ} {w : CoreVisit.Of Wk} {tv st' : ℕ}
    (hR : CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st'))
    (h₀ : ∃ vv, SubAt c 0 0 p₀.1.row.node p₀.2.1 vv)
    (hoff₀ : p₀.1.row.off = (envOffProgram Tb LB Gl R₀ H d).run (e, p₀.2.1))
    (hinP : ∀ g, Wk.inProgram g = EvenProg.inPC TL X' ws g) (houtP : ∀ g, Wk.outP g = EvenProg.outPC TL X' ws g)
    (hfit : WordNodesFit TL X' ws (fun _ J off => ∀ l a b, J = .table l a b →
      stripL l = true → ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧
        kinds.getD off 0 = 3 ∧ otAt e.2.2.2.2.1 off =
          (tdOracleL TL lo hreaders₀ Pd (tableOracle (normTurns Pd.len kinds Tm) vals) lifts off).tokens ∧
        n < lenP.run xI ∧ ∃ (A : ℕ) (F : Word), portWordAt ws a = enlargedLegWord A ∧
          wordPerm TL.σ ((enlargedLegWord A).map X'.letterOf) = 1 ∧
          portWordAt ws b = F ++ (enlargedLegWord A ++ WordNode.dualWord F) ∧
          ((P.word n).map Prod.fst).map X'.letterOf = F.map X'.letterOf)
      p₀.1.row.ρ p₀.1.row.node p₀.1.row.off)
    (hmate : ∀ z, TL.σ (X'.letterOf (dualLetter z)) = (TL.σ (X'.letterOf z))⁻¹)
    {l : ℕ} {a b' w₁ w₂ : ℕ × Bool} {Cc : CExpr R₀.signature}
    (hn : w.row.node = .comp (.table l a b') (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))
    (hs : stripL l = true)
    (hsw : StripWords ws (CExpr.comp (.table l a b') (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X' ws (CExpr.comp (.table l a b') (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) =
      some (E, ps)) :
    ((routeFIStripJbProgram Tb LB Gl R₀ H d eI lenP).run ((xI, e), EvenProg.rootAt tv w.row.node)).2 = false ∧
      Wk.inProgram (.tensor Cc (.identity w₂)) = (wordPerm TL.σ (tabNodeLetters X'.letterOf P
        ((routeFIStripJbProgram Tb LB Gl R₀ H d eI lenP).run ((xI, e), EvenProg.rootAt tv w.row.node)).1))⁻¹ := by
  obtain ⟨n, hlk, -, hjb⟩ := EvenProg.routeStripJbAt_reached LB he Wk Ev leafL nC carries TL X' ws lo hreaders₀ Pd
    Tm kinds vals lifts stripL hR h₀ hoff₀ houtP (WordNodesFit.mono (fun _ _ _ h l a b hJ hsl => by
      obtain ⟨n, h1, h2, h3, -⟩ := h l a b hJ hsl
      exact ⟨n, h1, h2, h3⟩) _ _ _ hfit) hn hs
  have hW := wordNodesFit_coreReached TL X' ws Wk Ev leafL nC carries houtP hR hfit
  rw [hn] at hW
  obtain ⟨n', hlk', -, -, hlt, A, F, ha, hlegA, hb, hF⟩ := hW.1 l a b' rfl hs
  have en : n' = n := by
    have e' := hlk'.symm.trans hlk
    simp only [DecoSel.cat.injEq, DecoSel.ref.injEq, and_true] at e'
    exact e'.1
  subst en
  have hj : (routeFIStripJbProgram Tb LB Gl R₀ H d eI lenP).run ((xI, e), EvenProg.rootAt tv w.row.node) = (n', false) := by
    rw [routeFIStripJbProgram_run, hn]
    dsimp only
    rw [hjb]
    simp only [hlt, ↓reduceIte]
  obtain ⟨e1, e2⟩ := stripOuter_of_ports hsw ha hb
  rw [hj, hinP]
  refine ⟨rfl, ?_⟩
  exact stripArm_inPC_eq TL X' ws hmate P n' A hE (by rw [hb, e1]) (by rw [e1, e2, length_dualWord]) hlegA
    (by rw [hF, e1])

end SymPlGH.Record.Direct
