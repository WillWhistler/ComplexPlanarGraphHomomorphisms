module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleKey

/-!
# The node of the strip value of a reached word subdivision

Lemma 14.37 (every island strip reads the two runs of one node), Lemma 14.36 (at a string passing a
node).

When at every strip table below the root of a core the listed value reads one node forward and then as its dual, and
that node has a property, the node read by the strip value of every reached word subdivision has the property: the fit
of the word nodes holds at every reached visit (`wordNodesFit_coreReached`), and the listed value at the offset of the
visit determines its node (`coreReached_stripNode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Visits

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  {R : RecordDatum L} {readers : Fin R₀.letters → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}

/-- **The node read by the strip value of a reached word subdivision has every property of the nodes listed at the
strip tables below the root** (Lemma 14.37): the fit holds at the reached visit, and its listed value names the node. -/
theorem coreReached_stripNode {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type}
    [CommGroup Λ] {val : Λ →* L.Kˣ} {N q : ℕ} (Wk : CoreWalk R R₀.signature H d mv (Fin N → Fin q))
    (Ev : CoreEval Wk M hsize Λ val) (leafL : ℕ → Bool) (nC : ℕ) (carries : Fin R₀.signature.coupons → Bool)
    (houtP : ∀ g, Wk.outP g = EvenProg.outPC T X ws g) {Tm : List (ℕ × DecoSel R₀ ℕ)} {stripL : ℕ → Bool}
    {side : ℕ → Prop} {Q : ℕ → Prop} {p₀ : CoreVisit.Of Wk × ℕ × ℕ}
    (hfit : WordNodesFit T X ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true → side l →
      ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧ Q n)
      p₀.1.row.ρ p₀.1.row.node p₀.1.row.off)
    (hside : ∀ l, stripL l = true → side l) :
    ∀ w tv st' l a b g n, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) g → stripL l = true →
      (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) → Q n := by
  intro w tv st' l a b g n hR hn hsl hlk
  have hW := wordNodesFit_coreReached T X ws Wk Ev leafL nC carries houtP hR hfit
  rw [hn] at hW
  obtain ⟨n', hlk', hq⟩ := hW.1 l a b rfl hsl (hside l hsl)
  have e := hlk'.symm.trans hlk
  simp only [DecoSel.cat.injEq, DecoSel.ref.injEq, and_true] at e
  rw [← e.1]
  exact hq

end Visits

end SymPlGH.Record.Direct
