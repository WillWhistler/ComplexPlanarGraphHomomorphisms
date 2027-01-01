module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeyOrReached

/-!
# A fact at the strip tables of a text at the word subdivisions reached in the walk with mirrors

See Lemmas 13.25, 14.36 and 14.37, read along
the embedding of the coupons into the datum with mirrors.

A fact of the right lift and the offset at every strip table of a text, from its root at the right lift `1` and the
offset `0`, is carried to the mapped text (`wordNodesFit_mapSig`), to the mapped root of an island core reached by the
walk of the text (`wordNodesFit_coreRoot`) and to every word subdivision reached from it in the walk with mirrors
(`wordNodesFit_strip_coreReached`): `wordNodesFit_strip_reached_mirror`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Mirror

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (X' : CompressedExpansion R₀.withMirrors.signature) (ws : WordProgram)
  (stripL : ℕ → Bool) (Φ : H → ℕ → Prop) (c : CExpr R₀.signature)

set_option hygiene false in
/-- The walk of a core with its coupons mapped into the signature with mirrors, at the output permutations of the
expressions with mirrors. -/
local notation "𝕎ₘ" => CoreWalk.mapSigWith R₀.embedIdx Wk i (EvenProg.outPC (R₀ := R₀.withMirrors) T X' ws)

set_option hygiene false in
/-- Its probe evaluator. -/
local notation "𝔼ₘ" => CoreEval.mapSigWith (f := R₀.embedIdx) Ev i (EvenProg.outPC (R₀ := R₀.withMirrors) T X' ws)

set_option hygiene false in
/-- The output permutations of the expressions with mirrors. -/
local notation "𝕠ₘ" => EvenProg.outPC (R₀ := R₀.withMirrors) T X' ws

/-- **A fact at the strip tables of a text holds at the word subdivisions reached in the walk with mirrors**
(Lemmas 13.25, 14.36 and 14.37): for the walk `Wk` of the text and its walk with the
coupons mapped into the signature with mirrors at the input permutations `i` and the output permutations of the
expressions with mirrors over `X'` (with the letters of `X`), when a fact `Φ` of the right lift and the offset holds at
every strip table of the text from its root `v₀` at the right lift `1` and the offset `0`, it holds at the right lift
and the offset of every word subdivision reached from the mapped root of an island core `.comp cl U` reached by the
walk of the text. -/
theorem wordNodesFit_strip_reached_mirror {R : RecordDatum L} {readers : Fin R₀.letters → ℕ} {d : ℕ}
    {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    {N q : ℕ} (Wk : CoreWalk R R₀.signature H d mv (Fin N → Fin q))
    {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
    {val' : Λ →* L.Kˣ} (Ev : CoreEval Wk M hsize Λ val')
    (hlet : ∀ y, X'.letterOf y = X.letterOf y)
    (i : CExpr R₀.withMirrors.signature → H) (hi : ∀ c', i (CExpr.mapSig R₀.embedIdx c') = Wk.inProgram c')
    (ho : ∀ c', EvenProg.outPC (R₀ := R₀.withMirrors) T X' ws (CExpr.mapSig R₀.embedIdx c') = Wk.outP c')
    {carries₀ : Fin R₀.signature.coupons → Bool} (carries : Fin R₀.withMirrors.signature.coupons → Bool)
    (hcar : ∀ k, carries (R₀.embedIdx k) = carries₀ k)
    {island₀ : CExpr R₀.signature → Bool} {island : CExpr R₀.withMirrors.signature → Bool}
    (hisl : ∀ c', island (CExpr.mapSig R₀.embedIdx c') = island₀ c')
    {v₀ V : RowVisit R₀.signature H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d}
    (hv : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries₀ island₀ v₀ V)
    (hρ₀ : v₀.ρ = 1) (hc₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    {cl U : CExpr R₀.signature} (hn : V.node = .comp cl U) (leafL : ℕ → Bool) (nC t β : ℕ)
    (h₀ : WordNodesFit T X ws (fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true → Φ ρ off) 1 c 0) :
    ∀ w tv st' l a b rest, CoreReachedAt (𝕎ₘ) (𝔼ₘ) leafL nC carries
      (CoreVisit.armCR (𝕎ₘ) (CoreVisit.ofRow (𝕎ₘ) (V.mapNode R₀.embedIdx)) (CExpr.mapSig R₀.embedIdx cl)
        (CExpr.mapSig R₀.embedIdx U), t, β) (w, tv, st') →
      w.row.node = .comp (.table l a b) rest → stripL l = true → Φ w.row.ρ w.row.off := by
  have hv' := RowVisits.mapSigWith Wk (embedIdx_injective R₀) R₀.input_embedIdx R₀.output_embedIdx hi ho hcar
    hisl hv
  have hn' : (V.mapNode R₀.embedIdx).node = .comp (CExpr.mapSig R₀.embedIdx cl) (CExpr.mapSig R₀.embedIdx U) := by
    show CExpr.mapSig R₀.embedIdx V.node = _
    rw [hn]
    rfl
  have hm := wordNodesFit_mapSig (R₀ := R₀) T R₀.embedIdx R₀.output_embedIdx X X' ws hlet
    (Q := fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true → Φ ρ off)
    (Q' := fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true → Φ ρ off)
    (fun _ l s t off h l' a' b' he' => by
      cases he'
      exact h _ _ _ rfl)
    (fun _ _ _ _ _ _ _ he' => by cases he')
    (fun _ _ _ _ _ _ _ he' => by cases he')
    (fun _ _ _ _ _ _ _ he' => by cases he') 1 c 0 h₀
  have hfit₀ : WordNodesFit (R₀ := R₀.withMirrors) T X' ws (fun ρ J off => ∀ l a b, J = .table l a b →
      stripL l = true → Φ ρ off)
      (v₀.mapNode R₀.embedIdx).ρ (v₀.mapNode R₀.embedIdx).node (v₀.mapNode R₀.embedIdx).off := by
    show WordNodesFit (R₀ := R₀.withMirrors) T X' ws _ v₀.ρ (CExpr.mapSig R₀.embedIdx v₀.node) v₀.off
    rw [hρ₀, hc₀, hoff₀]
    exact hm
  have hroot := wordNodesFit_coreRoot (R₀ := R₀.withMirrors) T X' ws (𝕎ₘ) carries island
    (fun _ => rfl) hv' hfit₀ hn'
  intro w tv st' l a b rest hw hnode hsl
  exact wordNodesFit_strip_coreReached (R₀ := R₀.withMirrors) T X' ws (𝕎ₘ)
    (𝔼ₘ) leafL nC carries stripL
    (Φ := Φ)
    (fun _ => rfl) hw hroot hnode hsl

end Mirror

end SymPlGH.Record.Direct
