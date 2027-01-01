module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripNodeLines
public import SymPlGH.Even.Direct.RouteStrip.RouteStripFarWord
public import SymPlGH.Even.Direct.Core.CoreRootWordFits
public import SymPlGH.Even.Direct.RouteCore.RouteCoreTensorLines

/-!
# The far word at the word subdivisions of an island core of the route

Lemmas 13.23 and 14.37 (every strip entry is the read gate of its
far word, a word of old letters), with the keys of the typed tables at the line nodes (Section 14).

The nodes of the walk of a core expand when its root does (`expands_coreReached`). At a strip table of the route with
an entry, the source port is the enlarged leg and the target port is the far word, the leg and the dual of the far word,
a word of old letters (`routeStrip_table_old`). When the node listed at the table reads the far word of every target
port of that shape, it reads this far word (`routeStrip_far_ports`), so it is a line node
(`routeStrip_tabNodeLines_far`). At an island core of the route, with the condition of the far word holding below the
root of the text and the table of the walk read in the table of the route, this holds at every reached word subdivision
(`routeCore_stripFar`, `routeCore_stripTabNodeLines`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Expands

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}

/-- **The nodes reached in the walk of a core expand when its root does.** -/
theorem expands_coreReached (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
    (leafL : ℕ → Bool) (nC : ℕ) (carries : Fin S.coupons → Bool) (XW : CompressedExpansion S)
    {p₀ p : CoreVisit.Of Wk × ℕ × ℕ} (h : CoreReachedAt Wk Ev leafL nC carries p₀ p)
    (h₀ : ∃ E ps, CExpr.expandVars XW Wk.ws p₀.1.row.node = some (E, ps)) :
    ∃ E ps, CExpr.expandVars XW Wk.ws p.1.row.node = some (E, ps) := by
  unfold CoreReachedAt at h
  induction h with
  | root => exact h₀
  | compL _ hn _ ih =>
      rw [hn] at ih
      exact (expands_comp_arms ih).1
  | compR _ hn _ ih =>
      rw [hn] at ih
      exact (expands_comp_arms ih).2
  | tensorL _ hn ih =>
      rw [hn] at ih
      exact (expands_tensor_arms ih).1
  | tensorR _ hn ih =>
      rw [hn] at ih
      exact (expands_tensor_arms ih).2

end Expands

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "𝔗" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

set_option hygiene false in
/-- The expansion of the texts of the route. -/
local notation "𝔛" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table

variable (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
  (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))

/-- **At a strip table of the route with an entry, a node reading the far word of every target port of the strip
shape reads the far word of the table** (Lemma 14.37): the source port is the enlarged leg `[Aᵛ, Aᵛ, A]`,
the target port `Y · [Aᵛ, Aᵛ, A] · Yᵛ` with `Y` a word of old letters, and the node reads `Y`. -/
theorem routeStrip_far_ports {l : ℕ} (hsl : routeStripL X l = true) {ws : WordProgram} {a b : ℕ × Bool}
    {e : OExpr (routeRd X).signature ((portWordAt ws a).map (routeEx X).letterOf)
      ((portWordAt ws b).map (routeEx X).letterOf)}
    (he : (routeTableSide X).table l (portWordAt ws a) (portWordAt ws b) = some e) {P : DecoProgram} {n : ℕ}
    (hfar : ∀ A Y, portWordAt ws b = Y ++ (enlargedLegWord A ++ WordNode.dualWord Y) →
      ((P.word n).map Prod.fst).map (routeEx X).letterOf = Y.map (routeEx X).letterOf) :
    ∃ A Y, portWordAt ws a = enlargedLegWord A ∧ portWordAt ws b = Y ++ (enlargedLegWord A ++ WordNode.dualWord Y) ∧
      ((P.word n).map Prod.fst).map (routeEx X).letterOf = Y.map (routeEx X).letterOf ∧
      ∀ y ∈ Y, y.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  obtain ⟨A, F, hu, hv, hold⟩ := routeStrip_table_old X hsl he
  have hb : portWordAt ws b = F ++ (enlargedLegWord A ++ WordNode.dualWord F) := by
    rw [hv, hu]
  exact ⟨A, F, hu, hb, hfar A F hb, hold⟩

section Core

variable {RT : RecordDatum (routeLetters X).K} {Rw : RecordDatum (routeLetters X).K} {lawsW : Rw.Laws}
  {MW : MoritaLines Rw lawsW} {hsizeW : ∀ b, 0 < MW.size b} {ΛW : Type} [CommGroup ΛW]
  {valW : ΛW →* (routeLetters X).K.Kˣ} {H : Type} [Group H] {readers : Fin (routeRd X).withMirrors.letters → ℕ}
  {dW : ℕ}
  {mvW : Rw.Perms → H → List (Σ a : Fin (routeRd X).withMirrors.letters, Fin (readers a)) →
    List (Σ a : Fin (routeRd X).withMirrors.letters, Fin (readers a))} {N₀ q₀ : ℕ}

end Core

end Route

end SymPlGH.Record.Direct
