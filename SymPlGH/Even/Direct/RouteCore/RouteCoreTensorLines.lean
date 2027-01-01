module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreTensorOutputs
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleKey
public import SymPlGH.Even.Direct.LetterFitStripPermsRoute
public import SymPlGH.Even.Direct.LetterFitRoute
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkHLeaf
public import SymPlGH.Even.Direct.Route.RouteLiftPremises
public import SymPlGH.Even.Direct.White.WhitePetalFuseTable

/-!
# The output words of the tensor products of the walk of an island core of the route are lines

Lemma 14.37 (the leaf `[Aᵛ] Z [A] → Z` and the strip
`[Aᵛ, Aᵛ, A] → Y [Aᵛ, Aᵛ, A] Yᵛ` on words of old letters), Lemmas 14.36 and 14.37.

At the route the entry of a strip table is the read gate of a far word of old letters (`slAtOf_old`), so the outer
words of a reached word subdivision are that word and its dual (`stripOuter_of_ports`), of old letters
(`routeStrip_outerOld`); old letters are lines at every lift (`routeGood_old`). So when the leaves of the core read
words of old letters, the output letters of every tensor product of the walk of the core are lines at every lift
(`routeCoreTensor_lines`, from `coreTensor_outLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The strip entries of the island cores -/

section Cores

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {nodup : κ.names.Nodup} {T : ReplayTable L.K} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)]}
  {rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters} (H : RouteCoupons κ (T := T) C)

/-- **A strip entry of the island cores is on a far word of old letters** (Lemma 14.37): its source is the
enlarged leg of its strand, its target the far word, the leg and the dual of the far word, and the far word is a word
of old letters. -/
theorem coreAt_sl_old
    {dlAt : ∀ (s : Bool) (Z : Word), Option (OExpr (C.datum f conj).signature
      (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo) (Z.map C.lo))}
    {clAt : Bool → ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {sh : Bool} {us vs : Word} {e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)}
    (he : H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) dlAt clAt (.sl sh) us vs =
      some e) :
    ∃ F : Word, us = enlargedLegWord (T.L.strand sh) ∧
      vs = F ++ (enlargedLegWord (T.L.strand sh) ++ WordNode.dualWord F) ∧ ∀ y ∈ F, y.1 ∈ T.oldLetters := by
  simp only [RouteCoupons.coreAt] at he
  by_cases h : us = enlargedLegWord (T.L.strand sh) ∧ vs = RouteCoupons.farWordOf vs ++
      (enlargedLegWord (T.L.strand sh) ++ WordNode.dualWord (RouteCoupons.farWordOf vs))
  · rw [dite_eq_left h] at he
    obtain ⟨e', he', -⟩ := Option.map_eq_some_iff.mp he
    exact ⟨_, h.1, h.2, slAtOf_old he'⟩
  · rw [dite_eq_right h] at he
    cases he

end Cores

/-! ## The route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The outer words of a word subdivision of the route are words of old letters** (Lemma 14.37): the
entry of its strip table is the read gate of a far word of old letters on the enlarged leg (`coreAt_sl_old`), so when
its source is between its outer words of equal lengths, the outer words are the far word and its dual
(`stripOuter_of_ports`). -/
theorem routeStrip_outerOld {ws : WordProgram} {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {Cc : CExpr (routeRd X).signature}
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ} (hsl : routeStripL X l = true)
    (hsw : StripWords ws (CExpr.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))
    (hE : CExpr.expandVars (routeEx X) ws (.table l a b) = some (E, ps)) :
    (∀ y ∈ portWordAt ws w₁, y.1 ∈ (routeTable X (routeTyping X)).oldLetters) ∧
      ∀ y ∈ portWordAt ws w₂, y.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  obtain ⟨sh, hk⟩ := routeStripL_sl X l hsl
  obtain ⟨e, he, rfl⟩ := table_of_expandVars hE
  have he' : (routeTableSide X).table l (portWordAt ws a) (portWordAt ws b) = some e := he
  rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at he'
  obtain ⟨F, ha, hb, hF⟩ := coreAt_sl_old (L := (routeLetters X).K) _ he'
  obtain ⟨e₁, e₂⟩ := stripOuter_of_ports hsw ha hb
  rw [e₁, e₂]
  exact ⟨hF, ReplayTable.old_dualWord _ hF⟩

variable {laws : (routeTDatum X).Laws} (ML : MoritaLines (routeTDatum X) laws)
  (hML : ML.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))

include hML in
/-- **The outer words of the word subdivisions of the route are lines at every lift** (Lemma 14.37): they are words
of old letters (`routeStrip_outerOld`), and old letters are lines at every lift (`routeGood_old`). -/
theorem routeStripOuter_lines (ws : WordProgram) :
    StripOuterLetters (routeEx X) ws (fun a => ∀ l, ML.isLine ((routeTL X).lo l a)) (routeStripL X) := by
  intro l a b w₁ w₂ Cc E ps hsl hsw hE
  obtain ⟨h₁, h₂⟩ := routeStrip_outerOld X hsl hsw hE
  exact ⟨fun y hy => (routeGood_old X (routeTyping X) ML hML (routePerm X) y (h₁ y hy)).1,
    fun y hy => (routeGood_old X (routeTyping X) ML hML (routePerm X) y (h₂ y hy)).1⟩

variable {H : Type} [Group H] {readers : Fin (routeRd X).letters → ℕ} {d : ℕ}
  {mv : (routeTDatum X).Perms → H → List (Σ a : Fin (routeRd X).letters, Fin (readers a)) →
    List (Σ a : Fin (routeRd X).letters, Fin (readers a))} {N q' : ℕ}
  {Wk : CoreWalk (routeTDatum X) (routeRd X).signature H d mv (Fin N → Fin q')} {hsize : ∀ b, 0 < ML.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ} {Ev : CoreEval Wk ML hsize Λ val} {nC : ℕ}
  {carries : Fin (routeRd X).signature.coupons → Bool}

end Route

end SymPlGH.Record.Direct
