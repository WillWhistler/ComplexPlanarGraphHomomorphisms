module

public import SymPlGH.Paper.Section14PlusDiscFrontVarsRoot
public import SymPlGH.Paper.Section14PlusC3FrontKinds

/-!
# The front variables of a key have the length of its front (proof of Lemma 14.36)

At every pairing `.pairing d L Y R a` of a valid disc, the front of the paired disc `d` is `L Y Y^∨ R`; so when the
coordinates of the readers of every pairing are as many as the letters of `Y Y^∨`, the coordinates of the readers of the
pairings fit the fronts (`capFits_of_lens`). At a valid disc of parts whose parts denote values and whose pairings are
closings or rotations, the coordinates `plusCapV` of the readers of every pairing are as many as the letters of `Y Y^∨`
(Lemma 13.17), so they fit (`plusCapFits`), and the front variables of every key of the list of the fold have the length
of the front of its disc (`plusKeyFrontVars_length_keys`, at the disc of the root `plusKeyFrontVars_length_keys_root`).
With the readers at the front variables, the front of every key of the list of the fold at its front variables is read
off the labelling of the root (`plusKey_frontVarNums_readAt_keys`, `plusKey_frontVarNums_readAt_keys_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

/-! ## The coordinates of the readers of the pairings fit -/

section Generic

variable {W A : Type} (K : Kinds W A) (capV : List Step → Disc W A → List ℕ)

mutual
/-- **The coordinates of the readers of the pairings fit** the fronts of a valid disc at the position `p`, when at every
pairing of its family the coordinates of the readers are as many as the letters of `Y Y^∨`. -/
theorem capFits_of_lens : ∀ (p : List Step) (δ : Disc W A), δ.Valid K →
    (∀ e ∈ δ.family, ∀ (d : Disc W A) (Lw Y R : List W) (a : A), e.1 = .pairing d Lw Y R a →
      (capV (p ++ e.2) e.1).length = (Y ++ dualStr K Y).length) →
    CapFits List.length capV p δ
  | p, .local q none b, hv, hc => by
      simp only [CapFits]
      refine bodyCapFits_of_lens p b hv.1 ?_
      intro e he d Lw Y R a hx
      exact hc e (List.mem_cons_of_mem _ he) d Lw Y R a hx
  | p, .local q (some l) b, hv, hc => by
      simp only [CapFits]
      refine bodyCapFits_of_lens (p ++ [Step.compR]) b hv.1 ?_
      intro e he d Lw Y R a hx
      have := hc (e.1, Step.compR :: e.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩)) d Lw Y R a hx
      simpa [List.append_assoc] using this
  | p, .wrap q X chi d, hv, hc => by
      simp only [CapFits]
      refine capFits_of_lens (p ++ wrapSteps) d hv.1 ?_
      intro e he d' Lw Y R a hx
      have := hc (e.1, [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ e.2)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩)) d' Lw Y R a hx
      simpa [wrapSteps, List.append_assoc] using this
  | p, .bend X, _, _ => by simp only [CapFits]
  | p, .pairing d Lw Y R a, hv, hc => by
      simp only [CapFits]
      have hlen := hc (.pairing d Lw Y R a, []) (by simp [Disc.family]) d Lw Y R a rfl
      simp only [List.append_nil] at hlen
      refine ⟨?_, ?_⟩
      · rw [dFrontLen_length K, hv.2.1, hlen]
        simp only [List.length_append]
        omega
      · refine capFits_of_lens (p ++ [Step.compL]) d hv.1 ?_
        intro e he d' Lw' Y' R' a' hx
        have := hc (e.1, Step.compL :: e.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩)) d' Lw' Y' R' a' hx
        simpa [List.append_assoc] using this
  | p, .bendFront q d X, hv, hc => by
      simp only [CapFits]
      refine capFits_of_lens (p ++ bendFrontSteps) d hv.1 ?_
      intro e he d' Lw Y R a hx
      have := hc (e.1, Step.compR :: Step.tens_l :: e.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩))
        d' Lw Y R a hx
      simpa [bendFrontSteps, List.append_assoc] using this

/-- **The coordinates of the readers of the pairings fit** the fronts of the discs of a valid construction (C1). -/
theorem bodyCapFits_of_lens : ∀ (p : List Step) (b : Body W A), b.Valid K →
    (∀ e ∈ b.family, ∀ (d : Disc W A) (Lw Y R : List W) (a : A), e.1 = .pairing d Lw Y R a →
      (capV (p ++ e.2) e.1).length = (Y ++ dualStr K Y).length) →
    BodyCapFits List.length capV p b
  | p, .nil, _, _ => by simp only [BodyCapFits]
  | p, .disc d r, hv, hc => by
      simp only [BodyCapFits]
      refine ⟨capFits_of_lens (p ++ [Step.tens_l]) d hv.1 ?_, bodyCapFits_of_lens (p ++ [Step.tens_r]) r hv.2 ?_⟩
      · intro e he d' Lw Y R a hx
        have := hc (e.1, Step.tens_l :: e.2) (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)) d' Lw Y R a hx
        simpa [List.append_assoc] using this
      · intro e he d' Lw Y R a hx
        have := hc (e.1, Step.tens_r :: e.2) (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)) d' Lw Y R a hx
        simpa [List.append_assoc] using this
  | p, .leg w r, hv, hc => by
      simp only [BodyCapFits]
      refine bodyCapFits_of_lens (p ++ [Step.tens_r]) r hv ?_
      intro e he d' Lw Y R a hx
      have := hc (e.1, Step.tens_r :: e.2) (List.mem_map.mpr ⟨e, he, rfl⟩) d' Lw Y R a hx
      simpa [List.append_assoc] using this
end

end Generic

/-! ## The front variables of the keys -/

section Keys

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames SymPlGH.Paper.StepsDiscs
  SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
open Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The datum letters of the duals of the letters of the expansion. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)

set_option maxHeartbeats 4000000 in
/-- **The coordinates of the readers of the pairings fit the fronts** (Lemma 13.17, in the proof of Lemma 14.36): at a
valid disc of parts whose parts denote values and whose pairings are closings or rotations, with its term expanded to
an expression `E`, the coordinates `plusCapV` of the readers of every pairing are as many as the letters of `Y Y^∨`. -/
theorem plusCapFits (r₀ : Record) {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (concreteCat X) r₀.program Δ) {u v : List (Fin (𝐔).letters)} {E : Expr (𝐔).signature u v}
    {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨u, v, E⟩, ps)) :
    CapFits List.length (plusCapV (concreteCat X) r₀.program (𝐡𝐝) E) [] Δ := by
  have hcap : ∀ w, (plusX X (routeTyping X) (concExtra X)).cap w =
      some (readCap (plusLo X (routeTyping X) (concExtra X))
        (letterCapOf (plusLo X (routeTyping X) (concExtra X)) (𝐡𝐝)) w) := fun w =>
    congrArg some (wordCapAt_noRail w)
  have hc := plusCapKinds (concreteCat X) r₀.program (𝐡𝐝) hcap (𝐓𝐋𝐔)
    (fun a => routeLifted_σ_lo_dual (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
      (tablePerm_dual D DL DR C X.fixed X.finite) a) h hv hd hp hE 1
  exact capFits_of_lens (𝐊 r₀) _ [] Δ hv (fun e he d Lw Y R a hx => (hc e he d Lw Y R a hx).1)

set_option maxHeartbeats 4000000 in
/-- **The front variables of every key of the list of the fold have the length of the front of its disc** (in the proof
of Lemma 14.36): under the hypotheses of `plusFrontVarsKinds_keys`. -/
theorem plusKeyFrontVars_length_keys (r₀ : Record) (t : PlusClosedText X Cp r₀) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (concreteCat X) r₀.program Δ)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀))))) :
    (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1).length = (k.1.front (𝐊 r₀)).length := by
  have hfit := plusCapFits X r₀ h hv hd hp hR
  have hm := (mem_plusDiscList.mp hk).1
  have hl := frontVarsOf_length List.length leaf (plusCapV (concreteCat X) r₀.program (𝐡𝐝) t.E) [] [] Δ hfit
    (by rw [dFrontLen_length (𝐊 r₀), hfront]; rfl)
  obtain ⟨fv, h1, h2⟩ := lookup_of_forall₂ hl (map_fst_frontVarsOf_nil _ _ _ _ Δ)
    (nodup_discPrunedFamily leaf Δ) hm
  unfold plusKeyFrontVars frontVarsAt
  rw [h1, Option.getD_some]
  exact h2.trans (dFrontLen_length (𝐊 r₀) k.1)

set_option maxHeartbeats 4000000 in
/-- **The front variables of every key of the list of the fold of the disc of the root have the length of the front of
its disc** (in the proof of Lemma 14.36): under the hypotheses of `plusFrontVarsKinds_keys_root`. -/
theorem plusKeyFrontVars_length_keys_root (r₀ : Record) (t : PlusClosedText X Cp r₀) {dimE : ℕ → ℕ} {K : RecordKit}
    {wk : ℕ → Word} {m : ℕ} {leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature}
    (H : ValueHyps (concreteCat X) dimE K wk m leg r₀) (hnc : NoColourLegs (concreteCat X) K r₀)
    (hrot : RotLaws (concreteCat X) dimE K) {root : ℕ} (hroot : root < r₀.exprs.length)
    (htgt : (nodeValue K r₀ root).tgt = [])
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ : Record.discAt (concreteCat X) leg K r₀ root = some Δ)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀))))) :
    (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1).length = (k.1.front (𝐊 r₀)).length :=
  plusKeyFrontVars_length_keys X r₀ t H.pieces leaf (discAt_valid H hnc hroot hΔ)
    (discAt_front_nil H hnc hrot hroot htgt hΔ)
    ((nodes_val H hnc hrot root hroot).1 Δ (by rw [← Record.discAt_eq]; exact hΔ)).1
    (discAt_plusPairings H hnc hrot hroot hΔ) hR hk

set_option maxHeartbeats 4000000 in
/-- **The front of every key of the list of the fold at its front variables is read off the labelling of the root**
(the premise on the fronts in Rule 3 of the fold of Lemma 14.36, at the front numbers `plusFrontVarNums` at the front
variables `plusKeyFrontVars`): under the hypotheses of `plusFrontVarsKinds_keys`. -/
theorem plusKey_frontVarNums_readAt_keys (r₀ : Record) (t : PlusClosedText X Cp r₀) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (concreteCat X) r₀.program Δ)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hid : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid hid k)
    (z : PlusTextTuple X r₀ t) :
    TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE hid z))
      (frontOfNums hex.choose.v (plusFrontVarNums X r₀ t hid (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1) z))
      (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1) := by
  have hfam := mem_family_of_mem_plusDiscList hk
  obtain ⟨hsub, hvk⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ hfam
  exact plusKey_frontVarNums_readAt X hid hex h (partsDen_at_sub hd hsub) hvk z k.2.2.1 _
    (plusFrontVarsKinds_keys X r₀ t h leaf hv hfront hd hp hR hk)
    (plusKeyFrontVars_length_keys X r₀ t h leaf hv hfront hd hp hR hk)

set_option maxHeartbeats 4000000 in
/-- **The front of every key of the list of the fold of the disc of the root at its front variables is read off the
labelling of the root** (the premise on the fronts in Rule 3 of the fold of Lemma 14.36): under the hypotheses of
`plusFrontVarsKinds_keys_root`. -/
theorem plusKey_frontVarNums_readAt_keys_root (r₀ : Record) (t : PlusClosedText X Cp r₀) {dimE : ℕ → ℕ}
    {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
    {leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature}
    (H : ValueHyps (concreteCat X) dimE K wk m leg r₀) (hnc : NoColourLegs (concreteCat X) K r₀)
    (hrot : RotLaws (concreteCat X) dimE K) {root : ℕ} (hroot : root < r₀.exprs.length)
    (htgt : (nodeValue K r₀ root).tgt = [])
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ : Record.discAt (concreteCat X) leg K r₀ root = some Δ)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hid : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid hid k)
    (z : PlusTextTuple X r₀ t) :
    TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE hid z))
      (frontOfNums hex.choose.v (plusFrontVarNums X r₀ t hid (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1) z))
      (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1) :=
  plusKey_frontVarNums_readAt_keys X r₀ t H.pieces leaf (discAt_valid H hnc hroot hΔ)
    (discAt_front_nil H hnc hrot hroot htgt hΔ)
    ((nodes_val H hnc hrot root hroot).1 Δ (by rw [← Record.discAt_eq]; exact hΔ)).1
    (discAt_plusPairings H hnc hrot hroot hΔ) hR hk hid hex z

end Keys

end SymPlGH.Paper.Section14Record
