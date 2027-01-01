module

public import SymPlGH.Paper.Section14PlusC3PairVal
public import SymPlGH.Paper.Section14PlusC3FrontLookPlus
public import SymPlGH.Paper.Section14PlusC3FrontKinds
public import SymPlGH.Paper.Section14PlusC3PairLines
public import SymPlGH.Paper.Section14PlusC3PairCons
public import SymPlGH.Paper.Section14PlusC3FrontLen

/-!
# The value of a pairing key at the disc of a record (proof of Lemma 14.36, Rule 3 of the fold)

At the disc `Δ` of the expressions of a record, with its term expanded to the closed expression of the text, a key of
the list of the fold whose disc is a pairing of a closing not marked by the readout marker has, with the colour summands
summed and the front numbers read at the front variables of the keys (`plusKeyFrontVars`), as its value a multiple of
the value of the key of the paired disc (`plusKeyDiscSum_close_pair_root`): `plusKeyDiscSum_close_pair` with all its
premises discharged.

* `plusStations_compL`: the stations do not change along the step `compL`;
* `plusKeyFrontVars_length`: the front variables of a key have the length of its front.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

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

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth


/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  (runWs X Cp r₀) (runText X Cp r₀)


/-- The readout marker of the pairings. -/
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)

/-- **The stations do not change along the step `compL`** at the lifts of the steps of a term. -/
theorem plusStations_compL (r₀ : Record)
    (tR : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (d d' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (p : List Step) :
    plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ tR) d (p ++ [Step.compL]) =
      plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ tR) d' p := by
  unfold plusStations
  rw [pathOffset_append]
  have h1 : plusRootStepLift X r₀ tR (p ++ [Step.compL]) = 1 := by simp [plusRootStepLift, termStepLift]
  rw [h1, one_mul]

/-- **The front variables of a key have the length of its front**, when the coordinates of the readers of the pairings
fit. -/
theorem plusKeyFrontVars_length (r₀ : Record) {u v : List (Fin (𝐔).letters)} (E : Expr (𝐔).signature u v)
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hfront : Δ.front (𝐊 r₀) = [])
    (hfit : CapFits List.length (plusCapV (concreteCat X) r₀.program (𝐡𝐝) E) [] Δ)
    {δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {p : List Step}
    (hm : (δ, p) ∈ discPrunedFamily leaf Δ) :
    (plusKeyFrontVars X r₀ E leaf Δ p).length = (δ.front (𝐊 r₀)).length := by
  have h := frontVarsOf_length List.length leaf (plusCapV (concreteCat X) r₀.program (𝐡𝐝) E) [] [] Δ hfit
    (by rw [dFrontLen_length (𝐊 r₀), hfront]; rfl)
  obtain ⟨fv, h1, h2⟩ := lookup_of_forall₂ h (map_fst_frontVarsOf_nil _ _ _ _ Δ)
    (nodup_discPrunedFamily leaf Δ) hm
  unfold plusKeyFrontVars frontVarsAt
  rw [h1, Option.getD_some]
  exact h2.trans (dFrontLen_length (𝐊 r₀) δ)

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusDiscKey X → PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a pairing of a closing at the disc of a record** (Lemma 14.52, Rule 3 of the fold of
Lemma 14.36): at the disc `Δ` of the expression `i` of a record, valid, with empty front, its parts denoting values, its
pairings closings or rotations, its term expanded to the closed expression of the text, with the front numbers of every key read at its front variables, a key of
the list of the fold whose disc is a pairing of a closing not marked by the readout marker has, at the labels of a
tuple of the domain, as its value `c` times the value of the key of the paired disc; `c` does not vanish when the legs
of the cap agree. -/
theorem plusKeyDiscSum_close_pair_root (r₀ : Record) (t : PlusClosedText X Cp r₀) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) {kit : RecordKit}
    {i : ℕ} (hi : i < r₀.exprs.length) (hwt : r₀.WellTyped kit) (hwo : (concreteCat X).WiresOld)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ : (Record.partsAt (concreteCat X) leg kit r₀ i).disc = some Δ)
    (hvΔ : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (concreteCat X) r₀.program Δ)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hfr : ∀ k' z, frZ r₀ t k' z = plusFrontVarNums X r₀ t (hid r₀ t) (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k'.2.1) z)
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ 𝐋𝐟 (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))} {qp : ℕ × Bool}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hl : 𝐋𝐟 (.pairing da Lw Y Rw pp) = false) (hpp : pp.expr = .cap qp)
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k)
    (hex' : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (da, k.2.1 ++ [Step.compL], k.2.2))
    {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t} (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ)
    (hzd : plusTextDom X words (some ⟨r₀, t⟩) z) :
    ∃ c : (routeLetters X).K.K,
      (plusKeyDiscSum X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) r₀ t k (words := words)).val ℓ =
        c • (plusKeyDiscSum X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) r₀ t (da, k.2.1 ++ [Step.compL], k.2.2)
          (words := words)).val ℓ ∧
      (LegsAgree (plusLoopCaps X (routeTyping X) (concExtra X))
          (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1) ((portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨).reverse
          ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
            (((frontOfNums hex'.choose.v (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z)).drop
              (Lw.map 𝐥𝐨).length).take ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++
                portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨).length)
            (leftLift (𝐓𝐋𝐔).σ ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++
              portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1)))
          (((𝐌).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ((frontOfNums hex.choose.v (frZ r₀ t k z)).drop (Lw.map 𝐥𝐨).length)
            (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1)) k.2.2.2).getD k.2.2.2) → c ≠ 0)  := by
  obtain ⟨k1, k2, k3⟩ := k
  simp only at hk hex hex' hkl ⊢
  subst hk
  have hmem := mem_plusDiscList.mp hkl
  have hfam := mem_family_of_mem_plusDiscList hkl
  obtain ⟨hsub, hvk⟩ := Disc.family_sub (𝐊 r₀) Δ hvΔ _ hfam
  have hdk := partsDen_at_sub hdΔ hsub
  have hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames :=
    (readCapLeaf_pairing (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)).mp (by rw [hl]; simp)
  have hm' : (da, k2 ++ [Step.compL]) ∈ discPrunedFamily 𝐋𝐟 Δ :=
    discPrunedFamily_pairing_inner 𝐋𝐟 Δ hmem.1 hl
  have hkl' : (da, k2 ++ [Step.compL], k3) ∈
      plusDiscList Δ 𝐋𝐟 (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))) := by
    rw [mem_plusDiscList, plusStations_compL X r₀ _ da (.pairing da Lw Y Rw pp) k2]
    exact ⟨hm', hmem.2⟩
  obtain ⟨hsub', hvk'⟩ := Disc.family_sub (𝐊 r₀) Δ hvΔ _ (mem_family_of_mem_discPruned 𝐋𝐟 Δ _ hm')
  have hdk' := partsDen_at_sub hdΔ hsub'
  refine plusKeyDiscSum_close_pair X hid frZ dfl hex h hdk hvk rfl hpp hold hex' hz
    (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ) ?_ ?_ ?_ ?_ ?_
  · rw [funext (hfr _)]
    exact plusKey_frontVarNums_readAt X (hid r₀ t) hex h hdk hvk z k3.1 _
      (plusFrontVarsKinds_keys X r₀ t h 𝐋𝐟 hvΔ hfront hdΔ hp hR hkl)
      (plusKeyFrontVars_length X r₀ t.E 𝐋𝐟 hfront (plusCapFits X r₀ h hvΔ hdΔ hp hR) hmem.1)
  · rw [funext (hfr _)]
    exact plusKey_frontVarNums_readAt X (hid r₀ t) hex' h hdk' hvk' z k3.1 _
      (plusFrontVarsKinds_keys X r₀ t h 𝐋𝐟 hvΔ hfront hdΔ hp hR hkl')
      (plusKeyFrontVars_length X r₀ t.E 𝐋𝐟 hfront (plusCapFits X r₀ h hvΔ hdΔ hp hR) hm')
  · intro u eD pD hD
    obtain ⟨u₀, eD₀, pD₀, hD₀, hE₀, -, -⟩ :=
      plusKey_close_colourFree X (hid r₀ t) h hdk hvk rfl hpp hold hex.choose hex.choose_spec
    have e := Option.some.inj (hD.symm.trans hD₀)
    have e1 := congrArg (fun x : (Σ u v, Expr (𝐔).signature u v) × List ℕ => x.1) e
    simp only at e1
    have g1 := congrArg Sigma.fst e1
    simp only at g1
    subst g1
    obtain ⟨-, g2⟩ := Sigma.mk.inj_iff.mp e1
    have g2' := eq_of_heq g2
    obtain ⟨-, g3⟩ := Sigma.mk.inj_iff.mp g2'
    have g3' := eq_of_heq g3
    subst g3'
    exact plusKeyFrontVars_close_inner X r₀ t 𝐋𝐟 Δ hmem.1 rfl hl hpp hex.choose_spec eD hE₀
  · exact plusKey_colour_drop_consistent X (hid r₀ t) h hvΔ hdΔ hR hkl hex hzd (𝐜𝐪 r₀)
  · exact plusPair_inner_lines_of_list X r₀ t (hid r₀ t) h leg hi hwt hwo hΔ hvΔ
      (by rw [hfront]; simp) hdΔ hkl rfl hold hex'

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a pairing of a rotation at the disc of a record** (Lemma 14.52, Rule 3 of the fold of
Lemma 14.36): at the disc `Δ` of the expression `i` of a record, valid, with empty front, its parts denoting values, its
pairings closings or rotations, its term expanded to the closed expression of the text, with the front numbers of every key read at its front variables, a key of
the list of the fold whose disc is a pairing of a rotation not marked by the readout marker has, at the labels of a
tuple of the domain, as its value `c` times the value of the key of the paired disc; `c` does not vanish when the legs
of the expanded pairing agree. -/
theorem plusKeyDiscSum_rotate_pair_root (r₀ : Record) (t : PlusClosedText X Cp r₀) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) {kit : RecordKit}
    {i : ℕ} (hi : i < r₀.exprs.length) (hwt : r₀.WellTyped kit) (hwo : (concreteCat X).WiresOld)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ : (Record.partsAt (concreteCat X) leg kit r₀ i).disc = some Δ)
    (hvΔ : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (concreteCat X) r₀.program Δ)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hfr : ∀ k' z, frZ r₀ t k' z = plusFrontVarNums X r₀ t (hid r₀ t) (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k'.2.1) z)
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ 𝐋𝐟 (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hl : 𝐋𝐟 (.pairing da Lw Y Rw pp) = false)
    (hnc : ∀ q, pp.expr ≠ CExpr.cap q)
    (hpp : pp.expr = (concreteCat X).capPorts r₀.program
      (Section14Composite.leafPorts (concreteCat X) r₀.program (WordNode.dualWord Y)))
    (hYr : (concreteCat X).Listed (WordNode.dualWord Y))
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k)
    (hex' : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (da, k.2.1 ++ [Step.compL], k.2.2))
    {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t} (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ)
    (hzd : plusTextDom X words (some ⟨r₀, t⟩) z) :
    ∃ c : (routeLetters X).K.K,
      (plusKeyDiscSum X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) r₀ t k (words := words)).val ℓ =
        c • (plusKeyDiscSum X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) r₀ t (da, k.2.1 ++ [Step.compL], k.2.2)
          (words := words)).val ℓ ∧
      (LegsAgree (plusLoopCaps X (routeTyping X) (concExtra X))
          (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1) ((WordNode.dualWord Y).map 𝐥𝐨).reverse
          ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
            (((frontOfNums hex'.choose.v (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z)).drop
              (Lw.map 𝐥𝐨).length).take (rotWord (𝐔) 𝐥𝐨 (WordNode.dualWord Y)).length)
            (leftLift (𝐓𝐋𝐔).σ (rotWord (𝐔) 𝐥𝐨 (WordNode.dualWord Y)) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1)))
          (((𝐌).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ((frontOfNums hex.choose.v (frZ r₀ t k z)).drop (Lw.map 𝐥𝐨).length)
            (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1)) k.2.2.2).getD k.2.2.2) → c ≠ 0)  := by
  obtain ⟨k1, k2, k3⟩ := k
  simp only at hk hex hex' hkl ⊢
  subst hk
  have hmem := mem_plusDiscList.mp hkl
  have hfam := mem_family_of_mem_plusDiscList hkl
  obtain ⟨hsub, hvk⟩ := Disc.family_sub (𝐊 r₀) Δ hvΔ _ hfam
  have hdk := partsDen_at_sub hdΔ hsub
  have hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames :=
    (readCapLeaf_pairing (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)).mp (by rw [hl]; simp)
  have hm' : (da, k2 ++ [Step.compL]) ∈ discPrunedFamily 𝐋𝐟 Δ :=
    discPrunedFamily_pairing_inner 𝐋𝐟 Δ hmem.1 hl
  have hkl' : (da, k2 ++ [Step.compL], k3) ∈
      plusDiscList Δ 𝐋𝐟 (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))) := by
    rw [mem_plusDiscList, plusStations_compL X r₀ _ da (.pairing da Lw Y Rw pp) k2]
    exact ⟨hm', hmem.2⟩
  obtain ⟨hsub', hvk'⟩ := Disc.family_sub (𝐊 r₀) Δ hvΔ _ (mem_family_of_mem_discPruned 𝐋𝐟 Δ _ hm')
  have hdk' := partsDen_at_sub hdΔ hsub'
  refine plusKeyDiscSum_rotate_pair X hid frZ dfl hex h hdk hvk rfl hpp hYr hold hex' hz
    (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ) ?_ ?_ ?_ ?_ ?_
  · rw [funext (hfr _)]
    exact plusKey_frontVarNums_readAt X (hid r₀ t) hex h hdk hvk z k3.1 _
      (plusFrontVarsKinds_keys X r₀ t h 𝐋𝐟 hvΔ hfront hdΔ hp hR hkl)
      (plusKeyFrontVars_length X r₀ t.E 𝐋𝐟 hfront (plusCapFits X r₀ h hvΔ hdΔ hp hR) hmem.1)
  · rw [funext (hfr _)]
    exact plusKey_frontVarNums_readAt X (hid r₀ t) hex' h hdk' hvk' z k3.1 _
      (plusFrontVarsKinds_keys X r₀ t h 𝐋𝐟 hvΔ hfront hdΔ hp hR hkl')
      (plusKeyFrontVars_length X r₀ t.E 𝐋𝐟 hfront (plusCapFits X r₀ h hvΔ hdΔ hp hR) hm')
  · intro u eD pD hD
    obtain ⟨u₀, eD₀, pD₀, hD₀, hE₀, -, -⟩ :=
      plusKey_rotate_colourFree X (hid r₀ t) h hdk hvk rfl hpp hYr hold hex.choose hex.choose_spec
    have e := Option.some.inj (hD.symm.trans hD₀)
    have e1 := congrArg (fun x : (Σ u v, Expr (𝐔).signature u v) × List ℕ => x.1) e
    simp only at e1
    have g1 := congrArg Sigma.fst e1
    simp only at g1
    subst g1
    obtain ⟨-, g2⟩ := Sigma.mk.inj_iff.mp e1
    have g2' := eq_of_heq g2
    obtain ⟨-, g3⟩ := Sigma.mk.inj_iff.mp g2'
    have g3' := eq_of_heq g3
    subst g3'
    exact plusKeyFrontVars_rotate_inner X r₀ t 𝐋𝐟 Δ hmem.1 rfl hl hnc hex.choose_spec eD hE₀
  · exact plusKey_colour_drop_consistent X (hid r₀ t) h hvΔ hdΔ hR hkl hex hzd (𝐜𝐪 r₀)
  · exact plusPair_inner_lines_of_list X r₀ t (hid r₀ t) h leg hi hwt hwo hΔ hvΔ
      (by rw [hfront]; simp) hdΔ hkl rfl hold hex'

end SymPlGH.Paper.Section14Record
