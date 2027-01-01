module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSGateMid
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsForced
public import SymPlGH.Paper.Section14RecordPlusEvalKitValues
public import SymPlGH.Even.Direct.Route.RouteLeafWordsOld
public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoTurns

/-!
# The strip entries of the island table of `D⁺` at the kit (Section 14.10)

At a strip label the island table of `D⁺` at the kit is the table of the route read over `D⁺`
(`plusIslandTableI_strip`): a strip label is no transport label and no label of the closure of a bank. So its strip
entries are the read gates of the gate family of the strips of `D⁺` on the strip words of the route
(`plusIslandTableI_stripEntry`), by the strip entries of the route (`routeIslandC`) read over `D⁺`
(`EvenDatumCore'.withKeys_strip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

/-- The strip labels of the island cores of the route. -/
abbrev plusStripL : ℕ → Bool := coreStripL (routeCoreOf (𝕋) (𝕋).islandLabel)

/-- **A strip label is the label of the strip of a side.** -/
theorem plusStripL_label {l : ℕ} (hl : plusStripL X l = true) :
    ∃ s, routeCoreOf (𝕋) (𝕋).islandLabel l = some (.sl s) := by
  unfold plusStripL coreStripL at hl
  split at hl
  · rename_i s hs
    exact ⟨s, hs⟩
  · exact absurd hl Bool.false_ne_true

/-- **No closure of a bank of the island table of the probes sits at a strip label.** -/
theorem kitCloseTableI_strip {l : ℕ} (hl : plusStripL X l = true) (u v : Word) :
    kitCloseTableI X B V l u v = none := by
  obtain ⟨s, hs⟩ := plusStripL_label X hl
  obtain ⟨rfl, -⟩ := routeCoreOf_mem hs
  unfold kitCloseTableI
  refine List.findSome?_eq_none_iff.mpr fun p hp => ?_
  obtain ⟨s', ch, hs'⟩ := kitCloseKeys_label X B V (kitCloseKeysI_sub X B V hp)
  have hne : p.1 ≠ coreLabel (𝕋) (𝕋).islandLabel (.sl s) := fun h =>
    CoreKind.noConfusion (routeCoreLabel_injective X (hs'.symm.trans h))
  rw [ite_eq_right_iff.mpr fun h => absurd h hne]

attribute [local irreducible] routeDatumAt plusCore in
/-- The island table of `D⁺` from a table of the route at a label and two words depends only on the entry there. -/
theorem plusIslandOf_congr (R : RouteTyping) (ex : List PlusKey)
    {rt rt' : ℕ → (u v : Word) → Option (OExpr ((routeDatumAt X R).datum 𝐟 𝐜).signature (u.map (routeDatumAt X R).lo)
      (v.map (routeDatumAt X R).lo))} {l : ℕ} {u v : Word} (h : rt l u v = rt' l u v) :
    plusIslandOf X R ex rt l u v = plusIslandOf X R ex rt' l u v := by
  unfold plusIslandOf
  exact congrArg (Option.map _) h

/-- **At a strip label the island table of `D⁺` is the table of the route read over `D⁺`.** -/
theorem plusIslandTableI_strip {l : ℕ} (hl : plusStripL X l = true) (u v : Word) :
    plusIslandTableI X B V l u v = plusIslandOf X (𝐑) (𝐱) (routeTableSide X).table l u v := by
  obtain ⟨s, hs⟩ := plusStripL_label X hl
  rw [plusIslandTableI, plusEvalTableT_ne X (𝐑) (𝐱) _ (plusStripL_ne_trLabel X l hl)]
  unfold kitIslandTableI
  rw [kitCloseTableI_strip X B V hl u v, Option.orElse_none]
  exact plusIslandOf_congr X (𝐑) (𝐱) (kitCoreTable_of_core X hs (fun _ _ h => CoreKind.noConfusion h) u v)

/-- **The far word of the target of a strip is its strip word.** -/
theorem farWordOf_eq_stripWord (v : Word) : RouteCoupons.farWordOf v = stripWord v := rfl

/-- An entry of the island table of `D⁺` from a table of the route is an entry of the route table, read over `D⁺`. -/
theorem plusIslandOf_some_inv (R : RouteTyping) (ex : List PlusKey)
    {rt : ℕ → (u v : Word) → Option (OExpr ((routeDatumAt X R).datum 𝐟 𝐜).signature (u.map (routeDatumAt X R).lo)
      (v.map (routeDatumAt X R).lo))} {l : ℕ} {u v : Word}
    {e' : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (h : plusIslandOf X R ex rt l u v = some e') : ∃ e₀, rt l u v = some e₀ := by
  rcases hrt : rt l u v with _ | e₀
  · rw [plusIslandOf_of_none X R ex hrt] at h
    exact absurd h (by simp)
  · exact ⟨e₀, rfl⟩

/-- **The words of a strip entry of the island table of `D⁺`**: its source is the enlarged leg
`[Aᵛ, Aᵛ, A]` of the strand of its side and its target the strip word, the enlarged leg and the dual of the strip
word. -/
theorem plusIslandTableI_stripShape {l : ℕ} {s : Bool} (hs : (𝐤) l = some (.sl s)) {u v : Word}
    {e' : OExpr (plusRD X (𝐑) (𝐱)).signature (u.map (plusLo X (𝐑) (𝐱))) (v.map (plusLo X (𝐑) (𝐱)))}
    (he : plusIslandTableI X B V l u v = some e') :
    u = enlargedLegWord ((𝕋).L.strand s) ∧
      v = RouteCoupons.farWordOf v ++ (enlargedLegWord ((𝕋).L.strand s) ++ WordNode.dualWord (RouteCoupons.farWordOf v)) := by
  have hl : plusStripL X l = true := by
    unfold plusStripL coreStripL
    rw [hs]
  rw [plusIslandTableI_strip X B V hl u v] at he
  obtain ⟨e₀, he₀⟩ := plusIslandOf_some_inv X (𝐑) (𝐱) he
  rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hs] at he₀
  simp only [RouteCoupons.coreAt] at he₀
  split_ifs at he₀ with h
  · exact h

/-- The target of a strip entry of the island table of `D⁺` has the length of its source and twice its strip word. -/
theorem plusIslandTableI_stripLength {l : ℕ} {s : Bool} (hs : (𝐤) l = some (.sl s)) {u v : Word}
    {e' : OExpr (plusRD X (𝐑) (𝐱)).signature (u.map (plusLo X (𝐑) (𝐱))) (v.map (plusLo X (𝐑) (𝐱)))}
    (he : plusIslandTableI X B V l u v = some e') :
    2 * (stripWord v).length + u.length = v.length := by
  obtain ⟨hu, hv⟩ := plusIslandTableI_stripShape X B V hs he
  have h := congrArg List.length hv
  rw [hu]
  simp only [List.length_append, enlargedLegWord, WordNode.dualWord, List.length_map, List.length_reverse,
    List.length_cons, List.length_nil] at h ⊢
  rw [← farWordOf_eq_stripWord]
  omega

/-- **The data of the island cores of the route**, at no state. -/
abbrev routeIslandC₀ :=
  routeIslandC X (routeTwist_laws X (𝐑)).one (routeML X) (routeML_lineOld X) ∅ [] (fun _ hp => hp.elim)

/-- **The strip entries of the island table of `D⁺` are the read gates of the gates of the strips of `D⁺`**: at a strip label, on the strip word of the route, a word of good letters, at a leg port. -/
theorem plusIslandTableI_stripEntry : ∀ (l : ℕ) (us vs : Word)
    (e' : OExpr (plusRD X (𝐑) (𝐱)).signature (us.map (plusLo X (𝐑) (𝐱))) (vs.map (plusLo X (𝐑) (𝐱)))),
    plusStripL X l = true → plusIslandTableI X B V l us vs = some e' →
      ∃ W : List (Fin (2 * (routeKeyData X (𝐑)).names.length)), (∀ a ∈ W, coreGood (𝕋) a) ∧
        coreStripOf (loD (routeDatumAt X (𝐑)) 𝐟 𝐜) (routeCoreOf (𝕋) (𝕋).islandLabel) l us vs = some W ∧
        us.map (plusLo X (𝐑) (𝐱)) ∈ SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) 𝐟 𝐜 (𝕋) ∧
        ∃ hv : (W.map (farOf (routeLine X (𝐑)) (plusGateL₀ X (𝐑))) :
            List (Fin (plusRD X (𝐑) (𝐱)).letters)) ++
            (innerPort (portNext (plusRD X (𝐑) (𝐱)) (routeLine X (𝐑)) (plusGateL₀ X (𝐑))
              (SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) 𝐟 𝐜 (𝕋))) W (us.map (plusLo X (𝐑) (𝐱))) ++
            (W.map (dualOf (plusRD X (𝐑) (𝐱)) (routeLine X (𝐑)) (plusGateL₀ X (𝐑)))).reverse) =
              vs.map (plusLo X (𝐑) (𝐱)),
          e' = castTarget hv (readFold (R := plusRD X (𝐑) (𝐱)) (farOf (routeLine X (𝐑)) (plusGateL₀ X (𝐑)))
            (dualOf (plusRD X (𝐑) (𝐱)) (routeLine X (𝐑)) (plusGateL₀ X (𝐑)))
            (portNext (plusRD X (𝐑) (𝐱)) (routeLine X (𝐑)) (plusGateL₀ X (𝐑))
              (SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) 𝐟 𝐜 (𝕋)))
            (plusStripGate X (𝐑) (𝐱)) W (us.map (plusLo X (𝐑) (𝐱)))) :=
  fun l us vs e' hl he => by
    obtain ⟨W, hW, hs, -, hv, he'⟩ := EvenDatumCore'.withKeys_strip (routeDatumAt X (𝐑)) (plusKeysAt X (𝐑) (𝐱))
      (plusWords (𝕋) (routeKeyData X (𝐑))) (plusTable (𝕋) (routeKeyData X (𝐑))) 𝐟 𝐜 (routeNames_nodup X (𝐑)) (𝕋)
      (routeRotIdx X (𝐑)) (route_rot_in X (𝐑)) (route_rot_out X (𝐑)) (routeLine X (𝐑)) (plusGateL₀ X (𝐑))
      (plusStripL X) (coreGood (𝕋)) (fun P => P ∈ SymPlGH.Record.Direct.legPorts (routeDatumAt X (𝐑)) 𝐟 𝐜 (𝕋))
      (coreStripOf (loD (routeDatumAt X (𝐑)) 𝐟 𝐜) (routeCoreOf (𝕋) (𝕋).islandLabel)) (routeTableSide X).table
      (plusIslandTableI X B V) (routeIslandC₀ X).strip (fun l us vs hl => plusIslandTableI_strip X B V hl us vs)
      l us vs e' hl he
    obtain ⟨s, hsl⟩ := plusStripL_label X hl
    obtain ⟨hu, -⟩ := plusIslandTableI_stripShape X B V hsl he
    have hleg' : us.map (plusLo X (𝐑) (𝐱)) ∈ SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) 𝐟 𝐜 (𝕋) := by
      rw [hu]
      exact legW_mem_legPorts (plusCore X (𝐑) (𝐱)) 𝐟 𝐜 (𝕋) s
    exact ⟨W, hW, hs, hleg', hv, he'⟩

end SymPlGH.Paper.Section14Record
