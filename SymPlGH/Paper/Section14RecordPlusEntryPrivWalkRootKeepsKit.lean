module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootKeepsLeaf
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootKeeps
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSStrips
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsWords
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveTables

/-!
# The typed entries of the island table of `D⁺` at the kit keep the selected parts off the colours (Section 14.10)

Every entry of the island table of `D⁺` at the kit is untwisted (`plusIslandI_untwistedAll`), and its typed image keeps
the selected parts off the colours at every right lift (`plusIslandI_keeps`):

* at the transport label the entry is an entry of the table of `D⁺` (`plusHXK`);
* the closures of the banks output two colours, and the unit and the split of the enlarged COPY output strand letters,
  all colours (`plusKeeps_typedImage_summed`);
* a strip entry is a read gate on the leg port of a shore, whose inner port is that leg port, of strand letters
  (`plusKeeps_typedImage_readFold`);
* a leaf entry keeps the selected parts at every node (`plusKeeps_typedImage_kitLeaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.RouteCoupons

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  {f : ℂ → L.K} {conj : L.K →+* L.K} {nodup : κ.names.Nodup}
  {slAt : ∀ (s : Bool) (Y : Word), Option (OExpr (C.datum f conj).signature
    ((enlargedLegWord (T.L.strand s)).map C.lo)
    ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map C.lo))}
  {dlAt : ∀ (s : Bool) (Z : Word), Option (OExpr (C.datum f conj).signature
    (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo) (Z.map C.lo))}
  {clAt : Bool → ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}

/-- **The unit of a rail outputs the enlarged leg word of its strand.** -/
theorem coreAt_cu_target {s : Bool} {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.coreAt f conj nodup slAt dlAt clAt (.cu s) u v = some e) : v = enlargedLegWord (T.L.strand s) := by
  simp only [coreAt] at he
  by_cases h : u = [(T.L.strand s, true), (T.L.strand s, false)] ∧ v = enlargedLegWord (T.L.strand s)
  · exact h.2
  · rw [dite_eq_right h] at he
    cases he

/-- **The split of a rail outputs two enlarged leg words of its strand.** -/
theorem coreAt_dp_target {s : Bool} {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.coreAt f conj nodup slAt dlAt clAt (.dp s) u v = some e) :
    v = enlargedLegWord (T.L.strand s) ++ enlargedLegWord (T.L.strand s) := by
  simp only [coreAt] at he
  by_cases h : u = enlargedLegWord (T.L.strand s) ∧
      v = enlargedLegWord (T.L.strand s) ++ enlargedLegWord (T.L.strand s)
  · exact h.2
  · rw [dite_eq_right h] at he
    cases he

end SymPlGH.Record.Direct.RouteCoupons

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
set_option hygiene false in
local notation "𝐓𝐋𝐔𝐤" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))

/-- **Every entry of the island table of `D⁺` at the kit is untwisted**: at the transport label it is an entry of the
table of `D⁺`, elsewhere an entry of an island. -/
theorem plusIslandI_untwistedAll : ∀ (l : ℕ) (u v : Word)
    (e : OExpr (plusRD X 𝐑 𝐱).signature (u.map (plusLo X 𝐑 𝐱)) (v.map (plusLo X 𝐑 𝐱))),
    plusIslandTableI X B V l u v = some e → Expr.Untwisted (𝐓𝐋𝐔𝐤).σ e := by
  intro l u v e he
  by_cases hl : l = plusTrLabel X 𝐑
  · subst hl
    rw [plusIslandTableI, plusEvalTableT_tr] at he
    exact plusTableT_untwistedT X 𝐑 𝐱 _ u v e he
  · exact plusIslandI_untwisted X B V l u v e hl he

/-- The strand letters of the route are colours of `D⁺`. -/
theorem plusSm_strandKit (s o : Bool) : plusSm X 𝐑 𝐱 (plusLo X 𝐑 𝐱 ((𝕋).L.strand s, o)) = true :=
  plusSm_of_routeRail X 𝐑 𝐱 _ (routeRail_strandLetter X s o)

/-- **The typed entries of the island table of `D⁺` at the kit keep the selected parts off the colours**, at every right lift. -/
theorem plusIslandI_keeps : ∀ (l : ℕ) (us vs : Word)
    (e : OExpr (plusRD X 𝐑 𝐱).signature (us.map (plusLo X 𝐑 𝐱)) (vs.map (plusLo X 𝐑 𝐱))),
    plusIslandTableI X B V l us vs = some e → ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) h,
      KeepsSelS (plusTD_laws X 𝐑 𝐱) (plusSmT X 𝐑 𝐱) (plusCouponOutS X 𝐑 𝐱)
        (LiftedLetters.typedImage (plusTypedImage X 𝐑 𝐱) ρ e h) := by
  intro l us vs e he₀ ρ h
  by_cases hl : l = plusTrLabel X 𝐑
  · subst hl
    have he := he₀
    rw [plusIslandTableI, plusEvalTableT_tr] at he
    exact plusHXK X 𝐑 𝐱 (plusTrLabel X 𝐑) us vs e he ρ h
  have he := he₀
  rw [plusIslandTableI, plusEvalTableT_ne X 𝐑 𝐱 _ hl] at he
  rcases kitIslandTableI_cases X B V he with ⟨s, b, -, -, huv⟩ | ⟨k, e₀, hk, hnot, hk₀, he'⟩
  · have hv : vs = [colourAt X 𝐑 s true, colourAt X 𝐑 s false] := (Prod.mk.inj huv).2
    refine plusKeeps_typedImage_summed X 𝐑 𝐱 e ρ h fun a ha => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    rw [hv] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact plusSm_strandKit X B V s true
    · exact plusSm_strandKit X B V s false
  cases k with
  | cl s ch => exact absurd rfl (hnot s ch)
  | cu s =>
      have hv := RouteCoupons.coreAt_cu_target _ hk₀
      refine plusKeeps_typedImage_summed X 𝐑 𝐱 e ρ h fun a ha => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      rw [hv] at hy
      simp only [enlargedLegWord, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact plusSm_strandKit X B V s _
  | dp s =>
      have hv := RouteCoupons.coreAt_dp_target _ hk₀
      refine plusKeeps_typedImage_summed X 𝐑 𝐱 e ρ h fun a ha => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      rw [hv] at hy
      simp only [enlargedLegWord, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> exact plusSm_strandKit X B V s _
  | sl s =>
      have hsl : plusStripL X l = true := by
        unfold plusStripL coreStripL
        rw [hk]
      obtain ⟨hus, -⟩ := plusIslandTableI_stripShape X B V hk he₀
      obtain ⟨W, -, -, hleg, hv, he''⟩ := plusIslandTableI_stripEntry X B V l us vs _ hsl he₀
      revert h
      rw [he'']
      intro h
      refine (keepsSelS_typedImage_castTarget (plusTypedImage X 𝐑 𝐱) ρ hv _ h).mpr ?_
      refine plusKeeps_typedImage_readFold X 𝐑 𝐱 W _ ρ _ fun a ha => ?_
      have ha' : a ∈ us.map (plusLo X 𝐑 𝐱) :=
        innerPort_fixed _ (portNext_leg (plusRD X 𝐑 𝐱) (routeLine X 𝐑) (plusGateL₀ X 𝐑) _ hleg) W ▸ ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha'
      rw [hus] at hy
      simp only [enlargedLegWord, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact plusSm_strandKit X B V s _
  | dl s =>
      have hK := plusKeeps_typedImage_kitLeaf X 𝐱 s us vs e₀ hk₀ (congrArg (List.map · us) (routeLo_eq_plusLo X 𝐑 𝐱))
        (congrArg (List.map · vs) (routeLo_eq_plusLo X 𝐑 𝐱)) ρ
      revert h
      rw [he']
      exact hK

end SymPlGH.Paper.Section14Record
