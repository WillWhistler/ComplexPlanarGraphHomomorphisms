module

public import SymPlGH.Paper.Section14DiscHiddenTurns

/-!
# Sort of the turn in the wrap rule (Lemma 14.36)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

attribute [local instance] Classical.propDecidable

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
/-- The turn coordinates of the expansion. -/
local notation "𝐰𝐜" => wordCoords ws (plusX X R ex) (plusWp X R ex ws) c
/-- The read letters of the word nodes at the lifts of their readers. -/
local notation "𝐫𝐥" => nodeReadLetters (𝐓𝐋𝐔) (plusX X R ex) ws 1 c

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ}

/- Every letter carried by this turn has the sort of its reader at the turn coordinate. -/
set_option maxHeartbeats 3200000 in
theorem plusWrap_carrier_sort (hex : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps))
    {m : ℕ} (hm : m < (𝐰𝐜).length) {x₁ : ℕ × ℕ}
    (hxm : (x₁, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0)
    {a b : Fin (plusTDatum X R ex).letters}
    (ha : LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws)
      (plusX X R ex) ws 1 c 0 x₁ a)
    (hk : (𝐓𝐋𝐔).kindAt 1 E (𝐰𝐜)[m] = .reader b) :
    (plusTDatum X R ex).letterSort a = (plusTDatum X R ex).letterSort b := by
  have hE := hex
  -- the kinds of the turn coordinates
  have hwp : ∀ J : CExpr (plusRD X R ex).signature, IsWordNode J →
      ∀ {E' : Σ u v, OExpr (plusRD X R ex).signature u v} {ps' : List ℕ},
        CExpr.expandVars (plusX X R ex) ws J = some (E', ps') → plusWp X R ex ws J = readSlots E'.2.2 :=
    fun J hJ _ _ h => turnCoords_eq_readSlots (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) J hJ h
  have hkinds := kinds_nodeReadLetters (𝐓𝐋𝐔) (plusX X R ex) ws (plusWp X R ex ws) hwp c 1 hE
  have hlenK : (𝐫𝐥).length = (𝐰𝐜).length := hkinds.length_eq.symm
  have hb : ∀ m (hm : m < (𝐰𝐜).length),
      (𝐓𝐋𝐔).kindAt 1 E (𝐰𝐜)[m] = .reader ((𝐫𝐥)[m]'(hlenK ▸ hm)) := fun m hm =>
    (List.forall₂_iff_get.mp hkinds).2 m hm (hlenK ▸ hm)
  -- the typed letters at the letters carrying the turns
  have hfit := length_nodeReadLetters_of_expands (𝐓𝐋𝐔) (X := plusX X R ex) (ws := ws) (letterCup := 𝐜𝐮)
    (fun w => rfl) (readSlots_letterCupOf _ _) c (Option.isSome_iff_exists.mpr ⟨_, hE⟩) 1
  have hT := plusTurnsIn X R ex ws (𝐜𝐮) (fun _ => True) c 0 0 hE
  have hturnE : ∀ (x₁ : ℕ × ℕ) (m : ℕ) (hm : m < (𝐰𝐜).length),
      (x₁, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 →
        LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c 0
          x₁ ((𝐫𝐥)[m]'(hlenK ▸ hm)) := by
    intro x₁ m hm hxm
    obtain ⟨-, e, he, i, hdi, hl⟩ := nodeReadLetters_at_turnsIn (𝐓𝐋𝐔) (plusX X R ex) ws (𝐜𝐮) plusTabTurns
      (fun _ => True) 1 c 0 0 hfit hT x₁ m hxm trivial
    rw [Nat.sub_zero, List.getElem?_eq_getElem (hlenK ▸ hm)] at hdi
    exact plusLeafEntry_read e he x₁ i _ hl hdi.symm
  have he : (𝐫𝐥)[m]'(hlenK ▸ hm) = b := by
    have h := (hb m hm).symm.trans hk
    injection h
  rw [← he]
  exact leafEntry_sort (fun _ => rfl) (fun _ => rfl) (fun x => plusLifts_mate X R ex x)
    (fun l x => plusLifts_dual X R ex l x) (plusTDatum_sort_dual X R ex) 1 c 0 ha (hturnE x₁ m hm hxm)


end Plus

end SymPlGH.Paper.Section14Record
