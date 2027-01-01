module

public import SymPlGH.Paper.Section14RecordKitCorrespondNatural

/-!
# The gathering of base vectors at the kit (proof of Lemma 14.23, `Boxes`)

The juxtaposition of two base-vector forms puts four base vectors side by side, one optional base vector of each side
for each form. Lemma 14.13 gathers them into one base vector of each side (`exists_gather`): a map `G` of the system
from the string of the two gathered base vectors to the string of the four sends the two gathered base vectors to a
nonzero constant `c_G` times the four. Read on the bank wire types of the kit (`bankWord`), the map `G` is natural for
the passages of both colours at the kit and sends the base vectors of the kit to `c_G` times the four
(`kit_gather`).

Lemma 14.13 and the proof of Lemma 14.23 (`Boxes`, juxtaposition).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even.Cert (dimsOf)
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- **The boxes of the kit are closed under complex multiples.** -/
theorem plane_smul (B : KitBlocks X) (c : ℂ) {Y : Word} {t : List ℕ → ℂ} (h : (plane B).mem Y t) :
    (plane B).mem Y (fun l => c * t l) := by
  obtain ⟨c₀, t₀, h₀, e⟩ := h
  exact ⟨c * c₀, t₀, h₀, fun l vl => by show c * t l = _; rw [e l vl, mul_assoc]⟩

/-- **The string of the base vector of an optional vacuum** of the bank of the side `s`: its bank wire type. -/
def bankWord (s : Bool) (o : Option ℕ) : Word := o.toList.map fun ω => (bankBlock s ω, false)

variable {X}

theorem bankWord_bank {s : Bool} {o : Option ℕ} (h : ∀ ω ∈ o, ω ∈ (𝕋).vacua s) :
    (routeBanks X).BankWord (bankWord s o) := by
  intro N hN
  obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp hN
  exact ⟨rfl, s, List.mem_map_of_mem (h ω (Option.mem_toList.mp hω))⟩

theorem bankWord_vacs (s : Bool) (o : Option ℕ) :
    (bankWord s o).map (fun N => (routeBanks X).vacOf N.1) = o.toList := by
  cases o with
  | none => rfl
  | some ω =>
      show [(bankBlock s ω) / 4 / 2] = [ω]
      rw [(bankBlock_digits s ω).2.1]

theorem bankWord_append {U W : Word} (hU : (routeBanks X).BankWord U) (hW : (routeBanks X).BankWord W) :
    (routeBanks X).BankWord (U ++ W) := fun N hN => (List.mem_append.mp hN).elim (hU N) (hW N)

variable (X)

/-- **The gathering of four base vectors at the kit** (Lemma 14.13, the proof of Lemma 14.23, juxtaposition): for
optional vacua `N₁'`, `N₁`, `N₂'`, `N₂` of the right, left, right and left banks there are an optional vacuum of each
side, a map `G` of the table and a nonzero constant `c_G`; read on the bank wire types, `G` goes from the string of
the two base vectors to the string of the four, commutes with the passages of both colours at the kit, and sends the
two base vectors to `c_G` times the four. -/
theorem kit_gather (oR₁ oL₁ oR₂ oL₂ : Option ℕ) (hR₁ : ∀ ω ∈ oR₁, ω ∈ (𝕋).vacua true)
    (hL₁ : ∀ ω ∈ oL₁, ω ∈ (𝕋).vacua false) (hR₂ : ∀ ω ∈ oR₂, ω ∈ (𝕋).vacua true)
    (hL₂ : ∀ ω ∈ oL₂, ω ∈ (𝕋).vacua false) :
    ∃ (oR oL : Option ℕ) (G : List ℕ → List ℕ → (routeLetters X).K.K) (c : (routeLetters X).K.K), c ≠ 0 ∧
      (∀ ω ∈ oR, ω ∈ (𝕋).vacua true) ∧ (∀ ω ∈ oL, ω ∈ (𝕋).vacua false) ∧
      (∀ s, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass s)
        (bankWord true oR ++ bankWord false oL)
        ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂))
        (fun y x => (routeLetters X).K.complexEmbedding (G y x))) ∧
      ∀ u, Valid (kit (routeBlocks X)).dim
          ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) u →
        sumOver (kit (routeBlocks X)).dim (bankWord true oR ++ bankWord false oL) (fun u' =>
          (routeLetters X).K.complexEmbedding (G u u') *
            vacProd (routeBanks X).vac (bankWord true oR ++ bankWord false oL) u') =
          (routeLetters X).K.complexEmbedding c *
            vacProd (routeBanks X).vac
              ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) u := by
  obtain ⟨oR, oL, G, c, hc, hR, hL, nat, law⟩ := exists_gather (X := X) oR₁ oL₁ oR₂ oL₂ hR₁ hL₁ hR₂ hL₂
  have bIn : (routeBanks X).BankWord (bankWord true oR ++ bankWord false oL) :=
    bankWord_append (bankWord_bank hR) (bankWord_bank hL)
  have bOut : (routeBanks X).BankWord
      ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) :=
    bankWord_append (bankWord_append (bankWord_bank hR₁) (bankWord_bank hL₁))
      (bankWord_append (bankWord_bank hR₂) (bankWord_bank hL₂))
  have vIn : (bankWord true oR ++ bankWord false oL).map (fun N => (routeBanks X).vacOf N.1) =
      oR.toList ++ oL.toList := by
    rw [List.map_append, bankWord_vacs, bankWord_vacs]
  have vOut : ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)).map
      (fun N => (routeBanks X).vacOf N.1) = (oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList) := by
    rw [List.map_append, List.map_append, List.map_append, bankWord_vacs, bankWord_vacs, bankWord_vacs,
      bankWord_vacs]
  have eIn : expandW (routeBlocks X).wl (bankWord true oR ++ bankWord false oL) =
      baseWord X (oR.toList ++ oL.toList) := by
    rw [(routeBanks X).expandW_bank bIn, vIn]
  have eOut : expandW (routeBlocks X).wl
      ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) =
      baseWord X ((oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList)) := by
    rw [(routeBanks X).expandW_bank bOut, vOut]
  refine ⟨oR, oL, G, c, hc, hR, hL, fun s => ?_, fun u vu => ?_⟩
  · have n₁ := nat s
    rw [← eIn, ← eOut] at n₁
    refine IsNaturalMap.congr_valid (fun y x vy vx => ?_) (kit_natural_of_table (routeBlocks X) s n₁)
    rw [(routeBanks X).expandI_bank bOut vy, (routeBanks X).expandI_bank bIn vx]
  · have vu' : Valid (𝕋).old.dim (baseWord X ((oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList))) u := by
      have h := valid_expandI (dimE := (routeLetters X).dim) (wl := (routeBlocks X).wl) vu
      rw [eOut, (routeBanks X).expandI_bank bOut vu] at h
      exact h
    have L₀ := congrArg (routeLetters X).K.complexEmbedding (law u vu')
    simp only [map_sumOver, map_mul] at L₀
    rw [(routeBanks X).vacProd_bank bOut vu, vOut, ← L₀]
    rw [sumOver_congr _ _ fun u' vu'' => by rw [(routeBanks X).vacProd_bank bIn vu'', vIn],
      (routeBanks X).sumOver_bank bIn, vIn]
    rfl

end Route

end SymPlGH.Paper.Section14RecordKit
