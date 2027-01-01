module

public import SymPlGH.Paper.Section14RecordKitFormOpsInst
public import SymPlGH.Paper.Section14RecordKitWhite
public import SymPlGH.Paper.Section14RecordPlusRunsGatherCoveredConcrete
public import SymPlGH.Paper.Section14RecordPlusCovered

/-!
# The catalogue of the expansion covers the tensors of the forms at the matrix of the datum (proof of Lemma 14.23)

At the matrix of the datum the catalogue of the expansion `D⁺` (`plusCatalogue`) has a local tensor for every fixed
tensor and map that the operations of the kit on base-vector forms (`routeFormOps`, read on the bank wire types of the kit) write:

* the base vector of a bank wire type, the fixed tensor of the vacuum of its bank (`concreteCat_base_isSome`);
* the gather map of four optional bank wire types, from the string of the two gathered base vectors to the string of
  the four (`concreteCat_gather_isSome`, from the words of the normalization of the four vacua);
* the transports of the rotations (`Section14RecordKitCatalogueRotCovers`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even.Exist
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-- The spelling of a word by the letters of its wire types is its expansion. -/
theorem flatWord_eq_expandW (wl : ℕ → Word) : ∀ w : Word, flatWord wl w = expandW wl w
  | [] => rfl
  | a :: w => by
    rw [show flatWord wl (a :: w) = flatLetter wl a ++ flatWord wl w from List.flatMap_cons, flatWord_eq_expandW wl w]
    rfl

/-- The operations on forms, read across an equality of the banks, keep their labels and wires. -/
theorem KitFormOps.fields_cast {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {b b' : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (e : b = b') (ops : KitFormOps K Kt letters b Gen) :
    (e ▸ ops).baseTag = ops.baseTag ∧ (e ▸ ops).rotWire = ops.rotWire ∧ (e ▸ ops).rotInv = ops.rotInv ∧
      (e ▸ ops).gatherTag = ops.gatherTag ∧ (e ▸ ops).gatherR = ops.gatherR ∧ (e ▸ ops).gatherL = ops.gatherL := by
  subst e
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (r : ℕ) (e : routeBank X = fun s b => (recordKit X r).bank s ((recordKit X r).wire b))

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

theorem routeFormOps_cast_baseTag : (e ▸ routeFormOps X r).baseTag = (routeBanks X).vacOf :=
  (KitFormOps.fields_cast _ _).1

theorem routeFormOps_cast_rotWire : (e ▸ routeFormOps X r).rotWire = rotWire X :=
  (KitFormOps.fields_cast _ _).2.1

theorem routeFormOps_cast_gatherTag : (e ▸ routeFormOps X r).gatherTag = gatherTag X :=
  (KitFormOps.fields_cast _ _).2.2.2.1

theorem routeFormOps_cast_gatherR : (e ▸ routeFormOps X r).gatherR = gatherR X :=
  (KitFormOps.fields_cast _ _).2.2.2.2.1

theorem routeFormOps_cast_gatherL : (e ▸ routeFormOps X r).gatherL = gatherL X :=
  (KitFormOps.fields_cast _ _).2.2.2.2.2

theorem routeFormOps_cast_rotInv : (e ▸ routeFormOps X r).rotInv = true :=
  (KitFormOps.fields_cast _ _).2.2.1

variable {X r e}

theorem recordKit_bank_iff {s : Bool} {b : ℕ} :
    (recordKit X r).bank s ((recordKit X r).wire b) ↔ b ∈ (routeBanks X).banks s :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

theorem optBank_route {s : Bool} {o : Option ℕ}
    (h : OptBank (fun s b => (recordKit X r).bank s ((recordKit X r).wire b)) s o) : OptBank (routeBank X) s o :=
  fun b hb => recordKit_bank_iff.mp (h b hb)

/-- The letter of the vacuum of a bank is a current of the bank. -/
theorem vacLetter_bankLetter {s : Bool} {ω : ℕ} (hω : ω ∈ (𝕋).vacua s) :
    (routeExtraction X).vacLetter ω ∈ (routeLetters X).bankLetterList := by
  obtain ⟨M, rfl⟩ := EvenTableInputs.exists_vacuum_of_mem_vacua (route_fd X) (routeTyping X) hω
  rw [routeExtraction_vacLetter X s M]
  exact (routeLetters X).mem_bankLetterList.mpr ⟨s, M, rfl⟩

/-! ## The base vectors -/

variable (X r e)

/-- **The base vector of a bank wire type is in the catalogue.** -/
theorem concreteCat_base_isSome (s : Bool) (N : ℕ) (h : (recordKit X r).bank s ((recordKit X r).wire N)) :
    ((plusCatalogue X (routeBlocks X) (routeBanks X)).fixed ((e ▸ routeFormOps X r).baseTag N) [] [(recordKit X r).wire N]).isSome := by
  have hb : N ∈ (routeBanks X).banks s := recordKit_bank_iff.mp h
  obtain ⟨hω, -⟩ := bankWire_digits hb
  have hlt := vac_lt_entBase hω
  have hg : gatherOf X ((routeBanks X).vacOf N) = none := by
    unfold gatherOf
    rw [if_neg (by omega), if_neg (by unfold unitTag; omega)]
  have hent : entRecipe X ((routeBanks X).vacOf N) = none := by
    unfold entRecipe
    rw [if_neg (by omega)]
  have hwl : flatWord (routeBlocks X).wl [(N, false)] =
      [((routeExtraction X).vacLetter ((routeBanks X).vacOf N), true)] := by
    show flatLetter (routeBlocks X).wl (N, false) ++ [] = _
    rw [List.append_nil]
    exact (routeBanks X).bankWord s N hb
  rw [routeFormOps_cast_baseTag]
  show ((plusCatalogue X (routeBlocks X) (routeBanks X)).fixed ((routeBanks X).vacOf N) [] [(N, false)]).isSome
  rw [plusCatalogue_fixed_eq, hg]
  simp only [hent]
  rw [hwl]
  exact oldAt_isSome X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) (vacKey_mem hω) rfl

/-! ## The gather maps -/

variable {X}

variable (X)

/-- **The gather map of four optional bank wire types is in the catalogue**, from the string of the two gathered
base vectors to the string of the four. -/
theorem concreteCat_gather_isSome (R₁ L₁ R₂ L₂ : Option ℕ)
    (h₁ : OptBank (fun s b => (recordKit X r).bank s ((recordKit X r).wire b)) true R₁)
    (h₂ : OptBank (fun s b => (recordKit X r).bank s ((recordKit X r).wire b)) false L₁)
    (h₃ : OptBank (fun s b => (recordKit X r).bank s ((recordKit X r).wire b)) true R₂)
    (h₄ : OptBank (fun s b => (recordKit X r).bank s ((recordKit X r).wire b)) false L₂) :
    ((plusCatalogue X (routeBlocks X) (routeBanks X)).fixed ((e ▸ routeFormOps X r).gatherTag R₁ L₁ R₂ L₂)
      ((recordKit X r).baseWordOf ((e ▸ routeFormOps X r).gatherR R₁ L₁ R₂ L₂)
        ((e ▸ routeFormOps X r).gatherL R₁ L₁ R₂ L₂))
      ((recordKit X r).baseWordOf R₁ L₁ ++ (recordKit X r).baseWordOf R₂ L₂)).isSome := by
  have g₁ := optBank_route h₁
  have g₂ := optBank_route h₂
  have g₃ := optBank_route h₃
  have g₄ := optBank_route h₄
  rw [routeFormOps_cast_gatherTag, routeFormOps_cast_gatherR, routeFormOps_cast_gatherL]
  unfold Section14RecordKit.gatherR Section14RecordKit.gatherL Section14RecordKit.gatherTag
  rw [baseWordOf_map, baseWordOf_bank r g₁ g₂, baseWordOf_bank r g₃ g₄]
  have v₁ := vacOpt_vacua g₁
  have v₂ := vacOpt_vacua g₂
  have v₃ := vacOpt_vacua g₃
  have v₄ := vacOpt_vacua g₄
  refine plusCatalogue_fixed_gather_isSome X (routeBlocks X) (routeBanks X) _ _ _ _ (mem_optVacua v₁)
    (mem_optVacua v₂) (mem_optVacua v₃) (mem_optVacua v₄) _ _ ?_
  rw [Section14RecordKit.gatherExpr_words X _ _ _ _ v₁ v₂ v₃ v₄, flatWord_eq_expandW, flatWord_eq_expandW]

end Route

end SymPlGH.Paper.Section14Record
