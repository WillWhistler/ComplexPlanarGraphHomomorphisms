module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitReads
public import SymPlGH.Paper.Section14RecordPlusRunsMoveProgramPrefix
public import SymPlGH.Paper.Section14RecordPlusDatumWords
public import SymPlGH.Paper.Section14RecordPlusRotLettersKit

/-!
# The ports and units of the root of a detached tree at the kit (Section 14.10; Lemma 14.37)

The tree of a detached tree ends in a tensor product when no readout wire has the empty string
(`endsInTensor_treeMap`); at the kit a readout wire is the string of a listed block, never empty. The ports of the dual
items of a covered tree are ports of the expansion (`kit_portOK_dualItems`), whose strings are words of old letters
(`kit_old_portsWord`). After its inclusion the rest of a detached tree has the units of the equality tensor of one leg,
of its tree and of the equality tensor of two legs (`wrapUnits_rest_detached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit

section Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **A listed readout with its absorbed crossings ends in a tensor product** when its readout wire is not empty. -/
theorem endsInTensor_readoutMap (i : ℕ) (s : Bool) (k : ℕ)
    (hne : ∀ kk, Cat.readout s k = some kk → Cat.wl (Cat.readoutWire s k) ≠ []) :
    ∀ (d p j : ℕ) (F : CExpr P.R.signature), Cat.readoutMap ws leg i s k d p j = some F → endsInTensor F = true
  | 0, p, j, F, h => by
      rw [PlusCatalogue.readoutMap] at h
      unfold PlusCatalogue.occSelAt PlusCatalogue.occAt at h
      obtain ⟨kk, hkk, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨a, w, hw⟩ := List.exists_cons_of_ne_nil (hne kk hkk)
      simp only [PlusCatalogue.wrapOcc, endsInTensor, hw, PlusCatalogue.readsAt]
  | d + 1, p, j, F, h => by
      rw [PlusCatalogue.readoutMap] at h
      obtain ⟨xz, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨inner, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl

/-- **The tree of a detached tree ends in a tensor product** when no readout wire of its side is empty. -/
theorem endsInTensor_treeMap (i : ℕ) (s : Bool)
    (hne : ∀ k kk, Cat.readout s k = some kk → Cat.wl (Cat.readoutWire s k) ≠ []) :
    ∀ (t : RTree) (j : ℕ) (F : CExpr P.R.signature) (j' : ℕ), Cat.treeMap ws leg i s t j = some (F, j') →
      endsInTensor F = true := by
  intro t
  refine RTree.rec
    (motive_1 := fun t => ∀ (j : ℕ) (F : CExpr P.R.signature) (j' : ℕ),
      Cat.treeMap ws leg i s t j = some (F, j') → endsInTensor F = true)
    (motive_2 := fun cs => ∀ (j : ℕ) (F : CExpr P.R.signature) (j' : ℕ),
      Cat.forestMap ws leg i s cs j = some (F, j') → endsInTensor F = true)
    ?equality ?crossing ?readout ?corner ?nil ?cons t
  case equality =>
    intro cs ih j F j' h
    rw [PlusCatalogue.treeMap] at h
    exact ih j F j' h
  case crossing =>
    intro key p inv c ih j F j' h
    rw [treeMap_crossing] at h
    obtain ⟨cj, -, hcF⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hcF
    rw [← hcF.1]
    rfl
  case readout =>
    intro key k p d j F j' h
    rw [PlusCatalogue.treeMap] at h
    obtain ⟨e₀, he₀, hcF⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hcF
    obtain ⟨rfl, -⟩ := hcF
    exact endsInTensor_readoutMap Cat ws leg i s k (hne k) d p j e₀ he₀
  case corner =>
    intro c j F j' h
    rw [PlusCatalogue.treeMap] at h; cases h
  case nil =>
    intro j F j' h
    rw [PlusCatalogue.forestMap] at h; cases h
  case cons =>
    intro t₀ rest iht ihr j F j' h
    cases rest with
    | nil =>
        rw [PlusCatalogue.forestMap] at h
        exact iht j F j' h
    | cons t₁ rest' =>
        simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨dc, -, tj, -, rj, -, hFeq⟩ := h
        simp only [Prod.mk.injEq] at hFeq
        rw [← hFeq.1]
        rfl

/-- **The units of the rest of a detached tree**: the equality tensor of one leg, the units of the tree, and the
equality tensor of two legs; the crossing of the colour wire and the identities carry none. -/
theorem wrapUnits_rest_detached (lg₁ lg₂ : ℕ → Letter → CExpr P.R.signature) (ko kt : Fin P.R.signature.coupons)
    (s : Bool) (pV pA : ℕ × Bool) (u₁ v₁ u₂ v₂ : Word) (f g : CExpr P.R.signature) (hf : ∀ k, f ≠ .occ k)
    (Y : List (ℕ × Bool)) :
    wrapUnits (.comp (.tensor (.identity pV) (.tensor (.comp (Cat.wrapOcc ws lg₁ ko u₁ v₁) (.comp f g)) (.identity pA)))
      (.comp (.tensor (.identity pV) (Cat.crossLeft ws s false Y))
        (.tensor (Cat.wrapOcc ws lg₂ kt u₂ v₂) (Cat.idPorts ws Y)))) =
      wrapUnits (Cat.wrapOcc ws lg₁ ko u₁ v₁) ++ (wrapUnits (.comp f g) ++ wrapUnits (Cat.wrapOcc ws lg₂ kt u₂ v₂)) := by
  have h1 : wrapUnits (CExpr.comp (Cat.wrapOcc ws lg₁ ko u₁ v₁) (CExpr.comp f g)) =
      wrapUnits (Cat.wrapOcc ws lg₁ ko u₁ v₁) ++ wrapUnits (CExpr.comp f g) := by
    cases f with
    | occ k => exact absurd rfl (hf k)
    | _ => rfl
  show [] ++ (wrapUnits (CExpr.comp _ (CExpr.comp f g)) ++ []) ++
    (([] ++ wrapUnits (Cat.crossLeft ws s false Y)) ++
      (wrapUnits (Cat.wrapOcc ws lg₂ kt u₂ v₂) ++ wrapUnits (Cat.idPorts ws Y))) = _
  rw [h1, wrapUnits_of_cexprNoVars _ (cexprNoVars_crossLeft Cat ws _ _ _),
    wrapUnits_of_cexprNoVars _ (cexprNoVars_idPorts Cat ws _)]
  simp

end Generic

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

local notation "𝕋" => routeTable X (routeTyping X)
local notation "𝒞" => plusCatalogue X B V

/-- **A readout wire of the kit is not empty**: its string is the string of a listed block. -/
theorem kit_readoutWire_ne {s : Bool} {k : ℕ} {kk : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (𝒞).readout s k = some kk) : (𝒞).wl ((𝒞).readoutWire s k) ≠ [] := by
  obtain ⟨d, hd, -, hw⟩ := kit_readout_listed X B V h
  show B.wl (B.block s k) ≠ []
  rw [← hw]
  exact B.blockNe s d hd

/-- **The ports of the dual items of a covered tree are ports of the expansion** at the kit. -/
theorem kit_portOK_dualItems (ws : WordProgram) (s : Bool) (t : RTree) (l : List Item) (hc : (𝒞).TreeCovered ws s t)
    (hl : t.items = some l) : ∀ p ∈ (𝒞).ports ws (dualItems l), (𝒞).PortOK ws p :=
  PlusCatalogue.portOK_itemPorts (plusCatalogue_oldWords X B V ws) (plusCatalogue_wiresOld X B V) _
    (inProgram_of_mem_dualItems (items_inProgram_covered (𝒞) ws s t l hc hl))

/-- **The concatenated strings of ports of the expansion are words of old letters** at the kit. -/
theorem kit_old_portsWord (ws : WordProgram) (Y : List (ℕ × Bool)) (hb : ∀ p ∈ Y, (𝒞).PortOK ws p) :
    ∀ a ∈ (Y.map (portWordAt ((𝒞).plusProgram ws))).flatten, a.1 ∈ (𝕋).oldLetters := by
  intro a ha
  obtain ⟨w, hw, haw⟩ := List.mem_flatten.mp ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
  have h := (hb p hp).2 a haw
  rwa [plusCatalogue_oldNames_eq] at h

end Kit

end SymPlGH.Paper.Section14Record
