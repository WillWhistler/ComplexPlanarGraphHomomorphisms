module

public import SymPlGH.Paper.Section14LeafF8AssemblyInterface

/-!
# The slot combinatorics of the leaf of `F₈` (Section 14)

`slotCombinatorics` proves `SlotCombinatorics`:

* a regular tuple of the full frame of the route is a bijection of the slots onto the fused points, so two regular
  tuples differ by a sort-preserving permutation of the slots, which is a list (`exists_actR_eq`);
* a regular tuple numbers the slots of each copy bijectively by `ℤ/4`, so the copies have slots
  (`dSlots_nonempty`);
* a list `g` reads the label of `τ` at the slot `g_v⁻¹ k` at the slot `k` of the copy `D_v`
  (`labelOf_actR_slot`), so the labels of `g·τ` are `r` minus those of `q` on the slots of `D_v` exactly when `g_v`
  is the reflection `reflPerm τ q r v` (`reflPerm_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LeafF8.Permit

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.NativeOwner
  SymPlGH.Decision.Even.Exist SymPlGH.Paper.MonoFrame SymPlGH.Paper.LeafF8.Column SymPlGH.Paper.LeafF8.Leaf

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- A regular tuple is a bijection of the slots onto the fused points. -/
theorem sectorEmb_bijective (τ : RegTup X) :
    Function.Bijective ((routeFamily X).sectorEmb (routeSort X) τ.1) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨τ.2, ?_⟩
  have := routeFamily_card X
  rw [Fintype.card_fin]
  omega

/-- **Every regular tuple is moved to every other by a list.** -/
theorem exists_actR_eq (τ τ' : RegTup X) : ∃ g : (routeTDatum X).Perms, actR g τ = τ' := by
  let E := Equiv.ofBijective _ (sectorEmb_bijective X τ)
  let E' := Equiv.ofBijective _ (sectorEmb_bijective X τ')
  let ψ : Equiv.Perm (Fin (Fintype.card (routeFamily X).Pt - 2 + 2)) := E'.trans E.symm
  have hψ : ∀ i, (routeFamily X).sectorEmb (routeSort X) τ.1 (ψ i) = (routeFamily X).sectorEmb (routeSort X) τ'.1 i :=
    fun i => E.apply_symm_apply (E' i)
  have hsort : ∀ i, routeSort X (ψ.symm i) = routeSort X i := by
    intro i
    have := congrArg Sigma.fst (hψ (ψ.symm i))
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  obtain ⟨g, hg⟩ := slotPerm_surjective (routeSort X) ψ.symm hsort
  refine ⟨g, Subtype.ext ((routeFamily X).sectorEmb_injective (routeSort X) ?_)⟩
  change (routeFamily X).sectorEmb (routeSort X) (moveTup (routeFamily X) (routeSort X) g τ.1) = _
  rw [sectorEmb_moveTup, hg]
  funext i
  rw [Equiv.symm_symm, hψ]

/-- A regular tuple of the route. -/
def baseTup : RegTup X :=
  ⟨fun i => ((Fintype.equivFin (routeFamily X).Pt).symm (Fin.cast (by have := routeFamily_card X; omega) i)).2,
    fun i j e => by
      have e' : (Fintype.equivFin (routeFamily X).Pt).symm (Fin.cast (by have := routeFamily_card X; omega) i) =
          (Fintype.equivFin (routeFamily X).Pt).symm (Fin.cast (by have := routeFamily_card X; omega) j) := e
      exact Fin.cast_injective _ ((Fintype.equivFin (routeFamily X).Pt).symm.injective e')⟩

/-- **The slots of the copies are not empty.** -/
theorem dSlots_nonempty (h : RegularNumbering X) (t₁ t₃ : NativeSourceUnit period phasePeriod) :
    (DSlots X t₁ t₃).Nonempty := by
  obtain ⟨k, -⟩ := (numReg X h (baseTup X) (sourceVariant D DL DR C t₁)).surjective 0
  refine ⟨(slotEquiv (routeSort X) (.inl (sourceVariant D DL DR C t₁)) k).1, ?_⟩
  simp only [DSlots, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inl (slotEquiv (routeSort X) (.inl (sourceVariant D DL DR C t₁)) k).2

theorem ptLabel_cast (v : ClassVariant D DL DR C) (s : VariantCode D DL DR C) (hs : s = .inl v)
    (x : (routeFamily X).X s) :
    ptLabel X ⟨s, x⟩ = classNum DR.control.conjugate (cast (congrArg (routeFamily X).X hs) x) := by
  subst hs
  rfl

/-- The number of a slot of a copy is the label of the tuple there. -/
theorem numReg_apply (h : RegularNumbering X) (τ : RegTup X) (v : ClassVariant D DL DR C)
    (k : Fin ((routeFamily X).slotCount (routeSort X) (.inl v))) :
    numReg X h τ v k = labelOf X τ (slotEquiv (routeSort X) (.inl v) k).1 := by
  rw [labelOf, ptLabel_cast X v _ (slotEquiv (routeSort X) (.inl v) k).2]
  rfl

theorem labelOf_actR (g : SlotPerm ((routeFamily X).slotCount (routeSort X))) (τ : RegTup X) (i : Fin (Fintype.card (routeFamily X).Pt - 2 + 2)) :
    labelOf X (actR g τ) i = labelOf X τ ((slotPerm (routeSort X) g).symm i) := by
  change ptLabel X ((routeFamily X).sectorEmb (routeSort X) (moveTup (routeFamily X) (routeSort X) g τ.1) i) = _
  rw [sectorEmb_moveTup]
  rfl

theorem slotPerm_symm_slotEquiv (g : SlotPerm ((routeFamily X).slotCount (routeSort X))) (s : VariantCode D DL DR C)
    (k : Fin ((routeFamily X).slotCount (routeSort X) s)) :
    (slotPerm (routeSort X) g).symm (slotEquiv (routeSort X) s k).1 =
      (slotEquiv (routeSort X) s ((g s).symm k)).1 := by
  rw [Equiv.symm_apply_eq]
  have := slotPerm_symm_mk (routeSort X) g s ((g s).symm k)
  have hC : ∀ k', (slotSigma (routeSort X)).symm ⟨s, k'⟩ = (slotEquiv (routeSort X) s k').1 := fun _ => rfl
  rw [hC, hC, Equiv.apply_symm_apply] at this
  exact this.symm

/-- **A list reads the label of `τ` at the slot `g_v⁻¹ k` at the slot `k` of a copy.** -/
theorem labelOf_actR_slot (h : RegularNumbering X) (g : SlotPerm ((routeFamily X).slotCount (routeSort X))) (τ : RegTup X)
    (v : ClassVariant D DL DR C) (k : Fin ((routeFamily X).slotCount (routeSort X) (.inl v))) :
    labelOf X (actR g τ) (slotEquiv (routeSort X) (.inl v) k).1 = numReg X h τ v ((g (.inl v)).symm k) := by
  rw [labelOf_actR X g τ, slotPerm_symm_slotEquiv X g]
  exact (numReg_apply X h τ v _).symm

/-- **The reflection on one copy.** -/
theorem reflPerm_iff (h : RegularNumbering X) (τ q : RegTup X) (r : ZMod 4) (v : ClassVariant D DL DR C)
    (p : Equiv.Perm (Fin ((routeFamily X).slotCount (routeSort X) (.inl v)))) :
    (∀ k, numReg X h q v k = r - numReg X h τ v (p.symm k)) ↔ p = reflPerm X h τ q r v := by
  constructor
  · intro H
    apply Equiv.ext
    intro k'
    apply (numReg X h q v).injective
    rw [H (p k'), Equiv.symm_apply_apply]
    simp only [reflPerm, Equiv.trans_apply, Equiv.subLeft_apply, Equiv.apply_symm_apply]
  · rintro rfl k
    simp only [reflPerm, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    have e : (Equiv.subLeft r).symm (numReg X h q v k) = r - numReg X h q v k :=
      (Equiv.symm_apply_eq _).mpr (by rw [Equiv.subLeft_apply, sub_sub_cancel])
    rw [e, sub_sub_cancel]

theorem dSlots_copy_iff (h : RegularNumbering X) (g : SlotPerm ((routeFamily X).slotCount (routeSort X)))
    (τ q : RegTup X) (r : ZMod 4) (v : ClassVariant D DL DR C) :
    (∀ i, routeSort X i = .inl v → labelOf X q i = r - labelOf X (actR g τ) i) ↔
      g (.inl v) = reflPerm X h τ q r v := by
  rw [← reflPerm_iff]
  constructor
  · intro H k
    rw [numReg_apply, ← labelOf_actR_slot X h]
    exact H _ (slotEquiv (routeSort X) (.inl v) k).2
  · intro H i hi
    have hk : i = (slotEquiv (routeSort X) (.inl v) ((slotEquiv (routeSort X) (.inl v)).symm ⟨i, hi⟩)).1 := by
      rw [Equiv.apply_symm_apply]
    rw [hk, labelOf_actR_slot X h, ← numReg_apply]
    exact H _

/-- **The slot combinatorics of the leaf.** -/
theorem slotCombinatorics (h : RegularNumbering X) (t₁ t₃ : NativeSourceUnit period phasePeriod) :
    SlotCombinatorics X h t₁ t₃ := by
  refine ⟨exists_actR_eq X, dSlots_nonempty X h t₁ t₃, fun g τ q r => ?_⟩
  have e₁ := dSlots_copy_iff X h g τ q r (sourceVariant D DL DR C t₁)
  have e₃ := dSlots_copy_iff X h g τ q r (sourceVariant D DL DR C t₃)
  have mem : ∀ i, i ∈ DSlots X t₁ t₃ ↔ (routeSort X i = .inl (sourceVariant D DL DR C t₁) ∨
      routeSort X i = .inl (sourceVariant D DL DR C t₃)) := by
    intro i
    simp only [DSlots, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro H
    exact ⟨e₁.mp fun i hi => H i ((mem i).mpr (Or.inl hi)), e₃.mp fun i hi => H i ((mem i).mpr (Or.inr hi))⟩
  · rintro ⟨H₁, H₃⟩ i hi
    rcases (mem i).mp hi with hi | hi
    · exact e₁.mpr H₁ i hi
    · exact e₃.mpr H₃ i hi

end SymPlGH.Paper.LeafF8.Permit
