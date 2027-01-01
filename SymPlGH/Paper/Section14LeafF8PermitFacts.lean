module

public import SymPlGH.Paper.Section14LeafF8PermitInterface

/-!
# Facts on the regular lists of the route frame, for `F₈` (Section 14)

* `regularNumbering`: a regular tuple of the full frame of the route numbers the slots of every copy `D_v`
  bijectively by `ℤ/4` (`RegularNumbering`): the points of the copy are the square classes, every copy has as many
  slots as points, and the points of a regular tuple at distinct slots are distinct.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8.Permit

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

include fourier in
/-- **A regular tuple numbers the slots of every copy bijectively** (`RegularNumbering`). -/
theorem regularNumbering : RegularNumbering X := by
  intro τ hτ v
  have hbij := classNum_bijective (P := D.presentation) D.presentation.field.complexEmbedding DR.control.conjugate
    DR.control.compatible fourier
  have hinj : Function.Injective (slotNum X τ v) := by
    intro k k' h
    unfold slotNum at h
    have h2 := hbij.1 h
    have hs : ∀ j, routeSort X (slotEquiv (routeSort X) (.inl v) j).1 = .inl v :=
      fun j => (slotEquiv (routeSort X) (.inl v) j).2
    have key : (⟨routeSort X (slotEquiv (routeSort X) (.inl v) k).1, τ (slotEquiv (routeSort X) (.inl v) k).1⟩ :
        (routeFamily X).Pt) = ⟨routeSort X (slotEquiv (routeSort X) (.inl v) k').1,
          τ (slotEquiv (routeSort X) (.inl v) k').1⟩ := by
      have e1 : (⟨routeSort X (slotEquiv (routeSort X) (.inl v) k).1, τ (slotEquiv (routeSort X) (.inl v) k).1⟩ :
          (routeFamily X).Pt) = ⟨.inl v, cast (congrArg (routeFamily X).X (hs k))
            (τ (slotEquiv (routeSort X) (.inl v) k).1)⟩ :=
        Sigma.ext (hs k) (cast_heq _ _).symm
      have e2 : (⟨routeSort X (slotEquiv (routeSort X) (.inl v) k').1, τ (slotEquiv (routeSort X) (.inl v) k').1⟩ :
          (routeFamily X).Pt) = ⟨.inl v, cast (congrArg (routeFamily X).X (hs k'))
            (τ (slotEquiv (routeSort X) (.inl v) k').1)⟩ :=
        Sigma.ext (hs k') (cast_heq _ _).symm
      rw [e1, e2]
      exact congrArg (Sigma.mk (Sum.inl v : VariantCode D DL DR C)) h2
    have := hτ key
    exact (slotEquiv (routeSort X) (.inl v)).injective (Subtype.ext this)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  rw [Fintype.card_fin, routeSort_full X (Sum.inl v : VariantCode D DL DR C)]
  exact Fintype.card_of_bijective hbij
include fourier in
/-- **The lifts of words keep the orbit**: the product of the permutations of the letters of any word sends the
variant of a source to the variant of a source, so every lift reached from a copy of the orbit `{c₁, c₃}` acts on
that orbit. -/
theorem routePerm_word_closed (w : List Letter) (u : NativeSourceUnit period phasePeriod) :
    ∃ u', (w.map (routePerm X)).prod (sourceVariant D DL DR C u) = sourceVariant D DL DR C u' := by
  induction w generalizing u with
  | nil => exact ⟨u, rfl⟩
  | cons x w ih =>
    obtain ⟨u₁, h₁⟩ := ih u
    obtain ⟨u₂, h₂⟩ := sourceVariants_closed D DL DR C X.fixed X.finite fourier x u₁
    refine ⟨u₂, ?_⟩
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, h₁]
    exact h₂

end SymPlGH.Paper.LeafF8.Permit
