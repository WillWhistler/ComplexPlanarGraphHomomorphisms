module

public import SymPlGH.Problem.ChargedSectionInsertionValue
public import SymPlGH.Problem.PinnedUniformPhaseQuotient
public import SymPlGH.Problem.PinnedSupportComponent

/-!
# Local block tensors read from actual marked strips

Only the boundary phase-one representatives of the chosen block
are read. Every component of the local input has an original
terminal. The common factor is the product of strip scalars and
the number of physical lifts of its private colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH PlanarHom PlanarHom.MultiGraph SymPlGH
open scoped Classical BigOperators

/-- Ordered, bipartite, unmarked local tableaux of one fixed kernel.
Internal degrees are multiples of the local index. -/
def anchoredLocalBlockTensors
    {C K : Type} [Fintype C] [Field K] {n : ℕ}
    (M : C → C → K) (index : ℕ) (word : Fin n → Bool) : Set ((Fin n → C) → K) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E)
      (G : MultiGraph (Fin n ⊕ V) E)
      (_ : Nonempty (OrderedPortDrawing G Function.Embedding.inl))
      (side : Fin n ⊕ V → Bool),
    (∀ i : Fin n, side (.inl i) = word i) ∧
    (∀ e, side (G.src e) = false) ∧ (∀ e, side (G.dst e) = true) ∧
    (∀ v : V, index ∣ G.degree (.inr v)) ∧
    (∀ v : V, ∃ i : Fin n, Relation.ReflTransGen
      (⟨G.src,G.dst⟩ : PlanarCounting.Statement.MultiGraph (Fin n ⊕ V) E).EdgeStep (.inr v) (.inl i)) ∧
    f = weightedPinnedGraphValue G M (fun _ _ => 1) Sum.inl}

namespace ResidueBoundaryGadget

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (H : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
  {Q L : Type} [Fintype Q]

/-- Raw type of the source section bounds all anchored local
block tensors for the exact same ordered terminal word. -/
theorem finite_anchoredLocalBlockRays_of_insertedStrip
    (bare : H.UnmarkedTerminals) (full : (rays R (fun _ : Fin n => false)).Finite)
    (A : Q → Q → P.field.K) (degree period : ℕ)
    (index : R.leftOrder ∣ degree) (phaseIndex : period ∣ degree)
    (classOf : Fin l → Q) (phase : Fin l → P.field.K) (scale : P.field.K)
    (live : scale ≠ 0) (roots : ∀ x, phase x ^ period = 1)
    (actual : ∀ x y, H.tensor ![.inl x,.inl y] =
      scale * (phase x * A (classOf x) (classOf y) * (phase y)⁻¹))
    (width : ℕ) (positiveWidth : (width : P.field.K) ≠ 0)
    (fibres : ∀ x : Q, Fintype.card {c : Fin l // classOf c = x} = width)
    (block : Q → L) (chosen : L)
    (cross : ∀ a b, block a ≠ block b → A a b = 0)
    (rep : {x : Q // block x = chosen} → Fin l)
    (fixed : ∀ x, classOf (rep x) = x.val)
    (phaseOne : ∀ x, phase (rep x) = 1)
    (word : Fin n → Bool) :
    (projectiveRay P.field.K '' anchoredLocalBlockTensors
      (fun (a b : {x : Q // block x = chosen}) => A a.val b.val) degree word).Finite := by
  let C := {x : Q // block x = chosen}
  let source : Set ((Fin n → Fin l ⊕ Fin r) → P.field.K) :=
    {f | ∃ G : ResidueBoundaryGadget R (fun _ : Fin n => false), G.tensor = f}
  have finite : (projectiveRay P.field.K '' source).Finite := by
    apply (full.insert ⊥).subset
    rintro _ ⟨_,⟨G,rfl⟩,rfl⟩
    by_cases nonzero : G.tensor = 0
    · rw [nonzero,projectiveRay_zero]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨G,nonzero,rfl⟩
  let read : ((Fin n → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] ((Fin n → C) → P.field.K) := {
    toFun f pins := f (Sum.inl ∘ rep ∘ pins)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have images := finite_projectiveRay_image P.field.K read source finite
  apply images.subset
  rintro _ ⟨f,⟨V,E,_,_,G,⟨drawing⟩,side,wordRead,srcSide,dstSide,interior,reaches,rfl⟩,rfl⟩
  have balanced (v : Fin n ⊕ V) (off : v ∉ Set.range (Function.Embedding.inl : Fin n ↪ Fin n ⊕ V)) :
      R.leftOrder ∣ G.degree v := by
    cases v with
    | inl i => exact (off ⟨i,rfl⟩).elim
    | inr x => exact index.trans (interior x)
  let out := H.insertChargedStrips G drawing side srcSide dstSide balanced
  let scalar := scale ^ Fintype.card E * (width : P.field.K) ^ Fintype.card V
  have outRead (pins : Fin n → C) :
      read out.tensor pins =
        scalar * weightedPinnedGraphValue G (fun a b : C => A a.val b.val) (fun _ _ => 1) Sum.inl pins := by
    change out.tensor (Sum.inl ∘ (rep ∘ pins)) = _
    rw [H.insertChargedStrips_tensor G drawing side srcSide dstSide balanced bare (rep ∘ pins)]
    have reduced := weightedPinnedGraphValue_of_uniformPhaseFibres G side srcSide dstSide
      (fun x y => H.tensor ![.inl x,.inl y]) A classOf phase scale actual period roots
      (fun v => phaseIndex.trans (interior v)) width fibres (rep ∘ pins) (fun i => phaseOne (pins i))
    have pinsRead : classOf ∘ (rep ∘ pins) = Subtype.val ∘ pins := funext (fun i => fixed (pins i))
    rw [pinsRead] at reduced
    exact reduced.trans (congrArg (fun x => scalar * x)
      (weightedPinnedGraphValue_restrict_supportBlock G A block chosen cross reaches pins))
  have exactRead : read out.tensor = scalar •
      weightedPinnedGraphValue G (fun a b : C => A a.val b.val) (fun _ _ => 1) Sum.inl :=
    funext outRead
  refine ⟨_,⟨out.tensor,⟨out,rfl⟩,rfl⟩,?_⟩
  rw [exactRead,projectiveRay_smul_nonzero P.field.K scalar
    (mul_ne_zero (pow_ne_zero _ live) (pow_ne_zero _ positiveWidth))]

end ResidueBoundaryGadget

end SymPlGH.TwoSorted
