module

public import SymPlGH.Paper.WireSystemRouteBoxRotation

/-!
# Law (B5) as printed: both emitted vectors of one form, the bent leg after the string

Law (B5) of Lemma 14.13 asks that for every base-vector form `J(β_{N'} ⊗ β_N)` on `Y` and every constant `c` both
emitted vectors of the same map `J` are boxes, the bent leg standing after `Y` in both:
`c (J(β_{N'} ⊗ ·) ⊗ 1_{N^∨})(cup of N)` on `Y N^∨` (`isBox_emitted_after`) and
`c (J(· ⊗ β_N) ⊗ 1_{N'^∨})(cup of N')` on `Y N'^∨` (`isBox_emitted_afterSecond`). The second is the rotation of the
emitted vector with the leg in front of `Y` (`isBox_emittedRight`), the leg being a string of one wire that runs from
the source `1` to the source `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle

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
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- **A box read through a function that agrees with it on the index lists of its string is a box.** -/
theorem IsBox.congr {Y : Word} {ψ ψ' : List ℕ → (routeLetters X).K.K} (h : IsBox X Y ψ)
    (e : ∀ y, Valid (𝕋).old.dim Y y → ψ y = ψ' y) : IsBox X Y ψ' := by
  obtain ⟨forms, hf, hψ⟩ := h
  exact ⟨forms, hf, fun y vy => (e y vy).symm.trans (hψ y vy)⟩

/-- **(B5), the second emitted vector of the same form, with the bent leg after `Y`** (Lemma 14.13): for a
base-vector form `J(β_{N'} ⊗ β_N)` on a string `Y` of wires whose right vacuum `ω` (of the displacement wire `N'`) is
present, and every constant `c`, the emitted vector `c (J(· ⊗ β_N) ⊗ 1_{N'^∨})(cup of N')` on `Y N'^∨` is a box. -/
theorem isBox_emitted_afterSecond (W : RouteWireSystem X) {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    {ω : ℕ} (hω : ω ∈ (𝕋).vacua true) (oL : Option ℕ) (hL : ∀ ω ∈ oL, ω ∈ (𝕋).vacua false)
    (J : List ℕ → List ℕ → (routeLetters X).K.K)
    (nat : ∀ s, IsNaturalMap (𝕋).old.dim (𝕋).q ((𝕋).pass s) (baseWord X ([ω] ++ oL.toList)) Y J)
    (c : (routeLetters X).K.K) :
    IsBox X (Y ++ WordNode.dualWord [((routeExtraction X).vacLetter ω, true)])
      fun l => c * sumOver (𝕋).old.dim (baseWord X oL.toList) (fun b =>
        J (l.take Y.length) ((l.drop Y.length).reverse ++ b) * baseState X oL.toList b) := by
  have hold : (routeExtraction X).vacLetter ω ∈ (𝕋).oldLetters := (routeExtraction X).letterOld true ω hω
  have oldP : ∀ a ∈ WordNode.dualWord [((routeExtraction X).vacLetter ω, true)], a.1 ∈ (𝕋).oldLetters := by
    intro a ha
    simp [WordNode.dualWord] at ha
    rw [ha]
    exact hold
  have basedP : PathChain (𝕋).letterPath 1 (WordNode.dualWord [((routeExtraction X).vacLetter ω, true)]) := by
    simp [WordNode.dualWord, PathChain, letterPathOf, (routeExtraction X).vacBased true ω hω]
  have r := (isBox_emittedRight W hω oL hL J nat c).rotate oldP basedP hY
  refine r.congr fun l vl => ?_
  have lY : (l.take Y.length).length = Y.length := (valid_length vl.take_append).trans rfl
  have l1 : (l.drop Y.length).length = 1 := by
    have := valid_length vl.drop_append
    simpa [WordNode.dualWord] using this
  have e1 : (l.drop Y.length ++ l.take Y.length).take 1 = l.drop Y.length := List.take_left' l1
  have e2 : (l.drop Y.length ++ l.take Y.length).drop 1 = l.take Y.length := List.drop_left' l1
  simp only [e1, e2]

end Route

end SymPlGH.Paper.WireSystemRoute
