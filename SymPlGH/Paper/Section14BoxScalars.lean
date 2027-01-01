module

public import SymPlGH.Paper.WireSystemRealisableLaws

/-!
# Scalar multiples of boxes, law (B5) and Lemma 14.20(a) with the zero vector

At the wire system that finite type provides at the matrix of the datum (Lemma 14.13, the boxes being the realisable
vectors):

* `IsRealisableBox.const_mul`: every scalar multiple of a box is a box;
* `emitted_boxes`, `emittedRight_boxes`: law (B5), the two emitted vectors of a base-vector form and their scalar
  multiples are boxes, the bent leg standing after the string;
* `realisable_baseVectorForm_zero`: Lemma 14.20(a), every realisable vector on a string based at the source wire is a
  scalar multiple of one base-vector form `J(β_{N'} ⊗ β_N)`, the scalar is not zero, and for the zero vector the
  form is the one with `J = 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Decision.Even.Exist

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

/-- **Every scalar multiple of a box is a box** (Lemma 14.13, the boxes being the realisable vectors). -/
theorem IsRealisableBox.const_mul {Y : Word} {ψ : List ℕ → (routeLetters X).K.K} (h : IsRealisableBox X Y ψ)
    (c : (routeLetters X).K.K) : IsRealisableBox X Y fun l => c * ψ l :=
  IsRealisableMap.const_mul h c

/-- **Law (B5), the first emitted vector** (Lemma 14.13): for a base-vector form `J(β_{N'} ⊗ β_N)` with a map `J` of
the system, the vector obtained by taking the base vector `β_N` of the left side out of the form and bending its leg
to the end of the string, after `Y`, is a box, and so is each of its scalar multiples. -/
theorem emitted_boxes {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) (oR : Option ℕ)
    (hR : ∀ ω ∈ oR, ω ∈ (𝕋).vacua true) {ω : ℕ} (hω : ω ∈ (𝕋).vacua false)
    (J : List ℕ → List ℕ → (routeLetters X).K.K) (hJ : IsSystemMap X (baseWord X (oR.toList ++ [ω])) Y J) :
    IsRealisableBox X (Y ++ WordNode.dualWord [((routeExtraction X).vacLetter ω, true)])
        (fun l => sumOver (𝕋).old.dim (baseWord X oR.toList) (fun b =>
          J (l.take Y.length) (b ++ (l.drop Y.length).reverse) * baseState X oR.toList b)) ∧
      ∀ c : (routeLetters X).K.K,
        IsRealisableBox X (Y ++ WordNode.dualWord [((routeExtraction X).vacLetter ω, true)])
          fun l => c * sumOver (𝕋).old.dim (baseWord X oR.toList) (fun b =>
            J (l.take Y.length) (b ++ (l.drop Y.length).reverse) * baseState X oR.toList b) := by
  have h₁ := isRealisable_emitted hY oR hR hω J hJ 1
  have h₀ : IsRealisableBox X (Y ++ WordNode.dualWord [((routeExtraction X).vacLetter ω, true)])
      (fun l => sumOver (𝕋).old.dim (baseWord X oR.toList) (fun b =>
        J (l.take Y.length) (b ++ (l.drop Y.length).reverse) * baseState X oR.toList b)) :=
    IsRealisable.congr_valid h₁ fun o _ => one_mul _
  exact ⟨h₀, fun c => h₀.const_mul c⟩

/-- **Law (B5), the second emitted vector** (Lemma 14.13): for a base-vector form written with the base vector
`β_{N'}` of the right side, the vector obtained by taking `β_{N'}` out of the form and bending its leg to the end of
the string, after `Y`, is a box, and so is each of its scalar multiples. -/
theorem emittedRight_boxes {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) {ω : ℕ}
    (hω : ω ∈ (𝕋).vacua true) (oL : Option ℕ) (hL : ∀ ω ∈ oL, ω ∈ (𝕋).vacua false)
    (J : List ℕ → List ℕ → (routeLetters X).K.K) (hJ : IsSystemMap X (baseWord X ([ω] ++ oL.toList)) Y J) :
    IsRealisableBox X (Y ++ WordNode.dualWord [((routeExtraction X).vacLetter ω, true)])
        (fun l => sumOver (𝕋).old.dim (baseWord X oL.toList) (fun b =>
          J (l.take Y.length) ((l.drop Y.length).reverse ++ b) * baseState X oL.toList b)) ∧
      ∀ c : (routeLetters X).K.K,
        IsRealisableBox X (Y ++ WordNode.dualWord [((routeExtraction X).vacLetter ω, true)])
          fun l => c * sumOver (𝕋).old.dim (baseWord X oL.toList) (fun b =>
            J (l.take Y.length) ((l.drop Y.length).reverse ++ b) * baseState X oL.toList b) := by
  have h₁ := isRealisable_emittedRight hY hω oL hL J hJ 1
  have h₀ : IsRealisableBox X (Y ++ WordNode.dualWord [((routeExtraction X).vacLetter ω, true)])
      (fun l => sumOver (𝕋).old.dim (baseWord X oL.toList) (fun b =>
        J (l.take Y.length) ((l.drop Y.length).reverse ++ b) * baseState X oL.toList b)) :=
    IsRealisable.congr_valid h₁ fun o _ => one_mul _
  exact ⟨h₀, fun c => h₀.const_mul c⟩

/-- **Lemma 14.20(a)**: every realisable vector `ψ` on a string `Y` of wires based at the source wire is a scalar
multiple of one base-vector form `J(β_{N'} ⊗ β_N)`, with displacement wires `N'` of the right side and `N` of the
left side and a map `J` of the system; the scalar is not zero, and the zero vector is the form with `J = 0`. -/
theorem realisable_baseVectorForm_zero {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    (based : PathChain (𝕋).letterPath 1 Y) {ψ : List ℕ → (routeLetters X).K.K} (h : IsRealisable X Y ψ) :
    ∃ ωR ∈ (𝕋).vacua true, ∃ ωL ∈ (𝕋).vacua false, ∃ J : List ℕ → List ℕ → (routeLetters X).K.K,
      IsSystemMap X (baseWord X [ωR, ωL]) Y J ∧
      ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
        (∀ y, Valid (𝕋).old.dim Y y →
          ψ y = c * sumOver (𝕋).old.dim (baseWord X [ωR, ωL]) (fun b => J y b * baseState X [ωR, ωL] b)) ∧
        ((∀ y, Valid (𝕋).old.dim Y y → ψ y = 0) → J = fun _ _ => 0) := by
  obtain ⟨ωR, hR, ωL, hL, J, hJ, c, hc, val⟩ := realisable_baseVectorForm hY based h
  by_cases hz : ∀ y, Valid (𝕋).old.dim Y y → ψ y = 0
  · refine ⟨ωR, hR, ωL, hL, fun _ _ => 0, ⟨isRealisableMap_zero _ _, fun s i j _ _ y' x _ _ => ?_⟩, 1, one_ne_zero,
      fun y vy => ?_, fun _ => rfl⟩
    · simp only [mul_zero, zero_mul]
      rw [sumOver_zeros, sumOver_zeros]
    · rw [hz y vy, one_mul]
      simp only [zero_mul]
      rw [sumOver_zeros]
  · exact ⟨ωR, hR, ωL, hL, J, hJ, c, hc, val, fun h' => absurd h' hz⟩

end Route

end SymPlGH.Paper.WireSystemRoute
