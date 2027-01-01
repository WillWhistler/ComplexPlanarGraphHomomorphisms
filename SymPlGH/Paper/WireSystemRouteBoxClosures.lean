module

public import SymPlGH.Paper.WireSystemRouteBoxes

/-!
# Law (B5) with the bent leg after the string, and closing boxes

At the wire system that finite type provides at the matrix of the datum (the replay table of the route), boxes are
the finite sums of base-vector forms (`IsBox`). This file proves:

* law (B5) of Lemma 14.13 with the bent leg standing after `Y` in both forms: for a form `J(β_{N'} ⊗ β_N)` the emitted
  vector `c (J(β_{N'} ⊗ ·) ⊗ 1_{N^∨})(cup of N)` on `Y N^∨` (`isBox_emitted_after`), and for a form written with the
  base vector of the left side first, `J'(β_N ⊗ β_{N'})`, the emitted vector `c (J'(β_N ⊗ ·) ⊗ 1_{N'^∨})(cup of N')`
  on `Y N'^∨` (`isBox_emitted_afterLeftFirst`);
* the closure of the boxes under closing a string against its dual, by the pairing, from `Y₁ Y Y^∨ Y₂` to `Y₁ Y₂`
  (`IsBox.close`), the form of the closed box being the form of the box composed with the pairing.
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

/-- **(B5), the first form, with the bent leg after `Y`** (Lemma 14.13): for a base-vector form `J(β_{N'} ⊗ β_N)`
on `Y` whose left vacuum `ω` (of the displacement wire `N`) is present and every constant `c`, the emitted vector
`c (J(β_{N'} ⊗ ·) ⊗ 1_{N^∨})(cup of N)` on `Y N^∨` is a box. -/
theorem isBox_emitted_after (W : RouteWireSystem X) {Y : Word} (oR : Option ℕ)
    (hR : ∀ ω ∈ oR, ω ∈ (𝕋).vacua true) {ω : ℕ} (hω : ω ∈ (𝕋).vacua false)
    (J : List ℕ → List ℕ → (routeLetters X).K.K)
    (nat : ∀ s, IsNaturalMap (𝕋).old.dim (𝕋).q ((𝕋).pass s) (baseWord X (oR.toList ++ [ω])) Y J)
    (c : (routeLetters X).K.K) :
    IsBox X (Y ++ WordNode.dualWord [((routeExtraction X).vacLetter ω, true)])
      fun l => c * sumOver (𝕋).old.dim (baseWord X oR.toList) (fun b =>
        J (l.take Y.length) (b ++ (l.drop Y.length).reverse) * baseState X oR.toList b) :=
  isBox_emitted W oR hR hω J nat c

/-- **(B5), the second form, with the bent leg after `Y`** (Lemma 14.13): for a form written with the base vector
of the left side first, `J'(β_N ⊗ β_{N'})`, with `J'` a map from the string of the vacua of at most one current of
the left side and of one current `N'` of the right side, in this order, into `Y`, commuting with the passages of
both colours, and every constant `c`, the emitted vector `c (J'(β_N ⊗ ·) ⊗ 1_{N'^∨})(cup of N')` on `Y N'^∨` is a
box. -/
theorem isBox_emitted_afterLeftFirst (W : RouteWireSystem X) {Y : Word} (oL : Option ℕ)
    (hL : ∀ ω ∈ oL, ω ∈ (𝕋).vacua false) {ω : ℕ} (hω : ω ∈ (𝕋).vacua true)
    (J : List ℕ → List ℕ → (routeLetters X).K.K)
    (nat : ∀ s, IsNaturalMap (𝕋).old.dim (𝕋).q ((𝕋).pass s) (baseWord X (oL.toList ++ [ω])) Y J)
    (c : (routeLetters X).K.K) :
    IsBox X (Y ++ WordNode.dualWord [((routeExtraction X).vacLetter ω, true)])
      fun l => c * sumOver (𝕋).old.dim (baseWord X oL.toList) (fun b =>
        J (l.take Y.length) (b ++ (l.drop Y.length).reverse) * baseState X oL.toList b) := by
  have hV : MagicBlocks.OnWord (𝕋).oldLetters [((routeExtraction X).vacLetter ω, true)] := by
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact (routeExtraction X).letterOld true ω hω
  refine IsBaseVectorForm.is_box ⟨none, oL,
    fun l u => c * J (l.take Y.length) (u ++ (l.drop Y.length).reverse), by simp, hL, fun s => ?_,
    fun l _ => ?_⟩
  · have hw : baseWord X (oL.toList ++ [ω]) = baseWord X oL.toList ++ [((routeExtraction X).vacLetter ω, true)] :=
      List.map_append
    have b := isNaturalMap_bendLast (W.magic s) (fun x hx => W.mate s x hx) (baseWord X oL.toList)
      [((routeExtraction X).vacLetter ω, true)] Y hV J (hw ▸ nat s)
    simpa using isNaturalMap_const_mul c b
  · simp only [Option.toList_none, List.nil_append]
    rw [← sumOver_mul_left]
    exact sumOver_congr _ _ fun b _ => by ring

/-- A sum over a string of a finite sum of functions is the finite sum of the sums. -/
theorem sumOver_list_sum {K : Type} [CommRing K] (dim : ℕ → ℕ) (Y : Word) (fs : List (List ℕ → K)) :
    sumOver dim Y (fun l => (fs.map fun f => f l).sum) = (fs.map fun f => sumOver dim Y f).sum := by
  induction fs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    rw [show (fun _ : List ℕ => (0 : K)) = fun l => (0 : K) * (0 : K) by simp, sumOver_mul_left]
    simp
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sumOver_add, ih]

/-- **Closing a map against the pairing**: for a map `J : B → Y₁ (Y Y^∨) Y₂` commuting with the passages of a magic
array whose dual letters carry the mates, the map `B → Y₁ Y₂` closing `Y` against `Y^∨` by the pairing commutes with
the passages. -/
theorem isNaturalMap_close {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ}
    {h : Blocks K} (M : MagicBlocks dim letters n h)
    (mate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, h (x.1, !x.2) j i a b = h x i j b a)
    (B Y₁ Y Y₂ : Word) (hY : MagicBlocks.OnWord letters Y) (J : List ℕ → List ℕ → K)
    (nat : IsNaturalMap dim n h B (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) J) :
    IsNaturalMap dim n h B (Y₁ ++ Y₂)
      (fun o i => sumOver dim Y (fun x => J (o.take Y₁.length ++ ((x ++ x.reverse) ++ o.drop Y₁.length)) i)) := by
  set P := WordNode.dualWord Y with hP
  have hdP : WordNode.dualWord P = Y := dualWord_dualWord Y
  have oldD : MagicBlocks.OnWord letters (WordNode.dualWord P) := by rw [hdP]; exact hY
  have oldP : MagicBlocks.OnWord letters P := by
    intro x hx
    simp only [hP, WordNode.dualWord, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hY y hy
  have cap := M.cap_natural P oldD fun x hx => mate x (by
    rcases List.mem_append.mp hx with h' | h'
    · exact oldD x h'
    · exact oldP x h')
  have g := isNaturalMap_tensor (isNaturalMap_identity (dim := dim) (n := n) (h := h) Y₁)
    (isNaturalMap_tensor cap (isNaturalMap_identity (dim := dim) (n := n) (h := h) Y₂))
  have nat' : IsNaturalMap dim n h B (Y₁ ++ ((WordNode.dualWord P ++ P) ++ Y₂)) J := by rw [hdP]; exact nat
  have c := isNaturalMap_comp nat' g
  simp only [List.nil_append] at c
  refine IsNaturalMap.congr_valid (fun o i vo _ => ?_) c
  have e := capAt_layer (A := ⟨dim, fun _ _ _ _ _ => 0⟩) (L := Y₁) (P := P) (R := Y₂) (fun m => J m i) o vo
  simp only [List.length_nil, List.take_zero, List.drop_zero, true_and] at e ⊢
  exact e.trans (by rw [hdP])

/-- An index list of `Y₁ (Y Y^∨) Y₂` read from an index list of `Y₁ Y₂` and one of `Y`. -/
theorem valid_close {dim : ℕ → ℕ} {Y₁ Y Y₂ : Word} {l x : List ℕ} (vl : Valid dim (Y₁ ++ Y₂) l)
    (vx : Valid dim Y x) :
    Valid dim (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) (l.take Y₁.length ++ ((x ++ x.reverse) ++ l.drop Y₁.length)) :=
  List.rel_append vl.take_append (List.rel_append (List.rel_append vx (valid_dualWord_reverse vx)) vl.drop_append)

/-- **Closing a base-vector form** against the pairing gives a base-vector form with the same base vectors. -/
theorem IsBaseVectorForm.close (W : RouteWireSystem X) {Y₁ Y Y₂ : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    {φ : List ℕ → (routeLetters X).K.K} (h : IsBaseVectorForm X (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) φ) :
    IsBaseVectorForm X (Y₁ ++ Y₂)
      fun l => sumOver (𝕋).old.dim Y (fun x => φ (l.take Y₁.length ++ ((x ++ x.reverse) ++ l.drop Y₁.length))) := by
  obtain ⟨oR, oL, J, hR, hL, nat, val⟩ := h
  refine ⟨oR, oL, fun o i => sumOver (𝕋).old.dim Y (fun x =>
    J (o.take Y₁.length ++ ((x ++ x.reverse) ++ o.drop Y₁.length)) i), hR, hL,
    fun s => isNaturalMap_close (W.magic s) (fun x hx => W.mate s x hx) _ Y₁ Y Y₂ hY J (nat s), fun l vl => ?_⟩
  calc sumOver (𝕋).old.dim Y (fun x => φ (l.take Y₁.length ++ ((x ++ x.reverse) ++ l.drop Y₁.length)))
      = sumOver (𝕋).old.dim Y (fun x => sumOver (𝕋).old.dim (baseWord X (oR.toList ++ oL.toList)) (fun b =>
          J (l.take Y₁.length ++ ((x ++ x.reverse) ++ l.drop Y₁.length)) b *
            baseState X (oR.toList ++ oL.toList) b)) :=
        sumOver_congr _ Y fun x vx => val _ (valid_close vl vx)
    _ = _ := by
        rw [sumOver_comm]
        refine sumOver_congr _ _ fun b _ => ?_
        rw [sumOver_mul_right]

/-- **The boxes are closed under closing** a string against its dual (Lemma 14.13, the operations on boxes): for a
box `ψ` on `Y₁ Y Y^∨ Y₂`, with `Y` a string of wires, the vector on `Y₁ Y₂` obtained by the pairing of `Y` with
`Y^∨` is a box; its base-vector forms are those of `ψ` composed with the pairing. -/
theorem IsBox.close (W : RouteWireSystem X) {Y₁ Y Y₂ : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    {ψ : List ℕ → (routeLetters X).K.K} (h : IsBox X (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) ψ) :
    IsBox X (Y₁ ++ Y₂)
      fun l => sumOver (𝕋).old.dim Y (fun x => ψ (l.take Y₁.length ++ ((x ++ x.reverse) ++ l.drop Y₁.length))) := by
  obtain ⟨forms, hf, hψ⟩ := h
  refine ⟨forms.map fun φ l => sumOver (𝕋).old.dim Y (fun x =>
    φ (l.take Y₁.length ++ ((x ++ x.reverse) ++ l.drop Y₁.length))), ?_, fun l vl => ?_⟩
  · intro φ' hφ'
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
    exact (hf φ hφ).close W hY
  · show sumOver _ Y _ = _
    rw [sumOver_congr _ Y fun x vx => hψ _ (valid_close vl vx)]
    have e := sumOver_list_sum (𝕋).old.dim Y (forms.map fun φ x =>
      φ (l.take Y₁.length ++ ((x ++ x.reverse) ++ l.drop Y₁.length)))
    simp only [List.map_map, Function.comp_def] at e ⊢
    exact e

end Route

end SymPlGH.Paper.WireSystemRoute
