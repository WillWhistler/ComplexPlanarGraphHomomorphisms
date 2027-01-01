module

public import SymPlGH.Paper.Section14LeafF8LeafAlgebra
public import SymPlGH.Paper.Section14LeafF8ColumnRoute
public import SymPlGH.Paper.Section14LeafF8DecoderKey
public import SymPlGH.Paper.Section14LeafF8MoritaPoints

/-!
# The leaf of `F₈` at the route: the statements of the route data and of the slot combinatorics

The lists of the leaf are read in three steps: the column criterion at the route (proved), the algebra of the leaf on
tuples (`SymPlGH.Paper.LeafF8.Leaf`, proved), and two sets of facts stated here as propositions:

* `RouteLeafInputs` (the route data): at a decoder coupon of the route, in an identification of the coordinates of
  the output word of the coupon with the nested coordinates of three letters, the blocks of the word are those of the
  algebra of the leaf with its laws on the slots of the copies `D_{c₁}`, `D_{c₃}`, the matrix of the coupon applied to
  the passage of its input word is the readout `Σ t_σ ⊗ λ_y ⊗ e_y` beside the basis vector, and the readout is live;
* `SlotCombinatorics` (the slots): every regular tuple is moved to every other by a list, the slots of the copies are
  not empty, and a list moves a regular tuple `τ` to the labels `r - lab q` on those slots exactly when its components
  at the two copies are the lists `reflPerm τ q r c`.

`LeafColumnLists₂` is the statement of the leaf at the route in these terms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LeafF8.Permit

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.NativeOwner
  SymPlGH.Decision.Even.Exist SymPlGH.Paper.MonoFrame SymPlGH.Paper.LeafF8.Column SymPlGH.Paper.LeafF8.Leaf
open scoped Matrix Kronecker

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-! ## The labels of the slots -/

/-- The label of a fused point: the class of a point of a copy `D_v`, read in `ℤ/4`; `0` on the pointed codes. -/
def ptLabel : (routeFamily X).Pt → ZMod 4
  | ⟨.inl _, x⟩ => classNum DR.control.conjugate x
  | ⟨.inr _, _⟩ => 0

/-- The label of a regular tuple at a slot. -/
def labelOf (s : RegTup X) (i : Fin (Fintype.card (routeFamily X).Pt - 2 + 2)) : ZMod 4 :=
  ptLabel X ⟨routeSort X i, s.1 i⟩

/-- The slots of the copies `D_{c_{t₁}}` and `D_{c_{t₃}}`. -/
def DSlots (t₁ t₃ : NativeSourceUnit period phasePeriod) : Finset (Fin (Fintype.card (routeFamily X).Pt - 2 + 2)) :=
  Finset.univ.filter fun i => routeSort X i = .inl (sourceVariant D DL DR C t₁) ∨
    routeSort X i = .inl (sourceVariant D DL DR C t₃)

/-- The output word of a coupon of the untyped signature of the route. -/
abbrev outWord (k : Fin (routeSignature (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).coupons) :=
  (routeSignature (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).output k

/-- The input word of a coupon of the untyped signature of the route. -/
abbrev inWord (k : Fin (routeSignature (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).coupons) :=
  (routeSignature (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).input k

/-! ## The route data -/

/-- **The route data of the leaf** at the normalized state `m` and the right lift `ρ`: when the fused crossing is
monomial and `ρ` keeps the copies `c_{t₁}`, `c_{t₃}`, at every decoder coupon `k` of `m`, for some identification `e` of the coordinates of its output word with the nested coordinates of three
letters `Y₁ × (Y₂ × (Col × Unit))`, blocks `B₁`, `B₂`, `B₃` along the slots and vectors `t`, `λ`:

* the blocks satisfy the laws of the leaf on the slots of the copies, with the labels `labelOf` and a class `cls` of
  the colours;
* the blocks of the output word at its lift (`wordBlocks` of `letterW`) are `wordW B₁ B₂ B₃` read through `e`;
* the matrix of the coupon applied to the passage of its input word at `b_q ⊗ e_y` is the readout
  `Σ_(y, σ) t_σ ⊗ λ_y ⊗ e_y`, read through `e`, beside `b_q`;
* some `λ_y` and both `t_σ` are nonzero. -/
def RouteLeafInputs (m : NormalState D period true) (t₁ t₃ : NativeSourceUnit period phasePeriod)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) : Prop :=
  FusedMono (routeFamily X) →
  (∀ v, (v = sourceVariant D DL DR C t₁ ∨ v = sourceVariant D DL DR C t₃) →
    ρ v = sourceVariant D DL DR C t₁ ∨ ρ v = sourceVariant D DL DR C t₃) →
  ∀ k, IsDecoderCoupon X m k →
    ∃ (Y₁ Y₂ Col : Type) (_ : Fintype Y₁) (_ : DecidableEq Y₁) (_ : Fintype Y₂) (_ : DecidableEq Y₂)
      (_ : Fintype Col) (_ : DecidableEq Col)
      (e : WordIdx (lifted X).dim (outWord X k) ≃ Y₁ × (Y₂ × (Col × Unit)))
      (B₁ : RegTup X → RegTup X → Fin (Fintype.card (routeFamily X).Pt - 2 + 2) → Matrix Y₁ Y₁ ℂ)
      (B₂ : RegTup X → RegTup X → Fin (Fintype.card (routeFamily X).Pt - 2 + 2) → Matrix Y₂ Y₂ ℂ)
      (B₃ : RegTup X → RegTup X → Fin (Fintype.card (routeFamily X).Pt - 2 + 2) → Matrix Col Col ℂ)
      (cls : Col → ZMod 4) (t : Bool → Y₁ → ℂ) (lam : Col → Y₂ → ℂ),
      LeafLaws B₁ B₂ B₃ (DSlots X t₁ t₃) (labelOf X) cls t lam ∧
      (∀ q s, wordBlocks (lifted X).σ (letterW X) (outWord X k) (leftLift (lifted X).σ (outWord X k) ρ) q s =
        (wordW B₁ B₂ B₃ q s).submatrix e e) ∧
      (letI := wordIdxFintype (lifted X).dim (inWord X k); letI := wordIdxDecEq (lifted X).dim (inWord X k)
       ∀ (q : RegTup X) (y : WordIdx (lifted X).dim (inWord X k)),
        embMat ((routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) k) ⊗ₖ (1 : Matrix (routeTDatum X).Reg (routeTDatum X).Reg _)) *ᵥ
          (embMat (wordPassageAt (lifted X).σ ((lifted X).passage (routeTD_laws X (routeTyping X))) (inWord X k)
            (leftLift (lifted X).σ (inWord X k) ρ)).c *ᵥ ev (rb X q) y) =
        fun p => (∑ y', ∑ σ, comp t lam σ y') (e p.1) * rb X q p.2) ∧
      (∃ y, lam y ≠ 0) ∧ ∀ σ, t σ ≠ 0

/-! ## The slot combinatorics -/

/-- The numbering of the slots of a copy by a regular tuple, when it is a bijection. -/
def numReg (h : RegularNumbering X) (τ : RegTup X) (v : ClassVariant D DL DR C) :
    Fin ((routeFamily X).slotCount (routeSort X) (.inl v)) ≃ ZMod 4 :=
  Equiv.ofBijective _ (h τ.1 τ.2 v)

/-- **The list of a reflection at a copy, between two regular tuples**: the slot permutation of `D_v` that sends the
slot numbered `K` by `τ` to the slot numbered `r - K` by `q`. -/
def reflPerm (h : RegularNumbering X) (τ q : RegTup X) (r : ZMod 4) (v : ClassVariant D DL DR C) :
    Equiv.Perm (Fin ((routeFamily X).slotCount (routeSort X) (.inl v))) :=
  ((numReg X h τ v).trans (Equiv.subLeft r)).trans (numReg X h q v).symm

/-- **The slot combinatorics**: lists move every regular tuple to every other; the slots of the copies `D_{c_{t₁}}`,
`D_{c_{t₃}}` are not empty; and a list `g` moves `τ` to a tuple whose labels are `r` minus those of `q` on these slots
exactly when its components at the two copies are the lists of the reflection `r` from `τ` to `q`. -/
def SlotCombinatorics (h : RegularNumbering X) (t₁ t₃ : NativeSourceUnit period phasePeriod) : Prop :=
  (∀ τ τ' : RegTup X, ∃ g : (routeTDatum X).Perms, actR g τ = τ') ∧ (DSlots X t₁ t₃).Nonempty ∧
    ∀ (g : (routeTDatum X).Perms) (τ q : RegTup X) (r : ZMod 4),
      (∀ i ∈ DSlots X t₁ t₃, labelOf X q i = r - labelOf X (actR g τ) i) ↔
        (g (.inl (sourceVariant D DL DR C t₁)) = reflPerm X h τ q r (sourceVariant D DL DR C t₁) ∧
          g (.inl (sourceVariant D DL DR C t₃)) = reflPerm X h τ q r (sourceVariant D DL DR C t₃))

/-! ## The statement of the leaf -/

/-- **The leaf has two lists at each block of the route** (Section 14, "A leaf with two lists"): at every Morita
lines `M`, every decoder coupon `k` of `m` and every block `c`, whose unit is the image `b_q` of a regular tuple, the
components at the copies `D_{c₁}`, `D_{c₃}` of the lists with a nonzero column at `c` are exactly the lists of the
reflections `r₀(K) = -K` and `r₁(K) = 2 - K` from the twisted tuple `t·q` to `q` (`t` the twist of the coupon at
`ρ`), the same reflection on both copies. -/
def LeafColumnLists₂ (h : RegularNumbering X) (m : NormalState D period true) (t₁ t₃ : NativeSourceUnit period phasePeriod)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) : Prop :=
  ∀ (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X))) k, IsDecoderCoupon X m k →
    ∀ (c : Fin M.blocks) (q : RegTup X), blockU M c = rb X q →
      {p | ∃ g, columnNonzero X M k ρ g c ∧
          p = (g (.inl (sourceVariant D DL DR C t₁)), g (.inl (sourceVariant D DL DR C t₃)))} =
        {(reflPerm X h (twR (nodeTwist (lifted X).σ (inWord X k) (outWord X k) ρ) q) q 0 (sourceVariant D DL DR C t₁),
            reflPerm X h (twR (nodeTwist (lifted X).σ (inWord X k) (outWord X k) ρ) q) q 0
              (sourceVariant D DL DR C t₃)),
          (reflPerm X h (twR (nodeTwist (lifted X).σ (inWord X k) (outWord X k) ρ) q) q 2 (sourceVariant D DL DR C t₁),
            reflPerm X h (twR (nodeTwist (lifted X).σ (inWord X k) (outWord X k) ρ) q) q 2
              (sourceVariant D DL DR C t₃))}

end SymPlGH.Paper.LeafF8.Permit
