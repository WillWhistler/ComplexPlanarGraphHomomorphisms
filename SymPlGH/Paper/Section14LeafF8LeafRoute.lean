module

public import SymPlGH.Paper.Section14LeafF8AssemblyInterface
public import SymPlGH.Paper.Section14LeafF8WordUnit

/-!
# The leaf of `F₈` at the route: the assembly (Section 14)

From the column criterion at the route, the route data of the leaf (`RouteLeafInputs`) and the slot combinatorics
(`SlotCombinatorics`), the components at the copies `D_{c₁}`, `D_{c₃}` of the lists with a nonzero column at a block of
the decoder coupon are exactly the lists of the two reflections `r₀`, `r₁` (`leafColumnLists₂`).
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
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The input word of a decoder coupon is empty. -/
theorem inWord_nil {m : NormalState D period true} {k} (hk : IsDecoderCoupon X m k) : inWord X k = [] := by
  obtain ⟨h, hw, -⟩ := hk
  exact routeSignature_input_nil _ k h (by rw [hw])

theorem wordIdx_nonempty_of_nil {n : ℕ} {dim : Fin n → ℕ} {u : List (Fin n)} (hu : u = []) :
    Nonempty (WordIdx dim u) := by
  subst hu; exact ⟨()⟩

theorem nonempty_input {L' : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L'} {n : ℕ} {H : Type}
    [Group H] {T' : LiftedLetters R n H} {S : CouponSignature n} (k : Fin S.coupons) (h : S.input k = []) :
    Nonempty (WordIdx T'.dim (S.input k)) := by
  rw [h]; exact ⟨()⟩

theorem inner_submatrix {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (W : Matrix B B ℂ)
    (e : A ≃ B) (F : B → ℂ) (v : A) :
    star (W.submatrix e e *ᵥ Pi.single v 1) ⬝ᵥ (fun a => F (e a)) = (Wᴴ *ᵥ F) (e v) := by
  have h1 : W.submatrix e e *ᵥ Pi.single v 1 = fun a => W (e a) (e v) := by
    funext a; rw [Matrix.mulVec_single_one]; rfl
  rw [h1]
  unfold dotProduct
  simp only [Pi.star_apply]
  rw [Equiv.sum_comp e (fun b => star (W b (e v)) * F b)]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]

attribute [local irreducible] SymPlGH.Record.Direct.routeDatumAt in
/-- **The column of the decoder coupon at a block is read by the algebra of the leaf.** -/
theorem columnNonzero_iff_leaf (hmono : FusedMono (routeFamily X)) {m : NormalState D period true}
    {t₁ t₃ : NativeSourceUnit period phasePeriod} {ρ : Equiv.Perm (ClassVariant D DL DR C)}
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X))) {k} (hk : IsDecoderCoupon X m k)
    (c : Fin M.blocks) (q : RegTup X) (hu : blockU M c = rb X q)
    {Y₁ Y₂ Col : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype Col] [DecidableEq Col]
    (e : WordIdx (lifted X).dim (outWord X k) ≃ Y₁ × (Y₂ × (Col × Unit)))
    (B₁ : RegTup X → RegTup X → Fin (Fintype.card (routeFamily X).Pt - 2 + 2) → Matrix Y₁ Y₁ ℂ)
    (B₂ : RegTup X → RegTup X → Fin (Fintype.card (routeFamily X).Pt - 2 + 2) → Matrix Y₂ Y₂ ℂ)
    (B₃ : RegTup X → RegTup X → Fin (Fintype.card (routeFamily X).Pt - 2 + 2) → Matrix Col Col ℂ)
    (t : Bool → Y₁ → ℂ) (lam : Col → Y₂ → ℂ)
    (hW : ∀ q s, wordBlocks (lifted X).σ (letterW X) (outWord X k) (leftLift (lifted X).σ (outWord X k) ρ) q s =
        (wordW B₁ B₂ B₃ q s).submatrix e e)
    (hvec : letI := wordIdxFintype (lifted X).dim (inWord X k); letI := wordIdxDecEq (lifted X).dim (inWord X k)
       ∀ (q : RegTup X) (y : WordIdx (lifted X).dim (inWord X k)),
        embMat ((routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) k) ⊗ₖ (1 : Matrix (routeTDatum X).Reg (routeTDatum X).Reg _)) *ᵥ
          (embMat (wordPassageAt (lifted X).σ ((lifted X).passage (routeTD_laws X (routeTyping X))) (inWord X k)
            (leftLift (lifted X).σ (inWord X k) ρ)).c *ᵥ ev (rb X q) y) =
        fun p => (∑ y', ∑ σ, comp t lam σ y') (e p.1) * rb X q p.2)
    (g : (routeTDatum X).Perms) :
    columnNonzero X M k ρ g c ↔
      (wordW B₁ B₂ B₃ q (actR g (twR (nodeTwist (lifted X).σ (inWord X k) (outWord X k) ρ) q)))ᴴ *ᵥ
        readout t lam ≠ 0 := by
  obtain ⟨ξ, hξ, htw⟩ := twist_rb hmono (nodeTwist (lifted X).σ (inWord X k) (outWord X k) ρ)
  have hcrit := twColumnNonzero_iff (routeTD_laws X (routeTyping X)) (lifted X)
    (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeTwist X (routeTyping X)) (routeReaders X)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M k ρ g c (rb X) (routePointBasis hmono) (alpha_rb hmono g) (fun _ => by simp)
    (actR_injective g) htw hξ (twR_injective _) q hu
  refine hcrit.trans ?_
  letI := wordIdxFintype (lifted X).dim (outWord X k)
  letI := wordIdxDecEq (lifted X).dim (outWord X k)
  have hP := basisPassage_wordPassageAt (L := (routeLetters X).K) (lifted X).σ (letterW X)
    ((lifted X).passage (routeTD_laws X (routeTyping X))) (fun l a => letter_basisPassage hmono l a)
    (outWord X k) (leftLift (lifted X).σ (outWord X k) ρ)
  have key : ∀ v : WordIdx (lifted X).dim (outWord X k), star (embMat (wordPassageAt (lifted X).σ ((lifted X).passage (routeTD_laws X (routeTyping X)))
      (outWord X k) (leftLift (lifted X).σ (outWord X k) ρ)).c *ᵥ
        ev (rb X (actR g (twR (nodeTwist (lifted X).σ (inWord X k) (outWord X k) ρ) q))) v) ⬝ᵥ
      (fun p => (∑ y', ∑ σ, comp t lam σ y') (e p.1) * rb X q p.2) =
      ((wordW B₁ B₂ B₃ q (actR g (twR (nodeTwist (lifted X).σ (inWord X k) (outWord X k) ρ) q)))ᴴ *ᵥ
        readout t lam) (e v) := by
    intro v
    rw [inner_basisPassage (routePointBasis hmono) hP _ q v (fun a => (∑ y', ∑ σ, comp t lam σ y') (e a)), hW,
      inner_submatrix]
    rfl
  obtain ⟨y₀⟩ := nonempty_input (T' := lifted X) (S := routeSignature (routeDatumAt X (routeTyping X))
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) k (inWord_nil hk)
  constructor
  · rintro ⟨y, v, hyv⟩ h0
    apply hyv
    refine ((congrArg (fun z => star _ ⬝ᵥ z) (hvec q y)).trans (key v)).trans ?_
    rw [h0]; rfl
  · intro hne
    obtain ⟨w, hw⟩ : ∃ w, ((wordW B₁ B₂ B₃ q (actR g (twR (nodeTwist (lifted X).σ (inWord X k) (outWord X k) ρ) q)))ᴴ *ᵥ
        readout t lam) w ≠ 0 := by
      by_contra hcon; push_neg at hcon; exact hne (funext hcon)
    refine ⟨y₀, e.symm w, fun h0 => hw ?_⟩
    have h1 := ((congrArg (fun z => star _ ⬝ᵥ z) (hvec q y₀)).trans (key (e.symm w))).symm.trans h0
    rwa [Equiv.apply_symm_apply] at h1

theorem sum_submatrix_eq_one {A B ι' : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype ι']
    (W : ι' → Matrix B B ℂ) (e : A ≃ B) (h : ∑ s, (W s).submatrix e e = 1) : ∑ s, W s = 1 := by
  ext i j
  have := congrFun (congrFun h (e.symm i)) (e.symm j)
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.one_apply,
    EmbeddingLike.apply_eq_iff_eq] at this
  rw [Matrix.sum_apply, Matrix.one_apply, this]

/-- **The leaf has two lists at each block of the route** (Section 14, "A leaf with two lists"): with a monomial
crossing, a right lift `ρ` keeping the copies `c_{t₁}`, `c_{t₃}`, the route data of the leaf and the slot combinatorics,
the components at the two copies of the lists with a nonzero column at a block of a decoder coupon are exactly the
lists of the reflections `r₀(K) = -K` and `r₁(K) = 2 - K` from the twisted tuple to the tuple of the block. -/
theorem leafColumnLists₂ (hmono : FusedMono (routeFamily X)) (h : RegularNumbering X) {m : NormalState D period true}
    {t₁ t₃ : NativeSourceUnit period phasePeriod} {ρ : Equiv.Perm (ClassVariant D DL DR C)}
    (hρ : ∀ v, (v = sourceVariant D DL DR C t₁ ∨ v = sourceVariant D DL DR C t₃) →
      ρ v = sourceVariant D DL DR C t₁ ∨ ρ v = sourceVariant D DL DR C t₃)
    (hB : RouteLeafInputs X m t₁ t₃ ρ) (hC : SlotCombinatorics X h t₁ t₃) : LeafColumnLists₂ X h m t₁ t₃ ρ := by
  intro M k hk c q hu
  obtain ⟨Y₁, Y₂, Col, _, _, _, _, _, _, e, B₁, B₂, B₃, cls, t, lam, hlaws, hW, hvec, hlam, ht⟩ := hB hmono hρ k hk
  have hcol := fun g => columnNonzero_iff_leaf (t₁ := t₁) (t₃ := t₃) hmono M hk c q hu e B₁ B₂ B₃ t lam hW hvec g
  have hunit : ∑ s, wordW B₁ B₂ B₃ q s = 1 := by
    letI := wordIdxFintype (lifted X).dim (outWord X k)
    letI := wordIdxDecEq (lifted X).dim (outWord X k)
    refine sum_submatrix_eq_one _ e ?_
    simp_rw [← hW]
    exact sum_wordBlocks (routeTD_laws X (routeTyping X)) (lifted X) (routePointBasis hmono) (letterW X)
      (fun l a => letter_basisPassage hmono l a) (outWord X k) (leftLift (lifted X).σ (outWord X k) ρ) q
  obtain ⟨htrans, hDS, hiff⟩ := hC
  ext ⟨p₁, p₃⟩
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨g, hg, e₁, e₃⟩
    rw [hcol g] at hg
    obtain ⟨r, hr, hlab⟩ := leaf_consistent hlaws q _ hg
    obtain ⟨g₁, g₃⟩ := (hiff g _ q r).mp hlab
    rcases hr with rfl | rfl
    · left; exact Prod.ext (e₁.trans g₁) (e₃.trans g₃)
    · right; exact Prod.ext (e₁.trans g₁) (e₃.trans g₃)
  · have hmk : ∀ r : ZMod 4, (r = 0 ∨ r = 2) → ∃ g, columnNonzero X M k ρ g c ∧
        g (.inl (sourceVariant D DL DR C t₁)) = reflPerm X h (twR (nodeTwist (lifted X).σ (inWord X k) (outWord X k) ρ)
          q) q r (sourceVariant D DL DR C t₁) ∧
        g (.inl (sourceVariant D DL DR C t₃)) = reflPerm X h (twR (nodeTwist (lifted X).σ (inWord X k) (outWord X k) ρ)
          q) q r (sourceVariant D DL DR C t₃) := by
      intro r hr
      obtain ⟨s, hs, hlab⟩ := leaf_exists hlaws hDS q hunit hlam ht r hr
      obtain ⟨g, hg⟩ := htrans (twR (nodeTwist (lifted X).σ (inWord X k) (outWord X k) ρ) q) s
      refine ⟨g, (hcol g).mpr (by rw [hg]; exact hs), ?_⟩
      have hlab' : ∀ i ∈ DSlots X t₁ t₃, labelOf X q i = r -
          labelOf X (actR g (twR (nodeTwist (lifted X).σ (inWord X k) (outWord X k) ρ) q)) i := by
        rw [hg]; exact hlab
      exact (hiff g (twR (nodeTwist (lifted X).σ (inWord X k) (outWord X k) ρ) q) q r).mp hlab'
    rintro (he | he)
    · obtain ⟨e₁, e₃⟩ := Prod.ext_iff.mp he
      obtain ⟨g, hg, g₁, g₃⟩ := hmk 0 (Or.inl rfl)
      exact ⟨g, hg, e₁.trans g₁.symm, e₃.trans g₃.symm⟩
    · obtain ⟨e₁, e₃⟩ := Prod.ext_iff.mp he
      obtain ⟨g, hg, g₁, g₃⟩ := hmk 2 (Or.inr rfl)
      exact ⟨g, hg, e₁.trans g₁.symm, e₃.trans g₃.symm⟩

end SymPlGH.Paper.LeafF8.Permit
