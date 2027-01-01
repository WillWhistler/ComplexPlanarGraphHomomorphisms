module

public import SymPlGH.Even.Support.BankLawCode
public import SymPlGH.Problem.Native.NativeCurrentOwnProduct
public import SymPlGH.Problem.Native.NativeWholeCouponComparison

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reader of a travelling current moves through its transport

Theorem 42.2 (Section 14 for `X, Q` makes `ρ_X` natural for the own strand. Applying
Section 14 to this map gives `β_{X,M}(ρ_X ⊗ 1_M) = (1_Y ⊗ ρ_X)(β_{X,M} ⊗ 1_Q)(1_X ⊗ c_M)`. Indeed
`β_{Q,M} = c_M`), Section 14.

The left action of the code on a current `X`, the product of the identity current with `X`, is natural for the own
strand (`carriedCurrentProduct_own`), as a map of old words `Q X → X`. Cabling it (Section 14,
`wholeOldCarrier_couponComparison`), with the cable of the word `Q X` the cable of `X` followed by that of `Q`
(Section 14, `successiveCarrierPassage_successiveCablePassage`) and the cable of `Q` the passage of the code
(`ShoreCode.code_cable`), gives `β (ℓ ⊗ 1) = (1 ⊗ ℓ) (c_Y ⊗ 1) (1 ⊗ β)` (`ShoreCode.action_transport`); its slice at
a point of the code is the reader law (`ShoreCode.reader_transport`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Even.Record Matrix NativeObject
  MarkedRectangularOperator
open SymPlGH.Record.Direct (bankAtomPerm bankAtomPerm_spec bankAtomEquiv)
open scoped Matrix Kronecker BigOperators

section Slice

variable {Y X U H : Type} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]
  [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]

/-- **The slice of a natural action at a point of the code**: if `β (T ⊗ 1) = (1 ⊗ T) (c ⊗ 1)(1 ⊗ β)` for a map
`T : U X → X`, then each slice `T(a, ·)` moves through `β`, passing `c`. -/
theorem slice_of_action (c : Matrix (Y × U) (U × Y) ℂ) (β : Matrix (Y × X) (X × Y) ℂ) (T : Matrix X (U × X) ℂ)
    (E : β * (T ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ T) * successiveCablePassage c β) (a : U) :
    β * ((Matrix.of fun x' x => T x' (a, x)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (∑ g, passageBlock c g a ⊗ₖ Matrix.of fun x' x => T x' (g, x)) * β := by
  ext ⟨y, x'⟩ ⟨x, m⟩
  have e := congrFun₂ E (y, x') ((a, x), m)
  have l1 : (β * (T ⊗ₖ (1 : Matrix Y Y ℂ))) (y, x') ((a, x), m) = ∑ x'', β (y, x') (x'', m) * T x'' (a, x) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite]
  have l2 : (β * ((Matrix.of fun x' x => T x' (a, x)) ⊗ₖ (1 : Matrix Y Y ℂ))) (y, x') (x, m) =
      ∑ x'', β (y, x') (x'', m) * T x'' (a, x) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite]
  have r1 : (((1 : Matrix Y Y ℂ) ⊗ₖ T) * successiveCablePassage c β) (y, x') ((a, x), m) =
      ∑ g, ∑ x'', ∑ y', T x' (g, x'') * (c (y, g) (a, y') * β (y', x'') (x, m)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun x'' _ => ?_
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
      change T x' (g, x'') * (passageBlock c g a * passageBlock β x'' x) y m = _
      rw [Matrix.mul_apply, Finset.mul_sum]
      rfl
    · intro y'' _ hy
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hy)]
    · simp
  have r2 : ((∑ g, passageBlock c g a ⊗ₖ Matrix.of fun x' x => T x' (g, x)) * β) (y, x') (x, m) =
      ∑ y', ∑ x'', ∑ g, c (y, g) (a, y') * T x' (g, x'') * β (y', x'') (x, m) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.of_apply, passageBlock, Finset.sum_mul]
  rw [l2, ← l1, e, r1, r2]
  calc (∑ g, ∑ x'', ∑ y', T x' (g, x'') * (c (y, g) (a, y') * β (y', x'') (x, m)))
      = ∑ x'', ∑ g, ∑ y', T x' (g, x'') * (c (y, g) (a, y') * β (y', x'') (x, m)) := Finset.sum_comm
    _ = ∑ x'', ∑ y', ∑ g, T x' (g, x'') * (c (y, g) (a, y') * β (y', x'') (x, m)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y', ∑ x'', ∑ g, T x' (g, x'') * (c (y, g) (a, y') * β (y', x'') (x, m)) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x'' _ =>
        Finset.sum_congr rfl fun g _ => ?_
      ring

/-- A two-chart restriction of a passage, block by block. -/
theorem slide_iff_blocks {Z S : Type} [Fintype Z] [Fintype S] [DecidableEq S]
    (R : Matrix (H × S) (S × H) ℂ) (R' : Matrix (Z × S) (S × Z) ℂ) (J₀ J₁ : Matrix H Z ℂ) :
    R * ((1 : Matrix S S ℂ) ⊗ₖ J₀) = (J₁ ⊗ₖ (1 : Matrix S S ℂ)) * R' ↔
      ∀ a b, passageBlock R a b * J₀ = J₁ * passageBlock R' a b := by
  have input (z : H) (a b : S) (y : Z) :
      (R * ((1 : Matrix S S ℂ) ⊗ₖ J₀)) (z, a) (b, y) = (passageBlock R a b * J₀) z y := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, passageBlock, mul_ite, ite_mul]
  have output (z : H) (a b : S) (y : Z) :
      ((J₁ ⊗ₖ (1 : Matrix S S ℂ)) * R') (z, a) (b, y) = (J₁ * passageBlock R' a b) z y := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, passageBlock, mul_ite, ite_mul]
  constructor
  · intro natural a b
    ext z y
    rw [← input, ← output, natural]
  · intro blocks
    ext ⟨z, a⟩ ⟨b, y⟩
    first | rw [input, output, blocks] | (rw [input, output]; dsimp only; rw [blocks])

/-- Two-chart restriction of the cable of a word: the cable of the word through a carrier, restricted by the input
chart of its last letter and the output chart of its first. -/
theorem successiveCable_restrict {Z S : Type} [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S]
    (L : Matrix (H × U) (U × H) ℂ) (R : Matrix (H × S) (S × H) ℂ) (L' : Matrix (Z × U) (U × Z) ℂ)
    (R' : Matrix (Z × S) (S × Z) ℂ) (J₀ J₁ J₂ : Matrix H Z ℂ)
    (hR : R * ((1 : Matrix S S ℂ) ⊗ₖ J₀) = (J₁ ⊗ₖ (1 : Matrix S S ℂ)) * R')
    (hL : L * ((1 : Matrix U U ℂ) ⊗ₖ J₁) = (J₂ ⊗ₖ (1 : Matrix U U ℂ)) * L') :
    successiveCablePassage L R * ((1 : Matrix (U × S) (U × S) ℂ) ⊗ₖ J₀) =
      (J₂ ⊗ₖ (1 : Matrix (U × S) (U × S) ℂ)) * successiveCablePassage L' R' := by
  rw [slide_iff_blocks] at hR hL ⊢
  rintro ⟨a, b⟩ ⟨c, d⟩
  simp only [passageBlock_successiveCablePassage]
  rw [Matrix.mul_assoc, hR, ← Matrix.mul_assoc, hL, Matrix.mul_assoc]

end Slice

/-- The cable of an old carrier through the two rails is its successive passage through the two sites. -/
theorem mixed_opposite_eq_successive {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    (A : Matrix (I × D) (D × I) ℂ) :
    mixedProbePassage A (oppositeProbePassage A) = successiveCarrierPassage A A := by
  have double : oppositeProbePassage (oppositeProbePassage A) = A := by
    ext ⟨i, d⟩ ⟨e, j⟩
    rfl
  rw [mixedProbePassage, double, successiveCarrierPassage]

/-- The permuted atom product is nonzero. -/
theorem permutedAtomProduct_ne_zero {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (σ : Equiv.Perm A) :
    permutedAtomProduct σ ≠ 0 := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty A›
  have e := congrFun₂ h a (σ a, a)
  simp [permutedAtomProduct] at e

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C₀ : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  {B : NativeBankShoreData C₀}
  {oppositeSide : Bool} {oppositeColour : I ↪ Fin l ⊕ Fin r}
  {probe : CheckerboardEncoderControl D.residuePalette oppositeSide oppositeColour
    D.presentation.field.complexEmbedding}
  {src : PlacedCheckerboardSource D.residuePalette side oppositeSide colour oppositeColour
    D.presentation.field.complexEmbedding}

local notation "Atom" => Fin C₀.split.blockCount

/-- The left atom reader is the slice of the product of the code with the current. -/
theorem shoreReader_eq_slice (x : B.Label) (g : Atom) :
    (Matrix.of fun x' z => permutedAtomProduct (bankAtomPerm B x) x' (g, z)) = shoreReader D B x g := by
  ext x' z
  simp only [Matrix.of_apply, permutedAtomProduct, embeddedOperator_diagonalReaderOf, bankAtomEquiv,
    Equiv.trans_apply, Equiv.refl_symm, Equiv.refl_apply]
  by_cases h : x' = z
  · subst h
    by_cases h' : g = bankAtomPerm B x x'
    · simp [h']
    · have : ¬ x' = (bankAtomPerm B x).symm g := fun e => h' (by rw [e, Equiv.apply_symm_apply])
      simp [h', this]
  · have : ¬ (x' = (bankAtomPerm B x).symm g ∧ z = (bankAtomPerm B x).symm g) :=
      fun e => h (e.1.trans e.2.symm)
    simp [h, this]

namespace ShoreCode

variable (O : ShoreCode D B)

/-- The passage of the code through a site is its own mate (the blocks of the own passage are symmetric). -/
theorem opposite_V : oppositeProbePassage O.V.passage = O.V.passage := by
  rw [O.v_passage_eq]
  ext ⟨i, d⟩ ⟨e, j⟩
  have h := congrFun₂ (codeOwnPass_symm (B := B) i j) e d
  simp only [Matrix.transpose_apply, passageBlock] at h
  simp only [oppositeProbePassage, Matrix.submatrix_apply, Matrix.transpose_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Matrix.conjTranspose_apply]
  rw [h]

/-- **The cable of the code through the two rails is the matrix cable of its probe** (`β_{Q,M} = c_M`, the remark
following Section 14). -/
theorem code_cable : mixedProbePassage O.V.passage (oppositeProbePassage O.V.passage) = O.V.matrixPassage := by
  rw [O.opposite_V]
  rfl

/-- **The left action of the code on a current is natural for the own strand** (Section 14 for `Q, X`): as a map of
old words `Q X → X`. -/
theorem action_strand (x : B.Label) :
    MatrixPassNatural (successiveCablePassage O.V.passage (ownOld D B x).passage) (ownOld D B x).passage
      (permutedAtomProduct (bankAtomPerm B x)) := by
  have prodOwn := C₀.carriedCurrentProduct_own B.root B.finiteSite 1 x.selected.representative
    (by rw [Matrix.conjTranspose_one, Matrix.one_mul]) x.selected.iso (Equiv.refl _) (bankAtomPerm B x)
    (fun a => by simp) (bankAtomPerm_spec B x) B.classes B.size B.sizeLive B.sizes B.average (Equiv.refl _)
    x.selected.componentPermutation
    (fun i j h => Matrix.one_apply_ne (fun e => h (by rw [e]; rfl))) x.selected.components
  dsimp only at prodOwn
  rw [ShoreCode.identity_chart (1 : Matrix I I ℂ) rfl, Matrix.one_mul] at prodOwn
  have e := congrArg Matrix.conjTranspose prodOwn.2
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, successiveCarrierPassage_adjoint] at e
  unfold MatrixPassNatural
  rw [O.v_passage_eq, ownOld_passage]
  exact e.symm

/-- **The left action moves through the transport** (Section 14): `β (ℓ ⊗ 1) = (1 ⊗ ℓ)(c_Y ⊗ 1)(1 ⊗ β)`. -/
theorem action_transport (x y : B.Label) :
    shoreBeta D B probe src x y * (permutedAtomProduct (bankAtomPerm B x) ⊗ₖ (1 : Matrix Atom Atom ℂ)) =
      ((1 : Matrix Atom Atom ℂ) ⊗ₖ permutedAtomProduct (bankAtomPerm B x)) *
        successiveCablePassage (O.pass (shoreTr D B probe src x y)) (shoreBeta D B probe src x y) := by
  have : Nonempty Atom := ⟨B.root⟩
  set N := shoreTr D B probe src x y
  set β := shoreBeta D B probe src x y
  set K := C₀.carriedAtomProbeChart N.selected.representative B.root
  set J := C₀.carriedAtomProbeChart y.selected.representative B.root
  have kIso : Kᴴ * K = 1 := C₀.carriedAtomProbeChart_isometry _ N.selected.iso N.selected.coiso B.root
  obtain ⟨slide₁, bIso, bCoiso, -⟩ := shoreBeta_laws D B probe src x y
  set A := successiveCablePassage O.V.passage (ownOld D B x).passage
  have cA : mixedProbePassage A (oppositeProbePassage A) =
      successiveCablePassage (successiveCarrierPassage O.V.passage O.V.passage)
        (successiveCarrierPassage (ownOld D B x).passage (ownOld D B x).passage) := by
    rw [mixed_opposite_eq_successive, successiveCarrierPassage_successiveCablePassage]
  have hQ : successiveCarrierPassage O.V.passage O.V.passage * ((1 : Matrix Atom Atom ℂ) ⊗ₖ K) =
      (K ⊗ₖ (1 : Matrix Atom Atom ℂ)) * O.pass N := by
    rw [← mixed_opposite_eq_successive, O.code_cable]
    exact (matrixCarrierNaturality_iff_block (O.pass N) O.V.matrixPassage K).mpr (O.code_slide_current N)
  have hX : successiveCarrierPassage (ownOld D B x).passage (ownOld D B x).passage *
      ((1 : Matrix Atom Atom ℂ) ⊗ₖ J) = (K ⊗ₖ (1 : Matrix Atom Atom ℂ)) * β := by
    rw [← mixed_opposite_eq_successive]
    exact slide₁
  have slide₀ : mixedProbePassage A (oppositeProbePassage A) * ((1 : Matrix (Atom × Atom) (Atom × Atom) ℂ) ⊗ₖ J) =
      (K ⊗ₖ (1 : Matrix (Atom × Atom) (Atom × Atom) ℂ)) * successiveCablePassage (O.pass N) β := by
    rw [cA]
    exact successiveCable_restrict _ _ _ _ J K K hX hQ
  have passUnitary := (C₀.bankCurrent_codeRestriction B.control B.finiteHost N.selected O.V).2
  have coiso₀ := (successiveCablePassage_unitary (O.pass N) β passUnitary.1 passUnitary.2 bIso bCoiso).2
  obtain ⟨-, -, -, -, comp⟩ := wholeOldCarrier_couponComparison A (ownOld D B x).passage
    (permutedAtomProduct (bankAtomPerm B x)) (permutedAtomProduct_ne_zero _) (O.action_strand x) J K K kIso kIso
    (successiveCablePassage (O.pass N) β) β coiso₀ slide₀ slide₁
  rw [kIso] at comp
  exact comp

/-- **The reader law of the transports** (Theorem 42.2, law (ii)): the left atom reader of the travelling current
moves through the transport, passing the transported current. -/
theorem reader_transport (x y : B.Label) (a : Atom) :
    shoreBeta D B probe src x y * (shoreReader D B x a ⊗ₖ (1 : Matrix Atom Atom ℂ)) =
      (∑ g, passageBlock (O.pass (shoreTr D B probe src x y)) g a ⊗ₖ shoreReader D B x g) *
        shoreBeta D B probe src x y := by
  have S := slice_of_action (O.pass (shoreTr D B probe src x y)) (shoreBeta D B probe src x y)
    (permutedAtomProduct (bankAtomPerm B x)) (O.action_transport x y) a
  simp only [shoreReader_eq_slice] at S
  exact S

end ShoreCode

end SymPlGH.Even.Support
