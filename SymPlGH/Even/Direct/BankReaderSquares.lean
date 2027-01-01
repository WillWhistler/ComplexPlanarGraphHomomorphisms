module

public import SymPlGH.Even.Support.BankLawReader
public import SymPlGH.Even.Support.CableSymm
public import SymPlGH.Problem.Native.NativeBankProductPassages

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reader squares of a bank current at the gates of the two strands

Section 14 (the product `R_12: M_1 ⊗ M_2 → M_12` of two currents is natural for the own
passages, and for the opposite passages with the paths `a → b` on `M_1` and `b → e` on `M_2`), Lemma 13.23 (on a
current `M = W Q_s` the right action of `Q_s` is a reader whose carried reader is the left action `X ↦ P_g X`,
Section 14), Section 14 (the squares of the reader on `M` for the physical strands, with the identity current as one
of the two currents).

On a current `M = W Q` of a bank, read in its carried atom chart (the column `g` is `W P_g`), the left action of the
atom `P_g` of `Q` is the diagonal unit at `σ⁻¹ g`, `σ` the permutation of the atoms by `W` (`shoreReader`): it is the
slice at `g` of the product `R : Q ⊗ M → M` with the identity current `Q` on the left (`permutedAtomProduct σ`). The
right action `X ↦ X P_g` is the diagonal unit at `g`, the slice at `g` of the product `M ⊗ Q → M` with `Q` on the
right (`permutedAtomProduct 1`); transposed, it reads the dual of the current (Section 14).

* `bankReaderSlice_left`: from the product square `T (1 ⊗ R) = (R ⊗ 1)(F then T)` of `R : Q ⊗ M → M`, for a passage
  `T` of the current and the passage `F` of the identity current, the left action has the reader square
  `T_(z m) ρ_g = Σ_(g', h) F((g', h), (m, g)) ρ_(g') T_(z h)`.
* `bankReaderSlice_right`: from the adjoint product square of `R : M ⊗ Q → M` and the symmetry `F_(w u)ᵀ = F_(u w)`
  of the blocks of `F`, the turned passage of `T` has the same square with the right action.
* `bankOwn_readerSquare`, `bankOwn_dualSquare`: the own passage `F_rᴴ F_l` of the current (Section 14), with the own
  passage of the identity current, from the own case of Section 14 (`carriedCurrentProduct_own`).
* `bankOpposite_readerSquare`, `bankOpposite_dualSquare`: the opposite passage on the path `a → b`, the restriction of
  the mixed cable of the crossings at `a` and `b` (Section 14), with the opposite passage of the identity current at
  the source `a` (the left end of the path) or `b` (its right end), from the opposite case of Section 14
  (`bankCurrentProduct_opposite`); the blocks of the passage of the identity current are symmetric
  (`codeOppositePass_symm`: the crossing is its own time reversal).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Even.Support
open scoped Matrix Kronecker

/-! ## Slices of the product squares at an atom -/

section Slice

variable {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- **The left action of the atoms has the reader square of a product square** (Section 14 with the identity current
on the left, Lemma 13.23): if `T (1 ⊗ R) = (R ⊗ 1)(F then T)` for the product `R = permutedAtomProduct σ` of the
identity current with the current, then the diagonal units `ρ_g = E_(σ⁻¹ g)` satisfy
`T_(z m) ρ_g = Σ_(g', h) F((g', h), (m, g)) ρ_(g') T_(z h)`. -/
theorem bankReaderSlice_left (σ : Equiv.Perm Y) (e : Y ≃ Y) (he : ∀ g, e g = σ.symm g)
    (T F : Matrix (Y × U) (U × Y) ℂ)
    (natural : T * ((1 : Matrix U U ℂ) ⊗ₖ permutedAtomProduct σ) =
      (permutedAtomProduct σ ⊗ₖ (1 : Matrix U U ℂ)) * successiveCarrierPassage F T)
    (z m : U) (g : Y) :
    passageBlock T z m * embeddedOperator (diagonalReaderOf e) g =
      ∑ g', ∑ h, F (g', h) (m, g) • (embeddedOperator (diagonalReaderOf e) g' * passageBlock T z h) := by
  have blocks := (matrixCarrierNaturality_iff_block _ _ _).mp natural z m
  have iff : ∀ w, (w = e g) ↔ (g = σ w) := fun w => by
    rw [he]
    constructor
    · rintro rfl
      simp
    · rintro rfl
      simp
  ext u w
  have key := congrFun (congrFun blocks u) (g, w)
  have heu : e (σ u) = u := by rw [he]; simp
  have lhsK : (passageBlock T z m * permutedAtomProduct σ) u (g, w) =
      if g = σ w then passageBlock T z m u w else 0 := by
    rw [Matrix.mul_apply]
    simp only [permutedAtomProduct, Matrix.of_apply]
    by_cases hg : g = σ w
    · simp only [hg, true_and, ite_true]
      rw [Finset.sum_eq_single w (fun v _ hv => by simp [hv]) (by simp)]
      simp
    · simp [hg]
  have rhsK : (permutedAtomProduct σ * passageBlock (successiveCarrierPassage F T) z m) u (g, w) =
      ∑ h, F (σ u, h) (m, g) * passageBlock T z h u w := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_eq_single u (fun b _ hb => Finset.sum_eq_zero fun a _ => by
        simp [permutedAtomProduct, Ne.symm hb]) (by simp),
      Finset.sum_eq_single (σ u) (fun a _ ha => by simp [permutedAtomProduct, ha]) (by simp)]
    simp only [permutedAtomProduct, Matrix.of_apply, and_self, ite_true, one_mul,
      passageBlock_successiveCarrierPassage, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    rfl
  have lhs : (passageBlock T z m * embeddedOperator (diagonalReaderOf e) g) u w =
      if g = σ w then passageBlock T z m u w else 0 := by
    rw [Matrix.mul_apply]
    simp only [embeddedOperator_diagonalReaderOf]
    by_cases hw : w = e g
    · rw [ite_eq_left ((iff w).mp hw), Finset.sum_eq_single (e g) (fun v _ hv => by simp [hv]) (by simp)]
      simp [hw]
    · rw [ite_eq_right (fun h => hw ((iff w).mpr h))]
      exact Finset.sum_eq_zero fun v _ => by simp [hw]
  have rhs : (∑ g', ∑ h, F (g', h) (m, g) • (embeddedOperator (diagonalReaderOf e) g' * passageBlock T z h)) u w =
      ∑ h, F (σ u, h) (m, g) * passageBlock T z h u w := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, embeddedOperator_diagonalReaderOf]
    rw [Finset.sum_eq_single (σ u)]
    · refine Finset.sum_congr rfl fun h _ => ?_
      rw [heu, Finset.sum_eq_single u (fun v _ hv => by simp [hv]) (by simp)]
      simp
    · intro g' _ hg'
      refine Finset.sum_eq_zero fun h _ => ?_
      have hu : u ≠ e g' := fun hu => hg' (by rw [hu, he]; simp)
      simp [hu]
    · simp
  rw [lhs, rhs, ← lhsK, key, rhsK]

/-- **The right action of the atoms has the reader square of an adjoint product square on the turned passage**
(Section 14, with the identity current on the right): if
`(T then F)(1 ⊗ Rᴴ) = (Rᴴ ⊗ 1) T` for the product `R = permutedAtomProduct 1` of the current with the identity
current, and the blocks of `F` are symmetric, then the diagonal units `E_g` satisfy
`Tᵛ_(z m) E_g = Σ_(g', h) F((g', h), (m, g)) E_(g') Tᵛ_(z h)` for the turned passage `Tᵛ` of `T`. -/
theorem bankReaderSlice_right (T F : Matrix (Y × U) (U × Y) ℂ)
    (symm : ∀ w u, (passageBlock F w u)ᵀ = passageBlock F u w)
    (natural : successiveCarrierPassage T F * ((1 : Matrix U U ℂ) ⊗ₖ (permutedAtomProduct (Equiv.refl Y))ᴴ) =
      ((permutedAtomProduct (Equiv.refl Y))ᴴ ⊗ₖ (1 : Matrix U U ℂ)) * T)
    (z m : U) (g : Y) :
    passageBlock (oppositeProbePassage T) z m * embeddedOperator (diagonalReaderOf (Equiv.refl Y).symm) g =
      ∑ g', ∑ h, F (g', h) (m, g) •
        (embeddedOperator (diagonalReaderOf (Equiv.refl Y).symm) g' * passageBlock (oppositeProbePassage T) z h) := by
  rw [permutedAtomProduct_refl, Matrix.conjTranspose_conjTranspose] at natural
  have blocks := (matrixCarrierNaturality_iff_block _ _ _).mp natural m z
  have flip : ∀ p h, F (p, h) (m, g) = F (g, m) (h, p) := fun p h => by
    have e := congrFun (congrFun (symm h m) g) p
    simpa only [Matrix.transpose_apply, passageBlock] using e
  ext p w
  have key := congrFun (congrFun blocks (w, g)) p
  have lhsK : (passageBlock (successiveCarrierPassage T F) m z * coordinateCopy (C := Y)) (w, g) p =
      ∑ h, passageBlock T h z w p * F (g, m) (h, p) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (p, p) (fun c _ hc => by simp [coordinateCopy, hc]) (by simp)]
    simp only [coordinateCopy, ite_true, mul_one, passageBlock_successiveCarrierPassage, Matrix.sum_apply,
      Matrix.kroneckerMap_apply]
    rfl
  have rhsK : (coordinateCopy (C := Y) * passageBlock T m z) (w, g) p =
      if w = g then passageBlock T m z g p else 0 := by
    rw [Matrix.mul_apply]
    by_cases hw : w = g
    · subst hw
      rw [ite_eq_left rfl, Finset.sum_eq_single w (fun v _ hv => by simp [coordinateCopy, Ne.symm hv]) (by simp)]
      simp [coordinateCopy]
    · rw [ite_eq_right hw]
      exact Finset.sum_eq_zero fun v _ => by
        have hne : (w, g) ≠ (v, v) := fun e => hw ((Prod.mk.inj e).1.trans (Prod.mk.inj e).2.symm)
        simp [coordinateCopy, hne]
  have lhs : (passageBlock (oppositeProbePassage T) z m *
      embeddedOperator (diagonalReaderOf (Equiv.refl Y).symm) g) p w =
      if w = g then passageBlock T m z g p else 0 := by
    rw [Matrix.mul_apply]
    simp only [embeddedOperator_diagonalReaderOf, Equiv.refl_symm, Equiv.refl_apply, passageBlock_oppositeProbePassage,
      Matrix.transpose_apply]
    by_cases hw : w = g
    · rw [ite_eq_left hw, Finset.sum_eq_single g (fun v _ hv => by simp [hv]) (by simp)]
      simp [hw]
    · rw [ite_eq_right hw]
      exact Finset.sum_eq_zero fun v _ => by simp [hw]
  have rhs : (∑ g', ∑ h, F (g', h) (m, g) • (embeddedOperator (diagonalReaderOf (Equiv.refl Y).symm) g' *
      passageBlock (oppositeProbePassage T) z h)) p w = ∑ h, passageBlock T h z w p * F (g, m) (h, p) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, embeddedOperator_diagonalReaderOf,
      Equiv.refl_symm, Equiv.refl_apply, passageBlock_oppositeProbePassage, Matrix.transpose_apply]
    rw [Finset.sum_eq_single p]
    · refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_eq_single p (fun v _ hv => by simp [hv]) (by simp), flip]
      simp only [and_self, ite_true, one_mul]
      ring
    · intro g' _ hg'
      refine Finset.sum_eq_zero fun h _ => ?_
      have hp : ¬ p = g' := fun e => hg' e.symm
      simp [hp]
    · simp
  rw [lhs, rhs, ← lhsK, key, rhsK]

end Slice

/-! ## The four squares of a bank current -/

section Shore

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C₀ : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (B : NativeBankShoreData C₀)

/-- **The opposite passage of a current of a bank on a source path** (Section 14): the restriction to its
carried atom chart of the mixed cable of the crossings with the matrices `H₀` and `H₁` of the two ends. -/
abbrev bankOppositePass (x : B.Label) (H₀ H₁ : Matrix I I ℂ) :
    Matrix (Fin C₀.split.blockCount × I) (I × Fin C₀.split.blockCount) ℂ :=
  restrictProbePassage (C₀.carriedAtomProbeChart x.selected.representative B.root)
    (mixedProbePassage (checkerboardSourceCrossing H₀) (checkerboardSourceCrossing H₁))

/-- **The opposite passage of the identity current at a source** (Section 14): the restriction to the atom
chart of the cable of the crossing with the matrix `H`. -/
abbrev codeOppositePass (H : Matrix I I ℂ) :
    Matrix (Fin C₀.split.blockCount × I) (I × Fin C₀.split.blockCount) ℂ :=
  restrictProbePassage (C₀.codeAtomProbeChart B.root)
    (mixedProbePassage (checkerboardSourceCrossing H) (checkerboardSourceCrossing H))

/-- **The blocks of the opposite passage of the identity current are symmetric** (Section 14): the crossing
is its own time reversal and its cable is the inverse cable of the crossing of `Hᴴ`. -/
theorem codeOppositePass_symm (H : Matrix I I ℂ) (w u : I) :
    (passageBlock (codeOppositePass B H) w u)ᵀ = passageBlock (codeOppositePass B H) u w := by
  have turn : ∀ (f : I) (c y : I) (x : I), checkerboardSourceCrossing Hᴴ (f, c) (y, x) =
      checkerboardSourceCrossing Hᴴ (x, y) (c, f) := fun f c y x => checkerboardSourceCrossing_turn Hᴴ f c y x
  have adj : checkerboardSourceCrossing H = (checkerboardSourceCrossing Hᴴ)ᴴ := by
    rw [← checkerboardSourceCrossing_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have mixed : mixedProbePassage (checkerboardSourceCrossing H) (checkerboardSourceCrossing H) =
      (successiveCablePassage (checkerboardSourceCrossing Hᴴ) (checkerboardSourceCrossing Hᴴ))ᴴ := by
    rw [successiveCablePassage_conjTranspose_eq_mixed _ turn, ← adj]
  have h := restrictCable_block_symm (checkerboardSourceCrossing Hᴴ) turn (C₀.codeAtomProbeChart B.root)
    (codeAtomProbeChart_star_swap C₀ B.root) w u
  rw [← mixed] at h
  exact h

/-- **The left action of the atoms on a current has the reader square at its own strand** (Section 14 for `Q, M`, the
own passages; Lemma 13.23): `h_(z m) ρ_g = Σ_(g', h) F((g', h), (m, g)) ρ_(g') h_(z h)` for the own
passage `h = F_rᴴ F_l`
of the current (Section 14) and the own passage `F` of the identity current. -/
theorem bankOwn_readerSquare (x : B.Label) (z m : I) (g : Fin C₀.split.blockCount) :
    passageBlock (ownPass D B x) z m * shoreReader D B x g =
      ∑ g', ∑ h, codeOwnPass B (g', h) (m, g) • (shoreReader D B x g' * passageBlock (ownPass D B x) z h) := by
  have prod := C₀.carriedCurrentProduct_own B.root B.finiteSite 1 x.selected.representative
    (by rw [Matrix.conjTranspose_one, Matrix.one_mul]) x.selected.iso (Equiv.refl _) (bankAtomPerm B x)
    (fun a => by simp) (bankAtomPerm_spec B x) B.classes B.size B.sizeLive B.sizes B.average (Equiv.refl _)
    x.selected.componentPermutation
    (fun i j h => Matrix.one_apply_ne (fun e => h (by rw [e]; rfl))) x.selected.components
  dsimp only at prod
  rw [ShoreCode.identity_chart (1 : Matrix I I ℂ) rfl, Matrix.one_mul] at prod
  exact bankReaderSlice_left (bankAtomPerm B x) _ (fun _ => rfl) _ _ prod.1 z m g

/-- **The right action of the atoms has the reader square at the own strand on the dual of the current** (Section 14
for `M, Q`, the own passages, in adjoint form): on the turned own passage `hᵛ`,
`hᵛ_(z m) E_g = Σ_(g', h) F((g', h), (m, g)) E_(g') hᵛ_(z h)`, `F` the own passage of the identity current. -/
theorem bankOwn_dualSquare (x : B.Label) (z m : I) (g : Fin C₀.split.blockCount) :
    passageBlock (oppositeProbePassage (ownPass D B x)) z m *
        embeddedOperator (diagonalReaderOf (Equiv.refl (Fin C₀.split.blockCount)).symm) g =
      ∑ g', ∑ h, codeOwnPass B (g', h) (m, g) •
        (embeddedOperator (diagonalReaderOf (Equiv.refl (Fin C₀.split.blockCount)).symm) g' *
          passageBlock (oppositeProbePassage (ownPass D B x)) z h) := by
  have prod := C₀.carriedCurrentProduct_own B.root B.finiteSite x.selected.representative 1 x.selected.iso
    (by rw [Matrix.conjTranspose_one, Matrix.one_mul]) (bankAtomPerm B x) (Equiv.refl _) (bankAtomPerm_spec B x)
    (fun a => by simp) B.classes B.size B.sizeLive B.sizes B.average x.selected.componentPermutation (Equiv.refl _)
    x.selected.components (fun i j h => Matrix.one_apply_ne (fun e => h (by rw [e]; rfl)))
  dsimp only at prod
  rw [ShoreCode.identity_chart (1 : Matrix I I ℂ) rfl,
    show x.selected.representative * 1 = x.selected.representative from Matrix.mul_one _] at prod
  exact bankReaderSlice_right _ _ (fun w u => codeOwnPass_symm w u) prod.2 z m g

variable {oppositeSide : Bool} {oppositeColour : I ↪ Fin l ⊕ Fin r}
  (probe : CheckerboardEncoderControl D.residuePalette oppositeSide oppositeColour
    D.presentation.field.complexEmbedding)

include probe in
/-- **The left action of the atoms on a current has the reader square at the opposite strand** (Section 14 for
`Q, M`, the opposite passages with the paths `a → a` and `a → b`; Lemma 13.23): for the opposite passage `h` of the
current on the path `a → b` and the opposite passage `F` of the identity current at `a`,
`h_(z m) ρ_g = Σ_(g', h) F((g', h), (m, g)) ρ_(g') h_(z h)`. -/
theorem bankOpposite_readerSquare (x : B.Label)
    (a b : PlacedCheckerboardSource D.residuePalette side oppositeSide colour oppositeColour
      D.presentation.field.complexEmbedding) (z m : I) (g : Fin C₀.split.blockCount) :
    passageBlock (bankOppositePass B x a.matrix b.matrix) z m * shoreReader D B x g =
      ∑ g', ∑ h, codeOppositePass B a.matrix (g', h) (m, g) •
        (shoreReader D B x g' * passageBlock (bankOppositePass B x a.matrix b.matrix) z h) := by
  obtain ⟨Mid, hMid⟩ := B.exists_identityBankPlacement
  have line : C₀.split.codeAtom B.root *ᵥ (1 : I → ℂ) = 1 := (B.line B.root).trans (ite_eq_left rfl)
  have prod := C₀.bankCurrentProduct_opposite B.control B.finiteHost line Mid x.selected x.selected x.selected
    (by rw [hMid, Matrix.one_mul]) rfl (bankAtomPerm B x) (bankAtomPerm_spec B x) a a b probe.wire probe.wireScale
    (MarkedCheckerboardWrapper.table_map_encoderControlWire probe)
  dsimp only at prod
  rw [C₀.carriedAtomProbeChart_isometry _ x.selected.iso x.selected.coiso B.root,
    Matrix.one_mul (permutedAtomProduct (bankAtomPerm B x)), hMid, ShoreCode.identity_chart (1 : Matrix I I ℂ) rfl]
    at prod
  exact bankReaderSlice_left (bankAtomPerm B x) _ (fun _ => rfl) _ _ prod.1 z m g

include probe in
/-- **The right action of the atoms has the reader square at the opposite strand on the dual of the current**
(Section 14 for `M, Q`, the opposite passages with the paths `a → b` and `b → b`, in adjoint form): on the turned
opposite passage `hᵛ` of the current on the path `a → b`, with the opposite passage `F` of the identity current at
`b`, `hᵛ_(z m) E_g = Σ_(g', h) F((g', h), (m, g)) E_(g') hᵛ_(z h)`. -/
theorem bankOpposite_dualSquare (x : B.Label)
    (a b : PlacedCheckerboardSource D.residuePalette side oppositeSide colour oppositeColour
      D.presentation.field.complexEmbedding) (z m : I) (g : Fin C₀.split.blockCount) :
    passageBlock (oppositeProbePassage (bankOppositePass B x a.matrix b.matrix)) z m *
        embeddedOperator (diagonalReaderOf (Equiv.refl (Fin C₀.split.blockCount)).symm) g =
      ∑ g', ∑ h, codeOppositePass B b.matrix (g', h) (m, g) •
        (embeddedOperator (diagonalReaderOf (Equiv.refl (Fin C₀.split.blockCount)).symm) g' *
          passageBlock (oppositeProbePassage (bankOppositePass B x a.matrix b.matrix)) z h) := by
  obtain ⟨Mid, hMid⟩ := B.exists_identityBankPlacement
  have line : C₀.split.codeAtom B.root *ᵥ (1 : I → ℂ) = 1 := (B.line B.root).trans (ite_eq_left rfl)
  have prod := C₀.bankCurrentProduct_opposite B.control B.finiteHost line x.selected Mid x.selected x.selected
    (by rw [hMid, Matrix.mul_one]) rfl (Equiv.refl _) (fun a => by rw [hMid]; simp) a b b probe.wire
    probe.wireScale (MarkedCheckerboardWrapper.table_map_encoderControlWire probe)
  dsimp only at prod
  rw [C₀.carriedAtomProbeChart_isometry _ x.selected.iso x.selected.coiso B.root,
    Matrix.one_mul (permutedAtomProduct (Equiv.refl (Fin C₀.split.blockCount))), hMid,
    ShoreCode.identity_chart (1 : Matrix I I ℂ) rfl] at prod
  exact bankReaderSlice_right _ _ (codeOppositePass_symm B b.matrix) prod.2 z m g

end Shore

end SymPlGH.Record.Direct
