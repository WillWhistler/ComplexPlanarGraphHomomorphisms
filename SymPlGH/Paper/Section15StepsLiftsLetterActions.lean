module

public import SymPlGH.Paper.Section15StepsLiftsLetterUnit
public import SymPlGH.Paper.Section15StepsLiftsEncodingUnit

/-!
# Section 15.11, group D8: the readout of a letter and the two actions (Lemma 15.46)

The realisation `ρ = J A` of a lift of a single fine letter, read out by `J = ε (1_H ⊗ ȷ ⊗ 1_M)`, commutes
with the two actions of `𝒩`, and it carries the lift of the vector `𝟙` to the realised unit `𝗎_c`.

* `letterReadoutAt l e`: the readout `J` with the letter read through a relabelling `e` of its wire (the
  wire of the string `[l]` is the letter beside the empty string).
* `letterReadoutAt_adjLeft`, `letterReadoutAt_adjRight`: `J` carries the left action on `H` and the right
  action on `M` to the two actions on `𝒩 ⊗ Vᵛ V Vᵛ V`.
* `liftEncodingR_adjLeft`: the encoding `B = (ψ ⊗ 1)(1 ⊗ Ω)` carries the left action of the lift to that on `H`;
  `phi_adjoint_adjRight`, `liftEncoding_adjRight`: `A = (1 ⊗ φ^*)(Ω ⊗ 1)` carries the right action to that
  on `M`.
* `letterReal_adjLeft`, `letterReal_adjRight`: `ρ = J A` commutes with the two actions (with `A = B`, the
  Morita clause).
* `eq_of_adjLeft_ones`: a map from `𝒩` commuting with the left action is fixed by its value at `𝟙`.
* `letterReal_unit`: `ρ u = 𝗎_c` for the lift `u` of the vector `𝟙` of the letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

/-- The concatenation onto a string `U = S S'` carries the left action. -/
theorem strConcatTo_adjLeft (S S' U : List Bool) (h : S ++ S' = U) (η : F.Tup sort → ℂ) :
    strConcatTo K sort S S' U h * (adjLeft (Y := strType q S) F sort η ⊗ₖ
      (1 : Matrix (F.Tup sort × strType q S') (F.Tup sort × strType q S') ℂ)) =
    adjLeft (Y := strType q U) F sort η * strConcatTo K sort S S' U h := by
  subst h
  exact strConcat_adjLeft S S' η

/-- The concatenation onto a string `U = S S'` carries the right action. -/
theorem strConcatTo_adjRight (S S' U : List Bool) (h : S ++ S' = U) (η : F.Tup sort → ℂ) :
    strConcatTo K sort S S' U h * ((1 : Matrix (F.Tup sort × strType q S) (F.Tup sort × strType q S) ℂ) ⊗ₖ
      adjRight F sort (K.strCarrier S') η) =
    adjRight F sort (K.strCarrier U) η * strConcatTo K sort S S' U h := by
  subst h
  exact strConcat_adjRight K sort S S' η

/-- **A map from `𝒩` that commutes with the left action is fixed by its value at `𝟙`.** -/
theorem eq_of_adjLeft_ones {Y : Type} [Fintype Y] [DecidableEq Y] (F₁ F₂ : Matrix (F.Tup sort × Y) (F.Tup sort) ℂ)
    (h₁ : ∀ η, F₁ * listLeft F sort η = adjLeft F sort η * F₁)
    (h₂ : ∀ η, F₂ * listLeft F sort η = adjLeft F sort η * F₂)
    (h : F₁ *ᵥ F.frameUnit sort = F₂ *ᵥ F.frameUnit sort) : F₁ = F₂ := by
  have hl : ∀ η : F.Tup sort → ℂ, listLeft F sort η *ᵥ F.frameUnit sort = η := by
    intro η; funext z
    simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
    exact listLeft_rowSum sort η z
  have hv : ∀ η, F₁ *ᵥ η = F₂ *ᵥ η := by
    intro η
    rw [← hl η, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h₁, h₂, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, h]
  ext a g
  have e := congrFun (hv (Pi.single g 1)) a
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using e

end Generic

section Reindex

variable {A A' B C : Type} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

/-- `P ⊗ (Q ⊗ R)`, reassociated. -/
theorem kron_kron_assoc' {X X' Y Y' Z Z' : Type} (P : Matrix X X' ℂ) (Q : Matrix Y Y' ℂ) (R : Matrix Z Z' ℂ) :
    P ⊗ₖ (Q ⊗ₖ R) = ((P ⊗ₖ Q) ⊗ₖ R).submatrix (Equiv.prodAssoc X Y Z).symm (Equiv.prodAssoc X' Y' Z').symm := by
  ext ⟨x, y, z⟩ ⟨x', y', z'⟩
  simp [mul_assoc]

/-- A map, then a relabelled matrix. -/
theorem mul_submatrix_id {E : Type} [Fintype B] (Z : Matrix A' A ℂ) (J : Matrix A B ℂ) (e : E → B) [Fintype A] :
    Z * J.submatrix id e = (Z * J).submatrix id e := by
  ext a b
  simp [Matrix.mul_apply]

/-- A relabelled readout, then a map that relabels in the same way. -/
theorem submatrix_mul_submatrix_equiv {E : Type} [Fintype E] (J : Matrix A B ℂ) (e : E ≃ B)
    (Z : Matrix B B ℂ) (Z' : Matrix E E ℂ) (hZ : Z.submatrix e e = Z') :
    J.submatrix id e * Z' = (J * Z).submatrix id e := by
  rw [← hZ, ← Matrix.submatrix_mul _ _ _ _ _ e.bijective]

end Reindex

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Fs" => shoreFamily M
local notation "Ks" => shoreKindCharts M

/-- The coordinates `H ⊗ X ⊗ M` of a letter read through a relabelling `e` of its wire. -/
def letterIdx {Xo : Type} (l : FineLetter) (e : Xo ≃ fineWire d l.1) :
    (G × strType q [false]) × (Xo × (G × strType q [true])) ≃
      (G × strType q [false]) × (fineWire d l.1 × (G × strType q [true])) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr e (Equiv.refl _))

/-- **The readout of a letter through a relabelling `e` of its wire**: `J (1 ⊗ e ⊗ 1)`. -/
def letterReadoutAt {Xo : Type} [Fintype Xo] [DecidableEq Xo] (l : FineLetter) (e : Xo ≃ fineWire d l.1) :
    Matrix (G × strType q realString) ((G × strType q [false]) × (Xo × (G × strType q [true]))) ℂ :=
  (letterReadout M d sort pc l).submatrix id (letterIdx M d sort l e)

/-- **The readout of a letter carries the left action on `H`**: `J (l_H(η) ⊗ 1) = l(η) J`. -/
theorem letterReadout_adjLeft (l : FineLetter) (η : G → ℂ) :
    letterReadout M d sort pc l * (adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ
      (1 : Matrix (fineWire d l.1 × (G × strType q [true])) (fineWire d l.1 × (G × strType q [true])) ℂ)) =
    adjLeft (Y := strType q realString) Fs sort η * letterReadout M d sort pc l := by
  set e := Equiv.prodAssoc (G × strType q [false]) (fineWire d l.1) (G × strType q [true]) with he
  have hk : (adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ
      (1 : Matrix (fineWire d l.1 × (G × strType q [true])) (fineWire d l.1 × (G × strType q [true])) ℂ)) =
      ((adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ)) ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix e.symm e.symm := by
    rw [← kron_kron_assoc', Matrix.one_kronecker_one]
  have hm : ∀ {X Y X' Y' : Type} [Fintype X] [Fintype X'] [DecidableEq X] [DecidableEq Y]
      (A : Matrix X X' ℂ) (B : Matrix Y Y' ℂ) [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype Y],
      ((1 : Matrix X X ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix Y' Y' ℂ)) = (A ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix X' X' ℂ) ⊗ₖ B) := by
    intro X Y X' Y' _ _ _ _ A B _ _ _ _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [letterReadout, hk, submatrix_mul_submatrix_equiv _ e.symm _ _ rfl]
  have hR : adjLeft (Y := strType q realString) Fs sort η *
      (strConcatTo (shoreKindCharts M) sort [false, true, false] [true] realString rfl *
        ((strConcatTo (shoreKindCharts M) sort [false] [true, false] [false, true, false] rfl *
            ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmath M d sort pc l)) ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))).submatrix id e.symm =
      (adjLeft (Y := strType q realString) Fs sort η *
      (strConcatTo (shoreKindCharts M) sort [false, true, false] [true] realString rfl *
        ((strConcatTo (shoreKindCharts M) sort [false] [true, false] [false, true, false] rfl *
            ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmath M d sort pc l)) ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)))).submatrix id e.symm :=
    mul_submatrix_id _ _ _
  rw [hR]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, hm,
    ← Matrix.mul_assoc, strConcatTo_adjLeft, Matrix.mul_assoc,
    show (adjLeft (Y := strType q [false, true, false]) Fs sort η *
        (strConcatTo (shoreKindCharts M) sort [false] [true, false] [false, true, false] rfl *
          ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmath M d sort pc l))) ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) =
      (adjLeft (Y := strType q [false, true, false]) Fs sort η ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
      ((strConcatTo (shoreKindCharts M) sort [false] [true, false] [false, true, false] rfl *
          ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmath M d sort pc l)) ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, strConcatTo_adjLeft, Matrix.mul_assoc]

/-- **The readout of a letter carries the right action on `M`**: `J (1 ⊗ 1 ⊗ r_M(η)) = r(η) J`. -/
theorem letterReadout_adjRight (l : FineLetter) (η : G → ℂ) :
    letterReadout M d sort pc l * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η)) =
    adjRight Fs sort ((Ks).strCarrier realString) η * letterReadout M d sort pc l := by
  set e := Equiv.prodAssoc (G × strType q [false]) (fineWire d l.1) (G × strType q [true]) with he
  have hk : ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η)) =
      ((1 : Matrix ((G × strType q [false]) × fineWire d l.1) ((G × strType q [false]) × fineWire d l.1) ℂ) ⊗ₖ
        adjRight Fs sort ((Ks).strCarrier [true]) η).submatrix e.symm e.symm := by
    rw [kron_kron_assoc', Matrix.one_kronecker_one]
  rw [letterReadout, hk, submatrix_mul_submatrix_equiv _ e.symm _ _ rfl]
  rw [mul_submatrix_id]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    show (strConcatTo (shoreKindCharts M) sort [false] [true, false] [false, true, false] rfl *
          ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmath M d sort pc l)) ⊗ₖ
        adjRight Fs sort ((Ks).strCarrier [true]) η =
      ((1 : Matrix (G × strType q [false, true, false]) (G × strType q [false, true, false]) ℂ) ⊗ₖ
        adjRight Fs sort ((Ks).strCarrier [true]) η) *
      ((strConcatTo (shoreKindCharts M) sort [false] [true, false] [false, true, false] rfl *
          ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmath M d sort pc l)) ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    ← Matrix.mul_assoc, strConcatTo_adjRight, Matrix.mul_assoc]

/-- **The relabelled readout carries the left action on `H`.** -/
theorem letterReadoutAt_adjLeft {Xo : Type} [Fintype Xo] [DecidableEq Xo] (l : FineLetter) (e : Xo ≃ fineWire d l.1)
    (η : G → ℂ) :
    letterReadoutAt M d sort pc l e * (adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ
      (1 : Matrix (Xo × (G × strType q [true])) (Xo × (G × strType q [true])) ℂ)) =
    adjLeft (Y := strType q realString) Fs sort η * letterReadoutAt M d sort pc l e := by
  rw [letterReadoutAt, submatrix_mul_submatrix_equiv _ (letterIdx M d sort l e)
      (adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ
        (1 : Matrix (fineWire d l.1 × (G × strType q [true])) (fineWire d l.1 × (G × strType q [true])) ℂ)) _ (by
      ext ⟨h, x, m⟩ ⟨h', x', m'⟩
      simp [letterIdx, Matrix.one_apply, e.injective.eq_iff]),
    letterReadout_adjLeft, mul_submatrix_id]

/-- **The relabelled readout carries the right action on `M`.** -/
theorem letterReadoutAt_adjRight {Xo : Type} [Fintype Xo] [DecidableEq Xo] (l : FineLetter) (e : Xo ≃ fineWire d l.1)
    (η : G → ℂ) :
    letterReadoutAt M d sort pc l e * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η)) =
    adjRight Fs sort ((Ks).strCarrier realString) η * letterReadoutAt M d sort pc l e := by
  rw [letterReadoutAt, submatrix_mul_submatrix_equiv _ (letterIdx M d sort l e)
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
        ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η)) _ (by
      ext ⟨h, x, m⟩ ⟨h', x', m'⟩
      simp [letterIdx, Matrix.one_apply, e.injective.eq_iff]),
    letterReadout_adjRight, mul_submatrix_id]

variable {M sort pc}

/-- **The encoding `B = (ψ ⊗ 1)(1 ⊗ Ω)` carries the left action of the lift to that on `H`.** -/
theorem liftEncodingR_adjLeft {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (η : G → ℂ) :
    liftEncodingR Y * Y.Λ.bim.l η =
      (adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ
        (1 : Matrix (Xo × (G × strType q [true])) (Xo × (G × strType q [true])) ℂ)) * liftEncodingR Y := by
  have hψ : Y.Λ.ψ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      (adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ := Y.Λ.ψ_left η
  have hR : ∀ (a : (G × strType q [false]) × (Xo × (G × strType q [true]))) (x : Y.Λ.L),
      liftEncodingR Y a x = (Y.Λ.ψ * capSliceR (M := M) (pc := pc) (L := Y.Λ.L) a.2.2) (a.1, a.2.1) x := by
    rintro ⟨h, ξ, m⟩ x
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [liftEncodingR, capSliceR, Matrix.of_apply, mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hs : ∀ m : G × strType q [true], capSliceR (M := M) (pc := pc) (L := Y.Λ.L) m * Y.Λ.bim.l η =
      (Y.Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        capSliceR (M := M) (pc := pc) (L := Y.Λ.L) m := by
    intro m
    ext ⟨x₁, ⟨g₁, t₁⟩⟩ x
    simp only [capSliceR, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    ring
  have key : ∀ m : G × strType q [true], Y.Λ.ψ * capSliceR (M := M) (pc := pc) (L := Y.Λ.L) m * Y.Λ.bim.l η =
      (adjLeft (Y := strType q [false]) Fs sort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        (Y.Λ.ψ * capSliceR (M := M) (pc := pc) (L := Y.Λ.L) m) := by
    intro m
    rw [Matrix.mul_assoc, hs, ← Matrix.mul_assoc, hψ, Matrix.mul_assoc]
  ext ⟨h, ξ, m⟩ x
  have k := congrFun (congrFun (key m) (h, ξ)) x
  rw [Matrix.mul_apply, Matrix.mul_apply] at k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [hR]
  refine k.trans ?_
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **The adjoint of `φ` carries the right action of the lift to that on `M`**:
`φ^* (1 ⊗ r_L(η)) = (1 ⊗ r_M(η)) φ^*`. -/
theorem phi_adjoint_adjRight {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (η : G → ℂ) :
    (Y.Λ.φ)ᴴ * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) =
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η) * (Y.Λ.φ)ᴴ := by
  set φ := Y.Λ.φ with hφ
  set Pm := legMs (q := q) sort pc with hPm
  have hsrc : φᴴ * φ = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := Y.Λ.φ_source
  have hsi : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
  have hpi : φᴴ * (φ * φᴴ) = φᴴ := by
    have h1 : φ * (φᴴ * φ) = φ := by rw [hsrc]; exact mul_balance_of_gram _ _ hsrc hsi
    have h2 := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h2
    rw [← Matrix.mul_assoc]; exact h2
  have hcomm : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) * (φ * φᴴ) =
      (φ * φᴴ) * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) := by
    have hc1 : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) *
        (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) = (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
    have hc2 : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) *
        balanceWith sort (adjRight Fs sort ((Ks).strCarrier [true])) Y.Λ.bim.l =
        balanceWith sort (adjRight Fs sort ((Ks).strCarrier [true])) Y.Λ.bim.l *
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) := by
      rw [balanceWith, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one, Y.Λ.bim.comm]
    have hr : φ * φᴴ = (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        balanceWith sort (adjRight Fs sort ((Ks).strCarrier [true])) Y.Λ.bim.l := Y.Λ.φ_range
    rw [hr, ← Matrix.mul_assoc, hc1, Matrix.mul_assoc, hc2, ← Matrix.mul_assoc]
  have hPr : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η) =
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hPm, legMs, adjLeft_adjRight_comm]
  have hPφ : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * φᴴ = φᴴ := by
    rw [← hsrc, Matrix.mul_assoc, hpi]
  calc φᴴ * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η)
      = φᴴ * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) * φ * φᴴ := by
        conv_lhs => rw [← hpi]
        rw [Matrix.mul_assoc, ← hcomm]
        simp only [Matrix.mul_assoc]
    _ = φᴴ * φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η) * φᴴ := by
        have hR : φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η) =
            ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) * φ := Y.Λ.φ_right η
        rw [Matrix.mul_assoc φᴴ _ φ, ← hR]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hsrc, hPr, Matrix.mul_assoc, hPφ]

/-- **The encoding `A = (1 ⊗ φ^*)(Ω ⊗ 1)` carries the right action of the lift to that on `M`.** -/
theorem liftEncoding_adjRight {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (η : G → ℂ) :
    liftEncoding Y * Y.Λ.bim.r η =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η)) * liftEncoding Y := by
  have hφ := phi_adjoint_adjRight Y hP η
  have hR : ∀ (a : (G × strType q [false]) × (Xo × (G × strType q [true]))) (x : Y.Λ.L),
      liftEncoding Y a x = ((Y.Λ.φ)ᴴ * capSlice (M := M) (pc := pc) (L := Y.Λ.L) a.1) a.2 x := by
    intro a x
    simp only [liftEncoding, capSlice, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hs : ∀ h : G × strType q [false], capSlice (M := M) (pc := pc) (L := Y.Λ.L) h * Y.Λ.bim.r η =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) *
        capSlice (M := M) (pc := pc) (L := Y.Λ.L) h := by
    intro h
    ext ⟨m₁, x₁⟩ x
    simp only [capSlice, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have key : ∀ h : G × strType q [false], (Y.Λ.φ)ᴴ * capSlice (M := M) (pc := pc) (L := Y.Λ.L) h * Y.Λ.bim.r η =
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η) *
        ((Y.Λ.φ)ᴴ * capSlice (M := M) (pc := pc) (L := Y.Λ.L) h) := by
    intro h
    rw [Matrix.mul_assoc, hs, ← Matrix.mul_assoc, hφ, Matrix.mul_assoc]
  ext ⟨h, ξ, m⟩ x
  have k := congrFun (congrFun (key h) (ξ, m)) x
  rw [Matrix.mul_apply, Matrix.mul_apply] at k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [hR]
  refine k.trans ?_
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

variable (M sort pc)

/-- The relabelling `e` commutes with the action on the outer legs. -/
theorem letterIdx_kron {Xo : Type} [Fintype Xo] [DecidableEq Xo] (l : FineLetter) (e : Xo ≃ fineWire d l.1)
    (Wh : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)
    (Wm : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) :
    (Wh ⊗ₖ ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ Wm)).submatrix (letterIdx M d sort l e)
      (letterIdx M d sort l e) = Wh ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wm) := by
  ext ⟨h, x, m⟩ ⟨h', x', m'⟩
  simp [letterIdx, Matrix.one_apply, e.injective.eq_iff]

/-- **The realisation `ρ = J A` of the lift of a letter commutes with the left action**, given the Morita
clause (which makes `A = B`). -/
theorem letterReal_adjLeft {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (l : FineLetter) (e : Xo ≃ fineWire d l.1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc)
    (hmorita : ∀ l : Y.Λ.L → ℂ,
      (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ Y.Λ.φ) *
          ((Y.Λ.ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix
            (Equiv.prodAssoc (G × strType q [false]) Xo (G × strType q [true])).symm
            (Equiv.prodAssoc Y.Λ.L (G × strType q [false]) (G × strType q [true])).symm)) *ᵥ
        (fun p : Y.Λ.L × ((G × strType q [false]) × (G × strType q [true])) =>
          l p.1 * ((legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) p.2) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (Y.Λ.φ * Y.Λ.φᴴ)) *ᵥ
        (fun p : (G × strType q [false]) × ((G × strType q [true]) × Y.Λ.L) =>
          ((legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (p.1, p.2.1) * l p.2.2))
    (η : G → ℂ) :
    letterReadoutAt M d sort pc l e * liftEncoding Y * Y.Λ.bim.l η =
      adjLeft (Y := strType q realString) Fs sort η * (letterReadoutAt M d sort pc l e * liftEncoding Y) := by
  rw [← liftEncodingR_eq_liftEncoding Y hP hPh hmorita, Matrix.mul_assoc, liftEncodingR_adjLeft,
    ← Matrix.mul_assoc, letterReadoutAt_adjLeft, Matrix.mul_assoc]

/-- **The realisation `ρ = J A` of the lift of a letter commutes with the right action.** -/
theorem letterReal_adjRight {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (l : FineLetter) (e : Xo ≃ fineWire d l.1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (η : G → ℂ) :
    letterReadoutAt M d sort pc l e * liftEncoding Y * Y.Λ.bim.r η =
      adjRight Fs sort ((Ks).strCarrier realString) η * (letterReadoutAt M d sort pc l e * liftEncoding Y) := by
  rw [Matrix.mul_assoc, liftEncoding_adjRight Y hP, ← Matrix.mul_assoc, letterReadoutAt_adjRight,
    Matrix.mul_assoc]

/-- **Lemma 15.46, the realisation of a letter carries the lifted unit to the realised unit**: for the lift
`u` of the vector `𝟙` of the letter, `ρ u = 𝗎_c`. -/
theorem letterReal_unit {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (l : FineLetter) (e : Xo ≃ fineWire d l.1)
    (had : (core D.presentation).IsHadamard) (positive : 0 < q)
    (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hc : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc)
    (hQh : (legHs (shoreKindCharts M) sort pc)ᴴ = legHs (shoreKindCharts M) sort pc)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc)
    (hmorita : ∀ l : Y.Λ.L → ℂ,
      (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ Y.Λ.φ) *
          ((Y.Λ.ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix
            (Equiv.prodAssoc (G × strType q [false]) Xo (G × strType q [true])).symm
            (Equiv.prodAssoc Y.Λ.L (G × strType q [false]) (G × strType q [true])).symm)) *ᵥ
        (fun p : Y.Λ.L × ((G × strType q [false]) × (G × strType q [true])) =>
          l p.1 * ((legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) p.2) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (Y.Λ.φ * Y.Λ.φᴴ)) *ᵥ
        (fun p : (G × strType q [false]) × ((G × strType q [true]) × Y.Λ.L) =>
          ((legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (p.1, p.2.1) * l p.2.2))
    (u : Matrix Y.Λ.L G ℂ) (hu : IsLiftedVector Y (fun _ => 1) u) :
    letterReadoutAt M d sort pc l e * liftEncoding Y * u = realUnit Ks sort pc := by
  refine eq_of_adjLeft_ones sort _ _ (fun η => ?_) (fun η => realUnit_adjLeft Ks sort pc η) ?_
  · rw [Matrix.mul_assoc _ u, (hu.1 η).1, ← Matrix.mul_assoc, letterReal_adjLeft M d sort pc Y l e hP hPh hmorita,
      Matrix.mul_assoc]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, liftEncoding_liftedVector Y hP hPh _ u hu,
      ← letterReadout_unit M d sort pc had positive hp hc hQh hPh l, letterReadoutAt,
      Matrix.submatrix_mulVec_equiv, Function.comp_id]
    congr 1
    funext a
    simp [letterIdx]

end Shores

end SymPlGH.Paper.Section15Steps
