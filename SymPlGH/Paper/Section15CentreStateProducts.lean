module

public import SymPlGH.Paper.Section15CentreStateMaps
public import SymPlGH.Paper.Section15RefinedLoopFrames

@[expose] public section

attribute [local simp] Function.swap

/-!
# Products of column states (Lemma 15.17(b), step 15.p.4)

The product of two states `x`, `y` of a word through a map `g` of the doubled word, `λ⁻¹ (x ⊗ y) g`, has the value
`g (E^* (x̂ ⊗ ŷ))` at the unit (`state_product_value`). For column states of the balanced product of the two strand
letters at the corner, and a map `g` of the doubled host that is, through the comparisons with the opened host and
with the opened tensor of two opened hosts, a map `R` from the opened tensor to the opened host, the product of the
column states of `s` and `t` is the column state of `s''` whenever `R` sends the compressed multiplication map of the
two compressed columns to the compression of `s''` (`FineCentreWire.columnState_product`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

section Generic

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {ℓ : Type} {Aw : ℓ → BimCat F}

/-- **The value of a product of two states**: `λ⁻¹ (x ⊗ y) g` takes the unit to `g (E^* (x̂ ⊗ ŷ))`. -/
theorem state_product_value {Z Z' : BalObj Aw} (x y : 𝟙_ (BalObj Aw) ⟶ Z) (g : Z ⊗ Z ⟶ Z') :
    mat (BalObj.hom ((λ_ (𝟙_ (BalObj Aw))).inv ≫ (x ⊗ₘ y) ≫ g)) * refOne F =
      mat (BalObj.hom g) * ((Eb Z.bo Z.bo)ᴴ * Matrix.of (fun i (_ : Unit) =>
        ((mat (BalObj.hom x) * refOne F) ⊗ₖ (mat (BalObj.hom y) * refOne F)) i ((), ()))) := by
  have ekr : mat (BalObj.hom (x ⊗ₘ y)) = mat (BalObj.hom x ⊗ₘ BalObj.hom y) := rfl
  have hcol : refOne F = mat (BalObj.hom (λ_ (𝟙_ (BalObj Aw))).hom) *
      (mat (BalObj.hom (λ_ (𝟙_ (BalObj Aw))).inv) * refOne F) := by
    rw [← Matrix.mul_assoc, ← bal_mat_comp, Iso.inv_hom_id]
    exact (Matrix.one_mul _).symm
  have key : mat (BalObj.hom ((λ_ (𝟙_ (BalObj Aw))).inv ≫ (x ⊗ₘ y) ≫ g)) *
      Matrix.of (fun i (_ : Unit × Unit) => refOne F i ()) =
      mat (BalObj.hom g) * ((Eb Z.bo Z.bo)ᴴ * ((mat (BalObj.hom x) * refOne F) ⊗ₖ (mat (BalObj.hom y) * refOne F))) := by
    rw [bal_mat_comp, bal_mat_comp, Matrix.mul_assoc, Matrix.mul_assoc, leftUnitor_inv_refOne, ekr,
      ← Matrix.mul_assoc (mat (BalObj.hom x ⊗ₘ BalObj.hom y)),
      show Eb (unitObj F) (unitObj F) = Eb (𝟙_ (BalObj Aw)).bo (𝟙_ (BalObj Aw)).bo from rfl,
      ← Eb_adj_kron (BalObj.hom x) (BalObj.hom y), Matrix.mul_assoc, mul_kronecker_mul]
  ext i u
  have := congrFun (congrFun key i) ((), ())
  simpa [Matrix.mul_apply, Matrix.of_apply, refOne] using this

end Generic

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d}

namespace FineCentreWire

variable {W : FineCentreWire c} {r' : ℕ} {V' : Matrix (Fin W.refDim) (Fin r') ℂ}
  {hV' : CornerData (regularAlg W.refMul W.centreChain.laws) V'}
  {hp' : V' * V'ᴴ ∈ regularAlg W.refMul W.centreChain.laws}
  {hpass : ∀ p : Bool, PassesCarrier W.refMul W.refUnit
    (numberedPass W.refNumbering (W.centreRef.c (some p))) (V' * V'ᴴ)}

/-- The doubled host word of the balanced product of the two strand letters at the corner. -/
abbrev hostWord (W : FineCentreWire c) {r' : ℕ} {V' : Matrix (Fin W.refDim) (Fin r') ℂ}
    (hV' : CornerData (regularAlg W.refMul W.centreChain.laws) V')
    (hp' : V' * V'ᴴ ∈ regularAlg W.refMul W.centreChain.laws)
    (hpass : ∀ p : Bool, PassesCarrier W.refMul W.refUnit
      (numberedPass W.refNumbering (W.centreRef.c (some p))) (V' * V'ᴴ)) :
    BalObj (openedLetters (W.centreLetters hV' hp' hpass)) :=
  letterObj (openedLetters (W.centreLetters hV' hp' hpass)) true ⊗
    letterObj (openedLetters (W.centreLetters hV' hp' hpass)) false

/-- The value at the unit of a column state, as a column. -/
theorem columnState_refOne {s : Matrix (Fin W.refDim × (hostOpened W hV' hp' hpass).Y) Unit ℂ}
    (hs : ∀ T ∈ regularAlg W.refMul W.centreChain.laws,
      openedRight W.refMul W.refUnit (hostOpened W hV' hp' hpass).c T * s =
        (T ⊗ₖ (1 : Matrix (hostOpened W hV' hp' hpass).Y (hostOpened W hV' hp' hpass).Y ℂ)) * s) :
    mat (BalObj.hom (columnState hs)) * refOne (cornerRefFrobenius hV') =
      mat (hostIso W hV' hp' hpass).inv * cornerColumn s := by
  have h := columnState_unitVec hs
  ext i u
  have := congrFun h i
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, refOne, BimCat.unitVec] using this

/-- **The product of two column states through a map of the doubled host read through the opened hosts** is the
column state of `s''` when the map sends the compressed multiplication map of the two compressed columns to the
compression of `s''`. -/
theorem columnState_product {s t s'' : Matrix (Fin W.refDim × (hostOpened W hV' hp' hpass).Y) Unit ℂ}
    (hs : ∀ T ∈ regularAlg W.refMul W.centreChain.laws,
      openedRight W.refMul W.refUnit (hostOpened W hV' hp' hpass).c T * s =
        (T ⊗ₖ (1 : Matrix (hostOpened W hV' hp' hpass).Y (hostOpened W hV' hp' hpass).Y ℂ)) * s)
    (ht : ∀ T ∈ regularAlg W.refMul W.centreChain.laws,
      openedRight W.refMul W.refUnit (hostOpened W hV' hp' hpass).c T * t =
        (T ⊗ₖ (1 : Matrix (hostOpened W hV' hp' hpass).Y (hostOpened W hV' hp' hpass).Y ℂ)) * t)
    (hs'' : ∀ T ∈ regularAlg W.refMul W.centreChain.laws,
      openedRight W.refMul W.refUnit (hostOpened W hV' hp' hpass).c T * s'' =
        (T ⊗ₖ (1 : Matrix (hostOpened W hV' hp' hpass).Y (hostOpened W hV' hp' hpass).Y ℂ)) * s'')
    (g : hostWord W hV' hp' hpass ⊗ hostWord W hV' hp' hpass ⟶ hostWord W hV' hp' hpass)
    (Rm : (succTensor (hostOpened W hV' hp' hpass) (hostOpened W hV' hp' hpass)).letter ⟶
      (hostOpened W hV' hp' hpass).letter)
    (hg : BalObj.hom g = ((hostIso W hV' hp' hpass).hom ⊗ₘ (hostIso W hV' hp' hpass).hom) ≫
      (succTensorIso (hostOpened W hV' hp' hpass) (hostOpened W hV' hp' hpass)).hom ≫ Rm ≫
        (hostIso W hV' hp' hpass).inv)
    (hR : mat Rm * (show Matrix (succTensor (hostOpened W hV' hp' hpass) (hostOpened W hV' hp' hpass)).letter.bim.ι
      Unit ℂ from OpenedCarrierData.tensorMap (hostOpened W hV' hp' hpass) (hostOpened W hV' hp' hpass) *
      Matrix.of (fun (i : (Fin r' × (hostOpened W hV' hp' hpass).Y) × (Fin r' × (hostOpened W hV' hp' hpass).Y))
        (_ : Unit) => (cornerColumn s ⊗ₖ cornerColumn t) i ((), ())) ) = cornerColumn s'') :
    (λ_ (𝟙_ (BalObj (openedLetters (W.centreLetters hV' hp' hpass))))).inv ≫
      (columnState hs ⊗ₘ columnState ht) ≫ g = columnState hs'' := by
  have hT : (show Matrix (succTensor (hostOpened W hV' hp' hpass) (hostOpened W hV' hp' hpass)).letter.bim.ι
        ((hostOpened W hV' hp' hpass).letter.bim.ι × (hostOpened W hV' hp' hpass).letter.bim.ι) ℂ from
        OpenedCarrierData.tensorMap (hostOpened W hV' hp' hpass) (hostOpened W hV' hp' hpass)) *
      (Eb (hostOpened W hV' hp' hpass).letter (hostOpened W hV' hp' hpass).letter *
        (Eb (hostOpened W hV' hp' hpass).letter (hostOpened W hV' hp' hpass).letter)ᴴ) =
      OpenedCarrierData.tensorMap (hostOpened W hV' hp' hpass) (hostOpened W hV' hp' hpass) := by
    rw [Eb_range]
    exact (hostOpened W hV' hp' hpass).letter.bim.mul_balancing_of_balanced
      (hostOpened W hV' hp' hpass).letter.bim (cornerRefFrobenius hV').toSeparability _
      (fun a => by
        rw [OpenedCarrierData.letter_right, OpenedCarrierData.letter_left, unop_op]
        exact OpenedCarrierData.tensorMap_balanced _ _ (Supported.pre a).2)
  have hφ : mat (hostIso W hV' hp' hpass).hom * mat (hostIso W hV' hp' hpass).inv = 1 := by
    rw [← BimCat.mat_comp, Iso.inv_hom_id, BimCat.mat_id]
  have hcol : ∀ M M' : Matrix (hostWord W hV' hp' hpass).bo.bim.ι (Fin (cornerRefFrobenius hV').k) ℂ,
      M * refOne (cornerRefFrobenius hV') = M' * refOne (cornerRefFrobenius hV') →
        M *ᵥ BimCat.unitVec (cornerRefFrobenius hV') = M' *ᵥ BimCat.unitVec (cornerRefFrobenius hV') := by
    intro M M' h
    funext i
    have := congrFun (congrFun h i) ()
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, refOne, BimCat.unitVec] using this
  have hkr : ∀ (A B : Matrix (hostOpened W hV' hp' hpass).letter.bim.ι (hostWord W hV' hp' hpass).bo.bim.ι ℂ)
      (u w : Matrix (hostWord W hV' hp' hpass).bo.bim.ι Unit ℂ),
      (A ⊗ₖ B) * Matrix.of (fun i (_ : Unit) => (u ⊗ₖ w) i ((), ())) =
        Matrix.of (fun i (_ : Unit) => ((A * u) ⊗ₖ (B * w)) i ((), ())) := by
    intro A B u w
    ext ⟨i, j⟩ x
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  apply BimCat.state_ext_unitVec
  apply hcol
  rw [state_product_value, columnState_refOne, columnState_refOne, columnState_refOne, hg, BimCat.mat_comp,
    BimCat.mat_comp, BimCat.mat_comp]
  have e1 : mat ((hostIso W hV' hp' hpass).hom ⊗ₘ (hostIso W hV' hp' hpass).hom) *
      (Eb (hostWord W hV' hp' hpass).bo (hostWord W hV' hp' hpass).bo)ᴴ =
      (Eb (hostOpened W hV' hp' hpass).letter (hostOpened W hV' hp' hpass).letter)ᴴ *
        (mat (hostIso W hV' hp' hpass).hom ⊗ₖ mat (hostIso W hV' hp' hpass).hom) :=
    (Eb_adj_kron (hostIso W hV' hp' hpass).hom (hostIso W hV' hp' hpass).hom).symm
  calc mat (hostIso W hV' hp' hpass).inv * mat Rm *
        mat (succTensorIso (hostOpened W hV' hp' hpass) (hostOpened W hV' hp' hpass)).hom *
        mat ((hostIso W hV' hp' hpass).hom ⊗ₘ (hostIso W hV' hp' hpass).hom) *
        ((Eb (hostWord W hV' hp' hpass).bo (hostWord W hV' hp' hpass).bo)ᴴ *
          Matrix.of (fun i (_ : Unit) => ((mat (hostIso W hV' hp' hpass).inv * cornerColumn s) ⊗ₖ
            (mat (hostIso W hV' hp' hpass).inv * cornerColumn t)) i ((), ())))
      = mat (hostIso W hV' hp' hpass).inv * mat Rm *
        (mat (succTensorIso (hostOpened W hV' hp' hpass) (hostOpened W hV' hp' hpass)).hom *
          (Eb (hostOpened W hV' hp' hpass).letter (hostOpened W hV' hp' hpass).letter)ᴴ) *
        ((mat (hostIso W hV' hp' hpass).hom ⊗ₖ mat (hostIso W hV' hp' hpass).hom) *
          Matrix.of (fun i (_ : Unit) => ((mat (hostIso W hV' hp' hpass).inv * cornerColumn s) ⊗ₖ
            (mat (hostIso W hV' hp' hpass).inv * cornerColumn t)) i ((), ()))) := by
        rw [Matrix.mul_assoc _ (mat ((hostIso W hV' hp' hpass).hom ⊗ₘ (hostIso W hV' hp' hpass).hom)),
          ← Matrix.mul_assoc (mat ((hostIso W hV' hp' hpass).hom ⊗ₘ (hostIso W hV' hp' hpass).hom)), e1]
        simp only [Matrix.mul_assoc]
    _ = mat (hostIso W hV' hp' hpass).inv * cornerColumn s'' := by
        erw [hkr (mat (hostIso W hV' hp' hpass).hom) (mat (hostIso W hV' hp' hpass).hom)
          (mat (hostIso W hV' hp' hpass).inv * cornerColumn s) (mat (hostIso W hV' hp' hpass).inv * cornerColumn t)]
        rw [← Matrix.mul_assoc (mat (hostIso W hV' hp' hpass).hom), hφ, Matrix.one_mul,
          ← Matrix.mul_assoc (mat (hostIso W hV' hp' hpass).hom), hφ, Matrix.one_mul, ← hR]
        have hψ : mat (succTensorIso (hostOpened W hV' hp' hpass) (hostOpened W hV' hp' hpass)).hom *
            (Eb (hostOpened W hV' hp' hpass).letter (hostOpened W hV' hp' hpass).letter)ᴴ =
            OpenedCarrierData.tensorMap (hostOpened W hV' hp' hpass) (hostOpened W hV' hp' hpass) := by
          exact (Matrix.mul_assoc _ _ _).trans hT
        rw [hψ]
        exact (Matrix.mul_assoc _ _ _).trans (Matrix.mul_assoc _ _ _)

end FineCentreWire

end SymPlGH.Paper.Section15
