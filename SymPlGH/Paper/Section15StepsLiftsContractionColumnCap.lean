module

public import SymPlGH.Paper.Section15StepsLiftsContraction
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGluing
public import SymPlGH.Paper.Section15StepsLegCaps
public import SymPlGH.Paper.Section15StepsLiftsPlaces
public import SymPlGH.Paper.Section15StepsLiftsConcatAssoc
public import SymPlGH.Paper.Section15StepsLiftsHostCoords

/-!
# Section 15.11, Lemma 15.42 (8a) on the other side: the cap of the mirror leg at a junction

The lists are those of the coarse classes of rows (`listL k`) and the letters the mirror legs, `V_(R,1)` (`false`)
and `V_(R,-1)` (`true`). The cap `Vᵛ V → 𝟙` of the mirror leg is a map of carriers, so the list of the junction
of `β ∈ 𝒩 ⊗ Vᵛ` and `γ ∈ 𝒩 ⊗ V`, `⟨β, γ⟩ = (1 ⊗ cap) ε(β ⊗ γ)`, is carried by the right action of the list
algebra on `γ`; and the cap applied in the middle of `ε(ε(α ⊗ β) ⊗ ε(γ ⊗ δ))` multiplies `δ` from the left by
`⟨β, γ⟩`.

* `mirrorCap_hom`: the cap of the mirror leg is a map of carriers;
* `junctionCap`, `junctionCap_apply`, `junctionCap_adjRight`: the list of a junction;
* `strConcatTo_mulVec_apply`, `capJunction_mulVec_apply`: the entries of the concatenation and of the cap;
* `capJunction_concat`: **`cap ε(ε(α ⊗ β) ⊗ ε(γ ⊗ δ)) = ε(α ⊗ ⟨β, γ⟩ δ)`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M

/-- **The cap of the mirror leg is a map of carriers**: `Vᵛ V → 𝟙`, `e_x ⊗ e_y ↦ [x = y]`. -/
theorem mirrorCap_hom :
    Carrier.Hom ((KK).strCarrier [false, true]) ((KK).strCarrier []) (capFT q) := by
  show Carrier.Hom _ _ (legCapVec q)
  rw [legCapVec_eq]
  exact (Carrier.Hom.kron (Carrier.Hom.id M.Rv) (Carrier.hom_rightUnitor M.R1)).comp M.capR_hom

/-- The coordinates of a string of one letter. -/
def strOne (b : Bool) (x : Fin q) : strType q [b] := (x, ())

@[simp] theorem strOne_fst (b : Bool) (x : Fin q) : (strOne (q := q) b x).1 = x := rfl

/-- **The list of a junction** `⟨β, γ⟩ = (1 ⊗ cap) ε(β ⊗ γ)` of `β ∈ 𝒩 ⊗ Vᵛ` and `γ ∈ 𝒩 ⊗ V`. -/
def junctionCap (β : ListTupC M k × strType q [false] → ℂ) (γ : ListTupC M k × strType q [true] → ℂ) :
    ListTupC M k → ℂ :=
  fun h => (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ capFT q) *ᵥ
    (strConcat (KK) (listL k) [false] [true] *ᵥ Evaluation.Frames.tensorVec β γ)) (h, ())

theorem listRight_kron_unit_apply (φ : ListTupC M k → ℂ) (w : ListTupC M k × Unit → ℂ) (h : ListTupC M k) :
    ((listRight (OF) (listL k) φ ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ w) (h, ()) =
      (OF).frameProd (listL k) (fun a => w (a, ())) φ h := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
    mul_one, listRight, rightMulM, Matrix.of_apply, CodeFamily.frameProd, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [show (default : Unit) = () from rfl]; ring

theorem kron_legCap_mulVec_apply (W : ListTupC M k × strType q [false, true] → ℂ) (h : ListTupC M k)
    (u : strType q []) :
    (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ capFT q) *ᵥ W) (h, u) =
      ∑ x : Fin q, W (h, (x, (x, u))) := by
  change ∑ w : ListTupC M k × (Fin q × (Fin q × Unit)),
    ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ legCapVec q) (h, u) w * W w = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single h]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Finset.univ_unique, Finset.sum_singleton]
      have hu : (default : Unit) = u := Subsingleton.elim _ _
      rw [hu]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
      change (if x = x then (1 : ℂ) else 0) * W (h, (x, (x, u))) = W (h, (x, (x, u)))
      simp
    · intro y _ hy
      refine Finset.sum_eq_zero fun v _ => ?_
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
      change (if x = y then (1 : ℂ) else 0) * W (h, (x, (y, v))) = 0
      simp [Ne.symm hy]
    · simp
  · intro h' _ hh
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hh]
  · simp

/-- **The list of a junction, in entries**: `⟨β, γ⟩ = ∑_x (β · γ(·, x))(·, x)`. -/
theorem junctionCap_apply (β : ListTupC M k × strType q [false] → ℂ) (γ : ListTupC M k × strType q [true] → ℂ)
    (h : ListTupC M k) :
    junctionCap M k β γ h =
      ∑ x : Fin q, (adjRight (OF) (listL k) ((KK).strCarrier [false]) (fun a => γ (a, strOne true x)) *ᵥ β)
        (h, strOne false x) := by
  simp only [junctionCap]
  refine (kron_legCap_mulVec_apply M k _ h ()).trans (Finset.sum_congr rfl fun x _ => ?_)
  exact strConcat_mulVec_tensorVec_applyColumn M k [false] [true] β γ h (x, (x, ()))

/-- **The list of a junction is carried by the right action on the second letter**:
`⟨β, γ · φ⟩ = ⟨β, γ⟩ φ`, the cap being a map of carriers. -/
theorem junctionCap_adjRight (β : ListTupC M k × strType q [false] → ℂ) (γ : ListTupC M k × strType q [true] → ℂ)
    (φ : ListTupC M k → ℂ) :
    junctionCap M k β (adjRight (OF) (listL k) ((KK).strCarrier [true]) φ *ᵥ γ) =
      (OF).frameProd (listL k) (junctionCap M k β γ) φ := by
  funext h
  have h1 := strConcat_adjRight (K := KK) (sort := listL k) [false] [true] φ
  have h2 := adjRight_carrierHom (listL k) ((KK).strCarrier [false, true]) ((KK).strCarrier []) (capFT q)
    (mirrorCap_hom M) φ
  have e : (strConcat (KK) (listL k) [false] [true] * ((1 : Matrix (ListTupC M k × strType q [false])
      (ListTupC M k × strType q [false]) ℂ) ⊗ₖ adjRight (OF) (listL k) ((KK).strCarrier [true]) φ)) *ᵥ
        Evaluation.Frames.tensorVec β γ =
      (adjRight (OF) (listL k) ((KK).strCarrier ([false] ++ [true])) φ * strConcat (KK) (listL k) [false] [true]) *ᵥ
        Evaluation.Frames.tensorVec β γ := by rw [h1]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec] at e
  have key : ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ capFT q) *ᵥ
      (strConcat (KK) (listL k) [false] [true] *ᵥ Evaluation.Frames.tensorVec β
        (adjRight (OF) (listL k) ((KK).strCarrier [true]) φ *ᵥ γ)) =
      adjRight (OF) (listL k) (CodeFamily.Carrier.unitC (OF)) φ *ᵥ
        (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ capFT q) *ᵥ
          (strConcat (KK) (listL k) [false] [true] *ᵥ Evaluation.Frames.tensorVec β γ)) := by
    calc _ = (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ capFT q) *
            adjRight (OF) (listL k) ((KK).strCarrier [false, true]) φ) *ᵥ
            (strConcat (KK) (listL k) [false] [true] *ᵥ Evaluation.Frames.tensorVec β γ) := by
          rw [← Matrix.mulVec_mulVec]; exact congrArg _ e
      _ = (adjRight (OF) (listL k) ((KK).strCarrier []) φ *
            ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ capFT q)) *ᵥ
            (strConcat (KK) (listL k) [false] [true] *ᵥ Evaluation.Frames.tensorVec β γ) := by rw [h2]
      _ = _ := by rw [← Matrix.mulVec_mulVec]; rfl
  simp only [junctionCap]
  rw [key, adjRight_unitC]
  exact listRight_kron_unit_apply M k φ _ h

theorem kron_one_mulVec_apply' {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A : Matrix X X ℂ) (v : X × Y → ℂ) (x : X) (y : Y) :
    ((A ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ v) (x, y) = (A *ᵥ fun a => v (a, y)) x := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem adjLeft_mulVec_apply' {Y : Type} [Fintype Y] [DecidableEq Y] (η : ListTupC M k → ℂ)
    (v : ListTupC M k × Y → ℂ) (h : ListTupC M k) (y : Y) :
    (adjLeft (OF) (listL k) η *ᵥ v) (h, y) = (OF).frameProd (listL k) η (fun a => v (a, y)) h := by
  rw [kron_one_mulVec_apply']
  simp only [Matrix.mulVec, dotProduct, listLeft, leftMulM, Matrix.of_apply, CodeFamily.frameProd,
    Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **The entries of the concatenation onto a string `U = S S'`**. -/
theorem strConcatTo_mulVec_apply (S S' U : List Bool) (hU : S ++ S' = U) (a : ListTupC M k × strType q S → ℂ)
    (c : ListTupC M k × strType q S' → ℂ) (g : ListTupC M k) (y : strType q U) :
    (strConcatTo (KK) (listL k) S S' U hU *ᵥ Evaluation.Frames.tensorVec a c) (g, y) =
      (adjRight (OF) (listL k) ((KK).strCarrier S)
          (fun h => c (h, (strAppendEquiv S S' (Equiv.cast (congrArg (strType q) hU.symm) y)).2)) *ᵥ a)
        (g, (strAppendEquiv S S' (Equiv.cast (congrArg (strType q) hU.symm) y)).1) := by
  subst hU
  exact strConcat_mulVec_tensorVec_applyColumn M k S S' a c g y

theorem capJunction_entry (S S' : List Bool) (g g' : ListTupC M k) (y : strType q (S ++ S'))
    (w : strType q S × (Fin q × (Fin q × strType q S'))) :
    capJunction M (listL k) S S' (S ++ S') rfl (g, y) (g', (strAppendEquiv S (false :: true :: S')).symm w) =
      if g = g' ∧ (strAppendEquiv S S' y).1 = w.1 ∧ w.2.1 = w.2.2.1 ∧ (strAppendEquiv S S' y).2 = w.2.2.2
      then 1 else 0 := by
  have hw := Equiv.apply_symm_apply (strAppendEquiv S (false :: true :: S')) w
  generalize (strAppendEquiv S (false :: true :: S')).symm w = w' at hw ⊢
  subst hw
  rfl

/-- **The entries of the cap at the junction**: the sum over the two middle letters set equal. -/
theorem capJunction_mulVec_apply (S S' : List Bool)
    (Z : ListTupC M k × strType q (S ++ (false :: true :: S')) → ℂ) (g : ListTupC M k) (y : strType q (S ++ S')) :
    (capJunction M (listL k) S S' (S ++ S') rfl *ᵥ Z) (g, y) =
      ∑ x : Fin q, Z (g, (strAppendEquiv S (false :: true :: S')).symm
        ((strAppendEquiv S S' y).1, (x, (x, (strAppendEquiv S S' y).2)))) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single g]
  · rw [← (strAppendEquiv S (false :: true :: S')).symm.sum_comp]
    rw [Finset.sum_congr rfl fun w _ => congrArg (fun c => c * Z (g, (strAppendEquiv S (false :: true :: S')).symm w))
      (capJunction_entry M k S S' g g y w)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (strAppendEquiv S S' y).1]
    · change ∑ w : Fin q × (Fin q × strType q S'), _ = _
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x, Finset.sum_eq_single (strAppendEquiv S S' y).2]
      · simp only [true_and, and_self, if_true, one_mul]
        rfl
      · intro t _ ht
        simp [Ne.symm ht]
      · simp
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun t _ => ?_
        simp [Ne.symm hx']
      · simp
    · intro s _ hs
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [Ne.symm hs]
    · simp
  · intro g' _ hg
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [capJunction, Ne.symm hg]
  · simp

theorem appendCap_cast_apply (S S' : List Bool) (z₁ : strType q S) (x : Fin q) (z₂ : strType q S') :
    strAppendEquiv (S ++ [false]) (true :: S') (Equiv.cast (congrArg (strType q) (append_cap_junction S S').symm)
        ((strAppendEquiv S (false :: true :: S')).symm (z₁, (x, (x, z₂))))) =
      ((strAppendEquiv S [false]).symm (z₁, (x, ())), (x, z₂)) := by
  have h := strAppendEquiv_assocCast S [false] (true :: S') ((strAppendEquiv S (false :: true :: S')).symm (z₁, (x, (x, z₂))))
  refine h.trans ?_
  change ((strAppendEquiv S [false]).symm
      (((strAppendEquiv S (false :: true :: S')) ((strAppendEquiv S (false :: true :: S')).symm (z₁, (x, (x, z₂))))).1,
        ((strAppendEquiv [false] (true :: S'))
          ((strAppendEquiv S (false :: true :: S')) ((strAppendEquiv S (false :: true :: S')).symm
            (z₁, (x, (x, z₂))))).2).1),
      ((strAppendEquiv [false] (true :: S'))
        ((strAppendEquiv S (false :: true :: S')) ((strAppendEquiv S (false :: true :: S')).symm
          (z₁, (x, (x, z₂))))).2).2) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- **The cap at the junction of two concatenations** (the heart of (8a)):
`cap ε(ε(α ⊗ β) ⊗ ε(γ ⊗ δ)) = ε(α ⊗ ⟨β, γ⟩ δ)` for `β ∈ 𝒩 ⊗ Vᵛ` and `γ ∈ 𝒩 ⊗ V`. -/
theorem capJunction_concat (S S' : List Bool) (α : ListTupC M k × strType q S → ℂ)
    (β : ListTupC M k × strType q [false] → ℂ) (γ : ListTupC M k × strType q [true] → ℂ)
    (δ : ListTupC M k × strType q S' → ℂ) :
    capJunction M (listL k) S S' (S ++ S') rfl *ᵥ
        (strConcatTo (KK) (listL k) (S ++ [false]) (true :: S') (S ++ (false :: true :: S'))
            (append_cap_junction S S') *ᵥ
          Evaluation.Frames.tensorVec (strConcat (KK) (listL k) S [false] *ᵥ Evaluation.Frames.tensorVec α β)
            (strConcat (KK) (listL k) [true] S' *ᵥ Evaluation.Frames.tensorVec γ δ)) =
      strConcat (KK) (listL k) S S' *ᵥ Evaluation.Frames.tensorVec α (adjLeft (OF) (listL k) (junctionCap M k β γ) *ᵥ δ) := by
  funext ⟨g, y⟩
  set z₁ := (strAppendEquiv S S' y).1
  set z₂ := (strAppendEquiv S S' y).2
  set δ₂ : ListTupC M k → ℂ := fun a => δ (a, z₂) with hδ₂
  rw [capJunction_mulVec_apply, strConcat_mulVec_tensorVec_applyColumn]
  have hx : ∀ x : Fin q, (strConcatTo (KK) (listL k) (S ++ [false]) (true :: S') (S ++ (false :: true :: S'))
        (append_cap_junction S S') *ᵥ
          Evaluation.Frames.tensorVec (strConcat (KK) (listL k) S [false] *ᵥ Evaluation.Frames.tensorVec α β)
            (strConcat (KK) (listL k) [true] S' *ᵥ Evaluation.Frames.tensorVec γ δ))
        (g, (strAppendEquiv S (false :: true :: S')).symm (z₁, (x, (x, z₂)))) =
      (adjRight (OF) (listL k) ((KK).strCarrier S)
        (fun h => (adjRight (OF) (listL k) ((KK).strCarrier [false])
          (fun a => (adjRight (OF) (listL k) ((KK).strCarrier [true]) δ₂ *ᵥ γ) (a, strOne true x)) *ᵥ β)
            (h, strOne false x)) *ᵥ α)
        (g, z₁) := by
    intro x
    rw [strConcatTo_mulVec_apply, appendCap_cast_apply]
    have e1 : (fun h => (strConcat (KK) (listL k) [true] S' *ᵥ Evaluation.Frames.tensorVec γ δ) (h, (x, z₂))) =
        fun a => (adjRight (OF) (listL k) ((KK).strCarrier [true]) δ₂ *ᵥ γ) (a, strOne true x) := by
      funext h
      exact strConcat_mulVec_tensorVec_applyColumn M k [true] S' γ δ h (x, z₂)
    rw [e1]
    set η : ListTupC M k → ℂ := fun a => (adjRight (OF) (listL k) ((KK).strCarrier [true]) δ₂ *ᵥ γ) (a, strOne true x)
    have h1 := strConcat_adjRight (K := KK) (sort := listL k) S [false] η
    have e2 : adjRight (OF) (listL k) ((KK).strCarrier (S ++ [false])) η *ᵥ
        (strConcat (KK) (listL k) S [false] *ᵥ Evaluation.Frames.tensorVec α β) =
        strConcat (KK) (listL k) S [false] *ᵥ Evaluation.Frames.tensorVec α
          (adjRight (OF) (listL k) ((KK).strCarrier [false]) η *ᵥ β) := by
      rw [Matrix.mulVec_mulVec, ← h1, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec]
    rw [e2, strConcat_mulVec_tensorVec_applyColumn, Equiv.apply_symm_apply]
    rfl
  rw [Finset.sum_congr rfl fun x _ => hx x, ← Finset.sum_apply, ← Matrix.sum_mulVec, ← adjRight_finsum]
  congr 3
  funext h
  rw [Finset.sum_apply, ← junctionCap_apply, junctionCap_adjRight, adjLeft_mulVec_apply']

end SymPlGH.Paper.Section15Steps.Corner
