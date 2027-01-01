module

public import SymPlGH.Paper.Section15StepsLiftsHostCoords
public import SymPlGH.Paper.Section15StepsLiftsHostSupply
public import SymPlGH.Paper.Section15StepsLiftsPadProductSplit
public import SymPlGH.Paper.Section15StepsLiftsMoritaMaps

/-!
# Section 15.11, Lemma 15.43 (8b): the junction of two padded strings on the paddings

The junction `ev_{T,T'} = ε_{V T, T' Vᵛ} : T⁺ ⊗ T'⁺ → (T T')⁺` (the two padded strings concatenated, the cap of
the leg on the two letters `Vᵛ V` in the middle) is, on the paddings `C_T : M ⊗ (𝒩 ⊗ T) ⊗ H → T⁺`, the padding of
the string `T T'` after the cap of the leg in the middle: on product vectors,
`ev_{T,T'} (C_T (a ⊗ u ⊗ b) ⊗ C_{T'} (c ⊗ u' ⊗ d)) = C_{T T'} (a ⊗ ε_{T,T'} (u ⊗ ev(b ⊗ c) u') ⊗ d)`
(`junction_padConc_mulVec`).

* `capJunction_self`: the cap of the middle letters is a map of the second string.
* `capJunction_concat_mulVec`: the cap of the middle letters after a concatenation.
* `padConc_mulVec`: the padding on product vectors.
* `capFront_concat_mulVec`: the cap of the first two letters of `Vᵛ T'⁺`, after the concatenation.
* `junction_padConc_mulVec`: the junction on the paddings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Ks" => shoreKindCharts M

/-- **The cap of the middle letters is a map of the second string**: on `S Vᵛ V S'`, onto `S S'`. -/
theorem capJunction_self (S S' : List Bool) :
    capJunction M sort S S' (S ++ S') rfl =
      (1 : Matrix Gs Gs ℂ) ⊗ₖ appendRightMap S (appendLeftMap S' (capFT q)) := by
  ext ⟨g, z⟩ ⟨g', y⟩
  simp only [capJunction, appendRightMap, appendLeftMap, capFT, legCapVec, capLetters, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply, Equiv.refl_apply, cast_eq]
  have e1 : strAppendEquiv S ([] ++ S') z = strAppendEquiv S S' z := rfl
  have e2 : strAppendEquiv S ([false, true] ++ S') y = strAppendEquiv S (false :: true :: S') y := rfl
  simp only [Equiv.cast_apply, cast_eq, e1, e2]
  have e3 : ∀ w : strType q ([] ++ S'), strAppendEquiv [] S' w = ((), w) := fun _ => rfl
  have e4 : ∀ w : strType q ([false, true] ++ S'), strAppendEquiv [false, true] S' w = ((w.1, (w.2.1, ())), w.2.2) :=
    fun _ => rfl
  simp only [e3, e4, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Equiv.refl_apply, Prod.mk.injEq]
  simp only [Matrix.kroneckerMap]
  erw [Matrix.of_apply, Matrix.of_apply]
  simp only [Matrix.one_apply]
  erw [Equiv.refl_apply, Equiv.refl_apply, Equiv.refl_apply]
  split_ifs <;> simp_all

/-- **The cap of the middle letters after a concatenation** is the cap of the first two letters of the second
string. -/
theorem capJunction_concat_mulVec (S S' U : List Bool) (h : S ++ S' = U) (α : Gs × strType q S → ℂ)
    (z : Gs × strType q (false :: true :: S') → ℂ) :
    capJunction M sort S S' U h *ᵥ (strConcat Ks sort S (false :: true :: S') *ᵥ fun p => α p.1 * z p.2) =
      strConcatTo Ks sort S S' U h *ᵥ fun p => α p.1 * (((1 : Matrix Gs Gs ℂ) ⊗ₖ appendLeftMap S' (capFT q)) *ᵥ z) p.2 := by
  subst h
  have hm := strConcat_mapSecond Ks sort S (appendLeftMap S' (capFT q))
  have hk := kron_mulVec_prodVec (1 : Matrix (Gs × strType q S) (Gs × strType q S) ℂ)
    ((1 : Matrix Gs Gs ℂ) ⊗ₖ appendLeftMap S' (capFT q)) α z
  rw [Matrix.one_mulVec] at hk
  rw [capJunction_self, Matrix.mulVec_mulVec]
  calc _ = (strConcat Ks sort S ([] ++ S') * ((1 : Matrix (Gs × strType q S) (Gs × strType q S) ℂ) ⊗ₖ
        ((1 : Matrix Gs Gs ℂ) ⊗ₖ appendLeftMap S' (capFT q)))) *ᵥ fun p => α p.1 * z p.2 :=
        congrArg (fun A => A *ᵥ fun p : (Gs × strType q S) × (Gs × strType q (false :: true :: S')) => α p.1 * z p.2) hm
    _ = _ := by rw [← Matrix.mulVec_mulVec]; exact congrArg _ hk

/-- **The padding on product vectors**: `C_T (a ⊗ u ⊗ b) = ε_{V T, Vᵛ} (ε_{V, T} (a ⊗ u) ⊗ b)`. -/
theorem padConc_mulVec (T : List Bool) (a : Gm → ℂ) (u : Gs × strType q T → ℂ) (b : Gh → ℂ) :
    padConc Ks sort T *ᵥ (fun p => (a p.1.1 * u p.1.2) * b p.2) =
      strConcat Ks sort (true :: T) [false] *ᵥ
        fun p => (strConcat Ks sort [true] T *ᵥ fun r => a r.1 * u r.2) p.1 * b p.2 := by
  have hk := kron_mulVec_prodVec (strConcatTo Ks sort [true] T (true :: T) rfl) (1 : Matrix Gh Gh ℂ)
    (fun r : Gm × (Gs × strType q T) => a r.1 * u r.2) b
  rw [Matrix.one_mulVec] at hk
  unfold padConc
  rw [← Matrix.mulVec_mulVec]
  exact congrArg _ hk

variable (q) in
/-- **The cap of the leg on two vectors**, `ev(b ⊗ c)`, as a vector of the list algebra. -/
def capLam (b : Gh → ℂ) (c : Gm → ℂ) : Gs → ℂ :=
  fun g => (((1 : Matrix Gs Gs ℂ) ⊗ₖ capFT q) *ᵥ
    (strConcatTo Ks sort [false] [true] [false, true] rfl *ᵥ fun r => b r.1 * c r.2)) (g, ())

/-- **The cap of the first two letters of `Vᵛ T'⁺`**, after the concatenation of `b` with the padding of
`c ⊗ u' ⊗ d`: the list `ev(b ⊗ c)` acts on `u'` from the left. -/
theorem capFront_concat_mulVec (T' : List Bool) (b : Gh → ℂ) (c : Gm → ℂ) (u' : Gs × strType q T' → ℂ)
    (d : Gh → ℂ) :
    ((1 : Matrix Gs Gs ℂ) ⊗ₖ appendLeftMap (T' ++ [false]) (capFT q)) *ᵥ
        (strConcat Ks sort [false] (padded T') *ᵥ
          fun p => b p.1 * (padConc Ks sort T' *ᵥ fun r => (c r.1.1 * u' r.1.2) * d r.2) p.2) =
      strConcat Ks sort T' [false] *ᵥ
        fun p => (adjLeft (Y := strType q T') (shoreFamily M) sort (capLam q M sort b c) *ᵥ u') p.1 * d p.2 := by
  rw [padConc_mulVec]
  set β := strConcat Ks sort [true] T' *ᵥ fun r => c r.1 * u' r.2 with hβ
  set γ := strConcatTo Ks sort [false] [true] [false, true] rfl *ᵥ fun r => b r.1 * c r.2 with hγ
  set w := strConcat Ks sort T' [false] *ᵥ fun r => u' r.1 * d r.2 with hw
  have hA := strConcat_assoc_mulVec Ks sort [false] (true :: T') [false] ([false] ++ padded T') rfl rfl b β d
  have hB := strConcat_assoc_mulVec Ks sort [false] [true] T' ([false] ++ ([true] ++ T')) rfl rfl b c u'
  have hC := strConcat_assoc_mulVec Ks sort [false, true] T' [false] ([false] ++ padded T') rfl rfl γ u' d
  have hm := strConcat_mapFirst Ks sort (T' ++ [false]) (capFT q) (capFT_hom M)
  have hk₂ := kron_mulVec_prodVec ((1 : Matrix Gs Gs ℂ) ⊗ₖ capFT q)
    (1 : Matrix (Gs × strType q (T' ++ [false])) (Gs × strType q (T' ++ [false])) ℂ) γ w
  rw [Matrix.one_mulVec] at hk₂
  have hD : ((1 : Matrix Gs Gs ℂ) ⊗ₖ appendLeftMap (T' ++ [false]) (capFT q)) *ᵥ
      (strConcat Ks sort [false, true] (T' ++ [false]) *ᵥ fun p => γ p.1 * w p.2) =
      strConcat Ks sort [] (T' ++ [false]) *ᵥ fun p => (((1 : Matrix Gs Gs ℂ) ⊗ₖ capFT q) *ᵥ γ) p.1 * w p.2 := by
    rw [Matrix.mulVec_mulVec]
    calc _ = (strConcat Ks sort [] (T' ++ [false]) * (((1 : Matrix Gs Gs ℂ) ⊗ₖ capFT q) ⊗ₖ
          (1 : Matrix (Gs × strType q (T' ++ [false])) (Gs × strType q (T' ++ [false])) ℂ))) *ᵥ
            fun p => γ p.1 * w p.2 :=
          congrArg (fun A => A *ᵥ fun p : (Gs × strType q [false, true]) × (Gs × strType q (T' ++ [false])) =>
            γ p.1 * w p.2) hm
      _ = _ := by rw [← Matrix.mulVec_mulVec]; exact congrArg _ hk₂
  have hlam : (fun p : (Gs × strType q []) × (Gs × strType q (T' ++ [false])) =>
      (((1 : Matrix Gs Gs ℂ) ⊗ₖ capFT q) *ᵥ γ) p.1 * w p.2) =
      fun p => capLam q M sort b c p.1.1 * w p.2 := by
    funext p
    obtain ⟨⟨g, u⟩, v⟩ := p
    rfl
  have hE := strConcat_nil_mulVec Ks sort (T' ++ [false]) (capLam q M sort b c) w
  have hk₃ := kron_mulVec_prodVec (adjLeft (Y := strType q T') (shoreFamily M) sort (capLam q M sort b c))
    (1 : Matrix Gh Gh ℂ) u' d
  rw [Matrix.one_mulVec] at hk₃
  have hF : adjLeft (Y := strType q (T' ++ [false])) (shoreFamily M) sort (capLam q M sort b c) *ᵥ w =
      strConcat Ks sort T' [false] *ᵥ
        fun p => (adjLeft (Y := strType q T') (shoreFamily M) sort (capLam q M sort b c) *ᵥ u') p.1 * d p.2 := by
    rw [hw, Matrix.mulVec_mulVec, ← strConcat_adjLeft (K := Ks) (sort := sort) T' [false] (capLam q M sort b c),
      ← Matrix.mulVec_mulVec, hk₃]
  calc _ = ((1 : Matrix Gs Gs ℂ) ⊗ₖ appendLeftMap (T' ++ [false]) (capFT q)) *ᵥ
          (strConcatTo Ks sort ([false] ++ (true :: T')) [false] ([false] ++ padded T') rfl *ᵥ
            fun p => (strConcat Ks sort [false] (true :: T') *ᵥ fun r => b r.1 * β r.2) p.1 * d p.2) :=
        congrArg _ hA
    _ = ((1 : Matrix Gs Gs ℂ) ⊗ₖ appendLeftMap (T' ++ [false]) (capFT q)) *ᵥ
          (strConcatTo Ks sort ([false, true] ++ T') [false] ([false] ++ padded T') rfl *ᵥ
            fun p => (strConcat Ks sort [false, true] T' *ᵥ fun r => γ r.1 * u' r.2) p.1 * d p.2) :=
        congrArg (fun v : Gs × strType q ([false] ++ (true :: T')) → ℂ =>
          ((1 : Matrix Gs Gs ℂ) ⊗ₖ appendLeftMap (T' ++ [false]) (capFT q)) *ᵥ
            (strConcatTo Ks sort ([false] ++ (true :: T')) [false] ([false] ++ padded T') rfl *ᵥ
              fun p => v p.1 * d p.2)) hB
    _ = ((1 : Matrix Gs Gs ℂ) ⊗ₖ appendLeftMap (T' ++ [false]) (capFT q)) *ᵥ
          (strConcat Ks sort [false, true] (T' ++ [false]) *ᵥ fun p => γ p.1 * w p.2) :=
        congrArg _ hC.symm
    _ = strConcat Ks sort [] (T' ++ [false]) *ᵥ
          fun p => (((1 : Matrix Gs Gs ℂ) ⊗ₖ capFT q) *ᵥ γ) p.1 * w p.2 := hD
    _ = adjLeft (Y := strType q (T' ++ [false])) (shoreFamily M) sort (capLam q M sort b c) *ᵥ w := by
        rw [hlam]; exact hE
    _ = _ := hF

/-- **The junction on the paddings, before the cuts**: the two padded strings concatenated and the cap of the
leg applied to the two middle letters give the padding of `T T'`, with `ev(b ⊗ c)` acting on `u'` from the
left: `cap (ε (C_T (a ⊗ u ⊗ b) ⊗ C_{T'} (c ⊗ u' ⊗ d))) = C_{T T'} (a ⊗ ε_{T,T'} (u ⊗ ev(b ⊗ c) u') ⊗ d)`. -/
theorem junction_padConc_mulVec (T T' : List Bool) (h₁ : (true :: T) ++ (T' ++ [false]) = padded (T ++ T'))
    (h₂ : padded T ++ padded T' = (true :: T) ++ (false :: true :: (T' ++ [false])))
    (a : Gm → ℂ) (u : Gs × strType q T → ℂ) (b : Gh → ℂ) (c : Gm → ℂ) (u' : Gs × strType q T' → ℂ)
    (d : Gh → ℂ) :
    capJunction M sort (true :: T) (T' ++ [false]) (padded (T ++ T')) h₁ *ᵥ
        (strConcatTo Ks sort (padded T) (padded T') ((true :: T) ++ (false :: true :: (T' ++ [false]))) h₂ *ᵥ
          fun p => (padConc Ks sort T *ᵥ fun r => (a r.1.1 * u r.1.2) * b r.2) p.1 *
            (padConc Ks sort T' *ᵥ fun r => (c r.1.1 * u' r.1.2) * d r.2) p.2) =
      padConc Ks sort (T ++ T') *ᵥ fun p =>
        (a p.1.1 * (strConcat Ks sort T T' *ᵥ fun r => u r.1 *
          (adjLeft (Y := strType q T') (shoreFamily M) sort (capLam q M sort b c) *ᵥ u') r.2) p.1.2) * d p.2 := by
  set α := strConcat Ks sort [true] T *ᵥ fun r => a r.1 * u r.2 with hα
  set B := padConc Ks sort T' *ᵥ fun r => (c r.1.1 * u' r.1.2) * d r.2 with hB
  set v := adjLeft (Y := strType q T') (shoreFamily M) sort (capLam q M sort b c) *ᵥ u' with hv
  have e0 := padConc_mulVec M sort T a u b
  have e1 := strConcat_assoc_mulVec Ks sort (true :: T) [false] (padded T')
    ((true :: T) ++ (false :: true :: (T' ++ [false]))) rfl h₂ α b B
  have e2 := capJunction_concat_mulVec M sort (true :: T) (T' ++ [false]) (padded (T ++ T')) h₁ α
    (strConcat Ks sort [false] (padded T') *ᵥ fun p => b p.1 * B p.2)
  have e3 := capFront_concat_mulVec M sort T' b c u' d
  have e4 := strConcat_assoc_mulVec Ks sort (true :: T) T' [false] (padded (T ++ T')) h₁ rfl α v d
  have e5 := strConcat_assoc_mulVec Ks sort [true] T T' (true :: (T ++ T')) rfl rfl a u v
  have e6 := padConc_mulVec M sort (T ++ T') a (strConcat Ks sort T T' *ᵥ fun r => u r.1 * v r.2) d
  calc _ = capJunction M sort (true :: T) (T' ++ [false]) (padded (T ++ T')) h₁ *ᵥ
          (strConcatTo Ks sort (padded T) (padded T') ((true :: T) ++ (false :: true :: (T' ++ [false]))) h₂ *ᵥ
            fun p => (strConcat Ks sort (true :: T) [false] *ᵥ fun r => α r.1 * b r.2) p.1 * B p.2) := by
        rw [← e0]
    _ = capJunction M sort (true :: T) (T' ++ [false]) (padded (T ++ T')) h₁ *ᵥ
          (strConcat Ks sort (true :: T) (false :: true :: (T' ++ [false])) *ᵥ
            fun p => α p.1 * (strConcat Ks sort [false] (padded T') *ᵥ fun r => b r.1 * B r.2) p.2) :=
        congrArg _ e1.symm
    _ = strConcatTo Ks sort (true :: T) (T' ++ [false]) (padded (T ++ T')) h₁ *ᵥ
          fun p => α p.1 * (strConcat Ks sort T' [false] *ᵥ fun r => v r.1 * d r.2) p.2 := by
        rw [e2]
        exact congrArg (fun z : Gs × strType q (T' ++ [false]) → ℂ =>
          strConcatTo Ks sort (true :: T) (T' ++ [false]) (padded (T ++ T')) h₁ *ᵥ fun p => α p.1 * z p.2) e3
    _ = strConcatTo Ks sort ((true :: T) ++ T') [false] (padded (T ++ T')) rfl *ᵥ
          fun p => (strConcat Ks sort (true :: T) T' *ᵥ fun r => α r.1 * v r.2) p.1 * d p.2 := e4
    _ = strConcatTo Ks sort ((true :: T) ++ T') [false] (padded (T ++ T')) rfl *ᵥ
          fun p => (strConcatTo Ks sort [true] (T ++ T') (true :: (T ++ T')) rfl *ᵥ
            fun r => a r.1 * (strConcat Ks sort T T' *ᵥ fun r => u r.1 * v r.2) r.2) p.1 * d p.2 :=
        congrArg (fun z : Gs × strType q ((true :: T) ++ T') → ℂ =>
          strConcatTo Ks sort ((true :: T) ++ T') [false] (padded (T ++ T')) rfl *ᵥ fun p => z p.1 * d p.2) e5.symm
    _ = _ := e6.symm

section Ext

theorem single_mul_single_prod {A B : Type} [DecidableEq A] [DecidableEq B] (x : A) (y : B) (p : A × B) :
    (Pi.single x (1 : ℂ) : A → ℂ) p.1 * (Pi.single y (1 : ℂ) : B → ℂ) p.2 = (Pi.single (x, y) (1 : ℂ) : A × B → ℂ) p := by
  obtain ⟨a, b⟩ := p
  simp only [Pi.single_apply, Prod.mk.injEq]
  by_cases ha : a = x <;> by_cases hb : b = y <;> simp [ha, hb]

variable {R A₁ A₂ A₃ A₄ A₅ A₆ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
  [Fintype A₃] [DecidableEq A₃] [Fintype A₄] [DecidableEq A₄] [Fintype A₅] [DecidableEq A₅]
  [Fintype A₆] [DecidableEq A₆]

/-- Two maps on `((A₁ ⊗ A₂) ⊗ A₃) ⊗ ((A₄ ⊗ A₅) ⊗ A₆)` that agree on the product vectors agree. -/
theorem matrix_ext_prod6 {X Y : Matrix R (((A₁ × A₂) × A₃) × ((A₄ × A₅) × A₆)) ℂ}
    (h : ∀ (x₁ : A₁ → ℂ) (x₂ : A₂ → ℂ) (x₃ : A₃ → ℂ) (x₄ : A₄ → ℂ) (x₅ : A₅ → ℂ) (x₆ : A₆ → ℂ),
      X *ᵥ (fun p => ((x₁ p.1.1.1 * x₂ p.1.1.2) * x₃ p.1.2) * ((x₄ p.2.1.1 * x₅ p.2.1.2) * x₆ p.2.2)) =
        Y *ᵥ (fun p => ((x₁ p.1.1.1 * x₂ p.1.1.2) * x₃ p.1.2) * ((x₄ p.2.1.1 * x₅ p.2.1.2) * x₆ p.2.2))) :
    X = Y := by
  ext r j
  have e := congrFun (h (Pi.single j.1.1.1 1) (Pi.single j.1.1.2 1) (Pi.single j.1.2 1) (Pi.single j.2.1.1 1)
    (Pi.single j.2.1.2 1) (Pi.single j.2.2 1)) r
  have hs : (fun p : ((A₁ × A₂) × A₃) × ((A₄ × A₅) × A₆) =>
      (((Pi.single j.1.1.1 (1 : ℂ) : A₁ → ℂ) p.1.1.1 * (Pi.single j.1.1.2 (1 : ℂ) : A₂ → ℂ) p.1.1.2) *
        (Pi.single j.1.2 (1 : ℂ) : A₃ → ℂ) p.1.2) *
      (((Pi.single j.2.1.1 (1 : ℂ) : A₄ → ℂ) p.2.1.1 * (Pi.single j.2.1.2 (1 : ℂ) : A₅ → ℂ) p.2.1.2) *
        (Pi.single j.2.2 (1 : ℂ) : A₆ → ℂ) p.2.2)) = Pi.single j 1 := by
    funext p
    simp only [single_mul_single_prod, Prod.mk.eta]
  rw [hs, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
  exact e

end Ext

variable (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "ev" => legCap (shoreKindCharts M) sort pc

/-- The cap of the leg on two cut vectors: `ev(Q b ⊗ P c)` read through the concatenation is `ev(b ⊗ c)`. -/
theorem capLam_cut (b : Gh → ℂ) (c : Gm → ℂ) :
    capLam q M sort (Qh *ᵥ b) (Pm *ᵥ c) = ev *ᵥ fun r => b r.1 * c r.2 := by
  funext g
  exact congrFun (capFT_concat M sort pc b c) (g, ())

/-- The padded string returning to the place after the padding: `T⁺ C_T (a ⊗ u ⊗ b) = C_T (P a ⊗ u ⊗ Q b)`. -/
theorem returning_padConc_mulVec (T : List Bool) (a : Gm → ℂ) (u : Gs × strType q T → ℂ) (b : Gh → ℂ) :
    returning Ks sort pc (padded T) *ᵥ (padConc Ks sort T *ᵥ fun p => (a p.1.1 * u p.1.2) * b p.2) =
      padConc Ks sort T *ᵥ fun p => ((Pm *ᵥ a) p.1.1 * u p.1.2) * (Qh *ᵥ b) p.2 := by
  have hk := kron_mulVec_prodVec (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) Qh
    (fun r : Gm × (Gs × strType q T) => a r.1 * u r.2) b
  have hk' := kron_mulVec_prodVec (legMs (q := q) sort pc) (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) a u
  rw [Matrix.one_mulVec] at hk'
  rw [hk'] at hk
  rw [Matrix.mulVec_mulVec, returning_padConc, ← Matrix.mulVec_mulVec]
  exact congrArg _ hk

/-- **The junction on the paddings** (15.padproduct): `ev_{T,T'} (C_T (a ⊗ u ⊗ b) ⊗ C_{T'} (c ⊗ u' ⊗ d)) =
C_{T T'} (P a ⊗ ε_{T,T'} (u ⊗ ev(b ⊗ c) u') ⊗ Q d)`, `ev_{T,T'}` the two strings concatenated, the cap of the leg
on the two middle letters, cut to the place on the inputs and on the output. -/
theorem junction_cut_padConc_mulVec (hP : Pm * Pm = Pm) (hQ : Qh * Qh = Qh) (T T' : List Bool)
    (h₁ : (true :: T) ++ (T' ++ [false]) = padded (T ++ T'))
    (h₂ : padded T ++ padded T' = (true :: T) ++ (false :: true :: (T' ++ [false])))
    (a : Gm → ℂ) (u : Gs × strType q T → ℂ) (b : Gh → ℂ) (c : Gm → ℂ) (u' : Gs × strType q T' → ℂ)
    (d : Gh → ℂ) :
    (returning Ks sort pc (padded (T ++ T')) * capJunction M sort (true :: T) (T' ++ [false]) (padded (T ++ T')) h₁ *
        strConcatTo Ks sort (padded T) (padded T') ((true :: T) ++ (false :: true :: (T' ++ [false]))) h₂ *
        (returning Ks sort pc (padded T) ⊗ₖ returning Ks sort pc (padded T'))) *ᵥ
        (fun p => (padConc Ks sort T *ᵥ fun r => (a r.1.1 * u r.1.2) * b r.2) p.1 *
          (padConc Ks sort T' *ᵥ fun r => (c r.1.1 * u' r.1.2) * d r.2) p.2) =
      padConc Ks sort (T ++ T') *ᵥ fun p =>
        ((Pm *ᵥ a) p.1.1 * (strConcat Ks sort T T' *ᵥ fun r => u r.1 *
          (adjLeft (Y := strType q T') (shoreFamily M) sort (ev *ᵥ fun r => b r.1 * c r.2) *ᵥ u') r.2) p.1.2) *
          (Qh *ᵥ d) p.2 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec,
    returning_padConc_mulVec, returning_padConc_mulVec, junction_padConc_mulVec M sort T T' h₁ h₂, capLam_cut,
    returning_padConc_mulVec, Matrix.mulVec_mulVec, hP, Matrix.mulVec_mulVec d, hQ]

/-- **The cap of the leg acting on a string from the left**: `(1 ⊗ ev ⊗ 1)` followed by the left action,
`H ⊗ M ⊗ (𝒩 ⊗ T') → 𝒩 ⊗ T'`. -/
def evLeft (T' : List Bool) : Matrix (Gs × strType q T') ((Gh × Gm) × (Gs × strType q T')) ℂ :=
  Matrix.of fun v r => ∑ g, ev g r.1 * adjLeft (Y := strType q T') (shoreFamily M) sort (Pi.single g 1) v r.2

theorem evLeft_mulVec (T' : List Bool) (X : Gh × Gm → ℂ) (u' : Gs × strType q T' → ℂ) :
    evLeft M sort pc T' *ᵥ (fun r => X r.1 * u' r.2) =
      adjLeft (Y := strType q T') (shoreFamily M) sort (ev *ᵥ X) *ᵥ u' := by
  rw [(isLeftActionOf_adjLeft (Y := strType q T') (F := shoreFamily M) (sort := sort)).expand (ev *ᵥ X)]
  funext v
  simp only [evLeft, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun r _ => by ring

/-- The reassociation `((M U) H) ((M U') H) ≅ (M (U ((H M) U'))) H`. -/
def kevEquiv (T T' : List Bool) :
    ((Gm × (Gs × strType q T)) × Gh) × ((Gm × (Gs × strType q T')) × Gh) ≃
      (Gm × ((Gs × strType q T) × ((Gh × Gm) × (Gs × strType q T')))) × Gh where
  toFun i := ((i.1.1.1, (i.1.1.2, ((i.1.2, i.2.1.1), i.2.1.2))), i.2.2)
  invFun o := (((o.1.1, o.1.2.1), o.1.2.2.1.1), ((o.1.2.2.1.2, o.1.2.2.2), o.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The junction read on the paddings**: `M U H ⊗ M U' H → M (T T') H`, `P ⊗ ε_{T,T'}(1 ⊗ ev ⊗ 1) ⊗ Q`. -/
def junctionKev (T T' : List Bool) :
    Matrix ((Gm × (Gs × strType q (T ++ T'))) × Gh)
      (((Gm × (Gs × strType q T)) × Gh) × ((Gm × (Gs × strType q T')) × Gh)) ℂ :=
  ((Pm ⊗ₖ (strConcat Ks sort T T' *
      ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ evLeft M sort pc T'))) ⊗ₖ Qh).submatrix id
    (kevEquiv M sort T T')

theorem junctionKev_mulVec (T T' : List Bool) (a : Gm → ℂ) (u : Gs × strType q T → ℂ) (b : Gh → ℂ) (c : Gm → ℂ)
    (u' : Gs × strType q T' → ℂ) (d : Gh → ℂ) :
    junctionKev M sort pc T T' *ᵥ
        (fun p => ((a p.1.1.1 * u p.1.1.2) * b p.1.2) * ((c p.2.1.1 * u' p.2.1.2) * d p.2.2)) =
      fun p => ((Pm *ᵥ a) p.1.1 * (strConcat Ks sort T T' *ᵥ fun r => u r.1 *
          (adjLeft (Y := strType q T') (shoreFamily M) sort (ev *ᵥ fun r => b r.1 * c r.2) *ᵥ u') r.2) p.1.2) *
          (Qh *ᵥ d) p.2 := by
  unfold junctionKev
  rw [Matrix.submatrix_mulVec_equiv, Function.comp_id]
  have e : ((fun p : ((Gm × (Gs × strType q T)) × Gh) × ((Gm × (Gs × strType q T')) × Gh) =>
      ((a p.1.1.1 * u p.1.1.2) * b p.1.2) * ((c p.2.1.1 * u' p.2.1.2) * d p.2.2)) ∘ (kevEquiv M sort T T').symm) =
      fun o => (fun r : Gm × ((Gs × strType q T) × ((Gh × Gm) × (Gs × strType q T'))) =>
        a r.1 * (fun s : (Gs × strType q T) × ((Gh × Gm) × (Gs × strType q T')) =>
          u s.1 * (fun t : (Gh × Gm) × (Gs × strType q T') => (fun w : Gh × Gm => b w.1 * c w.2) t.1 * u' t.2) s.2) r.2)
        o.1 * d o.2 := by
    funext o
    simp only [Function.comp, kevEquiv, Equiv.coe_fn_symm_mk]
    ring
  have h1 := kron_mulVec_prodVec (Pm ⊗ₖ (strConcat Ks sort T T' *
      ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ evLeft M sort pc T'))) Qh
    (fun r : Gm × ((Gs × strType q T) × ((Gh × Gm) × (Gs × strType q T'))) =>
      a r.1 * (fun s : (Gs × strType q T) × ((Gh × Gm) × (Gs × strType q T')) =>
        u s.1 * (fun t : (Gh × Gm) × (Gs × strType q T') => (fun w : Gh × Gm => b w.1 * c w.2) t.1 * u' t.2) s.2) r.2) d
  have h2 := kron_mulVec_prodVec Pm (strConcat Ks sort T T' *
      ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ evLeft M sort pc T')) a
    (fun s : (Gs × strType q T) × ((Gh × Gm) × (Gs × strType q T')) =>
        u s.1 * (fun t : (Gh × Gm) × (Gs × strType q T') => (fun w : Gh × Gm => b w.1 * c w.2) t.1 * u' t.2) s.2)
  have h3 := kron_mulVec_prodVec (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) (evLeft M sort pc T') u
    (fun t : (Gh × Gm) × (Gs × strType q T') => (fun w : Gh × Gm => b w.1 * c w.2) t.1 * u' t.2)
  rw [Matrix.one_mulVec, evLeft_mulVec M sort pc T' (fun w : Gh × Gm => b w.1 * c w.2) u'] at h3
  rw [← Matrix.mulVec_mulVec, h3] at h2
  rw [h2] at h1
  rw [e]
  exact h1

/-- **The junction on the paddings, as maps**: `ev_{T,T'} (C_T ⊗ C_{T'}) = C_{T T'} K`. -/
theorem junction_padConc (hP : Pm * Pm = Pm) (hQ : Qh * Qh = Qh) (T T' : List Bool)
    (h₁ : (true :: T) ++ (T' ++ [false]) = padded (T ++ T'))
    (h₂ : padded T ++ padded T' = (true :: T) ++ (false :: true :: (T' ++ [false]))) :
    returning Ks sort pc (padded (T ++ T')) * capJunction M sort (true :: T) (T' ++ [false]) (padded (T ++ T')) h₁ *
        strConcatTo Ks sort (padded T) (padded T') ((true :: T) ++ (false :: true :: (T' ++ [false]))) h₂ *
        (returning Ks sort pc (padded T) ⊗ₖ returning Ks sort pc (padded T')) *
        (padConc Ks sort T ⊗ₖ padConc Ks sort T') =
      padConc Ks sort (T ++ T') * junctionKev M sort pc T T' := by
  refine matrix_ext_prod6 fun a u b c u' d => ?_
  have hk := kron_mulVec_prodVec (padConc Ks sort T) (padConc Ks sort T')
    (fun r : (Gm × (Gs × strType q T)) × Gh => (a r.1.1 * u r.1.2) * b r.2)
    (fun r : (Gm × (Gs × strType q T')) × Gh => (c r.1.1 * u' r.1.2) * d r.2)
  rw [← Matrix.mulVec_mulVec _ (padConc Ks sort (T ++ T')) (junctionKev M sort pc T T'),
    junctionKev_mulVec M sort pc T T' a u b c u' d, ← Matrix.mulVec_mulVec _ _ (padConc Ks sort T ⊗ₖ padConc Ks sort T')]
  refine (congrArg _ hk).trans ?_
  exact junction_cut_padConc_mulVec M sort pc hP hQ T T' h₁ h₂ a u b c u' d

end SymPlGH.Paper.Section15Steps
