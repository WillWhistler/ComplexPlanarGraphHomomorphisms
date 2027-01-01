module

public import SymPlGH.Evaluation.Odd.Fine.PairMember
public import SymPlGH.Evaluation.Odd.Fine.PaddedPresentation
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreRangeActual

/-!
# The full members of the padded passage (Lemma 15.16; Lemma 15.17 of the base change)

Lemma 15.16 (the padding: `M := pW`, `H := Wᵛp`, `Z_T := M T H`; conjugating the
padded relative crossing by the two presentations gives the ordinary unitary `D_L ⊗ Z_T → Z_T ⊗ D_L`),
Lemma 15.17 (in its proof, the realisation `F_B(U X)` at the last pair of slots).

* `Chains.padPass χ χ' r : D ⊗ ((M ⊗ T) ⊗ H) → ((M ⊗ T) ⊗ H) ⊗ D`: **the padded passage**, the passage `r` of the probe
  `X` through `T` padded by `M` and `H`, read through the inverse of the left padding change (through the Morita factor
  `χ : D ⊗ M → M ⊗ X`) and the right padding change (through its mate `χ' : H ⊗ D → X ⊗ H`); unitary when `χ`, `χ'`
  and `r` are (`Chains.padPass_unitary`).
* `RangeActual.padPass`: on ranges of actual projections, the padded passage is range-actual when `χ`, `χ'` and `r`
  are.
* `padRangeMember`, `padPassMember`: over the members of a frame bank opened by the slots before the last two, **the
  full members `E_T` of the range projection of `Z_T = (M ⊗ T) ⊗ H` and `N_T` of the transported padded passage**
  `F(D Y_T) → F(Y_T D)`, `Y_T` the base word of `Z_T`. When the range of `D ⊗ Z_T` is all of `F(D)` beside the range
  of `Z_T` (and the same on the right), the full members satisfy, on all tuples,
  `E_T = E_Tᴴ = E_T²`, `N_Tᴴ N_T = T_D (1_D ⊗ E_T) T_Dᴴ` (the left tensor rule) and `N_T N_Tᴴ = E_T ⊗ 1_D` (the right
  tensor rule) (`padRangeMember_conjTranspose`, `padRangeMember_mul_self`, `padPassMember_gram`,
  `padPassMember_cogram`): equations between actual maps hold between their full members.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

section PadPass

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C) {D M H X T : C}

/-- **The padded passage** (Lemma 15.16, the padding): the passage `r : X ⊗ T → T ⊗ X` padded by `M` and `H`, read
through the inverse of the left padding change through `χ : D ⊗ M → M ⊗ X` and the right padding change through
`χ' : H ⊗ D → X ⊗ H`; read in free coordinates it is the ordinary unitary `D_L ⊗ Z_T → Z_T ⊗ D_L`. -/
def padPass (χ : D ⊗ M ⟶ M ⊗ X) (χ' : H ⊗ D ⟶ X ⊗ H) (r : X ⊗ T ⟶ T ⊗ X) :
    D ⊗ ((M ⊗ T) ⊗ H) ⟶ ((M ⊗ T) ⊗ H) ⊗ D :=
  d.adjoint (padLeftMap d χ T H) ≫ ((M ◁ r) ▷ H) ≫ padRightMap d χ' M T

/-- **The padded passage is unitary** when the Morita factor, its mate and the passage are. -/
theorem padPass_unitary {χ : D ⊗ M ⟶ M ⊗ X} {χ' : H ⊗ D ⟶ X ⊗ H} {r : X ⊗ T ⟶ T ⊗ X}
    (hχ : χ ≫ d.adjoint χ = 𝟙 _ ∧ d.adjoint χ ≫ χ = 𝟙 _) (hχ' : χ' ≫ d.adjoint χ' = 𝟙 _ ∧ d.adjoint χ' ≫ χ' = 𝟙 _)
    (hr : r ≫ d.adjoint r = 𝟙 _ ∧ d.adjoint r ≫ r = 𝟙 _) :
    padPass d χ χ' r ≫ d.adjoint (padPass d χ χ' r) = 𝟙 _ ∧
      d.adjoint (padPass d χ χ' r) ≫ padPass d χ χ' r = 𝟙 _ := by
  obtain ⟨l1, l2⟩ := padLeftMap_unitary d χ hχ T H
  obtain ⟨r1, r2⟩ := padRightMap_unitary d χ' hχ' M T
  have w1 : ((M ◁ r) ▷ H) ≫ ((M ◁ d.adjoint r) ▷ H) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, hr.1, MonoidalCategory.whiskerLeft_id,
      id_whiskerRight]
  have w2 : ((M ◁ d.adjoint r) ▷ H) ≫ ((M ◁ r) ▷ H) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, hr.2, MonoidalCategory.whiskerLeft_id,
      id_whiskerRight]
  simp only [padPass, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, d.adjoint_adjoint,
    Category.assoc]
  constructor
  · rw [reassoc_of% r1, reassoc_of% w1, l2]
  · rw [reassoc_of% l1, reassoc_of% w2, r2]

/-- **The range of a cut beside a range on which the position acts trivially on the left** (Lemma 15.16, the padding:
the free presentation of `D` at its right `K`-leg removes the `pK` factor since `pM = M`): when the cut `k` of `A`
has range projection the left action of a position `z` passing `A`, and `z` acts trivially on the left of `Z`, the
range of `D ⊗ Z` in `A ⊗ B` is all of `A` beside the range of `Z`. -/
theorem cut_tensor_range {z : 𝟙_ C ⟶ 𝟙_ C} {A B Z : C} {k : D ⟶ A} {J : Z ⟶ B}
    (hk : d.adjoint k ≫ k = unitLeft z A) (hA : UnitCommutes z A) (hZ : unitLeft z Z = 𝟙 Z) :
    d.adjoint (k ⊗ₘ J) ≫ (k ⊗ₘ J) = A ◁ (d.adjoint J ≫ J) := by
  rw [ReadWords.adjoint_tensorHom', tensorHom_comp_tensorHom, hk, MonoidalCategory.tensorHom_def,
    unitLeft_eq_unitRight hA,
    ← whiskerLeft_unitLeft, ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc, unitLeft_natural, hZ,
    Category.comp_id]

/-- **The range of a range beside a cut, the position acting trivially on the right** (Lemma 15.16, the padding, using
`H p = H`): the range of `Z ⊗ D` in `B ⊗ A` is the range of `Z` beside all of `A`. -/
theorem tensor_cut_range {z : 𝟙_ C ⟶ 𝟙_ C} {A B Z : C} {k : D ⟶ A} {J : Z ⟶ B}
    (hk : d.adjoint k ≫ k = unitLeft z A) (hZ : unitRight z Z = 𝟙 Z) :
    d.adjoint (J ⊗ₘ k) ≫ (J ⊗ₘ k) = (d.adjoint J ≫ J) ▷ A := by
  rw [ReadWords.adjoint_tensorHom', tensorHom_comp_tensorHom, hk, MonoidalCategory.tensorHom_def',
    whiskerLeft_unitLeft,
    ← MonoidalCategory.comp_whiskerRight, ← Category.assoc, unitRight_natural, hZ, Category.comp_id]

end PadPass

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces

universe u v

section Range

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L₀ : Type} {read₀ : L₀ → C}
  {act₀ : ActualClass (ReadWords.dagger read₀ d)} {D M H X T : C}
  {rD : ReadWords.RangeLetterData act₀ D} {rM : ReadWords.RangeLetterData act₀ M}
  {rH : ReadWords.RangeLetterData act₀ H} {rX : ReadWords.RangeLetterData act₀ X}
  {rT : ReadWords.RangeLetterData act₀ T}

/-- **The mate of a passage through `M` along the evaluation and the unit of `E = M Mᵛ` is range-actual** when the
passage, the evaluation and the unit are (Section 15; Lemma 15.16, the padding: the unit for `M H` is inserted on the
right, `D` is moved past the new `M` by `χ`, and the first `H M` is evaluated). -/
theorem RangeActual.evMate {A : EndAlgebra d} {Y Y' : C} {rM : ReadWords.RangeLetterData act₀ A.M}
    {rMd : ReadWords.RangeLetterData act₀ A.Md} {rY : ReadWords.RangeLetterData act₀ Y}
    {rY' : ReadWords.RangeLetterData act₀ Y'} {r : Y ⊗ A.M ⟶ A.M ⊗ Y'}
    (hunit : RangeActual act₀ (rangeUnit act₀) (rangeTensor act₀ rM rMd) A.unit)
    (hev : RangeActual act₀ (rangeTensor act₀ rMd rM) (rangeUnit act₀) A.ev)
    (hr : RangeActual act₀ (rangeTensor act₀ rY rM) (rangeTensor act₀ rM rY') r) :
    RangeActual act₀ (rangeTensor act₀ rMd rY) (rangeTensor act₀ rY' rMd) (Chains.evMate (A := A) r) :=
  (RangeActual.rightUnitor_inv _).comp ((RangeActual.whiskerLeft _ hunit).comp ((RangeActual.assoc_inv _ _ _).comp
    (((RangeActual.assoc_hom _ _ _).whiskerRight _).comp (((RangeActual.whiskerLeft _ hr).whiskerRight _).comp
      (((RangeActual.assoc_inv _ _ _).whiskerRight _).comp (((hev.whiskerRight _).whiskerRight _).comp
        ((RangeActual.leftUnitor_hom _).whiskerRight _)))))))

/-- **The padded passage is range-actual** when the Morita factor, its mate and the passage are. -/
theorem RangeActual.padPass {χ : D ⊗ M ⟶ M ⊗ X} {χ' : H ⊗ D ⟶ X ⊗ H} {r : X ⊗ T ⟶ T ⊗ X}
    (hχ : RangeActual act₀ (rangeTensor act₀ rD rM) (rangeTensor act₀ rM rX) χ)
    (hχ' : RangeActual act₀ (rangeTensor act₀ rH rD) (rangeTensor act₀ rX rH) χ')
    (hr : RangeActual act₀ (rangeTensor act₀ rX rT) (rangeTensor act₀ rT rX) r) :
    RangeActual act₀ (rangeTensor act₀ rD (rangeTensor act₀ (rangeTensor act₀ rM rT) rH))
      (rangeTensor act₀ (rangeTensor act₀ (rangeTensor act₀ rM rT) rH) rD) (Chains.padPass d χ χ' r) := by
  have hχa := hχ.adjoint
  unfold Chains.padPass
  rw [adjoint_padLeftMap]
  unfold padRightMap
  range_close

end Range

section Members

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : SymPlGH.Evaluation.Frames.CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  (B : Fine.FrameBank (sort := sort) (Y := Y) P)

variable {Z D : BimCat (Fine.cornerRefFrobenius hV)}
  (rZ : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) Z)
  (rD : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) D)

/-- **The full member `E_T` of the range projection** of a range `Z` (Lemma 15.16, the padding; Section 15, the
base change): of `j_Z j_Zᴴ` on its base word. -/
def padRangeMember : Matrix (F.Tup sort × Fine.wordTy Y rZ.base) (F.Tup sort × Fine.wordTy Y rZ.base) ℂ :=
  Fine.fullMember R hV hp P pass B (baseHom (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j))

/-- **The full member `N_T` of a transported map `D ⊗ Z → Z ⊗ D`** (Lemma 15.16): of `j_(Z D) c j_(D Z)ᴴ` from the
base word of `D Z` to that of `Z D`. -/
def padPassMember (c : D ⊗ Z ⟶ Z ⊗ D) :
    Matrix (F.Tup sort × Fine.wordTy Y (.tensor rZ.base rD.base))
      (F.Tup sort × Fine.wordTy Y (.tensor rD.base rZ.base)) ℂ :=
  Fine.fullMember R hV hp P pass B
    (baseHom (BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rD rZ).j ≫ c ≫ (rangeTensor _ rZ rD).j))

variable {B rZ rD}

/-- The padded range projection is self-adjoint. -/
theorem padRange_adjoint :
    (ReadWords.dagger (Fine.letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint
        (baseHom (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j)) =
      baseHom (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) := by
  ext
  change BimCat.bimMonoidalDagger.adjoint (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) =
    BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j
  rw [BimCat.bimMonoidalDagger.adjoint_comp, BimCat.bimMonoidalDagger.adjoint_adjoint]

/-- The padded range projection is idempotent. -/
theorem padRange_comp_self :
    baseHom (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ≫ baseHom (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) =
      baseHom (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) := by
  ext
  change (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ≫ BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j =
    BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j
  rw [Category.assoc, reassoc_of% rZ.iso]

section Laws

variable (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : Fine.lastTwo sort 0 ≠ Fine.lastTwo sort 1)
  (h_vv : V * Vᴴ = 1)

include hcard hA h_vv

/-- **`E_T` is self-adjoint** on all tuples. -/
theorem padRangeMember_conjTranspose : (padRangeMember B rZ)ᴴ = padRangeMember B rZ := by
  unfold padRangeMember
  rw [← Fine.fullMember_adjoint hcard hA h_vv rZ.proj, padRange_adjoint]

/-- **`E_T` is idempotent** on all tuples. -/
theorem padRangeMember_mul_self : padRangeMember B rZ * padRangeMember B rZ = padRangeMember B rZ := by
  unfold padRangeMember
  rw [← Fine.fullMember_comp hcard hA h_vv rZ.proj rZ.proj, padRange_comp_self]

variable {c : D ⊗ Z ⟶ Z ⊗ D}
  (hc : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rD rZ) (rangeTensor _ rZ rD) c)
  (uc : c ≫ BimCat.bimMonoidalDagger.adjoint c = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint c ≫ c = 𝟙 _)

include hc uc

/-- **The Gram identity of `N_T`** on all tuples (Lemma 15.16: the padded passage is unitary on
all of `D_L ⊗ Z_T`):
`N_Tᴴ N_T = T_D (1_D ⊗ E_T) T_Dᴴ`, the left tensor rule of `E_T`, when the range of `D ⊗ Z` is all of the base word of
`D` beside the range of `Z`. -/
theorem padPassMember_gram
    (hL : BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rD rZ).j ≫ (rangeTensor _ rD rZ).j =
      Words.real (Fine.letterRead R hV hp P pass) rD.base ◁ (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j)) :
    (padPassMember B rZ rD c)ᴴ * padPassMember B rZ rD c =
      Fine.ltensorMat (F.framePassage (Fine.wordCar P rD.base) sort) (padRangeMember B rZ) := by
  have e : baseHom (BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rD rZ).j ≫ c ≫ (rangeTensor _ rZ rD).j) ≫
      (ReadWords.dagger (Fine.letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint
        (baseHom (BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rD rZ).j ≫ c ≫ (rangeTensor _ rZ rD).j)) =
      (show ReadWords.Words (Fine.letterRead R hV hp P pass) from rD.base) ◁
        baseHom (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) := by
    ext
    change (BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rD rZ).j ≫ c ≫ (rangeTensor _ rZ rD).j) ≫
        BimCat.bimMonoidalDagger.adjoint
          (BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rD rZ).j ≫ c ≫ (rangeTensor _ rZ rD).j) =
      Words.real (Fine.letterRead R hV hp P pass) rD.base ◁ (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j)
    rw [← hL]
    simp only [BimCat.bimMonoidalDagger.adjoint_comp, BimCat.bimMonoidalDagger.adjoint_adjoint, Category.assoc]
    rw [reassoc_of% (rangeTensor _ rZ rD).iso, reassoc_of% uc.1]
  have h := Fine.fullMember_comp hcard hA h_vv hc ((Fine.pairOpenedAct R hV hp P pass B).adjoint_mem hc)
  rw [Fine.fullMember_adjoint hcard hA h_vv hc] at h
  exact (h.symm.trans (congrArg (Fine.fullMember R hV hp P pass B) e)).trans
    (Fine.fullMember_whiskerLeft hcard hA h_vv rZ.proj rD.base)

/-- **The co-Gram identity of `N_T`** on all tuples (Lemma 15.16): `N_T N_Tᴴ = E_T ⊗ 1_D`, the right tensor rule of
`E_T`, when the range of `Z ⊗ D` is the range of `Z` beside all of the base word of `D`. -/
theorem padPassMember_cogram
    (hR : BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rZ rD).j ≫ (rangeTensor _ rZ rD).j =
      (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ▷ Words.real (Fine.letterRead R hV hp P pass) rD.base) :
    padPassMember B rZ rD c * (padPassMember B rZ rD c)ᴴ =
      Fine.rtensorMat (padRangeMember B rZ) (Fine.wordTy Y rD.base) := by
  have e : (ReadWords.dagger (Fine.letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint
        (baseHom (BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rD rZ).j ≫ c ≫ (rangeTensor _ rZ rD).j)) ≫
      baseHom (BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rD rZ).j ≫ c ≫ (rangeTensor _ rZ rD).j) =
      baseHom (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ▷
        (show ReadWords.Words (Fine.letterRead R hV hp P pass) from rD.base) := by
    ext
    change BimCat.bimMonoidalDagger.adjoint
          (BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rD rZ).j ≫ c ≫ (rangeTensor _ rZ rD).j) ≫
        BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rD rZ).j ≫ c ≫ (rangeTensor _ rZ rD).j =
      (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ▷ Words.real (Fine.letterRead R hV hp P pass) rD.base
    rw [← hR]
    simp only [BimCat.bimMonoidalDagger.adjoint_comp, BimCat.bimMonoidalDagger.adjoint_adjoint, Category.assoc]
    rw [reassoc_of% (rangeTensor _ rD rZ).iso, reassoc_of% uc.2]
  have h := Fine.fullMember_comp hcard hA h_vv ((Fine.pairOpenedAct R hV hp P pass B).adjoint_mem hc) hc
  rw [Fine.fullMember_adjoint hcard hA h_vv hc] at h
  exact (h.symm.trans (congrArg (Fine.fullMember R hV hp P pass B) e)).trans
    (Fine.fullMember_whiskerRight hcard hA h_vv rZ.proj rD.base)

end Laws

end Members

end SymPlGH.Evaluation.Odd.Record
