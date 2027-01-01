module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXNeutralRight

/-!
# The total grade readers of the odd strands commute with the adjacent actions of points from any object

Theorem 17.23 (`E_k` is even and commutes with the left action of `N`: `j` intertwines it with left host
multiplication by `iota(a)`, of total grade zero for `a` in `N`, and the host product respects total grade),
Lemma 17.16 (the odd part of the neutral algebra is `f^{m'}`).

The odd points of the neutral part at the fermionic cut are maps `z : W → A` from the fermion `W = f` rather than states
`𝟙 → A`. Their multiplications on the strand (`lmulAW`, `rmulAW`) and their actions on the odd strands (`leftActXW`,
`splitActXW`) are maps from `W ⊗ A`, `A ⊗ W`, `W ⊗ X` and `X ⊗ W`. A point in the range of the grade factor of the
neutral index multiplies every range of a grade factor into itself (`GradeTagsA.comm_neutralW`,
`neutral_comm_pinnedW`), whatever its source. The read projections of the pair are maps of the left actions on `X`
and of the right actions on its dual (`pairCloseR_leftActXW`, `leftActXW_pairOpenR`, `pairCloseR_splitActXW`,
`splitActXW_pairOpenR`). So the total grade reader of `X`, routed through the pair, commutes with the left action of
such a point, and that of the dual with its right action through the split (`pinned_readX_comm_leftActXW`,
`pinned_readX_comm_splitActXW`, `pinned_readX_comm_adjacentW`). For `W = 𝟙` these are item 1 for states. The
module laws hold for points as for states: a state and a point act on an odd strand as their product
(`leftActX_leftActXW`, `leftActXW_leftActX`, `splitActX_splitActXW`, `splitActXW_splitActX`), so a state commuting
with a point commutes with it in the actions (`leftActX_comm_leftActXW`, `splitActX_comm_splitActXW`), and the left
and right actions commute (`splitActX_comm_leftActXW`, `leftActX_comm_splitActXW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {Wd : Type} (words : Wd → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {W : Q}

/-- **Left multiplication of the strand by a point from an object.** -/
def lmulAW (z : W ⟶ R.w αA) : W ⊗ R.w αA ⟶ R.w αA := (z ▷ R.w αA) ≫ mulReadA P words R

/-- **Right multiplication of the strand by a point from an object.** -/
def rmulAW (z : W ⟶ R.w αA) : R.w αA ⊗ W ⟶ R.w αA := (R.w αA ◁ z) ≫ mulReadA P words R

/-- **The left action of a point from an object on an odd strand.** -/
def leftActXW (o : Bool) (z : W ⟶ R.w αA) :
    W ⊗ R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))) :=
  (z ▷ _) ≫ leftReadX P words R o

/-- **The right action of a point from an object on an odd strand through the split.** -/
def splitActXW (o : Bool) (z : W ⟶ R.w αA) :
    R.w (.letter (some (CompiledLetter.odd o))) ⊗ W ⟶ R.w (.letter (some (CompiledLetter.odd o))) :=
  (R.w (.letter (some (CompiledLetter.odd o))) ◁ z) ≫ d.adjoint (splitReadX P words R o)

/-- The read projection back from the pair carries the product on the first strand to the left action on `X`. -/
theorem pairCloseR_leftActXW (z : W ⟶ R.w αA) :
    (W ◁ pairCloseR P words R true) ≫ leftActXW P words R true z =
      (α_ W (R.w αA) (R.w αA)).inv ≫ (lmulAW P words R z ▷ R.w αA) ≫ pairCloseR P words R true := by
  unfold leftActXW lmulAW
  simp only [comp_whiskerRight, Category.assoc]
  rw [whisker_exchange_assoc, pairCloseR_leftReadX, associator_inv_naturality_left_assoc]

/-- The read projection into the pair carries the left action on `X` to the product on the first strand. -/
theorem leftActXW_pairOpenR (z : W ⟶ R.w αA) :
    leftActXW P words R true z ≫ pairOpenR P words R true =
      (W ◁ pairOpenR P words R true) ≫ (α_ W (R.w αA) (R.w αA)).inv ≫ (lmulAW P words R z ▷ R.w αA) := by
  unfold leftActXW lmulAW
  simp only [comp_whiskerRight, Category.assoc]
  rw [leftReadX_pairOpenR, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc]

/-- The read projection of the dual back from the pair carries the product on the second strand to the split's right
action. -/
theorem pairCloseR_splitActXW (z : W ⟶ R.w αA) :
    (pairCloseR P words R false ▷ W) ≫ splitActXW P words R false z =
      (α_ (R.w αA) (R.w αA) W).hom ≫ (R.w αA ◁ rmulAW P words R z) ≫ pairCloseR P words R false := by
  unfold splitActXW rmulAW
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, pairCloseR_splitReadX, associator_naturality_right_assoc]

/-- The read projection of the dual into the pair carries the split's right action to the product on the second
strand. -/
theorem splitActXW_pairOpenR (z : W ⟶ R.w αA) :
    splitActXW P words R false z ≫ pairOpenR P words R false =
      (pairOpenR P words R false ▷ W) ≫ (α_ (R.w αA) (R.w αA) W).hom ≫ (R.w αA ◁ rmulAW P words R z) := by
  unfold splitActXW rmulAW
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [splitReadX_pairOpenR, whisker_exchange_assoc, associator_naturality_right_assoc]


/-! ## Products with points from an object and the module laws -/

/-- **The product of a point from an object with a state**, `z b`. -/
def prodWS (z : W ⟶ R.w αA) (b : 𝟙_ Q ⟶ R.w αA) : W ⟶ R.w αA := (ρ_ W).inv ≫ (z ⊗ₘ b) ≫ mulReadA P words R

/-- **The product of a state with a point from an object**, `b z`. -/
def prodSW (b : 𝟙_ Q ⟶ R.w αA) (z : W ⟶ R.w αA) : W ⟶ R.w αA := (λ_ W).inv ≫ (b ⊗ₘ z) ≫ mulReadA P words R

/-- The left action of a state followed by the left action of a point is the left action of their product. -/
theorem leftActX_leftActXW (o : Bool) (b : 𝟙_ Q ⟶ R.w αA) (z : W ⟶ R.w αA) :
    (W ◁ leftActX P words R o b) ≫ leftActXW P words R o z = leftActXW P words R o (prodWS P words R z b) := by
  rw [leftActX_eq]
  unfold leftActXW prodWS
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  conv_lhs => simp only [whisker_exchange_assoc]
  rw [leftReadX_assoc, MonoidalCategory.tensorHom_def]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- The left action of a point followed by the left action of a state is the left action of their product. -/
theorem leftActXW_leftActX (o : Bool) (b : 𝟙_ Q ⟶ R.w αA) (z : W ⟶ R.w αA) :
    leftActXW P words R o z ≫ leftActX P words R o b = leftActXW P words R o (prodSW P words R b z) := by
  rw [leftActX_eq]
  unfold leftActXW prodSW
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftReadX_assoc, MonoidalCategory.tensorHom_def']
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- **A state commuting with a point commutes with it in the left actions on an odd strand.** -/
theorem leftActX_comm_leftActXW (o : Bool) (b : 𝟙_ Q ⟶ R.w αA) (z : W ⟶ R.w αA)
    (h : prodWS P words R z b = prodSW P words R b z) :
    (W ◁ leftActX P words R o b) ≫ leftActXW P words R o z = leftActXW P words R o z ≫ leftActX P words R o b := by
  rw [leftActX_leftActXW, leftActXW_leftActX, h]

/-- **The split's right action of a state commutes with the left action of a point.** -/
theorem splitActX_comm_leftActXW (o : Bool) (b : 𝟙_ Q ⟶ R.w αA) (z : W ⟶ R.w αA) :
    (W ◁ splitActX P words R o b) ≫ leftActXW P words R o z = leftActXW P words R o z ≫ splitActX P words R o b := by
  rw [splitActX_eq]
  unfold leftActXW
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  conv_lhs => simp only [whisker_exchange_assoc]
  conv_rhs => rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, leftReadX_split]
  monoidal

/-- The split's right action of a state followed by that of a point is the split's right action of their product. -/
theorem splitActX_splitActXW (o : Bool) (b : 𝟙_ Q ⟶ R.w αA) (z : W ⟶ R.w αA) :
    (splitActX P words R o b ▷ W) ≫ splitActXW P words R o z = splitActXW P words R o (prodSW P words R b z) := by
  rw [splitActX_eq]
  unfold splitActXW prodSW
  simp only [comp_whiskerRight, Category.assoc]
  conv_lhs => simp only [← whisker_exchange_assoc]
  rw [splitReadX_assoc, MonoidalCategory.tensorHom_def']
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- The split's right action of a point followed by that of a state is the split's right action of their product. -/
theorem splitActXW_splitActX (o : Bool) (b : 𝟙_ Q ⟶ R.w αA) (z : W ⟶ R.w αA) :
    splitActXW P words R o z ≫ splitActX P words R o b = splitActXW P words R o (prodWS P words R z b) := by
  rw [splitActX_eq]
  unfold splitActXW prodWS
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, splitReadX_assoc, MonoidalCategory.tensorHom_def]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- **A state commuting with a point commutes with it in the split's right actions on an odd strand.** -/
theorem splitActX_comm_splitActXW (o : Bool) (b : 𝟙_ Q ⟶ R.w αA) (z : W ⟶ R.w αA)
    (h : prodWS P words R z b = prodSW P words R b z) :
    (splitActX P words R o b ▷ W) ≫ splitActXW P words R o z =
      splitActXW P words R o z ≫ splitActX P words R o b := by
  rw [splitActX_splitActXW, splitActXW_splitActX, h]

/-- **The left action of a state commutes with the split's right action of a point.** -/
theorem leftActX_comm_splitActXW (o : Bool) (b : 𝟙_ Q ⟶ R.w αA) (z : W ⟶ R.w αA) :
    (leftActX P words R o b ▷ W) ≫ splitActXW P words R o z = splitActXW P words R o z ≫ leftActX P words R o b := by
  rw [leftActX_eq]
  unfold splitActXW
  simp only [comp_whiskerRight, Category.assoc]
  conv_lhs => simp only [← whisker_exchange_assoc]
  rw [leftReadX_split]
  conv_rhs => rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  monoidal

section Fibres

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab)

/-- **A point from an object in the range of the neutral grade factor multiplies every range of a grade factor into
itself** (Lemma 17.19), on both sides. -/
theorem GradeFactorsA.comm_neutralW {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)}
    (HG : GradeFactorsA P words R gr) {mulIdx : Fin D → Fin D → Fin D}
    (hmul : GradedMulR P words R gr mulIdx) {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
    {z : W ⟶ R.w αA} (hz : z ≫ gr t₀ = z) (t : Fin D) :
    (W ◁ gr t) ≫ lmulAW P words R z = lmulAW P words R z ≫ gr t ∧
      (gr t ▷ W) ≫ rmulAW P words R z = rmulAW P words R z ≫ gr t := by
  have gl : ∀ k, (gr t₀ ⊗ₘ gr k) ≫ mulReadA P words R ≫ gr t =
      if k = t then (gr t₀ ⊗ₘ gr k) ≫ mulReadA P words R else 0 := by
    intro k
    have h := hmul t₀ k
    rw [hl k] at h
    split_ifs with hk
    · subst hk
      exact h
    · rw [← Category.assoc, ← h, Category.assoc, Category.assoc, HG.orth k t hk, Limits.comp_zero,
        Limits.comp_zero]
  have gr' : ∀ k, (gr k ⊗ₘ gr t₀) ≫ mulReadA P words R ≫ gr t =
      if k = t then (gr k ⊗ₘ gr t₀) ≫ mulReadA P words R else 0 := by
    intro k
    have h := hmul k t₀
    rw [hr k] at h
    split_ifs with hk
    · subst hk
      exact h
    · rw [← Category.assoc, ← h, Category.assoc, Category.assoc, HG.orth k t hk, Limits.comp_zero,
        Limits.comp_zero]
  have tot : ∑ k, gr k = 𝟙 (R.w αA) := HG.total
  constructor
  · have e1 : lmulAW P words R z ≫ gr t =
        ∑ k, (z ▷ R.w αA) ≫ (gr t₀ ⊗ₘ gr k) ≫ mulReadA P words R ≫ gr t := by
      unfold lmulAW
      conv_lhs => rw [← hz, ← Category.id_comp (mulReadA P words R), ← MonoidalCategory.whiskerLeft_id, ← tot,
        whiskerLeft_sum]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, comp_whiskerRight, Category.assoc,
        MonoidalCategory.tensorHom_def]
    have e2 : (W ◁ gr t) ≫ lmulAW P words R z = (z ▷ R.w αA) ≫ (gr t₀ ⊗ₘ gr t) ≫ mulReadA P words R := by
      unfold lmulAW
      rw [whisker_exchange_assoc]
      conv_lhs => rw [← hz]
      simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.tensorHom_def]
    rw [e1, e2, Finset.sum_eq_single t (fun k _ hk => by rw [gl k]; simp [hk])
      (fun h => absurd (Finset.mem_univ t) h), gl t]
    simp
  · have e1 : rmulAW P words R z ≫ gr t =
        ∑ k, (R.w αA ◁ z) ≫ (gr k ⊗ₘ gr t₀) ≫ mulReadA P words R ≫ gr t := by
      unfold rmulAW
      conv_lhs => rw [← hz, ← Category.id_comp (mulReadA P words R), ← id_whiskerRight, ← tot, sum_whiskerRight]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        MonoidalCategory.tensorHom_def']
    have e2 : (gr t ▷ W) ≫ rmulAW P words R z = (R.w αA ◁ z) ≫ (gr t ⊗ₘ gr t₀) ≫ mulReadA P words R := by
      unfold rmulAW
      rw [← whisker_exchange_assoc]
      conv_lhs => rw [← hz]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, MonoidalCategory.tensorHom_def']
    rw [e1, e2, Finset.sum_eq_single t (fun k _ hk => by rw [gr' k]; simp [hk])
      (fun h => absurd (Finset.mem_univ t) h), gr' t]
    simp

/-- The same with grade factors carrying label supports. -/
theorem GradeTagsA.comm_neutralW {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)} {shift : Fin D → Lab → Lab}
    (HG : GradeTagsA P words R Pl gr shift) {mulIdx : Fin D → Fin D → Fin D}
    (hmul : GradedMulR P words R gr mulIdx) {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
    {z : W ⟶ R.w αA} (hz : z ≫ gr t₀ = z) (t : Fin D) :
    (W ◁ gr t) ≫ lmulAW P words R z = lmulAW P words R z ≫ gr t ∧
      (gr t ▷ W) ≫ rmulAW P words R z = rmulAW P words R z ≫ gr t :=
  GradeFactorsA.comm_neutralW P words R HG.factors hmul hl hr hz t

/-- **A point from an object in the range of the neutral pin multiplies every pinned grade reader of the strand into
itself**, on both sides Lemma 17.19. -/
theorem neutral_comm_pinnedW_ofF {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D) {cg : ℂ}
    (HG : GradeFactorsA P words R (fun t => cg • statePinA P words R O t))
    {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR P words R (fun t => cg • statePinA P words R O t) mulIdx)
    {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k) (z : W ⟶ R.w αA)
    (hz : z ≫ (cg • statePinA P words R O t₀) = z) (g : Fin D) :
    ((W ◁ R.pinned O (stateReadA P words) g) ≫ lmulAW P words R z =
        lmulAW P words R z ≫ R.pinned O (stateReadA P words) g) ∧
      ((R.pinned O (stateReadA P words) g ▷ W) ≫ rmulAW P words R z =
        rmulAW P words R z ≫ R.pinned O (stateReadA P words) g) := by
  by_cases hcg : cg = 0
  · have hz0 : z = 0 := by rw [← hz, hcg, zero_smul, Limits.comp_zero]
    subst hz0
    simp [lmulAW, rmulAW]
  · have h := GradeFactorsA.comm_neutralW P words R HG hgm hl hr hz g
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      Linear.smul_comp, Linear.comp_smul] at h
    rw [GeneratedReading.pinned_eq_pin]
    exact ⟨smul_right_injective _ hcg h.1, smul_right_injective _ hcg h.2⟩

end Fibres

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D)

/-- **The total grade reader of `X` commutes with the left action of a point from an object commuting with the grade
readers of the strand** Theorem 17.23. -/
theorem pinned_readX_comm_leftActXW (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ}
    (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) (z : W ⟶ R.w αA)
    (hz : ∀ g, (W ◁ R.pinned O (stateReadA P words) g) ≫ lmulAW P words R z =
      lmulAW P words R z ≫ R.pinned O (stateReadA P words) g) (k : Fin D) :
    (W ◁ R.pinned O (stateReadX P words true) k) ≫ leftActXW P words R true z =
      leftActXW P words R true z ≫ R.pinned O (stateReadX P words true) k := by
  have hT : (W ◁ ∑ gh ∈ Finset.univ.filter (fun gh : Fin D × Fin D => add gh.1 gh.2 = k),
      R.pinned O (stateReadA P words) gh.1 ⊗ₘ R.pinned O (stateReadA P words) gh.2) ≫
        (α_ W (R.w αA) (R.w αA)).inv ≫ (lmulAW P words R z ▷ R.w αA) =
      (α_ W (R.w αA) (R.w αA)).inv ≫ (lmulAW P words R z ▷ R.w αA) ≫
        ∑ gh ∈ Finset.univ.filter (fun gh : Fin D × Fin D => add gh.1 gh.2 = k),
          R.pinned O (stateReadA P words) gh.1 ⊗ₘ R.pinned O (stateReadA P words) gh.2 := by
    simp only [whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun gh _ => ?_
    rw [← id_tensorHom, associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, id_tensorHom, hz, Category.id_comp, Category.comp_id]
  rw [stateReadX_pinned_routed P words R O true hpass hc hadd k, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul]
  congr 1
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [pairCloseR_leftActXW, reassoc_of% hT, reassoc_of% (leftActXW_pairOpenR P words R z)]

/-- **The total grade reader of the dual commutes with the split's right action of a point from an object commuting
with the grade readers of the strand** Theorem 17.23. -/
theorem pinned_readX_comm_splitActXW (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ}
    (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) (z : W ⟶ R.w αA)
    (hz : ∀ g, (R.pinned O (stateReadA P words) g ▷ W) ≫ rmulAW P words R z =
      rmulAW P words R z ≫ R.pinned O (stateReadA P words) g) (k : Fin D) :
    (R.pinned O (stateReadX P words false) k ▷ W) ≫ splitActXW P words R false z =
      splitActXW P words R false z ≫ R.pinned O (stateReadX P words false) k := by
  have hT : ((∑ gh ∈ Finset.univ.filter (fun gh : Fin D × Fin D => add gh.1 gh.2 = k),
      R.pinned O (stateReadA P words) gh.1 ⊗ₘ R.pinned O (stateReadA P words) gh.2) ▷ W) ≫
        (α_ (R.w αA) (R.w αA) W).hom ≫ (R.w αA ◁ rmulAW P words R z) =
      (α_ (R.w αA) (R.w αA) W).hom ≫ (R.w αA ◁ rmulAW P words R z) ≫
        ∑ gh ∈ Finset.univ.filter (fun gh : Fin D × Fin D => add gh.1 gh.2 = k),
          R.pinned O (stateReadA P words) gh.1 ⊗ₘ R.pinned O (stateReadA P words) gh.2 := by
    simp only [sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun gh _ => ?_
    rw [← tensorHom_id, associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_id, hz, Category.id_comp, Category.comp_id]
  rw [stateReadX_pinned_routed P words R O false hpass hc hadd k, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul]
  congr 1
  simp only [comp_whiskerRight, Category.assoc]
  rw [pairCloseR_splitActXW, reassoc_of% hT, reassoc_of% (splitActXW_pairOpenR P words R z)]

/-- **The total grade readers of the odd strands commute with the adjacent actions of a point from an object in the
range of the neutral pin** Theorem 17.23: the left action on `X` and the split's right action on its dual. -/
theorem pinned_readX_comm_adjacentW_ofF {cg : ℂ}
    (HG : GradeFactorsA P words R (fun t => cg • statePinA P words R O t))
    {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR P words R (fun t => cg • statePinA P words R O t) mulIdx)
    {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
    (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ} (hc : c ≠ 0)
    {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) (z : W ⟶ R.w αA)
    (hz : z ≫ (cg • statePinA P words R O t₀) = z) (k : Fin D) :
    ((W ◁ R.pinned O (stateReadX P words true) k) ≫ leftActXW P words R true z =
        leftActXW P words R true z ≫ R.pinned O (stateReadX P words true) k) ∧
      ((R.pinned O (stateReadX P words false) k ▷ W) ≫ splitActXW P words R false z =
        splitActXW P words R false z ≫ R.pinned O (stateReadX P words false) k) :=
  ⟨pinned_readX_comm_leftActXW P words R O hpass hc hadd z
      (fun g => (neutral_comm_pinnedW_ofF P words R O HG hgm hl hr z hz g).1) k,
    pinned_readX_comm_splitActXW P words R O hpass hc hadd z
      (fun g => (neutral_comm_pinnedW_ofF P words R O HG hgm hl hr z hz g).2) k⟩

end SymPlGH.Evaluation.Ordinary.Palette
