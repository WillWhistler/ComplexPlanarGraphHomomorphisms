module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeData
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CutGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutSlots
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The coherent matrix-unit gauge at the cut as gauge data of the tags

See Lemma 17.27.

The data of a coherent matrix-unit gauge (`CutGaugeM`) live on `A` and on the typed `X` and its dual; extended by a
default to the other letters (`mergeAX`) they give uniform data of the coordinates: the row and column indices, the
blocks (on `A` the blocks of its tag), the multiplicity numbers (on `A` a constant) and the liveness (every coordinate
of `A` is live, those of a typed `X` are live when they span its read projection, `cutM_liveA`, `cutM_projX`). The
numbers of the coordinates of `A` are the pairs of their indices (`multMU`). With the tags of `A` in the gauge and the
only tag of every other letter (`cutFam`) these are gauge data of the tags (`gaugeTagsM`) when the tags of `A` have
multiplicity the square of the size of the blocks. The indices of a live coordinate take every pair of values beside
its core at live coordinates, and with the core determine the coordinates (`cutM_hexM`, `cutM_hinjA`, `cutM_hinjX`),
and the units in the gauge are the indicators of the moves of the indices of the live coordinates (`cutM_hL`,
`cutM_hR`): the hypotheses of the index slots at the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix SymPlGH.Evaluation.Odd.Overlap.ShiftClock
open scoped Matrix BigOperators

section Merge

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {R : RegularFibre F J₀} (σ' : Fin T.letters → ι)

open scoped Notation.LA_strands

open Classical in
/-- **A function of the coordinates of `A` and of the typed `X` and its dual**, extended by a default value to the
other letters. -/
def mergeAX {α : Type} (fA : ∀ l m : J₀, R.Idx (.letter LA) l m → α)
    (fX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → α) (dflt : α) :
    ∀ y (l m : J₀), R.Idx (.letter y) l m → α :=
  fun y => if hA : y = LA then by subst hA; exact fA
    else if hT : y = letterX ρ σ' true then by subst hT; exact fX true
    else if hF : y = letterX ρ σ' false then by subst hF; exact fX false
    else fun _ _ _ => dflt

variable {α : Type} (fA : ∀ l m : J₀, R.Idx (.letter LA) l m → α)
  (fX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → α) (dflt : α)

/-- The merged gauge family at the strand letter is the strand family. -/
theorem mergeAX_A : mergeAX ρ σ' fA fX dflt LA = fA := by
  unfold mergeAX
  exact dite_eq_left rfl

/-- The palette letter of a typed `X` is not that of `A`. -/
theorem letterX_ne_A (hσ : Function.Injective σ') (b : Bool) : letterX ρ σ' b ≠ LA := fun h =>
  letter_odd_ne_even ρ b (hσ (Option.some.inj h))

/-- The palette letters of the typed `X` and of its dual differ. -/
theorem letterX_false_ne_true (hσ : Function.Injective σ') : letterX ρ σ' false ≠ letterX ρ σ' true := fun h => by
  have := ρ.letter_injective (hσ (Option.some.inj h))
  simp at this

/-- The merged gauge family at an odd letter is the odd family. -/
theorem mergeAX_X (hσ : Function.Injective σ') (b : Bool) : mergeAX ρ σ' fA fX dflt (letterX ρ σ' b) = fX b := by
  unfold mergeAX
  cases b
  · rw [dite_eq_right (letterX_ne_A ρ σ' hσ false), dite_eq_right (letterX_false_ne_true ρ σ' hσ)]
    exact dite_eq_left rfl
  · rw [dite_eq_right (letterX_ne_A ρ σ' hσ true)]
    exact dite_eq_left rfl

open Classical in
/-- **The numbers of the coordinates at the cut with matrix indices**: on `A` the pair of its row and column indices,
whose tags have multiplicity the square of the size of the blocks (`hMA`), on the other letters their numbering. -/
def multMU {B : ℕ} {M : Option ι → ℕ} (hMA : M LA = B * B)
    (hM : ∀ y, y ≠ LA → ∀ l l', Fintype.card (R.Idx (.letter y) l l') ≤ M y)
    (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B) : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y) :=
  fun y l l' i => if h : y = LA then by
      subst h
      exact Fin.cast hMA.symm (finProdFinEquiv (rowA l l' i, colA l l' i))
    else Fin.castLE (hM y h l l') (Fintype.equivFin _ i)

/-- At the strand letter, the multiplicity index of `i` is the encoding of its row and column in
    `Fin (B * B)`, cast along `hMA`. -/
theorem multMU_A {B : ℕ} {M : Option ι → ℕ} (hMA : M LA = B * B)
    (hM : ∀ y, y ≠ LA → ∀ l l', Fintype.card (R.Idx (.letter y) l l') ≤ M y)
    (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B) (l l' : J₀) (i : R.Idx (.letter LA) l l') :
    multMU ρ σ' hMA hM rowA colA LA l l' i = Fin.cast hMA.symm (finProdFinEquiv (rowA l l' i, colA l l' i)) := by
  unfold multMU
  exact dite_eq_left rfl

/-- At a letter other than the strand, the multiplicity index is the enumeration of the fibre
    index, cast into `M y`. -/
theorem multMU_ne {B : ℕ} {M : Option ι → ℕ} (hMA : M LA = B * B)
    (hM : ∀ y, y ≠ LA → ∀ l l', Fintype.card (R.Idx (.letter y) l l') ≤ M y)
    (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B) {y : Option ι} (hy : y ≠ LA) (l l' : J₀)
    (i : R.Idx (.letter y) l l') :
    multMU ρ σ' hMA hM rowA colA y l l' i = Fin.castLE (hM y hy l l') (Fintype.equivFin _ i) := by
  unfold multMU
  exact dite_eq_right hy

end Merge

section GaugeM

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} [NeZero N] {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {d : ℕ} (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (σ' : Fin T.letters → ι)
  (LB : LetterBends ρ F σ')
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  {M : Option ι → ℕ} (grOf : ∀ y, Gy y → G) (tagged : Option ι → Prop)
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B K : ℕ} [NeZero B]
  (ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  (ιg : Gy (someL σ' (ρ.letter .even)) → Gy (someL σ' (ρ.letter .even)))
  (blkOf : Gy (someL σ' (ρ.letter .even)) → Blk × Blk)
  (PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m) (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ)
  (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  (famA : ∀ l m : J₀, R.Idx (.letter (someL σ' (ρ.letter .even))) l m → Gy (someL σ' (ρ.letter .even)))
  (rowA colA : ∀ l m : J₀, R.Idx (.letter (someL σ' (ρ.letter .even))) l m → Fin B)
  (blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk)
  (rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B)
  (multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K)
  (liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool)
  (πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l)
  (dflt : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y) (m₀ : Fin K)

open scoped Notation.LA_strands Notation.FamM Notation.RowM_ColM_etc

set_option hygiene false in
local notation "LiveM" => mergeAX ρ σ' (fun _ _ _ => true) liveX true

open scoped Notation.GM

variable [NeZero d]

/-- **The coherent matrix-unit gauge at the cut gives gauge data of the tags** (Lemma 17.27): with the tags of `A` of
multiplicity the square of the size of the blocks (`hMA`), the identity on the other letters (`hone`, one tag `hsub`),
at most `M` coordinates of the other letters at a pair of labels (`hM`), and the facts `hsortTagged`, `htagGrade`,
`hxShift`, `hlines` of the record, which do not involve the gauge. -/
theorem gaugeTagsM (TF : TagFamilies R Gy Tf M grOf tagged) (hMA : M LA = B * B)
    (hone : ∀ y, y ≠ LA → ∀ g a b, Tf y g a b = 1) (hsub : ∀ y, y ≠ LA → Subsingleton (Gy y))
    (hM : ∀ y, y ≠ LA → ∀ l l', Fintype.card (R.Idx (.letter y) l l') ≤ M y) (hGM : GM)
    (hsortTagged : ∀ x, IsSortT ρ x → (∀ b, ρ.letter (.odd b) ≠ x) → tagged (someL σ' x))
    (htagGrade : ∀ x v, IsSortT ρ x → (∀ b, ρ.letter (.odd b) ≠ x) → grOf (someL σ' x) (tagIx x v) = tagTr v)
    (hxShift : ∀ b (l l' : J₀), R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l' → trXL b l l' • l = l')
    (hlines : LineDims ρ lineR P.fibre (someL σ')) :
    GaugeTags ρ tagTr lineR trXL P (FibreGauge.ofLetters R V hGM.unitary) σ' Tf grOf tagged FamM
      (multMU ρ σ' hMA hM rowA colA) tagIx := by
  classical
  refine ⟨TF, fun y g a b => ?_, fun y l l' i j hf hm => ?_, fun y l l' i => ?_, hsortTagged, htagGrade, hxShift,
    hlines⟩
  · by_cases hy : y = LA
    · subst hy
      rw [cutFam_A]
      exact hGM.diag_a g a b
    · have := hsub y hy
      rw [cutFam_ne ρ σ' famA dflt hy]
      show V y a b * Tf y g a b * (V y a b)ᴴ = _
      rw [hone y hy, Matrix.mul_one, (hGM.unitary y a b).2]
      have e : (fun i => if dflt y a b i = g then (1 : ℂ) else 0) = fun _ => 1 :=
        funext fun i => ite_eq_left (Subsingleton.elim _ _)
      rw [e, Matrix.diagonal_one]
  · by_cases hy : y = LA
    · subst hy
      rw [cutFam_A] at hf
      rw [multMU_A, multMU_A] at hm
      have e := finProdFinEquiv.injective (Fin.cast_injective _ hm)
      simp only [Prod.mk.injEq] at e
      exact hGM.injA l l' i j hf e.1 e.2
    · rw [multMU_ne ρ σ' hMA hM rowA colA hy, multMU_ne ρ σ' hMA hM rowA colA hy] at hm
      exact (Fintype.equivFin _).injective (Fin.castLE_injective _ hm)
  · by_cases hy : y = LA
    · subst hy
      rw [cutFam_A]
      intro h0
      have e := congrFun (congrFun (hGM.diag_a (famA l l' i) l l') i) i
      rw [h0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, Matrix.diagonal_apply_eq, ite_eq_left rfl] at e
      exact zero_ne_one e
    · rw [hone y hy]
      intro h0
      have e := congrFun (congrFun h0 i) i
      rw [Matrix.one_apply_eq, Matrix.zero_apply] at e
      exact one_ne_zero e

/-- **Every coordinate of `A` is live** at the cut. -/
theorem cutM_liveA (l l' : J₀) (c : R.Idx (.letter LA) l l') : LiveM LA l l' c = true := by
  rw [mergeAX_A]

/-- **The liveness of the coordinates of a typed `X`** at the cut is that of the gauge. -/
theorem cutM_liveX (hσ : Function.Injective σ') (b : Bool) : LiveM (letterX ρ σ' b) = liveX b :=
  mergeAX_X ρ σ' _ _ _ hσ b

/-- **The read projection of a typed `X` in the gauge is the indicator of the live coordinates** at the cut. -/
theorem cutM_projX (hσ : Function.Injective σ') (hGM : GM) (b : Bool) (l m : J₀) :
    V (letterX ρ σ' b) l m * PX b l m * (V (letterX ρ σ' b) l m)ᴴ =
      Matrix.diagonal fun c => if LiveM (letterX ρ σ' b) l m c = true then 1 else 0 := by
  rw [cutM_liveX ρ σ' liveX hσ b]
  exact hGM.projX b l m

/-- **The indices of a live coordinate take every pair of values beside its core at live coordinates** at the cut: the
rows and the columns of a coordinate of `A` occur beside its tag, and those of a live coordinate of a typed `X` beside
its blocks and multiplicity number. -/
theorem cutM_hexM (hσ : Function.Injective σ') (hsub : ∀ y, y ≠ LA → Subsingleton (Gy y)) (hGM : GM) :
    ∀ x, ActsT ρ x → ∀ (l l' : J₀) (c : R.Idx (.letter (someL σ' x)) l l') (r q : Fin B),
      LiveM _ l l' c = true → ∃ c', LiveM _ l l' c' = true ∧ FamM _ l l' c' = FamM _ l l' c ∧
        BlkM _ l l' c' = BlkM _ l l' c ∧ MultXM _ l l' c' = MultXM _ l l' c ∧ RowM _ l l' c' = r ∧
        ColM _ l l' c' = q := by
  rintro x (rfl | ⟨b, rfl⟩) l l' c r q hl
  · obtain ⟨c₁, h1, h2, h3⟩ := hGM.rowsA l l' c r
    obtain ⟨c₂, h4, h5, h6⟩ := hGM.colsA l l' c₁ q
    refine ⟨c₂, cutM_liveA ρ σ' liveX l l' c₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cutFam_A, h4, h1]
    · rw [mergeAX_A]
      show blkOf (famA l l' c₂) = blkOf (famA l l' c)
      rw [h4, h1]
    · rw [mergeAX_A]
    · rw [mergeAX_A, h5, h2]
    · rw [mergeAX_A, h6]
  · have hlX : liveX b l l' c = true := by
      have e := hl
      rw [show LiveM (letterX ρ σ' b) = liveX b from cutM_liveX ρ σ' liveX hσ b] at e
      exact e
    obtain ⟨c₁, hl1, h1, h2, h3, h4⟩ := hGM.rowsX b l l' c r hlX
    obtain ⟨c₂, hl2, h5, h6, h7, h8⟩ := hGM.colsX b l l' c₁ q hl1
    have hy : someL σ' (ρ.letter (.odd b)) ≠ LA := letterX_ne_A ρ σ' hσ b
    have := hsub _ hy
    refine ⟨c₂, ?_, Subsingleton.elim _ _, ?_, ?_, ?_, ?_⟩
    · rw [show LiveM (letterX ρ σ' b) = liveX b from cutM_liveX ρ σ' liveX hσ b]
      exact hl2
    · show mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf (tagIx (ρ.letter .even) 0))
        (letterX ρ σ' b) l l' c₂ = mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX
          (blkOf (tagIx (ρ.letter .even) 0)) (letterX ρ σ' b) l l' c
      rw [mergeAX_X ρ σ' _ _ _ hσ b, h5, h1]
    · show mergeAX ρ σ' (fun _ _ _ => m₀) multX m₀ (letterX ρ σ' b) l l' c₂ =
        mergeAX ρ σ' (fun _ _ _ => m₀) multX m₀ (letterX ρ σ' b) l l' c
      rw [mergeAX_X ρ σ' _ _ _ hσ b, h8, h4]
    · show mergeAX ρ σ' rowA rowX 0 (letterX ρ σ' b) l l' c₂ = r
      rw [mergeAX_X ρ σ' _ _ _ hσ b, h6, h2]
    · show mergeAX ρ σ' colA colX 0 (letterX ρ σ' b) l l' c₂ = q
      rw [mergeAX_X ρ σ' _ _ _ hσ b, h7]

/-- **The tag and the indices determine a coordinate of `A` at the cut.** -/
theorem cutM_hinjA (hGM : GM) (l l' : J₀) (i j : R.Idx (.letter LA) l l') (hf : FamM _ l l' i = FamM _ l l' j)
    (hr : RowM _ l l' i = RowM _ l l' j) (hc : ColM _ l l' i = ColM _ l l' j) : i = j := by
  rw [cutFam_A] at hf
  rw [mergeAX_A] at hr hc
  exact hGM.injA l l' i j hf hr hc

/-- **The blocks, the indices and the multiplicity number determine a coordinate of a typed `X` at the cut.** -/
theorem cutM_hinjX (hσ : Function.Injective σ') (hGM : GM) (b : Bool) (l l' : J₀)
    (i j : R.Idx (.letter (letterX ρ σ' b)) l l') (hb : BlkM _ l l' i = BlkM _ l l' j)
    (hr : RowM _ l l' i = RowM _ l l' j) (hc : ColM _ l l' i = ColM _ l l' j)
    (hm : MultXM _ l l' i = MultXM _ l l' j) : i = j := by
  rw [mergeAX_X ρ σ' _ _ _ hσ b] at hb hr hc hm
  exact hGM.injX b l l' i j hb hr hc hm

/-- **The left units in the gauge are the indicators of the moves of the row indices of the live coordinates** at the
cut. -/
theorem cutM_hL (hσ : Function.Injective σ') (hsub : ∀ y, y ≠ LA → Subsingleton (Gy y)) (hGM : GM) :
    ∀ x, ActsT ρ x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
      (FibreGauge.ofLetters R V hGM.unitary).U (.letter (someL σ' x)) a b * ML (someL σ' x) i r s a b *
          ((FibreGauge.ofLetters R V hGM.unitary).U (.letter (someL σ' x)) a b)ᴴ =
        Matrix.of fun c' c => if LiveM _ a b c = true ∧ (BlkM _ a b c).1 = i ∧ RowM _ a b c = s ∧
          LiveM _ a b c' = true ∧ FamM _ a b c' = FamM _ a b c ∧ BlkM _ a b c' = BlkM _ a b c ∧
          MultXM _ a b c' = MultXM _ a b c ∧ ColM _ a b c' = ColM _ a b c ∧ RowM _ a b c' = r then 1 else 0 := by
  rintro x (rfl | ⟨o, rfl⟩) i r s a b
  · show V LA a b * ML LA i r s a b * (V LA a b)ᴴ = _
    rw [hGM.leftA i r s a b]
    ext c' c
    simp only [Matrix.of_apply, cutFam_A, mergeAX_A]
    refine if_congr ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨by trivial, h1, h2, by trivial, h3, by rw [h3], trivial, h5, h4⟩,
      fun ⟨_, h1, h2, _, h3, _, _, h5, h4⟩ => ⟨h1, h2, h3, h4, h5⟩⟩ rfl rfl
  · have hy : someL σ' (ρ.letter (.odd o)) ≠ LA := letterX_ne_A ρ σ' hσ o
    have := hsub _ hy
    show V (letterX ρ σ' o) a b * ML (letterX ρ σ' o) i r s a b * (V (letterX ρ σ' o) a b)ᴴ = _
    rw [hGM.leftX o i r s a b]
    ext c' c
    simp only [Matrix.of_apply]
    rw [mergeAX_X ρ σ' _ _ _ hσ o, mergeAX_X ρ σ' _ _ _ hσ o, mergeAX_X ρ σ' _ _ _ hσ o,
      mergeAX_X ρ σ' _ _ _ hσ o, mergeAX_X ρ σ' _ _ _ hσ o]
    refine if_congr ⟨fun ⟨l1, h1, h2, l2, h3, h4, h5, h6⟩ =>
        ⟨l1, h1, h2, l2, Subsingleton.elim _ _, h3, h6, h5, h4⟩,
      fun ⟨l1, h1, h2, l2, _, h3, h6, h5, h4⟩ => ⟨l1, h1, h2, l2, h3, h4, h5, h6⟩⟩ rfl rfl

/-- **The right units in the gauge are the indicators of the moves of the column indices of the live coordinates** at
the cut. -/
theorem cutM_hR (hσ : Function.Injective σ') (hsub : ∀ y, y ≠ LA → Subsingleton (Gy y)) (hGM : GM) :
    ∀ x, ActsT ρ x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
      (FibreGauge.ofLetters R V hGM.unitary).U (.letter (someL σ' x)) a b * MR (someL σ' x) i r s a b *
          ((FibreGauge.ofLetters R V hGM.unitary).U (.letter (someL σ' x)) a b)ᴴ =
        Matrix.of fun c' c => if LiveM _ a b c = true ∧ (BlkM _ a b c).2 = i ∧ ColM _ a b c = r ∧
          LiveM _ a b c' = true ∧ FamM _ a b c' = FamM _ a b c ∧ BlkM _ a b c' = BlkM _ a b c ∧
          MultXM _ a b c' = MultXM _ a b c ∧ RowM _ a b c' = RowM _ a b c ∧ ColM _ a b c' = s then 1 else 0 := by
  rintro x (rfl | ⟨o, rfl⟩) i r s a b
  · show V LA a b * MR LA i r s a b * (V LA a b)ᴴ = _
    rw [hGM.rightA i r s a b]
    ext c' c
    simp only [Matrix.of_apply, cutFam_A, mergeAX_A]
    refine if_congr ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨by trivial, h1, h2, by trivial, h3, by rw [h3], trivial, h4, h5⟩,
      fun ⟨_, h1, h2, _, h3, _, _, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩ rfl rfl
  · have hy : someL σ' (ρ.letter (.odd o)) ≠ LA := letterX_ne_A ρ σ' hσ o
    have := hsub _ hy
    show V (letterX ρ σ' o) a b * MR (letterX ρ σ' o) i r s a b * (V (letterX ρ σ' o) a b)ᴴ = _
    rw [hGM.rightX o i r s a b]
    ext c' c
    simp only [Matrix.of_apply]
    rw [mergeAX_X ρ σ' _ _ _ hσ o, mergeAX_X ρ σ' _ _ _ hσ o, mergeAX_X ρ σ' _ _ _ hσ o,
      mergeAX_X ρ σ' _ _ _ hσ o, mergeAX_X ρ σ' _ _ _ hσ o]
    refine if_congr ⟨fun ⟨l1, h1, h2, l2, h3, h4, h5, h6⟩ =>
        ⟨l1, h1, h2, l2, Subsingleton.elim _ _, h3, h6, h4, h5⟩,
      fun ⟨l1, h1, h2, l2, _, h3, h6, h4, h5⟩ => ⟨l1, h1, h2, l2, h3, h4, h5, h6⟩⟩ rfl rfl

end GaugeM

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
