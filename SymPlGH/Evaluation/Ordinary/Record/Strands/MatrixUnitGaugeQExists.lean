module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeMult
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitSchurSign
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The coherent matrix-unit gauge of type Q on `A`

For type Q the same calculation is first done on the even matrix units: left and right multiplication by the two
odd generators are commuting odd involutions, and on each eigenspace an even basis is chosen with its image under $l$
as the odd basis; in coordinates $(\sigma,c,u)$, $l$ toggles $c$ and $r$ toggles it with sign $(-1)^\sigma$; the
corner twists at a unit, and a pure cup has entry $[c\in S][J(a)=\operatorname{rev}c]$ (Lemma 17.27).

A coherent matrix-unit gauge of the tags cut by a resolution of the multiplicity (`CutGaugeM` of `multTags`) is a
coherent matrix-unit gauge with multiplicity, its tag read as a pair (`cutGaugeMult_of_tags`), in which the
resolution is the coordinate projection of the multiplicity number (`gauge_res_diag`). Let `l` be a self-adjoint
involution of `A` commuting with the tags and the units and exchanging the two projections of the resolution. In the
gauge it is the identity on the rows and columns times a toggle of the multiplicity number with a phase
(`gaugeW_toggle`); multiplying the coordinates of the second copy by the conjugate phase (`gaugeQPhase`, `gaugeQ`)
makes it the plain toggle (`gaugeQ_leftQA`), keeps the resolution a coordinate projection (`gaugeQ_res`), and keeps the
gauge coherent (`cutGaugeMult_gaugeQ`): the units keep the tag and the multiplicity, so they see no phase. A second such
involution `r` commuting with `l` becomes the toggle with the sign `(-1)^σ` of the sector of the tag (`gaugeQSg`,
`gaugeQ_rightQA_sg`); when the cup slides `l` to the transposed `r`, the rephased cup is the partner matching with the
sign `(-1)^(σ c)` (`gaugeQ_cup`), so the sector read from the cup (`gaugeSgA`) is that of `r` (`gaugeQ_sgA_eq`,
`gaugeQ_rightQA`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum star_mem_algNum)
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (σ' : Fin T.letters → ι)
  (LB : LetterBends ρ F σ') {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  {G' : Type} [Fintype G'] [DecidableEq G']
  (TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
  (ιg : G' → G') (blkOf : G' → Blk × Blk) {K μ : ℕ}
  (PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ)

open scoped Notation.LA_strands

/-! ## The gauge with multiplicity from the gauge of the cut tags -/

/-- **In a coherent matrix-unit gauge of the tags cut by a resolution the sectors of the tags are zero**, the cup being
the plain partner matching. -/
theorem cutGaugeMult_of_tags_sgA (Pm : Fin μ → ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ)
    {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
    {fam₂ : ∀ l m : J₀, R.Idx (.letter LA) l m → G' × Fin μ} {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
    {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
    {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
    {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
    {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
    {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
    (hG : CutGaugeM ρ P σ' LB ML MR (multTags ρ σ' TA Pm) (fun g => (ιg g.1, g.2)) (fun g => blkOf g.1) PX V fam₂
      rowA colA blkX rowX colX multX liveX πX) (l m : J₀) (g : G') :
    gaugeSgA ρ P σ' LB V (fun l m c => (fam₂ l m c).1) l m g = 0 :=
  gaugeSgA_eq_zero ρ P σ' LB l m (fun x y => by rw [hG.cupA]; split_ifs <;> simp) g

/-- **A coherent matrix-unit gauge of the tags cut by a resolution is one with multiplicity**, the tag read as the
pair of a tag and a multiplicity number. -/
theorem cutGaugeMult_of_tags (Pm : Fin μ → ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ)
    (hsumP : ∀ l m, ∑ k, Pm k l m = 1)
    {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
    {fam₂ : ∀ l m : J₀, R.Idx (.letter LA) l m → G' × Fin μ} {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
    {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
    {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
    {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
    {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
    {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
    (hG : CutGaugeM ρ P σ' LB ML MR (multTags ρ σ' TA Pm) (fun g => (ιg g.1, g.2)) (fun g => blkOf g.1) PX V fam₂
      rowA colA blkX rowX colX multX liveX πX) :
    CutGaugeMult ρ P σ' LB ML MR TA ιg blkOf PX V (fun l m c => (fam₂ l m c).1) (fun l m c => (fam₂ l m c).2) rowA
      colA blkX rowX colX multX liveX πX := by
  classical
  have hT : ∀ g l m, TA g l m = ∑ k, multTags ρ σ' TA Pm (g, k) l m := fun g l m => by
    simp only [multTags, ← Matrix.mul_sum, hsumP, Matrix.mul_one]
  refine ⟨hG.unitary, hG.alg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hG.injX, hG.rowsX, hG.colsX, hG.leftX, hG.rightX,
    hG.projX, hG.partnerX, hG.livePartnerX, hG.cupX1, hG.cupX0, hG.lines⟩
  · intro g l m
    rw [hT, Matrix.mul_sum, Matrix.sum_mul]
    simp only [hG.diag_a]
    ext c₁ c₂
    rw [Matrix.sum_apply]
    simp only [Matrix.diagonal_apply]
    by_cases h : c₁ = c₂
    · subst h
      simp only [ite_true]
      rw [Finset.sum_eq_single (fam₂ l m c₁).2]
      · simp only [Prod.ext_iff, and_true]
      · intro k _ hk
        rw [ite_eq_right_iff]
        intro h
        exact absurd (congrArg Prod.snd h).symm hk
      · simp
    · simp only [h, ite_false, Finset.sum_const_zero]
  · intro l m c c' h1 h2 h3 h4
    exact hG.injA l m c c' (Prod.ext h1 h2) h3 h4
  · intro l m c r
    obtain ⟨c', h1, h2, h3⟩ := hG.rowsA l m c r
    exact ⟨c', congrArg Prod.fst h1, congrArg Prod.snd h1, h2, h3⟩
  · intro l m c q
    obtain ⟨c', h1, h2, h3⟩ := hG.colsA l m c q
    exact ⟨c', congrArg Prod.fst h1, congrArg Prod.snd h1, h2, h3⟩
  · intro i r s l m
    rw [hG.leftA]
    ext c' c
    simp only [Matrix.of_apply, Prod.ext_iff, and_assoc]
  · intro i r s l m
    rw [hG.rightA]
    ext c' c
    simp only [Matrix.of_apply, Prod.ext_iff, and_assoc]
  · intro l m c' c
    rw [hG.cupA, cutGaugeMult_of_tags_sgA ρ P σ' LB ML MR TA ιg blkOf PX Pm hG]
    simp only [Prod.ext_iff, and_assoc, Fin.val_zero, zero_mul, pow_zero]
  · intro l m c
    obtain ⟨c', h1, h2, h3⟩ := hG.partnerA l m c
    exact ⟨c', by rw [h1], by rw [h1], h2, h3⟩

/-- **In the gauge of the cut tags the resolution is the projection of the multiplicity number.** -/
theorem gauge_res_diag (Pm : Fin μ → ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ)
    (hsumT : ∀ l m, ∑ g, TA g l m = 1)
    {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
    {fam₂ : ∀ l m : J₀, R.Idx (.letter LA) l m → G' × Fin μ} {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
    {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
    {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
    {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
    {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
    {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
    (hG : CutGaugeM ρ P σ' LB ML MR (multTags ρ σ' TA Pm) (fun g => (ιg g.1, g.2)) (fun g => blkOf g.1) PX V fam₂
      rowA colA blkX rowX colX multX liveX πX) (k : Fin μ) (l m : J₀) :
    V LA l m * Pm k l m * (V LA l m)ᴴ = diagonal fun c => if (fam₂ l m c).2 = k then 1 else 0 := by
  classical
  have hP : Pm k l m = ∑ g, multTags ρ σ' TA Pm (g, k) l m := by
    simp only [multTags, ← Matrix.sum_mul, hsumT, Matrix.one_mul]
  rw [hP, Matrix.mul_sum, Matrix.sum_mul]
  simp only [hG.diag_a]
  ext c₁ c₂
  rw [Matrix.sum_apply]
  simp only [Matrix.diagonal_apply]
  by_cases h : c₁ = c₂
  · subst h
    simp only [ite_true]
    by_cases hk : (fam₂ l m c₁).2 = k
    · rw [Finset.sum_eq_single (fam₂ l m c₁).1]
      · simp [Prod.ext_iff, hk]
      · intro g _ hg
        rw [ite_eq_right_iff]
        intro h
        exact absurd (congrArg Prod.fst h).symm hg
      · simp
    · simp only [hk, ite_false]
      refine Finset.sum_eq_zero fun g _ => ?_
      rw [ite_eq_right_iff]
      intro h
      exact absurd (congrArg Prod.snd h) hk
  · simp only [h, ite_false, Finset.sum_const_zero]

/-! ## Rephasing the second copy -/

section Rephase

/-- Conjugation by an isometry preserves commutation. -/
theorem conj_comm_conj {α : Type} [Fintype α] [DecidableEq α] (V M U : Matrix α α ℂ) (hV : Vᴴ * V = 1)
    (h : M * U = U * M) : V * M * Vᴴ * (V * U * Vᴴ) = V * U * Vᴴ * (V * M * Vᴴ) := by
  have e : ∀ X Y : Matrix α α ℂ, V * X * Vᴴ * (V * Y * Vᴴ) = V * (X * Y) * Vᴴ := fun X Y => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  rw [e, e, h]

/-- A product of matrices with algebraic entries has algebraic entries. -/
theorem mul_mem_algNum_entries {α β γ : Type} [Fintype β] (X : Matrix α β ℂ) (Y : Matrix β γ ℂ)
    (hX : ∀ i j, X i j ∈ algNum) (hY : ∀ i j, Y i j ∈ algNum) : ∀ i j, (X * Y) i j ∈ algNum := fun i j => by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hX i k) (hY k j)

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  (hG : CutGaugeMult ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX)
  (Pm : Fin 2 → ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ)
  (hPd : ∀ k l m, V LA l m * Pm k l m * (V LA l m)ᴴ = diagonal fun c => if multA l m c = k then 1 else 0)
  (U : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ)
  (hU2 : ∀ l m, U l m * U l m = 1) (hUadj : ∀ l m, (U l m)ᴴ = U l m)
  (hUT : ∀ g l m, TA g l m * U l m = U l m * TA g l m)
  (hUL : ∀ i p q l m, ML LA i p q l m * U l m = U l m * ML LA i p q l m)
  (hUR : ∀ i p q l m, MR LA i p q l m * U l m = U l m * MR LA i p q l m)
  (hUP : ∀ k l m, U l m * Pm k l m = Pm (k + 1) l m * U l m)

/-- The odd generator in the gauge. -/
abbrev gaugeW (l m : J₀) : Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ :=
  V LA l m * U l m * (V LA l m)ᴴ

include hG hUL in
/-- The gauge intertwines the left units. -/
theorem gaugeW_unitL (l m : J₀) (i : Blk) (r s : Fin B) :
    unitL (famA l m) (multA l m) (rowA l m) (colA l m) blkOf i r s * gaugeW ρ σ' U (V := V) l m =
      gaugeW ρ σ' U (V := V) l m * unitL (famA l m) (multA l m) (rowA l m) (colA l m) blkOf i r s := by
  have e : unitL (famA l m) (multA l m) (rowA l m) (colA l m) blkOf i r s = V LA l m * ML LA i r s l m * (V LA l m)ᴴ :=
    (hG.leftA i r s l m).symm
  rw [e]
  exact conj_comm_conj _ _ _ (hG.unitary _ l m).1 (hUL i r s l m)

include hG hUR in
/-- The gauge intertwines the right units. -/
theorem gaugeW_unitR (l m : J₀) (i : Blk) (r s : Fin B) :
    unitR (famA l m) (multA l m) (rowA l m) (colA l m) blkOf i r s * gaugeW ρ σ' U (V := V) l m =
      gaugeW ρ σ' U (V := V) l m * unitR (famA l m) (multA l m) (rowA l m) (colA l m) blkOf i r s := by
  have e : unitR (famA l m) (multA l m) (rowA l m) (colA l m) blkOf i r s = V LA l m * MR LA i r s l m * (V LA l m)ᴴ :=
    (hG.rightA i r s l m).symm
  rw [e]
  exact conj_comm_conj _ _ _ (hG.unitary _ l m).1 (hUR i r s l m)

include hG hUT in
/-- The gauge intertwines the family projections. -/
theorem gaugeW_famProj (l m : J₀) (g : G') :
    famProj (famA l m) g * gaugeW ρ σ' U (V := V) l m = gaugeW ρ σ' U (V := V) l m * famProj (famA l m) g := by
  have e : famProj (famA l m) g = V LA l m * TA g l m * (V LA l m)ᴴ := (hG.diag_a g l m).symm
  rw [e]
  exact conj_comm_conj _ _ _ (hG.unitary _ l m).1 (hUT g l m)

include hG hPd hUP in
/-- The gauge intertwines the resolution. -/
theorem gaugeW_res (l m : J₀) (k : Fin 2) :
    gaugeW ρ σ' U (V := V) l m * diagonal (fun c => if multA l m c = k then (1 : ℂ) else 0) =
      diagonal (fun c => if multA l m c = k + 1 then (1 : ℂ) else 0) * gaugeW ρ σ' U (V := V) l m := by
  rw [← hPd, ← hPd]
  have e : ∀ X Y : Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ,
      V LA l m * X * (V LA l m)ᴴ * (V LA l m * Y * (V LA l m)ᴴ) = V LA l m * (X * Y) * (V LA l m)ᴴ := fun X Y => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V LA l m)ᴴ (V LA l m), (hG.unitary _ l m).1, Matrix.one_mul]
  rw [e, e, hUP]

include hG hUadj in
/-- The gauge is self-adjoint. -/
theorem gaugeW_adj (l m : J₀) : (gaugeW ρ σ' U (V := V) l m)ᴴ = gaugeW ρ σ' U (V := V) l m := by
  simp only [gaugeW, conjTranspose_mul, conjTranspose_conjTranspose, hUadj, Matrix.mul_assoc]

include hG hU2 in
/-- The gauge squares to the identity. -/
theorem gaugeW_sq (l m : J₀) : gaugeW ρ σ' U (V := V) l m * gaugeW ρ σ' U (V := V) l m = 1 := by
  simp only [gaugeW, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (V LA l m)ᴴ (V LA l m), (hG.unitary _ l m).1, Matrix.one_mul, ← Matrix.mul_assoc (U l m),
    hU2, Matrix.one_mul, (hG.unitary _ l m).2]

open Classical in
/-- **The phases of the gauge of type Q**: on `A` the phases of the odd generator in the gauge, the identity on the
other letters. -/
def gaugeQPhase (y : Option ι) (l m : J₀) : Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ :=
  if h : y = LA then by
    subst h
    exact phaseMat (mult := multA l m) (gaugeW ρ σ' U (V := V) l m)
  else 1

/-- The type Q phase at the strand letter is the phase matrix of the gauge `gaugeW`. -/
theorem gaugeQPhase_A (l m : J₀) :
    gaugeQPhase ρ σ' (multA := multA) U (V := V) LA l m =
      phaseMat (mult := multA l m) (gaugeW ρ σ' U (V := V) l m) := by
  simp [gaugeQPhase]

/-- The type Q phase at other letters is trivial. -/
theorem gaugeQPhase_ne {y : Option ι} (hy : y ≠ LA) (l m : J₀) :
    gaugeQPhase ρ σ' (multA := multA) U (V := V) y l m = 1 := by
  simp [gaugeQPhase, hy]

/-- **The coherent matrix-unit gauge of type Q on `A`**: the gauge with the phases. -/
def gaugeQ (y : Option ι) (l m : J₀) : Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ :=
  gaugeQPhase ρ σ' (multA := multA) U (V := V) y l m * V y l m

/-- The type Q gauge at other letters is the identity. -/
theorem gaugeQ_ne {y : Option ι} (hy : y ≠ LA) (l m : J₀) :
    gaugeQ ρ σ' (multA := multA) U (V := V) y l m = V y l m := by
  rw [gaugeQ, gaugeQPhase_ne ρ σ' U hy, Matrix.one_mul]

variable (UR : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ)
  (hR2 : ∀ l m, UR l m * UR l m = 1) (hRadj : ∀ l m, (UR l m)ᴴ = UR l m)
  (hRT : ∀ g l m, TA g l m * UR l m = UR l m * TA g l m)
  (hRL : ∀ i p q l m, ML LA i p q l m * UR l m = UR l m * ML LA i p q l m)
  (hRR : ∀ i p q l m, MR LA i p q l m * UR l m = UR l m * MR LA i p q l m)
  (hRP : ∀ k l m, UR l m * Pm k l m = Pm (k + 1) l m * UR l m)
  (hLR : ∀ l m, U l m * UR l m = UR l m * U l m)
  (hG0 : ∀ l m g, gaugeSgA ρ P σ' LB V famA l m g = 0)

variable (hUalg : ∀ l m i j, U l m i j ∈ algNum)
  (hslide : ∀ l m, U l m * cupKBA ρ P.fibre σ' LB l m = cupKBA ρ P.fibre σ' LB l m * (UR m l)ᵀ)
  (hι : Function.Involutive ιg) (hX : ∀ b, letterX ρ σ' b ≠ LA)
  (hLn : ∀ (r : Fin N) (o : Bool), someL σ' (ρ.letter (.line r o)) ≠ LA)

include hG hPd hU2 hUadj hUT hUL hUR hUP in
/-- The gauge toggles the multiplicity bit. -/
theorem gaugeW_toggle (l m : J₀) : ∀ x y, gaugeW ρ σ' U (V := V) l m x y ≠ 0 →
    (multA l m x = multA l m y + 1 ∧ ∀ d, gaugeW ρ σ' U (V := V) l m x d ≠ 0 → d = y) :=
  toggle_unique (hG.injA l m) (hG.rowsA l m) (hG.colsA l m) _ (gaugeW_unitL ρ P σ' LB ML MR TA ιg blkOf PX hG U hUL l m)
    (gaugeW_unitR ρ P σ' LB ML MR TA ιg blkOf PX hG U hUR l m)
    (gaugeW_famProj ρ P σ' LB ML MR TA ιg blkOf PX hG U hUT l m)
    (gaugeW_res ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hUP l m)

include hG hPd hU2 hUadj hUT hUL hUR hUP in
/-- The type Q gauge at the strand letter is unitary. -/
theorem gaugeQ_A_unitary (l m : J₀) :
    (phaseMat (mult := multA l m) (gaugeW ρ σ' U (V := V) l m))ᴴ *
        phaseMat (mult := multA l m) (gaugeW ρ σ' U (V := V) l m) = 1 ∧
      phaseMat (mult := multA l m) (gaugeW ρ σ' U (V := V) l m) *
        (phaseMat (mult := multA l m) (gaugeW ρ σ' U (V := V) l m))ᴴ = 1 :=
  phaseMat_unitary (hG.injA l m) (hG.rowsA l m) (hG.colsA l m) _
    (gaugeW_unitL ρ P σ' LB ML MR TA ιg blkOf PX hG U hUL l m)
    (gaugeW_unitR ρ P σ' LB ML MR TA ιg blkOf PX hG U hUR l m)
    (gaugeW_famProj ρ P σ' LB ML MR TA ιg blkOf PX hG U hUT l m)
    (gaugeW_res ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hUP l m)
    (gaugeW_adj ρ P σ' LB ML MR TA ιg blkOf PX hG U hUadj l m) (gaugeW_sq ρ P σ' LB ML MR TA ιg blkOf PX hG U hU2 l m)

include hG hPd hU2 hUadj hUT hUL hUR hUP in
/-- **Conjugation by the gauge of type Q on `A`** is the rephasing of the conjugation by the gauge. -/
theorem gaugeQ_A_conj (l m : J₀) (M : Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ)
    (hM : ∀ c' c, (V LA l m * M * (V LA l m)ᴴ) c' c ≠ 0 → famA l m c' = famA l m c ∧ multA l m c' = multA l m c) :
    gaugeQ ρ σ' (multA := multA) U (V := V) LA l m * M * (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m)ᴴ =
      V LA l m * M * (V LA l m)ᴴ := by
  rw [gaugeQ, gaugeQPhase_A]
  have e := phaseMat_conj_keep (hG.injA l m) (hG.rowsA l m) (hG.colsA l m) _
    (gaugeW_unitL ρ P σ' LB ML MR TA ιg blkOf PX hG U hUL l m)
    (gaugeW_unitR ρ P σ' LB ML MR TA ιg blkOf PX hG U hUR l m)
    (gaugeW_famProj ρ P σ' LB ML MR TA ιg blkOf PX hG U hUT l m)
    (gaugeW_res ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hUP l m)
    (gaugeW_adj ρ P σ' LB ML MR TA ιg blkOf PX hG U hUadj l m) (gaugeW_sq ρ P σ' LB ML MR TA ιg blkOf PX hG U hU2 l m)
    _ hM
  rw [← e]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

include hG hPd hU2 hUadj hUT hUL hUR hUP in
/-- **In the gauge of type Q the odd generator is the plain toggle of the multiplicity number.** -/
theorem gaugeQ_leftQA (l m : J₀) :
    gaugeQ ρ σ' (multA := multA) U (V := V) LA l m * U l m * (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m)ᴴ =
      Matrix.of fun c' c => if famA l m c' = famA l m c ∧ multA l m c' = multA l m c + 1 ∧
        rowA l m c' = rowA l m c ∧ colA l m c' = colA l m c then 1 else 0 := by
  rw [gaugeQ, gaugeQPhase_A, ← phaseMat_conj_eq (hG.injA l m) (hG.rowsA l m) (hG.colsA l m) _
    (gaugeW_unitL ρ P σ' LB ML MR TA ιg blkOf PX hG U hUL l m)
    (gaugeW_unitR ρ P σ' LB ML MR TA ιg blkOf PX hG U hUR l m)
    (gaugeW_famProj ρ P σ' LB ML MR TA ιg blkOf PX hG U hUT l m)
    (gaugeW_res ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hUP l m)
    (gaugeW_adj ρ P σ' LB ML MR TA ιg blkOf PX hG U hUadj l m) (gaugeW_sq ρ P σ' LB ML MR TA ιg blkOf PX hG U hU2 l m)]
  simp only [gaugeW, conjTranspose_mul, Matrix.mul_assoc]

include hG hPd hU2 hUadj hUT hUL hUR hUP in
/-- **In the gauge of type Q the resolution is the projection of the multiplicity number.** -/
theorem gaugeQ_res (k : Fin 2) (l m : J₀) :
    gaugeQ ρ σ' (multA := multA) U (V := V) LA l m * Pm k l m *
        (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m)ᴴ =
      diagonal fun c => if multA l m c = k then 1 else 0 := by
  rw [gaugeQ_A_conj ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP l m _ (fun c' c h => by
    rw [hPd] at h
    by_cases hc : c' = c
    · exact ⟨congrArg _ hc, congrArg _ hc⟩
    · exact absurd (by simp [diagonal_apply_ne _ hc]) h), hPd]

include hG hPd hU2 hUadj hUT hUL hUR hUP in
/-- **The gauge of type Q on `A` is unitary.** -/
theorem gaugeQ_A_unitary' (l m : J₀) :
    (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m)ᴴ * gaugeQ ρ σ' (multA := multA) U (V := V) LA l m = 1 ∧
      gaugeQ ρ σ' (multA := multA) U (V := V) LA l m * (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m)ᴴ = 1 := by
  have hD := gaugeQ_A_unitary ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP l m
  rw [gaugeQ, gaugeQPhase_A]
  constructor
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (phaseMat _) (V _ l m), hD.1,
      Matrix.one_mul, (hG.unitary _ l m).1]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V _ l m), (hG.unitary _ l m).2, Matrix.one_mul,
      hD.2]

include hG hPd hU2 hUadj hUT hUL hUR hUP in
/-- **Conjugation by the gauge of type Q carries the units and the tags of `A` to their coordinate forms.** -/
theorem gaugeQ_A_units (l m : J₀) :
    (∀ i r s, gaugeQ ρ σ' (multA := multA) U (V := V) LA l m * ML LA i r s l m *
        (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m)ᴴ =
      unitL (famA l m) (multA l m) (rowA l m) (colA l m) blkOf i r s) ∧
    (∀ i r s, gaugeQ ρ σ' (multA := multA) U (V := V) LA l m * MR LA i r s l m *
        (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m)ᴴ =
      unitR (famA l m) (multA l m) (rowA l m) (colA l m) blkOf i r s) ∧
    ∀ g, gaugeQ ρ σ' (multA := multA) U (V := V) LA l m * TA g l m *
        (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m)ᴴ = famProj (famA l m) g := by
  have hconj := gaugeQ_A_conj ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP l m
  refine ⟨fun i r s => ?_, fun i r s => ?_, fun g => ?_⟩
  · rw [hconj _ (fun c' c h => by
      rw [hG.leftA] at h
      by_contra hn
      exact h (by
        simp only [of_apply]
        rw [ite_eq_right_iff]
        intro hh
        exact absurd ⟨hh.2.2.1, hh.2.2.2.1⟩ hn))]
    exact hG.leftA i r s l m
  · rw [hconj _ (fun c' c h => by
      rw [hG.rightA] at h
      by_contra hn
      exact h (by
        simp only [of_apply]
        rw [ite_eq_right_iff]
        intro hh
        exact absurd ⟨hh.2.2.1, hh.2.2.2.1⟩ hn))]
    exact hG.rightA i r s l m
  · rw [hconj _ (fun c' c h => by
      rw [hG.diag_a] at h
      by_cases hc : c' = c
      · exact ⟨congrArg _ hc, congrArg _ hc⟩
      · exact absurd (by simp [diagonal_apply_ne _ hc]) h)]
    exact hG.diag_a g l m

include hG hPd hU2 hUadj hUT hUL hUR hUP in
/-- In the gauge of type Q the plain toggle of `A` squares to the identity. -/
theorem gaugeQ_toggle_sq (l m : J₀) :
    gaugeToggle (famA l m) (multA l m) (rowA l m) (colA l m) * gaugeToggle (famA l m) (multA l m) (rowA l m)
      (colA l m) = 1 := by
  have hu := gaugeQ_A_unitary' ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP l m
  have eT : gaugeToggle (famA l m) (multA l m) (rowA l m) (colA l m) =
      gaugeQ ρ σ' (multA := multA) U (V := V) LA l m * U l m * (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m)ᴴ :=
    (gaugeQ_leftQA ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP l m).symm
  rw [eT, gaugeConj_mul _ _ _ hu.1, hU2, Matrix.mul_one, hu.2]

open Classical in
/-- **The sectors of the tags of `A` read from the right multiplication by the odd generator** in the gauge of
type Q. -/
def gaugeQSg (l m : J₀) : G' → Fin 2 :=
  toggleSgnOf (famA l m) (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m * UR l m *
    (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m)ᴴ)

include hG hPd hU2 hUadj hUT hUL hUR hUP hR2 hRadj hRT hRL hRR hRP hLR in
/-- **In the gauge of type Q the right multiplication by the odd generator is the toggle with the sign of the sector
of the tag** (Section 17, Clifford summands). -/
theorem gaugeQ_rightQA_sg (l m : J₀) :
    gaugeQ ρ σ' (multA := multA) U (V := V) LA l m * UR l m * (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m)ᴴ =
      gaugeSgnToggle (famA l m) (multA l m) (rowA l m) (colA l m)
        (gaugeQSg ρ σ' U UR (V := V) (famA := famA) (multA := multA) l m) := by
  obtain ⟨hL, hR, hF⟩ := gaugeQ_A_units ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP l m
  have hu := gaugeQ_A_unitary' ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP l m
  have hT : gaugeToggle (famA l m) (multA l m) (rowA l m) (colA l m) =
      gaugeQ ρ σ' (multA := multA) U (V := V) LA l m * U l m * (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m)ᴴ :=
    (gaugeQ_leftQA ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP l m).symm
  have hres := fun k => gaugeQ_res ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP k l m
  unfold gaugeQSg
  generalize gaugeQ ρ σ' (multA := multA) U (V := V) LA l m = Gq at hL hR hF hu hT hres ⊢
  refine eq_gaugeSgnToggle (blkOf := blkOf) (hG.injA l m) (hG.rowsA l m) (hG.colsA l m) _ (fun i r s => ?_) (fun i r s
      => ?_)
    (fun g => ?_) (fun k => ?_) ?_ ?_ ?_
  · rw [← hL i r s]
    exact conj_comm_conj _ _ _ hu.1 (hRL i r s l m)
  · rw [← hR i r s]
    exact conj_comm_conj _ _ _ hu.1 (hRR i r s l m)
  · rw [← hF g]
    exact conj_comm_conj _ _ _ hu.1 (hRT g l m)
  · rw [← hres k, ← hres (k + 1), gaugeConj_mul _ _ _ hu.1, gaugeConj_mul _ _ _ hu.1, hRP]
  · simp only [conjTranspose_mul, conjTranspose_conjTranspose, hRadj, Matrix.mul_assoc]
  · rw [gaugeConj_mul _ _ _ hu.1, hR2, Matrix.mul_one, hu.2]
  · rw [hT]
    exact conj_comm_conj _ _ _ hu.1 (hLR l m)

include hG hPd hU2 hUadj hUT hUL hUR hUP hR2 hRadj hRT hRL hRR hRP hLR hG0 hslide hι in
/-- **In the gauge of type Q the cup of `A` is the partner matching with the sign `(-1)^(σ c)`** of the sector of the
tag of its second coordinate (Lemma 17.27, Clifford summands at a unit): the slide of the cup carries the plain toggle
to the transposed signed toggle, and the phases of the gauge are one on the first copies. -/
theorem gaugeQ_cup (l m : J₀) (x : R.Idx (.letter LA) l m) (y : R.Idx (.letter LA) m l) :
    (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m * cupKBA ρ P.fibre σ' LB l m *
        (gaugeQ ρ σ' (multA := multA) U (V := V) LA m l)ᵀ) x y =
      if famA l m x = ιg (famA m l y) ∧ multA l m x = multA m l y ∧ rowA l m x = colA m l y ∧
        colA l m x = rowA m l y then
        (-1 : ℂ) ^ ((gaugeQSg ρ σ' U UR (V := V) (famA := famA) (multA := multA) m l (famA m l y)).val *
          (multA m l y).val) else 0 := by
  classical
  obtain ⟨Pi, hPi⟩ : ∃ Pi, Pi = partnerMat (fam₁ := famA l m) (mult₁ := multA l m) (row₁ := rowA l m)
      (col₁ := colA l m) (fam₂ := famA m l) (mult₂ := multA m l) (row₂ := rowA m l) (col₂ := colA m l) ιg := ⟨_, rfl⟩
  have hPie : ∀ x y, Pi x y = if famA l m x = ιg (famA m l y) ∧ multA l m x = multA m l y ∧
      rowA l m x = colA m l y ∧ colA l m x = rowA m l y then 1 else 0 := fun x y => by rw [hPi]; rfl
  have hC : V LA l m * cupKBA ρ P.fibre σ' LB l m * (V LA m l)ᵀ = Pi := by
    ext x y
    rw [hG.cupA, hG0, hPie]
    simp only [Fin.val_zero, zero_mul, pow_zero]
  have hCm : gaugeQ ρ σ' (multA := multA) U (V := V) LA l m * cupKBA ρ P.fibre σ' LB l m *
      (gaugeQ ρ σ' (multA := multA) U (V := V) LA m l)ᵀ =
      diagonal (togglePhase (multA l m) (gaugeW ρ σ' U (V := V) l m)) * Pi *
        diagonal (togglePhase (multA m l) (gaugeW ρ σ' U (V := V) m l)) := by
    rw [gaugeQ, gaugeQ, gaugeQPhase_A, gaugeQPhase_A, transpose_mul, phaseMat, phaseMat, diagonal_transpose, ← hC]
    simp only [Matrix.mul_assoc]
  have hu := fun l m => gaugeQ_A_unitary' ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP l m
  have eT : gaugeToggle (famA l m) (multA l m) (rowA l m) (colA l m) =
      gaugeQ ρ σ' (multA := multA) U (V := V) LA l m * U l m * (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m)ᴴ :=
    (gaugeQ_leftQA ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP l m).symm
  refine congrFun (congrFun (eq_signedPartner ιg hι (hG.injA l m) (hG.injA m l) (hG.partnerA l m)
    (exists_toggle_of_sq (gaugeQ_toggle_sq ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP m l))
    (gaugeQSg ρ σ' U UR (V := V) (famA := famA) (multA := multA) m l) _ (fun x y h => ?_) (fun x y hP hy => ?_)
    ?_) x) y
  · rw [hCm, mul_diagonal, diagonal_mul, hPie] at h
    by_contra hn
    exact h (by simp only [hn, ite_false, mul_zero, zero_mul])
  · rw [hCm, mul_diagonal, diagonal_mul, hPie, ite_eq_left hP, mul_one]
    unfold togglePhase
    rw [hP.2.1, hy]
    simp
  · rw [eT, ← gaugeQ_rightQA_sg ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP UR hR2 hRadj hRT
      hRL hRR hRP hLR m l]
    exact gaugeConj_slide _ _ _ _ _ (hu l m).1 (hu m l).1 (hslide l m)

include hG hPd hU2 hUadj hUT hUL hUR hUP hR2 hRadj hRT hRL hRR hRP hLR hG0 hslide hι in
/-- **In the gauge of type Q the sector read from the cup is the sector of the right multiplication.** -/
theorem gaugeQ_sgA_eq (l m : J₀) (c : R.Idx (.letter LA) l m) :
    gaugeSgA ρ P σ' LB (gaugeQ ρ σ' (multA := multA) U (V := V)) famA l m (famA l m c) =
      gaugeQSg ρ σ' U UR (V := V) (famA := famA) (multA := multA) l m (famA l m c) := by
  obtain ⟨y, hyf, hy⟩ : ∃ y, famA l m y = famA l m c ∧ (multA l m y).val = 1 := by
    rcases Fin.exists_fin_two.mp ⟨multA l m c, rfl⟩ with h0 | h1
    · obtain ⟨c', h⟩ := exists_toggle_of_sq (gaugeQ_toggle_sq ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT
        hUL hUR hUP l m) c
      exact ⟨c', h.1, by rw [h.2.1, h0]; rfl⟩
    · exact ⟨c, rfl, by rw [h1]; rfl⟩
  rw [← hyf]
  exact gaugeSgA_eq_of_cup ρ P σ' LB ιg l m (gaugeQSg ρ σ' U UR (V := V) (famA := famA) (multA := multA) l m)
    (gaugeQ_cup ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP UR hR2 hRadj hRT hRL hRR hRP hLR
        hG0 hslide hι m l) (hG.partnerA m l) y hy

include hG hPd hU2 hUadj hUT hUL hUR hUP hR2 hRadj hRT hRL hRR hRP hLR hG0 hslide hι in
/-- **In the gauge of type Q the right multiplication by the odd generator is the toggle with the sign of the sector
read from the cup** (`gaugeSgA`). -/
theorem gaugeQ_rightQA (l m : J₀) :
    gaugeQ ρ σ' (multA := multA) U (V := V) LA l m * UR l m * (gaugeQ ρ σ' (multA := multA) U (V := V) LA l m)ᴴ =
      Matrix.of fun c' c => if famA l m c' = famA l m c ∧ multA l m c' = multA l m c + 1 ∧
        rowA l m c' = rowA l m c ∧ colA l m c' = colA l m c then
        (-1 : ℂ) ^ (gaugeSgA ρ P σ' LB (gaugeQ ρ σ' (multA := multA) U (V := V)) famA l m (famA l m c)).val else 0 := by
  rw [gaugeQ_rightQA_sg ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP UR hR2 hRadj hRT hRL hRR
      hRP hLR l m]
  ext c' c
  simp only [gaugeSgnToggle, of_apply, gaugeQ_sgA_eq ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR
      hUP UR hR2 hRadj hRT hRL hRR hRP hLR hG0 hslide hι l m c]

include hG hPd hU2 hUadj hUT hUL hUR hUP hR2 hRadj hRT hRL hRR hRP hLR hG0 hUalg hslide hι hX hLn in
/-- **The rephased gauge is a coherent matrix-unit gauge with multiplicity** (Section 17, Clifford summands): the
units keep the tag and the multiplicity number, so they see no phase, and the cup is the partner matching with the
sign of the sector (`gaugeQ_cup`, `gaugeQ_sgA_eq`), the slide of the cup carrying the left multiplication by the odd
generator to the transposed right one. -/
theorem cutGaugeMult_gaugeQ :
    CutGaugeMult ρ P σ' LB ML MR TA ιg blkOf PX (gaugeQ ρ σ' (multA := multA) U (V := V)) famA multA rowA colA blkX
      rowX colX multX liveX πX := by
  classical
  have hW := fun l m => gaugeW_toggle ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP l m
  have hD := fun l m => gaugeQ_A_unitary ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP l m
  have hconj := gaugeQ_A_conj ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP
  have hXV : ∀ b l m, gaugeQ ρ σ' (multA := multA) U (V := V) (letterX ρ σ' b) l m = V (letterX ρ σ' b) l m :=
    fun b l m => gaugeQ_ne ρ σ' U (hX b) l m
  have hLV : ∀ r o l m, gaugeQ ρ σ' (multA := multA) U (V := V) (someL σ' (ρ.letter (.line r o))) l m =
      V (someL σ' (ρ.letter (.line r o))) l m := fun r o l m => gaugeQ_ne ρ σ' U (hLn r o) l m
  refine
    { unitary := fun y l m => ?_, alg := fun y l m i j => ?_, diag_a := fun g l m => ?_, injA := hG.injA,
      rowsA := hG.rowsA, colsA := hG.colsA, leftA := fun i r s l m => ?_, rightA := fun i r s l m => ?_,
      cupA := fun l m c' c => ?_, partnerA := hG.partnerA, injX := hG.injX, rowsX := hG.rowsX, colsX := hG.colsX,
      leftX := fun b i r s l m => by rw [hXV]; exact hG.leftX b i r s l m,
      rightX := fun b i r s l m => by rw [hXV]; exact hG.rightX b i r s l m,
      projX := fun b l m => by rw [hXV]; exact hG.projX b l m, partnerX := hG.partnerX,
      livePartnerX := hG.livePartnerX, cupX1 := fun l m => by rw [hXV, hXV]; exact hG.cupX1 l m,
      cupX0 := fun l m => by rw [hXV, hXV]; exact hG.cupX0 l m,
      lines := fun r o l m j' j => by rw [hLV, hLV]; exact hG.lines r o l m j' j }
  · by_cases hy : y = LA
    · subst hy
      rw [gaugeQ, gaugeQPhase_A]
      constructor
      · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (phaseMat _) (V _ l m), (hD l m).1,
          Matrix.one_mul, (hG.unitary _ l m).1]
      · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V _ l m), (hG.unitary _ l m).2, Matrix.one_mul,
          (hD l m).2]
    · rw [gaugeQ_ne ρ σ' U hy]
      exact hG.unitary y l m
  · by_cases hy : y = LA
    · subst hy
      rw [gaugeQ, gaugeQPhase_A]
      simp only [phaseMat, diagonal_mul]
      refine mul_mem ?_ (hG.alg _ l m i j)
      have hWa : ∀ x d, gaugeW ρ σ' U (V := V) l m x d ∈ algNum :=
        mul_mem_algNum_entries _ _ (mul_mem_algNum_entries _ _ (hG.alg _ l m) (hUalg l m))
          (fun x d => by rw [conjTranspose_apply]; exact star_mem_algNum (hG.alg _ l m d x))
      unfold togglePhase
      split_ifs
      · exact star_mem_algNum (sum_mem fun d _ => hWa i d)
      · exact one_mem _
    · rw [gaugeQ_ne ρ σ' U hy]
      exact hG.alg y l m i j
  · rw [hconj l m _ (fun c' c h => by
      rw [hG.diag_a] at h
      by_cases hc : c' = c
      · exact ⟨congrArg _ hc, congrArg _ hc⟩
      · exact absurd (by simp [diagonal_apply_ne _ hc]) h)]
    exact hG.diag_a g l m
  · rw [hconj l m _ (fun c' c h => by
      rw [hG.leftA] at h
      by_contra hn
      exact h (by
        simp only [of_apply]
        rw [ite_eq_right_iff]
        intro hh
        exact absurd ⟨hh.2.2.1, hh.2.2.2.1⟩ hn))]
    exact hG.leftA i r s l m
  · rw [hconj l m _ (fun c' c h => by
      rw [hG.rightA] at h
      by_contra hn
      exact h (by
        simp only [of_apply]
        rw [ite_eq_right_iff]
        intro hh
        exact absurd ⟨hh.2.2.1, hh.2.2.2.1⟩ hn))]
    exact hG.rightA i r s l m
  · -- the cup: the signed partner matching
    rw [gaugeQ_cup ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP UR hR2 hRadj hRT hRL hRR hRP
        hLR hG0 hslide hι l m c' c]
    split_ifs
    · rcases Fin.exists_fin_two.mp ⟨multA m l c, rfl⟩ with h0 | h1
      · rw [h0]
        simp
      · rw [gaugeQ_sgA_eq ρ P σ' LB ML MR TA ιg blkOf PX hG Pm hPd U hU2 hUadj hUT hUL hUR hUP UR hR2 hRadj hRT hRL
          hRR hRP hLR hG0 hslide hι m l c]
    · rfl

end Rephase

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
