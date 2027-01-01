module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZTagsX
public import SymPlGH.Evaluation.Ordinary.Palette.CentreBlockData

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tags of the strand at block data

See Section 12. For block data of the neutral part
(`CentreBlockData`: block states `ε_l`, normalized block points `z_l`, `ε_l = κ z_l`), the tags `P_g L_i R_j` of the
strand at the block states (`tagB`) are a complete family of orthogonal self-adjoint idempotents (`tagB_comp`,
`tagB_sum`, `tagB_adjoint`) commuting with the multiplications by the points of the neutral part (`tagB_comm_lmulA`,
`tagB_comm_rmulA`); the controlled projector of the strand normalized by `c κ̄²` pins at the product point of a refined
tag to the tag (`recordZReadA_pinned_tagB`), so its components at the opened points of the record code letter sum to
one (`recordZReadA_codeComp_sumB`). At the block units of an ordinary coordinate algebra these are the tags `tagA`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open scoped Matrix

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "κ" => (Word.letter (none : PLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents in
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  (Z : ZChart P words) (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words)) {D : ℕ}
  (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter L.period))) D)
  {k : ℕ} {u : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {r : ℕ} (bs : Fin r → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
  (cg : ℂ)

/-- **The tag of the strand at a refined tag** `(g, (i, j))` for block states `ε`: the grade factor of `g`, then the
left multiplication by `ε_i` and the right multiplication by `ε_j`. -/
def tagB (w : Fin (D * (r * r))) : R.w αA ⟶ R.w αA :=
  (cg • statePinA P words R O (finProdFinEquiv.symm w).1) ≫
    lmulA P words R (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1) ≫
      rmulA P words R (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2)

/-- **The normalization of the controlled projector of the strand** at block states `κ z`: `c κ̄²`. -/
abbrev readBNorm (c s : ℂ) : ℂ := c * star s * star s

variable {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}

variable {R O bs cg}
variable (horth : PointsOrth R u) (hmul : MulCoords R u Mp)
  (HF : GradeFactorsA P words R (fun t => cg • statePinA P words R O t))
  {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR P words R (fun t => cg • statePinA P words R O t) mulIdx)
  {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
  (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) u (cg • statePinA P words R O t₀) (mulReadA P words R))
  {zp : Fin r → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))} {cb : ℂ}
  (Bd : CentreBlockData P words R u bs zp cb)

include horth HF hgm hl hr hP0 Bd in
/-- The multiplications by the block states commute with the grade factors. -/
theorem blockState_comm_gradeB (l : Fin r) (t : Fin D) :
    (cg • statePinA P words R O t) ≫ lmulA P words R (bs l) = lmulA P words R (bs l) ≫ (cg • statePinA P words R O t) ∧
      (cg • statePinA P words R O t) ≫ rmulA P words R (bs l) =
        rmulA P words R (bs l) ≫ (cg • statePinA P words R O t) := by
  obtain ⟨x, hx⟩ := Bd.coord l
  rw [hx]
  exact neutral_comm_grade_ofF horth HF hgm hl hr hP0 x t

include Bd in
/-- **Multiplications by the block states commute with multiplications by the points of the neutral part** on the
same side. -/
theorem blockState_commB (l : Fin r) (x : Fin k → ℂ) :
    lmulA P words R (bs l) ≫ lmulA P words R (coordPt u x) = lmulA P words R (coordPt u x) ≫ lmulA P words R (bs l) ∧
      rmulA P words R (bs l) ≫ rmulA P words R (coordPt u x) =
        rmulA P words R (coordPt u x) ≫ rmulA P words R (bs l) := by
  have hc := (Bd.central l x).symm
  refine ⟨?_, ?_⟩
  · rw [lmulA_comp, lmulA_comp, hc]
  · rw [rmulA_comp, rmulA_comp, hc]

include horth HF hgm hl hr hP0 Bd in
/-- **The tags of the strand at block data are orthogonal idempotents.** -/
theorem tagB_comp (w w' : Fin (D * (r * r))) :
    tagB R O bs cg w ≫ tagB R O bs cg w' = if w = w' then tagB R O bs cg w else 0 := by
  have he : ∀ a b, (cg • statePinA P words R O a) ≫ (cg • statePinA P words R O b) =
      if a = b then cg • statePinA P words R O a else 0 := fun a b => by
    split_ifs with h
    · subst h; exact HF.idem a
    · exact HF.orth a b h
  have h := comp_triple (fun a => cg • statePinA P words R O a) (fun b => lmulA P words R (bs b))
    (fun c => rmulA P words R (bs c)) he Bd.lmulA_comp Bd.rmulA_comp
    (fun a b => (blockState_comm_gradeB horth HF hgm hl hr hP0 Bd b a).1)
    (fun a b => (blockState_comm_gradeB horth HF hgm hl hr hP0 Bd b a).2)
    (fun a b => lmulA_comm_rmulA P words R _ _)
    (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm w').1 (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm w').2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2
    (finProdFinEquiv.symm (finProdFinEquiv.symm w').2).2
  unfold tagB
  exact h.trans (if_congr (triple_idx_eq w w') rfl rfl)

include HF Bd in
/-- **The tags of the strand at block data resolve the identity.** -/
theorem tagB_sum : ∑ w, tagB R O bs cg w = 𝟙 _ := by
  have h := sum_comp_triple (fun a => cg • statePinA P words R O a) (fun b => lmulA P words R (bs b))
    (fun c => rmulA P words R (bs c)) HF.total Bd.sum_lmulA Bd.sum_rmulA
  rw [← h]
  unfold tagB
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun w : Fin (D * (r * r)) => (cg • statePinA P words R O (finProdFinEquiv.symm w).1) ≫
      lmulA P words R (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1) ≫
        rmulA P words R (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2))]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun j : Fin (r * r) => (cg • statePinA P words R O a) ≫
      lmulA P words R (bs (finProdFinEquiv.symm j).1) ≫ rmulA P words R (bs (finProdFinEquiv.symm j).2))]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]

include horth HF hgm hl hr hP0 Bd in
/-- **The tags of the strand at block data are self-adjoint.** -/
theorem tagB_adjoint (w : Fin (D * (r * r))) :
    (DaggerKaroubi.monoidalDagger d).adjoint (tagB R O bs cg w) = tagB R O bs cg w := by
  have hadj : ∀ t, (DaggerKaroubi.monoidalDagger d).adjoint (cg • statePinA P words R O t) =
      cg • statePinA P words R O t := HF.adj
  unfold tagB
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp, hadj,
    Bd.lmulA_adjoint, Bd.rmulA_adjoint, Category.assoc,
    ← (blockState_comm_gradeB horth HF hgm hl hr hP0 Bd _ _).1,
    ← reassoc_of% (blockState_comm_gradeB horth HF hgm hl hr hP0 Bd _ _).2, lmulA_comm_rmulA]

include horth HF hgm hl hr hP0 Bd in
/-- **The tags at block data commute with the left multiplications by the points of the neutral part.** -/
theorem tagB_comm_lmulA (w : Fin (D * (r * r))) (x : Fin k → ℂ) :
    tagB R O bs cg w ≫ lmulA P words R (coordPt u x) = lmulA P words R (coordPt u x) ≫ tagB R O bs cg w := by
  unfold tagB
  simp only [Category.assoc]
  rw [← lmulA_comm_rmulA, reassoc_of% (blockState_commB Bd _ x).1,
    reassoc_of% (neutral_comm_grade_ofF horth HF hgm hl hr hP0 x _).1]

include horth HF hgm hl hr hP0 Bd in
/-- **The tags at block data commute with the right multiplications by the points of the neutral part.** -/
theorem tagB_comm_rmulA (w : Fin (D * (r * r))) (x : Fin k → ℂ) :
    tagB R O bs cg w ≫ rmulA P words R (coordPt u x) = rmulA P words R (coordPt u x) ≫ tagB R O bs cg w := by
  unfold tagB
  simp only [Category.assoc]
  rw [(blockState_commB Bd _ x).2, reassoc_of% (lmulA_comm_rmulA P words R _ _),
    reassoc_of% (neutral_comm_grade_ofF horth HF hgm hl hr hP0 x _).2]

/-! ### The controlled projector at the points of block data -/

variable (zr : ∀ i, zp i ≫ R.G Z.proj = zp i)
  (zo : ∀ i j, zp j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zp i) = if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zp i) ≫ zp i = R.G Z.proj)
  (hpassZ : ∀ j, R.PointPasses (zp j)
    (R.G (stateLetterCross P words (some CompiledLetter.even) (some CompiledLetter.even))))

include Bd hpassZ in
/-- **The controlled projector of the strand, normalized by `c κ̄²`, pins at the point of a refined tag to the tag**,
for block data with `ε = κ z`. -/
theorem recordZReadA_pinned_tagB (w : Fin (D * (r * r))) :
    (recordZReading Z R).pinned (recordZPointsOf Z R O zp zr zo zs) (recordZReadAH P words Z (readBNorm cg cb))
        w = rangeConjA Z R (tagB R O bs cg w) := by
  have hL : ∀ i, lmulA P words R (bs i) = star cb •
      (DaggerKaroubi.monoidalDagger d).adjoint (lmulA P words R (zp i)) := fun i => by
    rw [← Bd.lmulA_adjoint i, Bd.smul i, lmulA_smul, adjoint_smul_eq, starRingEnd_apply]
  have hR : ∀ j, rmulA P words R (bs j) = star cb •
      (DaggerKaroubi.monoidalDagger d).adjoint (rmulA P words R (zp j)) := fun j => by
    rw [← Bd.rmulA_adjoint j, Bd.smul j, rmulA_smul, adjoint_smul_eq, starRingEnd_apply]
  have hmid : readBNorm cg cb • (statePinA P words R O (finProdFinEquiv.symm w).1 ≫
        (DaggerKaroubi.monoidalDagger d).adjoint
          (lmulA P words R (zp (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1)) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint
          (rmulA P words R (zp (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2))) =
      tagB R O bs cg w := by
    unfold tagB readBNorm
    rw [hL, hR]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    ring
  exact (recordZReadA_pinned Z R O _ _ zr zo zs hpassZ w).trans (congrArg (fun X => _ ≫ X ≫ _) hmid)

include HF Bd hpassZ in
/-- **The pins of the controlled projector of the strand at block data resolve the identity.** -/
theorem recordZReadA_pinned_sumB :
    ∑ w, (recordZReading Z R).pinned (recordZPointsOf Z R O zp zr zo zs)
        (recordZReadAH P words Z (readBNorm cg cb)) w = 𝟙 _ := by
  simp only [recordZReadA_pinned_tagB Z Bd zr zo zs hpassZ]
  rw [rangeConjA_sum, tagB_sum HF Bd, rangeConjA_id]

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab}
  {line neutral evenSort : PLetter L.period → Prop}
  {reader : ∀ W : Word (PLetter L.period), Set (Mat (recordZPalette P words Z).dim W W)}
  (PP : PlainPalette ((recordZReading Z R).regularFibre Pl) line neutral evenSort reader)

include HF Bd hpassZ in
/-- **The components of the controlled projector of the strand at the opened points of block data sum to one.** -/
theorem recordZReadA_codeComp_sumB (a b : Lab) :
    ∑ w, codeCompOf ((recordZReading Z R).openedCodeFibre Pl (recordZPointsOf Z R O zp zr zo zs) PP)
        (recordZReadAH P words Z (readBNorm cg cb)) a b w = 1 :=
  GeneratedReading.codeCompOf_openedCodeFibre_sum Pl (recordZReading Z R) _ PP _
    (recordZReadA_pinned_sumB Z HF Bd zr zo zs hpassZ) a b

end SymPlGH.Evaluation.Ordinary.Palette
