module

public import SymPlGH.Paper.Section15NativeCentre
public import SymPlGH.Evaluation.Odd.Fine.CutLoopProjection
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCross
public import SymPlGH.Evaluation.Odd.Structure.RestrictedDetector
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutPasses

@[expose] public section

attribute [local simp] Function.swap

/-!
# The centre projection of the vacuum passes the host

At a cut with crossings `Cr` and a vacuum `W` on the range of its vacuum projection, the centre
projection `Z = sepMorW m η s` of the vacuum is a map of detectors for the passage of the host
(`sepMorW_flips`): it is built from the cup `η m†`, the self-passage `s` and the product `m` of the
vacuum, each a map of detectors (the vacuum projection, the host product and the host unit pass every
object; the host cable satisfies the braid relation). Through the host it is letter-slot naturality
of the host cable (`hostCable_passing_sepMorW`): `(Z ⊗ 1) c_H = c_H (1 ⊗ Z)`. At a component of the
fine opening, on the carriers (`FineCut.cHostCable_passing_cZ`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open SymPlGH.Evaluation.Symmetric (sepMorW)
open scoped Kronecker

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- A literally passing point followed by a map of detectors passes literally. -/
theorem unitFlip_comp {X Y : DetectorPassage D} {e : 𝟙_ C ⟶ X.obj} {g : X.obj ⟶ Y.obj} {T : C}
    (he : X.UnitFlip e T) (hg : DetectorPassage.Flips X Y g T) : Y.UnitFlip (e ≫ g) T := by
  unfold DetectorPassage.UnitFlip at *
  unfold DetectorPassage.Flips at hg
  rw [comp_whiskerRight, Category.assoc, hg, reassoc_of% he, MonoidalCategory.whiskerLeft_comp]

/-- A multiple of a literally passing point passes literally. -/
theorem unitFlip_smul {X : DetectorPassage D} {e : 𝟙_ C ⟶ X.obj} {T : C} (a : ℂ) (he : X.UnitFlip e T) :
    X.UnitFlip (a • e) T := by
  unfold DetectorPassage.UnitFlip at *
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, he, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul]

variable {R : SymPlGH.Evaluation.Symmetric.PositiveRead D} {K : CutStrands R} {Cr : CutCrossingsCore K}

/-- **The host cable is a map of the cabled host detectors**: the braid relation of the host cable. -/
theorem hostCable_flips :
    DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector)
      (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) Cr.hostCable K.hostObj := by
  unfold DetectorPassage.Flips
  dsimp only [DetectorPassage.cable, DetectorPassage.cablePass]
  have h := Cr.hostCable_braid
  simp only [Category.assoc] at h ⊢
  exact h

variable (W : CutVacuumCentre Cr) (T : C)

theorem vacE_flips : DetectorPassage.Flips Cr.hostDetector Cr.hostDetector W.V.e T := by
  rw [W.e_eq]
  exact Cr.vacProj_flips T

theorem vacMul_flips :
    DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) Cr.hostDetector W.V.mul T := by
  rw [W.mul_eq]
  exact DetectorPassage.Flips.smul _ ((DetectorPassage.Flips.cable (vacE_flips W T) (vacE_flips W T)).comp
    ((show DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) Cr.hostDetector
      K.hostMul T from Cr.hostMul_mulFlip T).comp (vacE_flips W T)))

theorem vacUnit_unitFlip : Cr.hostDetector.UnitFlip W.V.unit T := by
  rw [W.unit_eq]
  exact unitFlip_smul _ (Cr.hostUnit_unitFlip T)

theorem vacSelf_flips :
    DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector)
      (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) W.V.self K.hostObj := by
  rw [W.self_eq]
  exact (DetectorPassage.Flips.cable (vacE_flips W _) (vacE_flips W _)).comp (hostCable_flips.comp
    (DetectorPassage.Flips.cable (vacE_flips W _) (vacE_flips W _)))

/-- **The centre projection of the vacuum is a map of host detectors through the host.** -/
theorem sepMorW_flips :
    DetectorPassage.Flips Cr.hostDetector Cr.hostDetector (sepMorW D W.V.mul W.V.unit W.V.self) K.hostObj := by
  have hu : (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).UnitFlip
      (W.V.unit ≫ D.adjoint W.V.mul) K.hostObj :=
    unitFlip_comp (vacUnit_unitFlip W _) (DetectorPassage.Flips.adjoint (vacMul_flips W _))
  have h2 := DetectorPassage.Flips.cable (DetectorPassage.Flips.id Cr.hostDetector K.hostObj)
    ((vacSelf_flips W).comp (vacMul_flips W K.hostObj))
  rw [MonoidalCategory.id_tensorHom] at h2
  have hf := (DetectorPassage.Flips.associator_hom _ _ _ K.hostObj).comp (h2.comp (vacMul_flips W K.hostObj))
  exact DetectorPassage.Flips.insertPoint hu hf

/-- **Letter-slot naturality of the host cable for the centre projection**:
`(Z ⊗ 1) c_H = c_H (1 ⊗ Z)`. -/
theorem hostCable_passing_sepMorW :
    (sepMorW D W.V.mul W.V.unit W.V.self ⊗ₘ 𝟙 K.hostObj) ≫ Cr.hostCable =
      Cr.hostCable ≫ (𝟙 K.hostObj ⊗ₘ sepMorW D W.V.mul W.V.unit W.V.self) := by
  have h := sepMorW_flips W
  unfold DetectorPassage.Flips at h
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
  exact h

end Generic

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- **The centre projection passes the host cable**, on the carriers. -/
theorem cHostCable_passing_cZ :
    (cZ c ▷ c.cHost) ≫ c.cHostCable = c.cHostCable ≫ (c.cHost ◁ cZ c) := by
  have hn := hostCable_passing_sepMorW c.vacuum
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] at hn
  have h1 := ((opens_Z c).whiskerRight c.strands.hostObj).comp c.opens_hostCable
  have h2 := c.opens_hostCable.comp ((opens_Z c).whiskerLeft c.strands.hostObj)
  exact Opens.eq c.r_pos h1 h2 hn

end FineCut

end SymPlGH.Paper.Section15
