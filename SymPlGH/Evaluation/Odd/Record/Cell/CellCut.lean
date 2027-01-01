module

public import SymPlGH.Evaluation.Odd.Fine.FineVacuumPowers
public import SymPlGH.Evaluation.Odd.Fine.HostLoopReading
public import SymPlGH.Evaluation.Odd.Fine.HostFlatCut
public import SymPlGH.Evaluation.Odd.Fine.FineHostChart
public import SymPlGH.Evaluation.Odd.Fine.FineComponent
public import SymPlGH.Evaluation.Odd.Fine.FineVacuumSlot
public import SymPlGH.Evaluation.Odd.Fine.CutUnitReading
public import SymPlGH.Evaluation.Frames.SlotResolutionExists
public import SymPlGH.Evaluation.Frames.SlotResolutionPositive
public import SymPlGH.Evaluation.Odd.Record.OuterChargedInputs
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell

/-!
# The graded matching cut at a component of the fine opening (Lemmas 15.16 and 15.17)

Lemma 15.17 (the position codes of the two maximal codes, opened at the matching cut, grade `C` on every common
unit component by the product of their two position groups; the vacuum `B = C_0` on one common unit component),
Lemma 15.16 (the fine opening `F′` by the regular algebra of the two maximal codes; the passing components of the
reference, on each of which exactly one `z_k` is one).

A component of the fine opening is the datum `FineCut d`: slot sorts with as many slots of each sort as the maximal code
of that sort has atoms, a slot resolution of the regular frame of the fine code family on them Lemma 13.27, a minimal
passing projection `V Vᴴ` of the reference for both fine strands, and the slots of the two vacua under whose point
images it lies. Every fine datum has one (`FineCut.nonempty`: `exists_bool_fullSort`, `slotResolution_exists`,
`exists_strandComponent`, `exists_vacSlot`).

At a component the two opened fine strands with the passage `τ` of `D_L` through `D_R` are a cut
(`FineCut.strands`, Lemma 15.16), with the crossings of the fine cut (`FineCut.crossings`), the vacuum on
the range of the vacuum projection (`FineCut.vacuum`, Lemma 15.17), and the host is a standard special
dagger Frobenius algebra in its regular reading (`FineCut.laws`, `FineCut.std`, Section 15 and Lemma 15.17).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

/-- **A component of the fine opening** (Lemma 15.16): slot sorts with as many slots of each sort as
the maximal code of that sort has atoms, a slot resolution of the regular frame of the fine code family
(Lemma 13.27), a minimal passing projection `V Vᴴ` of the reference for both fine strands, and the slots
of the two vacua under whose point images it lies. -/
structure FineCut (d : FineCodeData X CR CL) where
  n : ℕ
  sort : Fin (n + 2) → Bool
  full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s)
  k : ℕ
  R : d.codeFamily.SlotResolution sort k
  r : ℕ
  V : Matrix (Fin k) (Fin r) ℂ
  hV : CornerData R.refAlg V
  hp : V * Vᴴ ∈ R.refAlg
  pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
    (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ)
  hk : 0 < (cornerRefFrobenius hV).k
  vacR : Fin (d.codeFamily.slotCount sort true)
  vacL : Fin (d.codeFamily.slotCount sort false)
  hzR : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R true vacR (d.root true)) = Vᴴ
  hzL : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R false vacL (d.root false)) = Vᴴ
  hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
    (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0

namespace FineCut

/-- The slot sorts with as many slots of each sort as the maximal code of that sort has atoms. -/
theorem exists_fullSort (d : FineCodeData X CR CL) :
    ∃ (n : ℕ) (sort : Fin (n + 2) → Bool),
      ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s) := by
  obtain ⟨n, sort, hT, hF⟩ := exists_bool_fullSort (d.s true) (d.s false) (d.atoms_pos true) (d.atoms_pos false)
  refine ⟨n, sort, fun s => ?_⟩
  change (Finset.univ.filter fun i => sort i = s).card = Fintype.card (Fin (d.s s))
  rw [Fintype.card_fin]
  cases s
  · exact hF
  · exact hT

/-- **Every fine datum has a component of its fine opening** (Lemmas 15.16 and 13.27): a full slot
resolution, a minimal passing component for both strands, and the slots of the two vacua under its point
images. -/
theorem nonempty (d : FineCodeData X CR CL) : Nonempty (FineCut d) := by
  obtain ⟨n, sort, full⟩ := exists_fullSort d
  obtain ⟨k, ⟨R⟩⟩ := d.codeFamily.slotResolution_exists sort full
  have : NeZero k := ⟨(CodeFamily.SlotResolution.pos _ R full).ne'⟩
  obtain ⟨r, V, hV, hp, hne, hpass, hmin⟩ := d.exists_strandComponent R
  obtain ⟨vacR, hzR⟩ := d.exists_vacSlot R full true hV hp hne hmin
  obtain ⟨vacL, hzL⟩ := d.exists_vacSlot R full false hV hp hne hmin
  exact ⟨⟨n, sort, full, k, R, r, V, hV, hp, hpass.pass, cornerRefFrobenius_k_pos_of_ne R hV hp hne, vacR, vacL,
    hzR, hzL, hmin⟩⟩

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The two opened fine strands at the component** with the passage `τ` of `D_L` through `D_R`
(Lemma 15.16). -/
abbrev strands := d.cutStrands c.R c.hV c.hp c.pass c.hk c.full c.vacR c.vacL c.hzR c.hzL c.hmin

/-- **The crossings of the fine cut** (Lemma 15.16). -/
abbrev crossings := d.fineCutCrossings c.R c.hV c.hp c.pass c.hk c.full c.vacR c.vacL c.hzR c.hzL c.hmin

/-- **The vacuum of the fine cut on the range of its vacuum projection** (Lemmas 15.16 and 15.17, Lemma 15.17). -/
def vacuum : CutVacuumCentre c.crossings.toCutCrossingsCore :=
  Classical.choose (d.exists_fineCutVacuumCentre_at c.R c.hV c.hp c.pass c.full c.hk c.vacR c.vacL c.hzR c.hzL c.hmin)

/-- **The host of the fine cut is a special dagger Frobenius algebra** (Lemmas 15.16 and 15.17). -/
theorem laws : c.strands.host.FrobeniusLaws :=
  d.cutStrands_hostFrobeniusLaws c.R c.hV c.hp c.pass c.hk c.full c.vacR c.vacL c.hzR c.hzL c.hmin

/-- **The host of the fine cut is standard** (Lemma 15.17). -/
theorem std : c.strands.host.FlatStandard :=
  d.cutStrands_flatStandard c.R c.hV c.hp c.pass c.hk c.full c.vacR c.vacL c.hzR c.hzL c.hmin

/-- **The matching-cut algebra of the fine cut in its regular reading** (Lemma 15.17): the left
multiplications of the flat host, graded by the positions of the two maximal codes. -/
abbrev cutAlg : SymPlGH.Evaluation.Odd.Selection.MatchingCutAlgebra :=
  hostMatchingCut c.strands.host c.laws c.std

/-- **The loop algebra of the fine cut** (Lemma 15.17): the left multiplications by the vectors fixed by the loop
projection of the whole host. -/
abbrev loopAlg : StarSubalgebra ℂ (Matrix c.strands.host.H.bo.bim.ι c.strands.host.H.bo.bim.ι ℂ) :=
  hostLoopAlgebra c.vacuum.hostLoopProj c.laws c.std

end FineCut

end SymPlGH.Evaluation.Odd.Fine
