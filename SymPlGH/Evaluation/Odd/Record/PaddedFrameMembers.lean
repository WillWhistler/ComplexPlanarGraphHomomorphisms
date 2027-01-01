module

public import SymPlGH.Evaluation.Odd.Record.PaddedBentFrame
public import SymPlGH.Evaluation.Odd.Fine.RangePassMember

@[expose] public section

attribute [local simp] Function.swap

/-!
# The full members of the padding as members of a palette frame bank (Lemma 15.16)

Lemma 15.16 (the cable `R : D ⊗ C → C ⊗ D` of `c` and of its genuine mate). The padding is that of
Lemma 15.16; see Section 15.

For a frame bank `B` whose members are scaled members of a palette frame datum (`hmem`), and splittings `ι` of the
ranges of the members `E_T` of the range projections:

* `padRangeMember_mem`: **`E_T` is a member** at the chart of the frame beside the base word (a nonzero idempotent
  scaled member), and `rangeChart_wire`: the identity of its range is a member at the range chart `J ι`;
* `rangePass_padPassMember_scaledMem`: **the restricted padded passage `c^A` of a range-actual passage is a scaled
  member** from the base word of the strand followed by the range to the range followed by the strand;
* `compress_rangeMapMember_scaledMem`: **the compression `ι'ᴴ G ι` of the full member of a range-actual map is a scaled
  member** between the range charts.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P}
  {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} {Fd : Fine.PaletteFrameData Pal F Y}
  (hmem : ∀ {u v : Word L} {N : Matrix (F.Tup sort × Fine.wordTy Y v) (F.Tup sort × Fine.wordTy Y u) ℂ},
    N ∈ B.mem u v → N ∈ Fd.mem sort u v)
  (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : Fine.lastTwo sort 0 ≠ Fine.lastTwo sort 1)
  (h_vv : V * Vᴴ = 1)
  {Z Z' Dd : BimCat (Fine.cornerRefFrobenius hV)}
  (rZ : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) Z)
  (rZ' : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) Z')
  (rD : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) Dd)

include hmem hcard hA h_vv in
/-- **The member `E_T` of a range projection is a member** at the chart of the frame beside the base word, when its
range is split by an isometry from a nonempty space: a nonzero idempotent scaled member. -/
theorem padRangeMember_mem {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    {ι : Matrix (F.Tup sort × Fine.wordTy Y rZ.base) K ℂ} (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = padRangeMember B rZ) :
    padRangeMember B rZ ∈ Pal.currentCodeMapBank (Fd.fullShores sort rZ.base) (Fd.fullShores sort rZ.base)
      (Fd.fullCurrents sort rZ.base) (Fd.fullCurrents sort rZ.base) (Fd.fullChart sort rZ.base)
      (Fd.fullChart sort rZ.base) := by
  have h := hmem (Fine.fullMember_spec (B := B) rZ.proj).1
  refine ResiduePalette.currentCodeMapBank_of_scaled_idem (Fd.full_iso sort rZ.base) h
    (padRangeMember_mul_self hcard hA h_vv) ?_
  intro h0
  have e : ιᴴ * (ι * ιᴴ) * ι = 1 := by rw [← Matrix.mul_assoc, iso, Matrix.one_mul, iso]
  rw [range, h0, Matrix.mul_zero, Matrix.zero_mul] at e
  have e' := congrFun (congrFun e (Classical.arbitrary K)) (Classical.arbitrary K)
  simp at e'

include hmem hcard hA h_vv in
/-- **The identity of the range of `E_T` is a member at the range chart `J ι`.** -/
theorem rangeChart_wire {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    {ι : Matrix (F.Tup sort × Fine.wordTy Y rZ.base) K ℂ} (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = padRangeMember B rZ) :
    (1 : Matrix K K ℂ) ∈ Pal.currentCodeMapBank (Fd.fullShores sort rZ.base) (Fd.fullShores sort rZ.base)
      (Fd.fullCurrents sort rZ.base) (Fd.fullCurrents sort rZ.base) (Fd.fullChart sort rZ.base * ι)
      (Fd.fullChart sort rZ.base * ι) := by
  have h := padRangeMember_mem hmem hcard hA h_vv rZ iso range
  rw [← range] at h
  exact Pal.currentCodeMapBank_rangeWire h

/-- The range chart is isometric. -/
theorem rangeChart_isometry {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (F.Tup sort × Fine.wordTy Y rZ.base) K ℂ} (iso : ιᴴ * ι = 1) :
    (Fd.fullChart sort rZ.base * ι)ᴴ * (Fd.fullChart sort rZ.base * ι) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Fd.fullChart sort rZ.base)ᴴ,
    Fd.full_iso sort rZ.base, Matrix.one_mul, iso]

include hmem hcard hA h_vv in
/-- **The restricted padded passage `c^A` of a range-actual passage is a scaled member** from the base word of the
strand followed by the range of `E_T` to the range followed by the strand, at the range chart `J ι`. -/
theorem rangePass_padPassMember_scaledMem (adj : Pal.AdjointClosed) (hP : Fd.SlotPasses P) (c : Dd ⊗ Z ⟶ Z ⊗ Dd)
    (hc : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rD rZ) (rangeTensor _ rZ rD) c)
    {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    {ι : Matrix (F.Tup sort × Fine.wordTy Y rZ.base) K ℂ} (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = padRangeMember B rZ) :
    Fine.rangePass (F.framePassage (Fine.wordCar P rD.base) sort) (padPassMember B rZ rD c) ι ∈
      Pal.ScaledMem (Fin.append (Fd.palShores rD.base) (Fd.fullShores sort rZ.base))
        (Fin.append (Fd.fullShores sort rZ.base) (Fd.palShores rD.base))
        (Fin.append (Fd.palCurrents rD.base) (Fd.fullCurrents sort rZ.base))
        (Fin.append (Fd.fullCurrents sort rZ.base) (Fd.palCurrents rD.base))
        (orderedProductChart (Fd.palChart rD.base) (Fd.fullChart sort rZ.base * ι))
        (orderedProductChart (Fd.fullChart sort rZ.base * ι) (Fd.palChart rD.base)) :=
  Fd.rangePass_scaledMem sort adj hP rD.base rZ.base (hmem (Fine.fullMember_spec hc).1)
    (padRangeMember_mem hmem hcard hA h_vv rZ iso range) range

include hmem hcard hA h_vv in
/-- **The compression `ι'ᴴ G ι` of the full member of a range-actual map is a scaled member** between the range
charts. -/
theorem compress_rangeMapMember_scaledMem {g : Z ⟶ Z'}
    (hg : RangeActual (Fine.pairOpenedAct R hV hp P pass B) rZ rZ' g)
    {K K' : Type} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype K'] [DecidableEq K'] [Nonempty K']
    {ι : Matrix (F.Tup sort × Fine.wordTy Y rZ.base) K ℂ} {ι' : Matrix (F.Tup sort × Fine.wordTy Y rZ'.base) K' ℂ}
    (iso : ιᴴ * ι = 1) (iso' : ι'ᴴ * ι' = 1) (range : ι * ιᴴ = padRangeMember B rZ)
    (range' : ι' * ι'ᴴ = padRangeMember B rZ') :
    ι'ᴴ * rangeMapMember rZ rZ' g * ι ∈ Pal.ScaledMem (Fd.fullShores sort rZ.base) (Fd.fullShores sort rZ'.base)
      (Fd.fullCurrents sort rZ.base) (Fd.fullCurrents sort rZ'.base) (Fd.fullChart sort rZ.base * ι)
      (Fd.fullChart sort rZ'.base * ι') := by
  have h := hmem (Fine.fullMember_spec hg).1
  have pi := padRangeMember_mem hmem hcard hA h_vv rZ iso range
  rw [← range] at pi
  have pi' := padRangeMember_mem hmem hcard hA h_vv rZ' iso' range'
  rw [← range'] at pi'
  have h1 := ResiduePalette.scaledMem_rangeIn (Fd.full_iso sort rZ.base) pi h
  have h2 := ResiduePalette.scaledMem_rangeOut (Fd.full_iso sort rZ'.base) h1 pi'
  rwa [Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Record
