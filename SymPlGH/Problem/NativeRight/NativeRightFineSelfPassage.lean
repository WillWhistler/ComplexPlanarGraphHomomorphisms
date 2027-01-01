module

public import SymPlGH.Problem.NativeRight.NativeRightFineOwnPassage
public import SymPlGH.Problem.NativeRight.NativeRightClassProjection
public import SymPlGH.Problem.Native.NativeAdjointCodeExchange

/-!
# The self passage of the original neutral right class

The first class rail is already present in the original reverse
square cable. Restrict the other rail using the same original
neutral projection. Its genuine adjoint supplies the other COPY
law and the other unit through that same occupied chart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I J C : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {colour : I ↪ Fin l ⊕ Fin r} {emb : P.field.K →+* ℂ} {d : R.PortCurrent}
  (T : NativeCarryChart true R colour emb d J C)

local notation "site" => (fun _ : Fin 1 => true)
local notation "two" => Fin.append site site
local notation "H" => physicalPinChart (singleHostNumbering colour)
local notation "N" => T.neutralChart
local notation "D" => (H * N)

omit [Nonempty I] in
/-- The two zero-current class legs use the actual fine
projection, with the same unphased class chart on both. -/
def asNeutralFine : NativeCarryChart true R colour emb 0 J J where
  fine := T.fine
  parent := id
  fineWidth := T.fineWidth
  coarseWidth := T.fineWidth
  finePositive := T.finePositive
  coarsePositive := T.finePositive
  fineCount := T.fineCount
  coarseCount := T.fineCount
  finePhase := fun _ => 1
  coarsePhase := fun _ => 1
  transition := fun _ => 1
  phaseRead := fun _ => (mul_one _).symm
  fineUnit := by intro x; simp only [map_one,star_one,mul_one]
  coarseUnit := by intro x; simp only [map_one,star_one,mul_one]
  transitionUnit := by intro j; simp only [map_one,star_one,mul_one]
  coarseProj := T.fineProj
  fineProj := T.fineProj
  coarseScale := T.fineScale
  fineScale := T.fineScale
  coarseLive := T.fineLive
  fineLive := T.fineLive
  coarseRead := by
    have unit : (emb ∘ fun _ : I => (1 : P.field.K)) = (fun _ => (1 : ℂ)) := funext fun _ => map_one emb
    simpa only [Function.id_comp,unit] using T.fineRead
  fineRead := T.fineRead

set_option maxRecDepth 1900 in
/-- The original right self passage closes both class rails and
keeps the original COPY-diagonal point on every class. -/
theorem exists_rightNeutralFineSelfPassage
    (control : CheckerboardEncoderControl R true colour emb)
    (F : NativeProbeExchange R emb site site H D)
    (point : ∀ y, F.exchange *ᵥ Pi.single (y,T.fine y) 1 = Pi.single (T.fine y,y) 1)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour site site)).Finite) :
    ∃ X : NativeProbeExchange R emb site site D D,
      X.exchange = rightCarryClassPassage N F.exchange ∧
      ∀ j, X.exchange *ᵥ Pi.single (j,j) 1 = Pi.single (j,j) 1 := by
  let A := T.asNeutralFine
  let _ : Nonempty J := ‹Nonempty I›.map T.fine
  have z : Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = 0 := by
    funext i; fin_cases i <;> rfl
  let G : MarkedRectangularOperator R two two (Fin.append 0 0) (Fin.append 0 0) :=
    F.placement.castWordsAndCurrents rfl rfl z.symm z.symm
  have read : G.table.map emb = emb F.scale • (orderedProductChart D H * F.exchange * (orderedProductChart H D)ᴴ) := by
    rw [table_castWordsAndCurrents]
    exact F.read
  have unphase : A.carryChart = N := by
    change phasedClassChart T.fine T.fineWidth (emb ∘ fun _ => 1) = _
    have unit : (emb ∘ fun _ : I => (1 : P.field.K)) = (fun _ => (1 : ℂ)) := funext fun _ => map_one emb
    rw [unit]
  have actual : G.table.map emb = emb F.scale •
      (orderedProductChart (H*A.carryChart) H * F.exchange * (orderedProductChart H (H*A.carryChart))ᴴ) := by
    rw [unphase]
    exact read
  obtain ⟨slide,blocks,matched,placed⟩ := A.rightClassReader_laws_of_frt F.exchange F.block_projections point G
    F.scale F.scaleLive actual control.mirror control.conjugate control.compatible control.edge control.left
        control.right
    control.complete finite
  let S := rightCarryClassPassage N F.exchange
  have b : CheckerboardBlockProjections S := blocks
  have inverseSlide : F.exchangeᴴ * ((1 : Matrix J J ℂ) ⊗ₖ (N * Nᴴ)) =
      ((N * Nᴴ) ⊗ₖ (1 : Matrix J J ℂ)) * F.exchangeᴴ := by
    have moved := congrArg Matrix.conjTranspose slide
    simpa only [A,asNeutralFine,neutralChart,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one] using moved.symm
  have back : restrictProbePassage N F.exchangeᴴ = Sᴴ := by
    change _ = (rightCarryClassPassage N F.exchange)ᴴ
    rw [restrictProbePassage_eq_compression, rightCarryClassPassage]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have nIso := T.neutralChart_isometry
  have law : CheckerboardBlockProjections F.exchangeᴴ := by
    simpa only [NativeProbeExchange.adjoint_exchange] using (F.adjoint control).block_projections
  have span (a b : J) (v : J → ℂ) :
      ∃ w : J → ℂ, passageBlock F.exchangeᴴ a b *ᵥ (N *ᵥ v) = N *ᵥ w := by
    refine ⟨passageBlock Sᴴ a b *ᵥ v,?_⟩
    rw [Matrix.mulVec_mulVec, restrictProbePassage_block_slide_of_projection F.exchangeᴴ N nIso inverseSlide,
      back, ← Matrix.mulVec_mulVec]
  have adj : CheckerboardBlockProjections Sᴴ := by
    simpa only [back] using law.restrictProbe N nIso span
  have unit : ProbeExchangeUnits S := by
    constructor
    · intro u v j
      simpa only [Matrix.sum_apply,passageBlock,Matrix.one_apply] using congrFun₂ (b.rowSum v) u j
    · intro u v a
      have h := congrFun₂ (adj.columnSum u) a v
      simp only [Matrix.sum_apply,passageBlock,Matrix.conjTranspose_apply] at h
      rw [← star_sum] at h
      have table := congrArg star h
      simp only [star_star] at table
      by_cases same : v = a
      · subst v; simpa only [Matrix.one_apply_eq,star_one,ite_true] using table
      · simpa only [Matrix.one_apply_ne (Ne.symm same),star_zero,same,ite_false] using table
  let amount := A.classPassageScale control.conjugate F.scale
  let X : NativeProbeExchange R emb site site D D := {
    exchange := S
    iso := b.unitary.1
    coiso := b.unitary.2
    copyLeft := (matrixPassNatural_copyProduct_iff S).mpr b.rowProduct
    copyRight := by
      have copy := (matrixPassNatural_copyProduct_iff Sᴴ).mpr adj.rowProduct
      have law := secondProbeExchange_adjoint_copyNatural Sᴴ adj.unitary.1 adj.unitary.2 copy adj.rowSum
      simpa only [Matrix.conjTranspose_conjTranspose] using law
    units := unit
    placement := (A.placedClassPassage G control.mirror).castWordsAndCurrents rfl rfl z z
    scale := amount
    scaleLive := A.classPassageScale_ne_zero control.conjugate F.scaleLive
    read := by
      rw [table_castWordsAndCurrents]
      rw [unphase] at placed
      exact placed }
  exact ⟨X,rfl,matched⟩

end SymPlGH.TwoSorted.NativeCarryChart
