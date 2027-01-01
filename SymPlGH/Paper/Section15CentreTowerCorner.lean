module

public import SymPlGH.Paper.Section15CentreCorner

/-!
# The image of the corner of the fine cut in the tower passes the strands (Lemma 15.17(b), step 15.p.4)

Along the tower of a reference extended by copies of a passed algebra, a central projection `p` of a stage that
passes a family of letters and the passage `ρ` of the algebra through the stage acts on the next stage as `p ⊗ 1`,
again a central projection passing the extended letters and the extended passage of the algebra
(`StageCorner.succ`). The image of a projection of the base under the column chain of a stage is the left
multiplication by its value, and it moves up the tower as `p ↦ p ⊗ 1` (`stageCorner_succ`).

At a centre wire `W` of a fine cut `c`, the corner `V Vᴴ` of `c` passes both fine strands, and it passes the
passage of the centre through the fine reference when the centre is passed by it (`W.ref`); then its image
`chainCorner W` in the centre-refined reference is a projection passing the two strand letters of the tower
(`chainCorner_passing`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record
open scoped Kronecker

section Stage

variable {D : CentreTowerData} {J : Type} (sel : J → D.L)

/-- A projection of a stage that is a central projection passing the selected letters and passing the passage of
the algebra through the stage. -/
structure StageCorner {n : ℕ} (A : CentreStage D n) (p : Matrix A.X A.X ℂ) : Prop where
  passing : PassingProj A.m A.η A.laws (fun j => A.c (sel j)) p
  passRef : PassesCarrier A.m A.η A.ρ p

variable {sel}

/-- A central projection is the right multiplication by its value at the unit. -/
theorem StageCorner.frobRight_eq {n : ℕ} {A : CentreStage D n} {p : Matrix A.X A.X ℂ} (h : StageCorner sel A p) :
    frobRight A.m (p * A.η) = p :=
  (eq_frobRight_of_comm A.laws p fun a =>
    h.passing.central _ (frobeniusLeftAction_intertwines _ a A.laws.assoc)).symm

/-- **A corner of a stage gives a corner of the next stage**, `p ⊗ 1`. -/
theorem StageCorner.succ {n : ℕ} {A : CentreStage D n} {p : Matrix A.X A.X ℂ} (h : StageCorner sel A p) :
    StageCorner sel A.succ (p ⊗ₖ (1 : Matrix D.N D.N ℂ)) where
  passing :=
    { mem := A.E.kron_one_mem h.passing.mem
      idem := by
        show (p ⊗ₖ (1 : Matrix D.N D.N ℂ) : Matrix (A.X × D.N) (A.X × D.N) ℂ) * (p ⊗ₖ (1 : Matrix D.N D.N ℂ)) =
          p ⊗ₖ (1 : Matrix D.N D.N ℂ)
        rw [← Matrix.mul_kronecker_mul, h.passing.idem, Matrix.one_mul]
      adj := by
        show (p ⊗ₖ (1 : Matrix D.N D.N ℂ) : Matrix (A.X × D.N) (A.X × D.N) ℂ)ᴴ = p ⊗ₖ (1 : Matrix D.N D.N ℂ)
        rw [conjTranspose_kronecker, h.passing.adj, conjTranspose_one]
      central := fun T hT => by
        have hz := A.E.frobRight_kron_one h.passRef
        have hx := PassedAlgebra.leftAction_of_mem (m := A.E.extMul) (η := A.E.extUnit)
          (laws := A.E.ext_laws A.laws) hT
        have key := leftAction_mul_frobRight (A.E.ext_laws A.laws)
          ((show Matrix (A.X × D.N) (A.X × D.N) ℂ from T) * A.E.extUnit)
          ((p ⊗ₖ (1 : Matrix D.N D.N ℂ)) * A.E.extUnit)
        rw [hz, hx] at key
        exact key.symm
      pass := fun j => A.E.extend_passes (A.letter (sel j)) (A.letterPass (sel j)) h.frobRight_eq h.passRef
        (h.passing.pass j) }
  passRef := A.E.extend_passes A.E.toLetter A.selfPass h.frobRight_eq h.passRef h.passRef

/-- The image of a column of the base under the column chain of a stage, as a left multiplication. -/
abbrev stageCorner {n : ℕ} (A : CentreStage D n) (a : Matrix D.X₀ Unit ℂ) : Matrix A.X A.X ℂ :=
  frobeniusLeftAction A.m (A.chain.K * a)

/-- **The image of a column moves up the tower as `p ↦ p ⊗ 1`.** -/
theorem stageCorner_succ {n : ℕ} (A : CentreStage D n) (a : Matrix D.X₀ Unit ℂ) :
    stageCorner A.succ a = stageCorner A a ⊗ₖ (1 : Matrix D.N D.N ℂ) := by
  have hT : stageCorner A a ∈ regularAlg A.m A.laws := frobeniusLeftAction_intertwines _ _ A.laws.assoc
  have e := A.E.kron_one_eq_leftAction hT
  rw [leftAction_unit A.laws] at e
  rw [e, ← Matrix.mul_assoc]
  exact rfl

/-- **The image of a corner of the base is a corner at every stage.** -/
theorem stageCorner_stage {a : Matrix D.X₀ Unit ℂ} (h0 : StageCorner sel (CentreStage.zero D) (stageCorner
    (CentreStage.zero D) a)) : ∀ n, StageCorner sel (D.stage n) (stageCorner (D.stage n) a)
  | 0 => h0
  | n + 1 => by
    rw [D.stage_succ, stageCorner_succ]
    exact (stageCorner_stage h0 n).succ

end Stage

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d} (W : FineCentreWire c)

/-- **The image of the corner of the fine cut passes the strand letters of the tower** (Lemma 15.17(b), step
15.p.4), when the corner passes the centre: `V Vᴴ` passes the passage `W.ref` of the centre through the fine
reference. -/
theorem chainCorner_passing (href : PassesCarrier (fineRefMul c) c.R.unitCol W.ref (c.V * c.Vᴴ)) :
    PassingProj W.centreRef.m W.centreRef.η W.centreRef.laws (fun p : Bool => W.centreRef.c (some p))
      (chainCorner W) := by
  have hbase : stageCorner (CentreStage.zero W.towerData)
      (show Matrix W.towerData.X₀ Unit ℂ from c.V * c.Vᴴ * c.R.unitCol) = c.V * c.Vᴴ := by
    show frobeniusLeftAction (fineRefMul c) ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) *
      (c.V * c.Vᴴ * c.R.unitCol : Matrix (Fin c.k) Unit ℂ)) = c.V * c.Vᴴ
    rw [Matrix.one_mul]
    exact PassedAlgebra.leftAction_of_mem (laws := c.R.specialDaggerFrobenius) c.hp
  have h0 : StageCorner (fun p : Bool => some p) (CentreStage.zero W.towerData) (stageCorner
      (CentreStage.zero W.towerData) (show Matrix W.towerData.X₀ Unit ℂ from c.V * c.Vᴴ * c.R.unitCol)) := by
    rw [hbase]
    exact
      { passing :=
          { mem := c.hp
            idem := by
              show (c.V * c.Vᴴ : Matrix (Fin c.k) (Fin c.k) ℂ) * (c.V * c.Vᴴ) = c.V * c.Vᴴ
              rw [Matrix.mul_assoc, ← Matrix.mul_assoc c.Vᴴ, c.hV.iso, Matrix.one_mul]
            adj := by
              show (c.V * c.Vᴴ : Matrix (Fin c.k) (Fin c.k) ℂ)ᴴ = c.V * c.Vᴴ
              rw [conjTranspose_mul, conjTranspose_conjTranspose]
            central := c.hV.central
            pass := fun p => c.pass p }
        passRef := href }
  exact (stageCorner_stage h0 W.z).passing

end SymPlGH.Paper.Section15
