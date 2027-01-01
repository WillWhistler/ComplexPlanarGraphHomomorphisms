module

public import SymPlGH.Evaluation.Odd.Fine.LiftProjections
public import SymPlGH.Evaluation.Odd.Fine.FineFrameBank
public import SymPlGH.Literature.CodeDiagramNativeVacuum

@[expose] public section

attribute [local simp] Function.swap

/-!
# The total-zero projection of `D D` passes the code passages cabled over the pair (Lemma 15.16, Section 13)

Lemma 15.16 (the code passages `γ_Y` through every word `Y`, cabled from
the letters) and the construction of the lift in Lemma 15.16 (`P_B` passes the S-host and the
seed cables: it fixes the tensor of the units, which the host and the old passages pass literally, and
Section 13 applies).

`FineCodeData.passCable_totalZeroPair`: the passage of the code of `c` through the pair of the strand
`p`, cabled letter after letter (`successiveCarrierPassage (pass c p) (pass c p)`), commutes with
`P_DD`. By Lemma 13.3 at the palette: the cabled passage is actual (`currentCodeMapBank_successiveCarrierPassage`
with `FineCodeData.pass_mem`), unitary, passes the tensor of the units of the pair (each code passage
passes the unit of the strand, `strandCarrier_rowUnit`) and the unit of the code (`pass_natural`), and
`P_DD` fixes the tensor of the units.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- A code passage passes the unit of the strand: `γ (w ⊗ 1) = 1 ⊗ w`. -/
theorem pass_strandUnit (c p : Bool) (w : Fin (d.s c) → ℂ) :
    d.pass c p *ᵥ (fun r => w r.1 * (fun _ => (1 : ℂ)) r.2) = fun r => (fun _ => (1 : ℂ)) r.1 * w r.2 := by
  have flip := probePassage_flip_uniformUnit (d.strandPass p c) (d.strandPass_rowUnit p c) w
  have e : d.strandPass p c = (d.pass c p)ᴴ := by
    simp only [pass, Matrix.conjTranspose_conjTranspose]
  calc d.pass c p *ᵥ (fun r => w r.1 * (fun _ => (1 : ℂ)) r.2)
      = d.pass c p *ᵥ (d.strandPass p c *ᵥ (fun r => (1 : ℂ) * w r.2)) := by rw [flip]
    _ = _ := by rw [Matrix.mulVec_mulVec, e, (d.pass_unitary c p).2, Matrix.one_mulVec]

/-- The blocks of a code passage fix the unit of the strand: `Γ_(j,i) 1 = [j = i] 1`. -/
theorem pass_block_one (c p : Bool) (j i : Fin (d.s c)) :
    passageBlock (d.pass c p) j i *ᵥ (fun _ => (1 : ℂ)) =
      (if j = i then (fun _ => (1 : ℂ)) else 0 : FineProbeLabel S T p → ℂ) := by
  funext y
  have h := congrFun (d.pass_strandUnit c p (fun a => if a = i then 1 else 0)) (y, j)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_one, one_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  simp only [Matrix.mulVec, dotProduct, passageBlock, mul_one]
  have e : (∑ x, ∑ x_1, d.pass c p (y, j) (x, x_1) * if x = i then 1 else 0) =
      ∑ x_1, d.pass c p (y, j) (i, x_1) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [← e, h]
  split_ifs <;> simp


/-- The cabled code passage passes the tensor of the units of the pair. -/
theorem passCable_hostFlip (c p : Bool) (w : Fin (d.s c) → ℂ) :
    successiveCarrierPassage (d.pass c p) (d.pass c p) *ᵥ
        (fun r => w r.1 * (fun _ => (1 : ℂ)) r.2) = fun r => (fun _ => (1 : ℂ)) r.1 * w r.2 := by
  refine probePassage_flip_point _ (fun _ => (1 : ℂ)) (fun j i => ?_) w
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_mulVec]
  simp only [kronecker_mulVec_one, d.pass_block_one]
  funext r
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · by_cases h : j = i <;> simp [h]
  · intro b _ hb
    simp [hb]
  · simp

/-- The cabled code passage passes the unit of the code. -/
theorem passCable_probeFlip (c p : Bool) (x : FineProbeLabel S T p × FineProbeLabel S T p → ℂ) :
    successiveCarrierPassage (d.pass c p) (d.pass c p) *ᵥ
        (fun r => (fun _ => (1 : ℂ)) r.1 * x r.2) = fun r => x r.1 * (fun _ => (1 : ℂ)) r.2 :=
  probePassage_flip_uniformUnit _ (Frames.passageBlock_rowSum_of_unitNatural _
    (MatrixPassNatural.successive_carrier_point (d.pass_natural c p).2.1 (d.pass_natural c p).2.1)) x

/-- The successive carrier passage of each code passage pair lies in the current code map bank of
    the palette for the corresponding neutral channel words. -/
theorem passCable_actual (c p : Bool) :
    successiveCarrierPassage (d.pass c p) (d.pass c p) ∈ X.palette.currentCodeMapBank
      (Fin.append (neutralChannelWord (d.F.shore c)) (neutralChannelWord (d.F.shore p)))
      (Fin.append (neutralChannelWord (d.F.shore p)) (neutralChannelWord (d.F.shore c))) 0 0
      (orderedProductChart (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c)
        (orderedProductChart (d.F.chart p) (d.F.chart p)))
      (orderedProductChart (orderedProductChart (d.F.chart p) (d.F.chart p))
        (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c)) := by
  have h := X.palette.currentCodeMapBank_successiveCarrierPassage (d.codeChart_iso c) (d.F.isometry p)
    (d.F.isometry p) (bank_appendZero (d.pass_mem c p)) (bank_appendZero (d.pass_mem c p)) (d.F.wire p)
    (d.F.wire p)
  rwa [zeroAppend_currents 1 1, zeroAppend_currents 2 2] at h

/-- **`P_DD` passes the code passages cabled over the pair** (Lemma 15.16 and the construction of the lift
there): `γ_(DD) (1 ⊗ P_DD) = (P_DD ⊗ 1) γ_(DD)`. -/
theorem passCable_totalZeroPair (c p : Bool) :
    successiveCarrierPassage (d.pass c p) (d.pass c p) *
        ((1 : Matrix (Fin (d.s c)) (Fin (d.s c)) ℂ) ⊗ₖ d.totalZeroPair p) =
      (d.totalZeroPair p ⊗ₖ (1 : Matrix (Fin (d.s c)) (Fin (d.s c)) ℂ)) *
        successiveCarrierPassage (d.pass c p) (d.pass c p) := by
  have := Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr ⟨d.root c, Finset.mem_univ _⟩ |>.trans_eq
    (Finset.card_fin _))
  have u := successiveCarrierPassage_unitary (d.pass c p) (d.pass c p) (d.pass_unitary c p).1
    (d.pass_unitary c p).2 (d.pass_unitary c p).1 (d.pass_unitary c p).2
  have one_ne : (fun _ => (1 : ℂ) : Fin (d.s c) → ℂ) ≠ 0 := fun h =>
    one_ne_zero (congrFun h (d.root c))
  have pair_ne : (fun _ => (1 : ℂ) : FineProbeLabel S T p × FineProbeLabel S T p → ℂ) ≠ 0 := by
    have := d.nonempty p
    intro h
    exact one_ne_zero (congrFun h (Classical.arbitrary _, Classical.arbitrary _))
  exact X.palette.commutes_projection_of_placedAnchoredRange
    (orderedProductChart (d.F.chart p) (d.F.chart p))
    (orderedProductChart (d.F.chart c) (d.F.chart c) * d.B c)
    (d.pairChart_iso p) (d.codeChart_iso c)
    (d.totalZeroPair p) (d.totalZeroPair_hermitian p) (d.totalZeroPair_idem p)
    (successiveCarrierPassage (d.pass c p) (d.pass c p)) u.1
    (fun _ => 1) (fun _ => 1) pair_ne one_ne (d.totalZeroPair_fix p)
    (d.passCable_hostFlip c p) (d.passCable_probeFlip c p) (d.totalZeroPair_actual p) (d.code_wire c)
    (d.passCable_actual c p) X.mirror X.conj X.keep X.edge X.left X.right (X.finite _)

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
