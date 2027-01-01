module

public import SymPlGH.Evaluation.Odd.Fine.FineComponent
public import SymPlGH.Evaluation.Odd.Fine.VacuumSlot
public import SymPlGH.Evaluation.Odd.Fine.CodeLaws

/-!
# The slot of the vacuum on a passing component of the fine reference (Section 15)

Lemma 15.16 (`F(P_0)(1)` is the sum over `k` of `z_k δ_k` with `z_k`
central projections of sum one, which pass every word by the transparency of `P_0`. The unit is split by
minimal nonzero central projections passing every strand, and exactly one `z_k` is one)
and Lemma 13.19.

* `FineCodeData.cross_vacuum`, `FineCodeData.pointFlips`: the vacuum atom of a fine code passes every
  crossing of the fine codes literally (its passage through a strand is natural for the vacuum,
  `pass_natural`, and the cable and the compression keep it), so the point flips hold at the vacuum.
* `FineCodeData.vacPoint_passing`: the left multiplication by the image `z_i` of the vacuum at a
  slot `i` is a passing projection: idempotent, self-adjoint and central by the point flips
  (`compSlotImage_central`), and passing both strand carriers, since the slot embedding intertwines
  the passages (`slotPointed_passes`) and the passage of the code passes the vacuum literally.
* `FineCodeData.exists_vacSlot`: on a passing component `z = V Vᴴ` below which every passing
  projection is `0` or `z`, exactly as chosen by `exists_strandComponent`, some slot has
  `Vᴴ R(z_vac) = Vᴴ`: the `z_i` are passing projections with sum one
  (`FineCodeData.exists_vacComponent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker

/-- A passage natural for a basis point has the trivial block at that point. -/
theorem passageBlock_point_of_natural {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U]
    [DecidableEq U] (R : Matrix (Y × U) (U × Y) ℂ) (x : U)
    (h : MatrixPassNatural (unitCarrierPassage (H := Y)) R (Matrix.single x () (1 : ℂ))) (a : U) :
    passageBlock R a x = if a = x then 1 else 0 := by
  ext y y'
  unfold MatrixPassNatural at h
  have e := congrFun (congrFun h (y, a)) ((), y')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    unitCarrierPassage, Matrix.submatrix_apply, Matrix.single_apply, Fintype.univ_punit,
    Finset.sum_singleton] at e
  by_cases hax : a = x
  · subst hax
    simp only [passageBlock, ite_true, Matrix.one_apply]
    by_cases hy : y = y' <;> simpa [hy] using e
  · simp only [passageBlock, hax, ite_false, Matrix.zero_apply]
    simpa [Ne.symm hax] using e

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **The vacuum atom of the passing code passes every crossing of the fine codes literally.** -/
theorem cross_vacuum (s t : Bool) (a : Fin (d.s s)) :
    passageBlock (d.cross s t) a (d.root s) = if a = d.root s then 1 else 0 := by
  have one := (d.pass_natural s t).2.2
  have cabled := MatrixPassNatural.successive_carrier_point one one
  have blk := passageBlock_point_of_natural _ _ cabled a
  change passageBlock (restrictProbePassage (d.B t) (successiveCarrierPassage (d.pass s t)
    (d.pass s t))) a (d.root s) = _
  rw [restrictProbePassage_block, blk]
  split_ifs
  · rw [Matrix.mul_one, d.B_isometry]
  · rw [Matrix.mul_zero, Matrix.zero_mul]

/-- **The vacuum atoms of the fine codes are carried by the point flips** (Lemma 15.16, the
transparency of `P_0`). -/
theorem pointFlips (s : Bool) : d.codeFamily.PointFlips s (d.root s) := by
  intro t a i
  obtain ⟨b, x⟩ := i
  change d.cross t s (d.root s, a) (b, x) = _
  rw [d.cross_opposite s t, Matrix.conjTranspose_apply]
  have h := congrFun (congrFun (d.cross_vacuum s t x) b) a
  change d.cross s t (b, x) (d.root s, a) = _ at h
  rw [h]
  by_cases hx : x = d.root s
  · subst hx
    rw [ite_eq_left rfl]
    by_cases hb : b = a
    · subst hb
      erw [Matrix.one_apply_eq]
      rw [ite_eq_left rfl, star_one]
    · erw [Matrix.one_apply_ne hb]
      rw [ite_eq_right (fun e => hb (Prod.ext_iff.mp e).1), star_zero]
  · split_ifs with h1 h2 h3
    · exact absurd h1 hx
    · exact absurd h1 hx
    · exact absurd (Prod.ext_iff.mp h3).2 hx
    · exact star_zero _

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ} (R : d.codeFamily.SlotResolution sort k)

/-- **On a passing component exactly as chosen by `exists_strandComponent`, the vacuum lies at one
slot** (Lemma 15.16: on a minimal central projection passing every strand exactly one `z_k` is one):
some slot `vac` has `Vᴴ R(z_vac) = Vᴴ`. -/
theorem exists_vacSlot (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p : Bool) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V)
    (hmem : V * Vᴴ ∈ R.refAlg) (hne : V * Vᴴ ≠ 0)
    (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0) :
    ∃ vac : Fin (d.codeFamily.slotCount sort p),
      Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R p vac (d.root p)) = Vᴴ :=
  gen_exists_vacSlot R d.strandCarrier d.root (d.pointFlips p) (fun j => (d.pass_natural p j).2.2) full hV hmem hne hmin

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
