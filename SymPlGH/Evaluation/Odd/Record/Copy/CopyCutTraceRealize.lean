module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutTrace
public import SymPlGH.Evaluation.Odd.Record.RecordChainTensor
public import SymPlGH.Evaluation.Odd.Fine.RefChainTrace

/-!
# The trace law of a host realized along a column chain (Section 15)

Lemma 15.17 (the contractions are ordinary positive traces), Lemma 15.17
(the realization on the opened words along the column chain).

The realization on the opened words along a column chain is the realization of the chain reindexed by the word wires
(`recordWordRealizeMatAt_apply`), so a product and a unit realized from matrices `f`, `g` over the reference of the
slot resolution, with scales `a`, `b`, satisfy the trace law of the host (`RecordDatum.HostTraceLaw`) as soon as `f`
and `g` satisfy it at the reference of the slot resolution (`hostTraceLaw_recordWordRealizeAtL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ}
  {η' : Matrix (Fin Rr.rdim) Unit ℂ} (C : RefChain R m' η')
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {u v : List (Fin Rr.letters)}

variable (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = m' i (a, b)) (hK : MatOverL L C.K)
  (hu : MatOverL L R.unitCol)

/-- **The trace law of a realized host** (Section 15): a product and a unit realized along the chain from matrices
`f`, `g` with scales `a`, `b` satisfy the trace law when the scaled `f` and `g` satisfy it at the reference of the slot
resolution. -/
theorem hostTraceLaw_recordWordRealizeAtL {w : List (Fin Rr.letters)} {W₀ : Type} [Fintype W₀] [DecidableEq W₀]
    (eW : WordIdx Rr.letterDim w ≃ Z) (eWW : WordIdx Rr.letterDim (w ++ w) ≃ Y)
    (e₀ : WordIdx Rr.letterDim [] ≃ W₀) {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : MatOverL L f)
    {g : Matrix (Fin k × Z) (Fin k × W₀) ℂ} (hg : MatOverL L g) (hgl : LeftLin (F.compMulOf sort R.ι) g)
    (a b : L.K)
    (h : ∀ x i j, ∑ y, L.complexEmbedding a * f (i, eW y) (j, eWW ((appendEquiv Rr.letterDim w w).symm (x, y))) =
      Star.star (L.complexEmbedding b * g (j, eW x) (i, e₀ ()))) :
    HostTraceLaw laws (a • recordWordRealizeAtL laws C hm eWW eW hK hu hf)
      (b • recordWordRealizeAtL laws C hm e₀ eW hK hu hg) := by
  intro r r'' x
  apply L.complexEmbedding.injective
  rw [map_sum, laws.conj_embedding]
  have hM := fun p q => congrFun (congrFun (atUnit_recordWordRealizeAtL laws C hm eWW eW hK hu hf) p) q
  have hU := fun p q => congrFun (congrFun (atUnit_recordWordRealizeAtL laws C hm e₀ eW hK hu hg) p) q
  simp only [Matrix.map_apply] at hM hU
  simp only [atUnit_smul, Matrix.smul_apply, smul_eq_mul, map_mul, hM, hU, recordWordRealizeMatAt_apply]
  have hgl' : LeftLin (F.compMulOf sort R.ι) (L.complexEmbedding b • g) := by
    intro c
    rw [Matrix.smul_mul, Matrix.mul_smul, hgl c]
  have key := C.realizeMat_ptrace (L.complexEmbedding a • f) hgl' (e₀ ()) (fun y => eW y)
    (fun x' y => eWW ((appendEquiv Rr.letterDim w w).symm (eW.symm x', y)))
    (fun x' i j => by simpa [Matrix.smul_apply] using h (eW.symm x') i j) (eW x) r r''
  simp only [Equiv.symm_apply_apply, C.realizeMat_smul, Matrix.smul_apply, smul_eq_mul] at key
  rw [key, star_mul']
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
