module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutCount
public import SymPlGH.Evaluation.Odd.Record.FineCutJTrace
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutPass
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramSplit
public import SymPlGH.Evaluation.Odd.Fine.HostFlatClosure
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramFine

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace of the end cut through the passage on the carriers of the host (Lemma 15.17)

Lemma 15.17 (the host is special with a standard unit; the counit is tracial),
Lemma 15.17 (the vacuum and the loop projection), Lemma 15.17 (the end cut and the Gram of the comparison code),
Lemma 15.17.

* `cup_closure_trace_right`: closing a matrix on the **second** leg of the cup of a standard special dagger Frobenius
  matrix algebra is its trace, `(mᴴ η)ᴴ (1 ⊗ T) (mᴴ η) = Tr T`.
* `FineCut.cEndCutPass_close`: the state equation `w(D) = d_B (n / (d_B k²)) u` of `endCutPass_count` opens on the
  carriers of the host: `c m (1 ⊗ D_c) = λ u` with the carrier end cut `D_c` at the scale `k² d_B`.
* `FineCut.cEndCutPass_trace`: **the trace of the carrier end cut** is `d_B (n / (d_B k²))` times the number of
  coordinates of the carrier host (closing the state equation by the carrier unit, a standard special dagger Frobenius
  matrix algebra), for the raw Gram `ρ` of the cut range and `n = (d_B k²)² ρ`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

section Cup

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **Closing a matrix on the second leg of the cup of a standard special dagger Frobenius algebra is its trace.** -/
theorem cup_closure_trace_right {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1) (unitNorm : (ηᴴ * η) () () = Fintype.card X)
    (T : Matrix X X ℂ) :
    ((mᴴ * η)ᴴ * (((1 : Matrix X X ℂ) ⊗ₖ T) * (mᴴ * η))) () () = T.trace := by
  set D := frobeniusCupMatrix m η
  have twice : D * D.map star = 1 :=
    frobeniusCupMatrix_mul_conjugate m η laws conjTranspose_one (Matrix.one_mul m)
      (by rw [one_kronecker_one, Matrix.mul_one]) (by rw [one_kronecker_one, Matrix.mul_one])
  have norm : (Dᴴ * D).trace = (1 : Matrix X X ℂ).trace := by
    rw [frobeniusCupMatrix_normSq m η laws.special (Matrix.one_mul η), unitNorm, trace_one]
  have symm := antilinearInvolution_matrix_symmetric D 1 conjTranspose_one twice norm
  have gram := antilinearInvolution_matrix_gram D 1 conjTranspose_one twice norm
  have gram' : Dᴴ * D = 1 := mul_eq_one_comm.mp gram
  have reshape (i j : X) : (mᴴ * η) (i, j) () = D i j := by
    change D j i = D i j
    exact congrArg (fun M : Matrix X X ℂ => M j i) symm
  have hrow (i j : X) : (((1 : Matrix X X ℂ) ⊗ₖ T) * (mᴴ * η)) (i, j) () = ∑ l, T j l * D i l := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [kroneckerMap_apply, reshape]
    · intro k _ hk
      simp [kroneckerMap_apply, Ne.symm hk]
    · simp
  have e1 : ((mᴴ * η)ᴴ * (((1 : Matrix X X ℂ) ⊗ₖ T) * (mᴴ * η))) () () =
      ∑ j, ∑ l, T j l * (Dᴴ * D) j l := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, reshape, hrow, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e1, gram']
  simp [Matrix.one_apply, Matrix.trace]

/-- **The total moment of the passed centre from the trace of the end cut**: `Σ_z |tr A_z|² = tr D`,
`tr D = d_B (n / (d_B k_v²)) T` (Lemma 15.17), `d_B = b`, `k_v² = s` and the unit normalization
`k b s = n T` of the marginal give `Σ_z |tr A_z|² = b k` (the premise `hcut`). -/
theorem endMoment_of_endCutTrace {Z L : Type} [Fintype Z] [Fintype L] (A : Z → Matrix X X ℂ) (D : Matrix L L ℂ)
    {dBv kv2 n Tc b s k : ℂ} (hb : b ≠ 0) (hs : s ≠ 0)
    (hmom : ∑ z, star (A z).trace * (A z).trace = D.trace) (htr : D.trace = dBv * (n / (dBv * kv2)) * Tc)
    (hdB : dBv = b) (hkv : kv2 = s) (hk : k * (b * s) = n * Tc) :
    ∑ z, star (A z).trace * (A z).trace = b * k := by
  rw [hmom, htr, hdB, hkv]
  have hk' : k = n * Tc / (b * s) := by rw [← hk]; field_simp
  rw [hk']
  field_simp

/-- A matrix read in reindexed coordinates has the same trace. -/
theorem trace_eq_of_reindex {L L' : Type} [Fintype L] [Fintype L'] (e : L ≃ L') (Dm : Matrix L L ℂ)
    (M : Matrix L' L' ℂ) (h : ∀ g y, Dm g y = M (e g) (e y)) : Dm.trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, h]
  exact Equiv.sum_comp e (fun x => M x x)

end Cup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The state equation of the end cut opens on the carriers of the host**: `c m (1 ⊗ D_c) = λ u`. -/
theorem cEndCutPass_close {ρ n : ℂ}
    (hn : ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) ^ 2 * ρ = n)
    (hgram : (BalObj.monoidalDagger _).adjoint
        ((c.vacuum.jCutRangeW (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))) ⊗ₘ
          c.vacuum.jCutRangeW (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) ≫
          c.crossings.pairMulRaw ≫
          c.vacuum.jCutRangeW (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) ≫
      (c.vacuum.jCutRangeW (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))) ⊗ₘ
          c.vacuum.jCutRangeW (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) ≫
          c.crossings.pairMulRaw ≫
          c.vacuum.jCutRangeW (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))) =
        ρ • c.vacuum.jCutRangeW (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) :
    c.cHostCup ≫ (c.cHost ◁ c.cEndCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))) ≫ c.cHostMul =
      ((c.vacuum.V.dB : ℂ) * (n / ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2))) • c.cHostUnit := by
  have e := c.vacuum.endCutPass_count c.vacuum.centre_facts c.pairsPass c.vacuum_endCutPass_maps rfl hn hgram
  have h1 := c.opens_hostCup.comp
    (((c.opens_endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))).whiskerLeft _).comp c.opens_hostMul)
  have h2 := c.opens_hostUnit.smul ((c.vacuum.V.dB : ℂ) * (n / ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2)))
  exact Opens.eq c.r_pos h1 h2 e

/-- **The trace of the carrier end cut**: `d_B (n / (d_B k²))` times the number of coordinates of the
carrier host. -/
theorem cEndCutPass_trace {ρ n : ℂ}
    (hn : ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) ^ 2 * ρ = n)
    (hgram : (BalObj.monoidalDagger _).adjoint
        ((c.vacuum.jCutRangeW (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))) ⊗ₘ
          c.vacuum.jCutRangeW (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) ≫
          c.crossings.pairMulRaw ≫
          c.vacuum.jCutRangeW (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) ≫
      (c.vacuum.jCutRangeW (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))) ⊗ₘ
          c.vacuum.jCutRangeW (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) ≫
          c.crossings.pairMulRaw ≫
          c.vacuum.jCutRangeW (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))) =
        ρ • c.vacuum.jCutRangeW (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) :
    (PassedCarrier.mat (c.cEndCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))).trace =
      (c.vacuum.V.dB : ℂ) * (n / ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2)) * Fintype.card c.cHost.Y := by
  have hcl := cup_closure_trace_right c.cHost_matrixLaws c.cHostUnit_normSq
    (PassedCarrier.mat (c.cEndCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))))
  have e2 : ((PassedCarrier.mat c.cHostUnit)ᴴ * PassedCarrier.mat (c.cHostCup ≫
      (c.cHost ◁ c.cEndCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))) ≫ c.cHostMul)) () () =
      (((PassedCarrier.mat c.cHostMul)ᴴ * PassedCarrier.mat c.cHostUnit)ᴴ *
        (((1 : Matrix c.cHost.Y c.cHost.Y ℂ) ⊗ₖ
          PassedCarrier.mat (c.cEndCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) *
          ((PassedCarrier.mat c.cHostMul)ᴴ * PassedCarrier.mat c.cHostUnit))) () () := by
    simp only [cHostCup, PassedCarrier.mat_comp, PassedCarrier.mat_whiskerLeft, PassedCarrier.mat_adj,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have e3 : ((PassedCarrier.mat c.cHostUnit)ᴴ * PassedCarrier.mat
      (((c.vacuum.V.dB : ℂ) * (n / ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2))) • c.cHostUnit)) () () =
      (c.vacuum.V.dB : ℂ) * (n / ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2)) * Fintype.card c.cHost.Y := by
    rw [PassedCarrier.mat_smul, Matrix.mul_smul]
    exact congrArg (fun z => (c.vacuum.V.dB : ℂ) * (n / ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2)) * z)
      c.cHostUnit_normSq
  refine hcl.symm.trans (e2.symm.trans ?_)
  rw [c.cEndCutPass_close hn hgram]
  exact e3

/-- **The trace of the carrier end cut from the Gram on the carrier cut range** (the fine Gram by `op_eq_of_eq`). -/
theorem cEndCutPass_trace_of_carrierGram {ρ n : ℂ}
    (hn : ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) ^ 2 * ρ = n)
    (hc : PassedCarrier.adj ((c.cJCutRangeW (c.cEndCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))) ⊗ₘ
          c.cJCutRangeW (c.cEndCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) ≫ c.cPairMulRaw ≫
          c.cJCutRangeW (c.cEndCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) ≫
      (c.cJCutRangeW (c.cEndCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))) ⊗ₘ
          c.cJCutRangeW (c.cEndCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) ≫ c.cPairMulRaw ≫
          c.cJCutRangeW (c.cEndCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))) =
        ρ • c.cJCutRangeW (c.cEndCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) :
    (PassedCarrier.mat (c.cEndCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))).trace =
      (c.vacuum.V.dB : ℂ) * (n / ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2)) * Fintype.card c.cHost.Y := by
  have hg := c.opens_endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))
  have hv := ((c.opens_jCutRangeW hg).tensor (c.opens_jCutRangeW hg)).comp
    (c.opens_pairMulRaw.comp (c.opens_jCutRangeW hg))
  have hgr := c.op_eq_of_eq (hv.adjoint.comp hv) ((c.opens_jCutRangeW hg).smul ρ) hc
  exact c.cEndCutPass_trace hn hgr

end FineCut

end SymPlGH.Evaluation.Odd.Fine
