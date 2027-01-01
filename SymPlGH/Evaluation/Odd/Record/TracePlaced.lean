module

public import SymPlGH.Evaluation.Odd.Record.TraceTrees

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace of a placed state as a pairing

Theorem 15.20 and Lemma 15.24 (statement: `ζ(v^* u)`).

For a bimodule state `Q` whose action is cut at the atom `e`, the readers of the word are absorbed by the action on
both sides and the cut by the action, so the trace `Tr((act_U Q)^† e Θ_U f (Θ_U f)^*)` of Theorem 15.20 is the pairing
`Σ_i Σ_p conj((A F)(p, i)) F(p, i)` of `F = f` at the unit against `A F`, `A` the action at the unit
(`placedTrace_eq_sum`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open HullProduct
open scoped Kronecker
open Matrix (vecMulVec)
open SymPlGH.Evaluation.Odd.Phase (ContourData pairValue)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-- **The trace of a placed state is a pairing** (Section 15): for a bimodule state `Q` whose action is cut at the atom
`e`, `Tr((act_U Q)^† e Θ_U f (Θ_U f)^*) = Σ_i Σ_p conj((A F)(p, i)) F(p, i)`, with `A` the action and `F = f` at the
unit. -/
theorem placedTrace_eq_sum (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
    (e : W.Atom) (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base)) {Q : R.OMap [] (W.wword (U.map Ch.ty))}
    (hQ : R.OBimod laws Q) (hAe : ocut R e.1 (W.act Ch U Q) = W.act Ch U Q) :
    W.placedTrace Ch e U f Q = ∑ i : R.Reg, ∑ p : R.Reg × WordIdx R.letterDim (U.map V.base),
      R.conj ((atUnit (R.regAlgebra laws) (W.act Ch U Q) * atUnit (R.regAlgebra laws) f) p (i, ())) *
        atUnit (R.regAlgebra laws) f p (i, ()) := by
  unfold placedTrace
  rw [atUnit_ocomp, atUnit_oadj, atUnit_ocut, atUnit_ocomp, atUnit_ocomp, atUnit_oadj, atUnit_ocomp]
  have hA : (R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base))
      L.K)) * atUnit (R.regAlgebra laws) (W.act Ch U Q) = atUnit (R.regAlgebra laws) (W.act Ch U Q) := by
    rw [← atUnit_ocut, hAe]
  have hAP : atUnit (R.regAlgebra laws) (W.act Ch U Q) * atUnit (R.regAlgebra laws) (readerWord laws rd U) =
      atUnit (R.regAlgebra laws) (W.act Ch U Q) := by
    rw [← atUnit_ocomp, act_readerWord hW hC hrb hR hri snake U hQ]
  have hPA : atUnit (R.regAlgebra laws) (readerWord laws rd U) * atUnit (R.regAlgebra laws) (W.act Ch U Q) =
      atUnit (R.regAlgebra laws) (W.act Ch U Q) := by
    rw [← atUnit_ocomp, readerWord_act hW hC hrb hri snake U hQ]
  have hP : R.adj (atUnit (R.regAlgebra laws) (readerWord laws rd U)) =
      atUnit (R.regAlgebra laws) (readerWord laws rd U) := by
    rw [← atUnit_oadj, oadj_readerWord_of hrb hra]
  have hE : R.adj (R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base))
      (WordIdx R.letterDim (U.map V.base)) L.K)) =
      R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K) := by
    rw [R.adj_kron_one, adj_leftMul' laws, e.2.2.1]
  have hAE : R.adj (atUnit (R.regAlgebra laws) (W.act Ch U Q)) * (R.leftMul e.1 ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K)) =
      R.adj (atUnit (R.regAlgebra laws) (W.act Ch U Q)) := by
    conv_lhs => rw [← hE]
    rw [← R.adj_mul, hA]
  have hPAd : atUnit (R.regAlgebra laws) (readerWord laws rd U) * R.adj (atUnit (R.regAlgebra laws) (W.act Ch U Q)) =
      R.adj (atUnit (R.regAlgebra laws) (W.act Ch U Q)) := by
    conv_lhs => rw [← hP]
    rw [← R.adj_mul, hAP]
  have hAPd : R.adj (atUnit (R.regAlgebra laws) (W.act Ch U Q)) * atUnit (R.regAlgebra laws) (readerWord laws rd U) =
      R.adj (atUnit (R.regAlgebra laws) (W.act Ch U Q)) := by
    conv_lhs => rw [← hP]
    rw [← R.adj_mul, hPA]
  rw [← Matrix.mul_assoc, hAE, R.adj_mul, hP]
  generalize atUnit (R.regAlgebra laws) (W.act Ch U Q) = A at hA hAP hPA hAE hPAd hAPd ⊢
  generalize atUnit (R.regAlgebra laws) (readerWord laws rd U) = P at hAP hPA hP hPAd hAPd ⊢
  generalize atUnit (R.regAlgebra laws) f = F
  rw [show R.adj A * (P * F * (R.adj F * P)) = (R.adj A * P * F * R.adj F) * P by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm, hAPd, show P * (R.adj A * F * R.adj F) = (P * R.adj A) * F * R.adj F by
      simp only [Matrix.mul_assoc], hPAd, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← R.adj_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, RecordDatum.adj, Matrix.map_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]

variable (V) in
/-- **The sites of the queries**: those of the stored blocks, none for the density. -/
def qSites : Option (Fin V.blockCount) → List (Fin V.pieces)
  | some b => V.blockSites b
  | none => []

variable (W Ch) in
/-- **The states of the queries at an atom**: the realizing state of a stored block, the unit for the density. -/
def qState {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e) :
    ∀ o : Option (Fin V.blockCount), R.OMap [] (W.wword ((qSites V o).map Ch.ty))
  | some b => W.realizer Ch ρ (V.blockSites b) b
  | none => oid laws []

/-- The realizer of a cast state is the cast realizer. -/
theorem realizer_castState {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    {M M' : List (Fin V.pieces)} (h : M = M') (b : Fin V.blockCount) :
    W.realizer Ch ρ M' b = castState (W := W) (Ch := Ch) h (W.realizer Ch ρ M b) := by
  subst h
  rfl

/-- The realizer is a bimodule map. -/
theorem obimod_realizer {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (M : List (Fin V.pieces)) (b : Fin V.blockCount) : R.OBimod laws (W.realizer Ch ρ M b) := by
  classical
  by_cases h : ∃ s : R.OMap [] (W.wword (M.map Ch.ty)), W.NeutralAt e (U := []) s ∧
      ρ.op M s = vecMulVec (fun w => V.blockCoeff b (wordIdxNats w)) (Star.star fun w => V.blockCoeff b (wordIdxNats w))
  · exact (realizer_spec ρ M b h).1.1.1
  · rw [realizer_eq_zero ρ M b h]
    exact obimod_zero

/-- **The trace of the query state of a stored block is the pairing of the contour trees** (Section 15): for
a block fitting the pieces at increasing positions of the word, and contour types along the word at the mask of the
positions, the trace of the query state against the cut density of a represented tree state is the coefficient of the
pinned tree against the query tree of its physical tree, with the reading `δ`. -/
theorem placedTrace_eq_coefficient (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (C : R.PhysCodes) (U : List (Fin V.pieces)) (pos : List ℕ)
    (b : Fin V.blockCount) (hpos : pos.Pairwise (· < ·)) (hlt : ∀ q ∈ pos, q < U.length)
    (hfit : pos.map (fun q => U[q]?) = (V.blockSites b).map some)
    (τ : ℕ → Fin (Fintype.card (TraceType (qSites V))))
    (hτ0 : τ 0 = Fintype.equivFin (TraceType (qSites V)) none)
    (hτ : ChainTypes (qSites V) (some b) τ 1 U (maskOf U.length pos) 0) {w : List (Fin R.letters)}
    (hw : U.map V.base = w) (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t)
    (T₀ : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (hrep : R.TreeRep laws (R.termX laws t ℓ) (some (T₀, ts))) :
    W.placedTrace Ch e U (termOn laws U hw t ℓ) (W.queryState proj pass Ch ρ U pos b) =
      ∑ i : Fin ((ContourData.alphabet (R.physAlphabetId laws C)
            (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).edgeDim
          (ContourData.alphabet (R.physAlphabetId laws C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).root),
        ∑ j : Fin ((ContourData.alphabet (R.physAlphabetId laws C)
            (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).edgeDim
          (ContourData.alphabet (R.physAlphabetId laws C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).root),
          (if (i : ℕ) = j then 1 else 0) *
            (pairValue (ContourData.alphabet (R.physAlphabetId laws C)
                (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))) R.conj
              (ContourData.contourTree (R.physAlphabetId laws C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
                false τ 0 (R.physTreeOf laws C T₀ ts))
              (ContourData.contourTree (R.physAlphabetId laws C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
                true τ 0 (R.physTreeOf laws C T₀ ts))).2.2 i j := by
  subst hw
  have hM : qSites V (some b) = maskW (V.gensWith proj pass) U (maskOf U.length pos) := by
    show V.blockSites b = _
    rw [maskW_maskOf (V.gensWith proj pass) U pos hpos hlt]
    show V.blockSites b = pos.filterMap fun q => U[q]?
    have h2 := congrArg (List.filterMap id) hfit
    simp only [List.filterMap_map, Function.id_comp, List.filterMap_some] at h2
    exact h2.symm
  have hs := obimod_realizer (W := W) (Ch := Ch) ρ (maskW (V.gensWith proj pass) U (maskOf U.length pos)) b
  have hact := act_placeAt_eq_wchain hW hC hR hrb hri snake e U pos hs
  have hQ : R.OBimod laws (W.queryState proj pass Ch ρ U pos b) :=
    obimod_ocomp (obimod_oadj laws (obimod_phys hW readingGens_laws e.2.1.1 _)) hs
  have hAe : ocut R e.1 (W.act Ch U (W.queryState proj pass Ch ρ U pos b)) = W.act Ch U (W.queryState proj pass Ch ρ U
      pos b) := by
    show ocut R e.1 (W.act Ch U (W.placeAt proj pass Ch e U pos _)) = W.act Ch U (W.placeAt proj pass Ch e U pos _)
    rw [hact, ocut_ocut_atom]
  rw [placedTrace_eq_sum hW hC hR hrb hri hra snake e U _ hQ hAe,
    contourPair_eq R laws hr C (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
      (traceContour_dim_pos (qSites V) e.1 (W.qState Ch ρ)) τ
      (R.termX laws t ℓ) T₀ ts hrep]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
  congr 2
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun y _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  show atUnit (R.regAlgebra laws) (W.act Ch U (W.placeAt proj pass Ch e U pos
    (W.realizer Ch ρ (maskW (V.gensWith proj pass) U (maskOf U.length pos)) b))) (r, x) (r', y) = _
  rw [hact, realizer_castState ρ hM b, List.map_map]
  exact (chainVal_traceContour_root (qSites V) hW hC hR hrb hri snake e.1 (W.qState Ch ρ) (some b) τ U
    (maskOf U.length pos) hM hτ0 hτ r r' x y).symm

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
