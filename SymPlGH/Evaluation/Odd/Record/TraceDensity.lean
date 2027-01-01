module

public import SymPlGH.Evaluation.Odd.Record.TracePlaced

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace of the cut density as a pairing

Theorem 15.20 and Lemma 15.24 (statement: `ζ(v^* u)`).

The placement of the unit at no positions is the unit of the word cut at the atom (`placeAt_nil`), whose action is the
readers of the word cut at the atom (`act_placeAt_nil`). The trace `Tr(e Θ_U f (Θ_U f)^*)` is the pairing of `f` against
the readers cut at `e` applied to it (`densTrace_eq_sum`), hence the coefficient of the pinned tree against the query
tree of the density, the query without sites (`densTrace_eq_coefficient`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open HullProduct
open scoped Kronecker
open SymPlGH.Evaluation.Odd.Phase (ContourData pairValue)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-- The mask of the empty mask word is empty. -/
theorem maskW_maskOf_nil (U : List (Fin V.pieces)) : maskW (V.gensWith proj pass) U (maskOf U.length []) = [] := by
  rw [maskW_maskOf (V.gensWith proj pass) U [] List.Pairwise.nil fun q h => absurd h List.not_mem_nil]
  rfl

/-- **The placement of units at every letter is the unit of the word.** -/
theorem heq_placeDR_unitWord (hW : W.Laws) : ∀ U : List (Fin V.pieces),
    HEq ((Diag.placeDR (V.gensWith proj pass) Ch.ty U (maskOf U.length [])).phys R.unit) (W.unitWord (U.map Ch.ty))
  | [] => heq_of_eq (ocut_unit laws _)
  | a :: U => by
    rw [show (a :: U).length = U.length + 1 from rfl, maskOf_succ_false U.length [] (List.not_mem_nil)]
    show HEq (ocast R _ _ (otensor laws ((Diag.unit (G := readingGens Ch.ty V.spin
      V.parity) a).phys R.unit) ((Diag.placeDR (V.gensWith proj pass) Ch.ty U
        (maskOf U.length ([] : List ℕ))).phys R.unit))) _
    refine (heq_ocast _ _ _).trans (HEq.trans ?_ (W.heq_unitWord_cons (Ch.ty a) (U.map Ch.ty)).symm)
    refine heq_otensor (by simp [wword]) (by simp [wword]) (by rw [maskW_maskOf_nil]; rfl) rfl ?_
      (heq_placeDR_unitWord hW U)
    show HEq (ocut R R.unit (ocast R rfl (wword_single _).symm (W.unit (Ch.ty a)))) _
    rw [ocut_unit laws]
    exact heq_ocast _ _ _

/-- **The placement of the unit at no positions is the unit of the word cut at the atom.** -/
theorem placeAt_nil_eq (hW : W.Laws) (e : W.Atom) (U : List (Fin V.pieces))
    (hM0 : qSites V none = maskW (V.gensWith proj pass) U (maskOf U.length [])) :
    W.placeAt proj pass Ch e U [] (castState (W := W) (Ch := Ch) hM0
        (oid laws [] : R.OMap [] (W.wword ((qSites V none).map Ch.ty)))) =
      ocut R e.1 (W.unitWord (U.map Ch.ty)) := by
  rw [placeAt_eq_ocut hW e U [] _]
  congr 1
  have hv : W.wword ((maskW (V.gensWith proj pass) U (maskOf U.length [])).map Ch.ty) = [] := by
    rw [← hM0]
    rfl
  apply eq_of_heq
  refine HEq.trans ?_ (heq_placeDR_unitWord (proj := proj) (pass := pass) hW U)
  refine (heq_ocomp rfl hv rfl (heq_ocast hv rfl _).symm (heq_ocast _ _ _)).trans ?_
  rw [ocomp_oid_right]
  exact heq_ocast _ _ _

/-- **The action of the placement of the unit at no positions is the readers of the word cut at the atom.** -/
theorem act_placeAt_nil (hW : W.Laws) (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd a)) (snake : R.Snake)
    (e : W.Atom) (U : List (Fin V.pieces)) (hM0 : qSites V none = maskW (V.gensWith proj pass) U (maskOf U.length [])) :
    W.act Ch U (W.placeAt proj pass Ch e U [] (castState (W := W) (Ch := Ch) hM0
        (oid laws [] : R.OMap [] (W.wword ((qSites V none).map Ch.ty))))) =
      ocut R e.1 (readerWord laws rd U) := by
  rw [placeAt_nil_eq hW e U hM0, act_ocut hW hC U e.2.1.1, act_unitWord hW hC hrb snake U]

/-- **The trace of the cut density is a pairing** (Section 15): `Tr(e Θ_U f (Θ_U f)^*) = Σ_i Σ_p conj((E F)(p, i))
F(p, i)`, with `E` the readers cut at `e` and `F = f` at the unit. -/
theorem densTrace_eq_sum (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (e : W.Atom) (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base)) :
    densTrace laws rd e U f = ∑ i : R.Reg, ∑ p : R.Reg × WordIdx R.letterDim (U.map V.base),
      R.conj ((atUnit (R.regAlgebra laws) (ocut R e.1 (readerWord laws rd U)) * atUnit (R.regAlgebra laws) f) p
        (i, ())) * atUnit (R.regAlgebra laws) f p (i, ()) := by
  have hPb := obimod_readerWord_of laws hrb U
  have hPP : atUnit (R.regAlgebra laws) (readerWord laws rd U) * atUnit (R.regAlgebra laws) (readerWord laws rd U) =
      atUnit (R.regAlgebra laws) (readerWord laws rd U) := by
    rw [← atUnit_ocomp, readerWord_idem_of laws hrb hri U]
  have hP : R.adj (atUnit (R.regAlgebra laws) (readerWord laws rd U)) =
      atUnit (R.regAlgebra laws) (readerWord laws rd U) := by
    rw [← atUnit_oadj, oadj_readerWord_of hrb hra]
  have hE : R.adj (R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base))
      (WordIdx R.letterDim (U.map V.base)) L.K)) =
      R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K) := by
    rw [R.adj_kron_one, adj_leftMul' laws, e.2.2.1]
  have hPE : atUnit (R.regAlgebra laws) (readerWord laws rd U) * (R.leftMul e.1 ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K)) =
      (R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K)) *
        atUnit (R.regAlgebra laws) (readerWord laws rd U) := by
    have h := congrArg (atUnit (R.regAlgebra laws))
      (ocomp_ocut_right laws e.2.1.1 (readerWord laws rd U) (oid laws (U.map V.base)) hPb.1 hPb.2.1)
    rw [atUnit_ocomp, atUnit_ocut, atUnit_ocut, atUnit_ocomp, atUnit_oid_one, Matrix.mul_one, Matrix.mul_one] at h
    exact h
  unfold densTrace
  rw [atUnit_ocut, atUnit_ocut, atUnit_ocomp, atUnit_oadj, atUnit_ocomp, R.adj_mul, hP]
  generalize atUnit (R.regAlgebra laws) (readerWord laws rd U) = P at hPP hP hPE ⊢
  generalize (R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base))
    (WordIdx R.letterDim (U.map V.base)) L.K)) = E at hE hPE ⊢
  generalize atUnit (R.regAlgebra laws) f = F
  have key : Matrix.trace (E * (P * F * (R.adj F * P))) = Matrix.trace (R.adj (E * P * F) * F) := by
    calc Matrix.trace (E * (P * F * (R.adj F * P)))
        = Matrix.trace (P * (E * P * F * R.adj F)) := by
          rw [show E * (P * F * (R.adj F * P)) = (E * P * F * R.adj F) * P by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
      _ = Matrix.trace (P * E * F * R.adj F) := by
          rw [show P * (E * P * F * R.adj F) = (P * E) * P * F * R.adj F by simp only [Matrix.mul_assoc], hPE,
            Matrix.mul_assoc E P P, hPP, ← hPE]
      _ = Matrix.trace (R.adj F * (P * E * F)) := by
          rw [Matrix.trace_mul_comm]
      _ = Matrix.trace (R.adj (E * P * F) * F) := by
          rw [R.adj_mul, R.adj_mul, hE, hP]
          simp only [Matrix.mul_assoc]
  rw [key]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, RecordDatum.adj, Matrix.map_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]

/-- **The trace of the cut density is the pairing of the contour trees** (Section 15): for contour types
along the word at the empty mask with the query without sites, the trace of the cut density of a represented tree state
is the coefficient of the pinned tree against the query tree of its physical tree, with the reading `δ`. -/
theorem densTrace_eq_coefficient (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (C : R.PhysCodes) (U : List (Fin V.pieces))
    (τ : ℕ → Fin (Fintype.card (TraceType (qSites V))))
    (hτ0 : τ 0 = Fintype.equivFin (TraceType (qSites V)) none)
    (hτ : ChainTypes (qSites V) none τ 1 U (maskOf U.length []) 0) {w : List (Fin R.letters)}
    (hw : U.map V.base = w) (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t)
    (T₀ : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (hrep : R.TreeRep laws (R.termX laws t ℓ) (some (T₀, ts))) :
    densTrace laws rd e U (termOn laws U hw t ℓ) =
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
  have hM0 : qSites V none = maskW (V.gensWith 0 0) U (maskOf U.length []) := (maskW_maskOf_nil U).symm
  have hs : R.OBimod laws (castState (W := W) (Ch := Ch) hM0
      (oid laws [] : R.OMap [] (W.wword ((qSites V none).map Ch.ty)))) := obimod_ocast _ _ (obimod_oid laws [])
  have hact := act_placeAt_eq_wchain hW hC hR hrb hri snake e U [] hs
  rw [densTrace_eq_sum hrb hri hra e U _,
    contourPair_eq R laws hr C (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
      (traceContour_dim_pos (qSites V) e.1 (W.qState Ch ρ)) τ (R.termX laws t ℓ) T₀ ts hrep]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
  congr 2
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun y _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [← act_placeAt_nil hW hC hrb snake e U hM0, hact, List.map_map]
  exact (chainVal_traceContour_root (qSites V) hW hC hR hrb hri snake e.1 (W.qState Ch ρ) none τ U
    (maskOf U.length []) hM0 hτ0 hτ r r' x y).symm

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
