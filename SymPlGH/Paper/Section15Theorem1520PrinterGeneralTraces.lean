module

public import SymPlGH.Paper.Section15Theorem1520PrinterGeneralPhys
public import SymPlGH.Evaluation.Odd.Record.TraceDensity

/-!
# The traces of a scaled represented state as pairings

See Section 15 (Theorem 15.20, Step 7).

When the value at the unit of a state `f` of a word of pieces is `P F`, a scalar times a map represented by a
distributed tree with dictionary nodes, the trace of the query state of a stored block against the cut density of `f`
is `conj(P) P` times the coefficient of the pinned tree against the query tree of the physical tree of `F`
(`xplacedTrace_eq_coefficient`), and so is the trace of the cut density (`xdensTrace_eq_coefficient`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open HullProduct
open scoped Kronecker
open Matrix (vecMulVec)
open SymPlGH.Evaluation.Odd.Phase (ContourData pairValue)

namespace RecordDatum

/-- **A pairing of a scaled map** is the pairing of the map times `conj(P) P`. -/
theorem sum_conj_smul {L : ExactFieldPresentation} (R : RecordDatum L) {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix κ κ L.K) (F : Matrix κ (ι × Unit) L.K) (P : L.K) :
    ∑ i : ι, ∑ p : κ, R.conj ((A * (P • F)) p (i, ())) * (P • F) p (i, ()) =
      R.conj P * P * ∑ i : ι, ∑ p : κ, R.conj ((A * F) p (i, ())) * F p (i, ()) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
  ring

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd} {D : R.NodeDict}

/-- **The trace of the query state of a stored block against a scaled represented state is a pairing** (Section 15):
for a block fitting the pieces at increasing positions of the word and contour types along the word at the mask of the
positions, when the value at the unit of `f` is `P F` with `F` represented by a distributed tree with dictionary nodes,
the trace of the query state against the cut density of `f` is `conj(P) P` times the coefficient of the pinned tree
against the query tree of the physical tree of `F`, with the reading `δ`. -/
theorem xplacedTrace_eq_coefficient (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (C : R.XPhysCodes D) (U : List (Fin V.pieces)) (pos : List ℕ)
    (b : Fin V.blockCount) (hpos : pos.Pairwise (· < ·)) (hlt : ∀ q ∈ pos, q < U.length)
    (hfit : pos.map (fun q => U[q]?) = (V.blockSites b).map some)
    (τ : ℕ → Fin (Fintype.card (TraceType (qSites V))))
    (hτ0 : τ 0 = Fintype.equivFin (TraceType (qSites V)) none)
    (hτ : ChainTypes (qSites V) (some b) τ 1 U (maskOf U.length pos) 0)
    (f : R.OMap [] (U.map V.base)) (F : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (c : L.K) (hf : atUnit (R.regAlgebra laws) f = c • F)
    (T₀ : DTree (XNode R D)) (ts : List (Option (Fin R.letters)))
    (hrep : R.XTreeRep laws D F (some (T₀, ts))) :
    W.placedTrace Ch e U f (W.queryState proj pass Ch ρ U pos b) = R.conj c * c *
      ∑ i : Fin ((ContourData.alphabet (R.xphysAlphabetId laws D C)
            (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).edgeDim
          (ContourData.alphabet (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).root),
        ∑ j : Fin ((ContourData.alphabet (R.xphysAlphabetId laws D C)
            (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).edgeDim
          (ContourData.alphabet (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).root),
          (if (i : ℕ) = j then 1 else 0) *
            (pairValue (ContourData.alphabet (R.xphysAlphabetId laws D C)
                (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))) R.conj
              (ContourData.contourTree (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
                false τ 0 (R.xphysTreeOf laws D C T₀ ts))
              (ContourData.contourTree (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
                true τ 0 (R.xphysTreeOf laws D C T₀ ts))).2.2 i j := by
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
  rw [placedTrace_eq_sum hW hC hR hrb hri hra snake e U _ hQ hAe, hf, R.sum_conj_smul,
    xcontourPair_eq R laws D hr C (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
      (traceContour_dim_pos (qSites V) e.1 (W.qState Ch ρ)) τ F T₀ ts hrep]
  congr 1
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

/-- **The trace of the cut density of a scaled represented state is a pairing** (Section 15): for contour types
along the word at the empty mask with the query without sites, when the value at the unit of `f` is `P F` with `F`
represented by a distributed tree with dictionary nodes, the trace of the cut density of `f` is `conj(P) P` times the
coefficient of the pinned tree against the query tree of the physical tree of `F`, with the reading `δ`. -/
theorem xdensTrace_eq_coefficient (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (C : R.XPhysCodes D) (U : List (Fin V.pieces))
    (τ : ℕ → Fin (Fintype.card (TraceType (qSites V))))
    (hτ0 : τ 0 = Fintype.equivFin (TraceType (qSites V)) none)
    (hτ : ChainTypes (qSites V) none τ 1 U (maskOf U.length []) 0)
    (f : R.OMap [] (U.map V.base)) (F : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (c : L.K) (hf : atUnit (R.regAlgebra laws) f = c • F)
    (T₀ : DTree (XNode R D)) (ts : List (Option (Fin R.letters)))
    (hrep : R.XTreeRep laws D F (some (T₀, ts))) :
    densTrace laws rd e U f = R.conj c * c *
      ∑ i : Fin ((ContourData.alphabet (R.xphysAlphabetId laws D C)
            (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).edgeDim
          (ContourData.alphabet (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).root),
        ∑ j : Fin ((ContourData.alphabet (R.xphysAlphabetId laws D C)
            (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).edgeDim
          (ContourData.alphabet (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).root),
          (if (i : ℕ) = j then 1 else 0) *
            (pairValue (ContourData.alphabet (R.xphysAlphabetId laws D C)
                (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))) R.conj
              (ContourData.contourTree (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
                false τ 0 (R.xphysTreeOf laws D C T₀ ts))
              (ContourData.contourTree (R.xphysAlphabetId laws D C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
                true τ 0 (R.xphysTreeOf laws D C T₀ ts))).2.2 i j := by
  have hM0 : qSites V none = maskW (V.gensWith 0 0) U (maskOf U.length []) := (maskW_maskOf_nil U).symm
  have hs : R.OBimod laws (castState (W := W) (Ch := Ch) hM0
      (oid laws [] : R.OMap [] (W.wword ((qSites V none).map Ch.ty)))) := obimod_ocast _ _ (obimod_oid laws [])
  have hact := act_placeAt_eq_wchain hW hC hR hrb hri snake e U [] hs
  rw [densTrace_eq_sum hrb hri hra e U _, hf, R.sum_conj_smul,
    xcontourPair_eq R laws D hr C (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
      (traceContour_dim_pos (qSites V) e.1 (W.qState Ch ρ)) τ F T₀ ts hrep]
  congr 1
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
