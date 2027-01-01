module

public import SymPlGH.Evaluation.Odd.Record.RecordChainWhisker
public import SymPlGH.Evaluation.Odd.Record.CableRuleTransport
public import SymPlGH.Evaluation.Odd.Record.StrandCableNatural
public import SymPlGH.Evaluation.Odd.Fine.LiftCableSquare

/-!
# A realized cable of a record natural for a map of a word, from the square at the frame (Section 15)

Lemma 15.16 (transporting back through the two free presentations gives the identity over `A`), Lemmas 13.19 and 13.25.

Let `C` be the realization on the opened words of a record, along a column chain, of a map `f` from a word `h` beside
a word `u` to `u` beside `h`, in coordinates `Z`, `Z′` of the juxtaposed words that are pairs of coordinates `X` of `h`
and `W` of `u`. When `C` absorbs the realization of a map `f₁` of `h` beside `u`, the passage of the reference through
`h` is a unitary `c`, and the realization of `f` in the pairs, beside the realization of `f₁` followed by `c^*`, is
natural for the matrix `J` of a map of `u`, the cable `C` is natural for the map (`cableNat_of_frame_square`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ}
  {η' : Matrix (Fin Rr.rdim) Unit ℂ} (C : RefChain R m' η')
  (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = m' i (a, b)) (hK : MatOverL L C.K)
  (hu : MatOverL L R.unitCol)
  {h u : List (Fin Rr.letters)} {X W Z Z' : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
  [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
  (eh : WordIdx Rr.letterDim h ≃ X) (ew : WordIdx Rr.letterDim u ≃ W) (σs : Z ≃ X × W) (τt : Z' ≃ W × X)

/-- **A cable natural for a nonzero multiple of a map is natural for the map.** -/
theorem cableNat_of_smul {h' : List (Fin Rr.letters)} {F : Rr.OMap (h ++ u) (u ++ h')} {J : Rr.OMap u u} {c : L.K}
    (hc : c ≠ 0) (hF : CableNat laws F (c • J)) : CableNat laws F J := by
  unfold CableNat at hF ⊢
  rw [otensor_smul_right, ocomp_smul_right, otensor_smul_left, ocomp_smul_left] at hF
  exact smul_right_injective _ hc hF

/-- **The realization of a map of juxtaposed words at the unit** is the realization of the map read on the pairs of
coordinates. -/
theorem map_atUnit_recordWordRealizeAtL_pairs {f : Matrix (Fin k × Z') (Fin k × Z) ℂ} (hf : MatOverL L f) :
    (atUnit (Rr.regAlgebra laws) (recordWordRealizeAtL laws C hm ((appendIdx eh ew).trans σs.symm)
      ((appendIdx ew eh).trans τt.symm) hK hu hf)).map L.complexEmbedding =
      (C.realizeMat (reix σs.symm τt.symm f)).submatrix ((Equiv.refl (Fin Rr.rdim)).prodCongr (appendIdx ew eh))
        ((Equiv.refl (Fin Rr.rdim)).prodCongr (appendIdx eh ew)) := by
  rw [atUnit_recordWordRealizeAtL]
  ext p q
  rw [recordWordRealizeMatAt_apply, Matrix.submatrix_apply]
  unfold RefChain.realizeMat
  rw [indMat_reix]
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.trans_apply]
  rfl

/-- **A realized cable natural for a map of a word, from the square at the frame** (Section 15): the cable `C` of `h`
through `u`, realized along the chain from `f` in coordinates pairing those of the two words, absorbing the
realization of `f₁` beside `u`; the passage `c` of the reference through `h` unitary; if the realization of `f` on the
pairs, beside the realization of `f₁` followed by `c^*`, is natural for the matrix `Jp` of a map `J` of `u`, then `C`
is natural for `J`. -/
theorem cableNat_of_frame_square {f : Matrix (Fin k × Z') (Fin k × Z) ℂ} (hf : MatOverL L f)
    {f₁ : Matrix (Fin k × X) (Fin k × X) ℂ} (hf₁ : MatOverL L f₁)
    {c : Matrix (X × Fin Rr.rdim) (Fin Rr.rdim × X) ℂ} (hc : WordPassAt laws c h eh) (hcu : cᴴ * c = 1)
    (habs : recordWordRealizeAtL laws C hm ((appendIdx eh ew).trans σs.symm) ((appendIdx ew eh).trans τt.symm) hK hu
        hf =
      ocomp laws (recordWordRealizeAtL laws C hm ((appendIdx eh ew).trans σs.symm) ((appendIdx ew eh).trans τt.symm)
        hK hu hf) (otensor laws (recordWordRealizeAtL laws C hm eh eh hK hu hf₁) (oid laws u)))
    {J : Rr.OMap u u} {Jp : Matrix (Fin Rr.rdim × W) (Fin Rr.rdim × W) ℂ}
    (hJ : ∀ a b, L.complexEmbedding (atUnit (Rr.regAlgebra laws) J a b) = Jp (a.1, ew a.2) (b.1, ew b.2))
    (hsq : (C.realizeMat (reix σs.symm τt.symm f)).submatrix (Equiv.prodAssoc _ _ _) id *
        cableBesideW (W := W) (C.realizeMat f₁ * cᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ Jp) =
      (Jp ⊗ₖ (1 : Matrix X X ℂ)) * ((C.realizeMat (reix σs.symm τt.symm f)).submatrix (Equiv.prodAssoc _ _ _) id *
        cableBesideW (W := W) (C.realizeMat f₁ * cᴴ))) :
    CableNat laws (recordWordRealizeAtL laws C hm ((appendIdx eh ew).trans σs.symm) ((appendIdx ew eh).trans τt.symm)
      hK hu hf) J := by
  have hP₁ : ∀ a b, L.complexEmbedding (atUnit (Rr.regAlgebra laws) (recordWordRealizeAtL laws C hm eh eh hK hu hf₁)
      a b) = C.realizeMat f₁ (a.1, eh a.2) (b.1, eh b.2) := by
    intro a b
    have e := congrFun (congrFun (atUnit_recordWordRealizeAtL laws C hm eh eh hK hu hf₁) a) b
    rw [Matrix.map_apply, recordWordRealizeMatAt_apply] at e
    exact e
  have hQ := map_atUnit_oid_otensor laws ew ew eh hc hJ
  have hP := map_atUnit_otensor_oid laws ew ew eh hJ
  have hR := map_atUnit_otensor_oid laws eh eh ew hP₁
  unfold CableNat
  refine cable_natural_of_atUnit laws (Rr.leftLinear_leftExtend laws _) J ?_
  refine cable_square_of_frame (K := Fin Rr.rdim) ((Equiv.refl (Fin Rr.rdim)).prodCongr (appendIdx eh ew))
    ((Equiv.refl (Fin Rr.rdim)).prodCongr (appendIdx ew eh))
    (map_atUnit_recordWordRealizeAtL_pairs laws C hm hK hu eh ew σs τt hf) ?_ hcu ?_ ?_ hsq
  · have e := congrArg (fun G => (atUnit (Rr.regAlgebra laws) G).map L.complexEmbedding) habs
    simp only [atUnit_ocomp, Matrix.map_mul] at e
    have hPm : (openWhiskerRight W (C.realizeMat f₁)).submatrix
        ((Equiv.refl (Fin Rr.rdim)).prodCongr (appendIdx eh ew))
        ((Equiv.refl (Fin Rr.rdim)).prodCongr (appendIdx eh ew)) =
        (atUnit (Rr.regAlgebra laws) (otensor laws (recordWordRealizeAtL laws C hm eh eh hK hu hf₁)
          (oid laws u))).map L.complexEmbedding := by
      ext a b
      rw [Matrix.map_apply, hR]
      rfl
    rw [hPm]
    exact e.symm
  · ext a b
    rw [Matrix.map_apply, hQ]
    rfl
  · ext a b
    rw [Matrix.map_apply, hP]
    rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
