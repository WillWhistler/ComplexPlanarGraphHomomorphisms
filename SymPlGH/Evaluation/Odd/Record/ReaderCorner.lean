module

public import SymPlGH.Evaluation.Odd.Record.ReaderDimensions
public import SymPlGH.Evaluation.Odd.Record.PhysicalTensor
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPush
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLifts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace of the neutral projection of a piece and the dimension of its support

Lemma 15.17 (the positive relative bends are standard and the contractions are ordinary
positive traces; `H_Y = Y Y^v`, with unit `id_Y`; the reader and its
mate on the dual pair; the selected pieces and their dimensions).

With standard bends:

* the partial trace over the dual letter of the mate of a bimodule map `Θ` on a letter is the passed partial trace of
  `Θ` (`wordTrace_mateLetter`): closing the mate on the right closes `Θ` on the left;
* for a self-adjoint idempotent `Θ` the passed partial trace is the left multiplication by the Gram of the adjoint of
  the left bend `κ = cap (1 ⊗ Θ)` (`passedTrace_eq_leftMul_gram`), and it has the trace of `Θ` (`trace_passedTrace`);
* so the trace of the neutral projection `Q_a = Θ_a ⊗ Θ_a^∨` of a piece is `tr (L_G L_G)`, `G` the Gram of the
  adjoint of the left bend of its reader (`trace_pieceCorner`), and the Grams of the two bends of the reader have left
  multiplications of equal traces (`trace_leftMul_gram_pieceCap`).

For local charts whose Grams of the bends of the readers are `b` times elements `p` and `q`, `b` the dimension of the
whole type of the piece, the supports are `p` and `q` (`LocalCharts.leftSupp_eq`, `LocalCharts.rightSupp_eq`); with
`q` idempotent and the projection of the whole type cut by `p` of trace `b² tr L_p` (for instance when its bend trace
is `b²` on a central `p`, `LocalCharts.trace_ocut_proj_of_bendTrace`), the trace of the projection cut by the left
support is the trace of the neutral projection of the piece (`LocalCharts.trace_leftSupp_proj`); the supports are
idempotent when `p` and `q` are (`LocalCharts.leftSupp_idem_of`, `LocalCharts.rightSupp_idem_of`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The cup of a letter at the unit is `1_R ⊗ cup`** (the naturality law of the cups). -/
theorem atUnit_ocup (a : Fin R.letters) :
    atUnit (R.regAlgebra laws) (ocup laws a) =
      Matrix.of fun p q => (if p.1 = q.1 then 1 else 0) * R.cup a p.2 q.2 :=
  atUnit_ocomplete_of_natural laws (R.cup a) fun q p => by
    rw [wordPassage_c, wordPassage_c]
    exact laws.cup_natural a p q

/-- **The bend of a map on a letter at the unit**: `((Θ ⊗ 1) η)(s₂, (x, y)) = Σ_{x₂} Θ(s₂ x, s x₂) cup(x₂, y)`. -/
theorem atUnit_letterBend_apply {b : Fin R.letters} (Θ : R.OMap [b] [b]) (s₂ s : R.Reg)
    (j₂ : Fin (R.letterDim b)) (j₃ : Fin (R.letterDim (R.dual b))) :
    atUnit (R.regAlgebra laws) (letterBend laws b Θ) (s₂, (j₂, (j₃, ()))) (s, ()) =
      ∑ x₂, atUnit (R.regAlgebra laws) Θ (s₂, (j₂, ())) (s, (x₂, ())) * R.cup b (x₂, (j₃, ())) () := by
  classical
  have hm : letterBend laws b Θ = ocomp laws
      (ocast R (u' := [b, R.dual b]) (v' := [b, R.dual b]) rfl rfl (otensor laws Θ (oid laws [R.dual b])))
      (ocup laws b) :=
    eq_of_heq (heq_ocomp rfl rfl rfl (heq_ocast _ _ _).symm HEq.rfl)
  have hC := atUnit_heq (laws := laws) (u := [b, R.dual b]) (v := [b, R.dual b]) (u' := [b] ++ [R.dual b])
    (v' := [b] ++ [R.dual b]) rfl rfl
    (heq_ocast (R := R) (u' := [b, R.dual b]) (v' := [b, R.dual b]) rfl rfl (otensor laws Θ (oid laws [R.dual b])))
  have r5 : ∀ (h : WordIdx R.letterDim [b, R.dual b] = WordIdx R.letterDim ([b] ++ [R.dual b]))
      (x : Fin (R.letterDim b)) (y : Fin (R.letterDim (R.dual b))),
      appendEquiv R.letterDim [b] [R.dual b] (cast h (x, (y, ()))) = ((x, ()), (y, ())) :=
    fun _ _ _ => rfl
  rw [hm]
  unfold ocomp
  rw [atUnit_compNode, hC, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.cast_apply,
    Fintype.sum_prod_type, Fintype.sum_unique, PUnit.default_eq_unit, atUnit_otensor_oid, r5]
  rw [atUnit_ocup laws b]
  simp only [Matrix.of_apply, Prod.mk.injEq, and_true, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit laws in
/-- The nested cap of a one-letter word is the cap of the letter, entrywise. -/
theorem capMat_single (b : Fin R.letters) (y : Fin (R.letterDim (R.dual b))) (x : Fin (R.letterDim b)) :
    R.capMat [b] (y, ()) (x, ()) = R.cap b () (y, (x, ())) := by
  show (1 : Matrix Unit Unit L.K) () () * R.cap b () (y, (x, ())) = _
  rw [Matrix.one_apply_eq, one_mul]

/-- **The partial trace of the mate is the passed partial trace** (standard bends): closing the mate `Θ^∨` of a
bimodule map on its dual letter closes `Θ` on the left, after passing the reference through the letter. -/
theorem wordTrace_mateLetter (hs : R.Snake) (hb : R.StandardBends) {b : Fin R.letters} {Θ : R.OMap [b] [b]}
    (hΘ : R.OBimod laws Θ) : R.wordTrace laws (mateLetter laws b Θ) = R.passedTrace laws Θ := by
  classical
  ext g g'
  have key : R.passedTrace laws Θ g g' = ∑ xb : WordIdx R.letterDim [R.dual b], ∑ x : WordIdx R.letterDim [b],
      ∑ xb' : WordIdx R.letterDim [R.dual b], ∑ x' : WordIdx R.letterDim [b], R.capMat [b] xb x *
        (∑ y₁ : WordIdx R.letterDim [R.dual b], ∑ s, ∑ s₂,
          (wordPassage (R.refPassage laws) [R.dual b]).cinv (g, xb) (y₁, s₂) *
            atUnit (R.regAlgebra laws) Θ (s₂, x) (s, x') *
              (wordPassage (R.refPassage laws) [R.dual b]).c (y₁, s) (g', xb')) *
        R.conj (R.capMat [b] xb' x') :=
    (passedTrace_eq_rbendTrace laws hs hb [b] Θ g g').trans (atUnit_rbendTrace_apply laws [b] Θ g g')
  have hcc : ∀ (y : Fin (R.letterDim (R.dual b))) (x : Fin (R.letterDim b)),
      R.conj (R.cap b () (y, (x, ()))) = R.cup b (x, (y, ())) () := fun y x => by
    rw [hb, R.conj_conj laws]
  rw [key]
  have hm : mateLetter laws b Θ = ocomp laws
      (ocast R (u' := [R.dual b, b, R.dual b]) (v' := [R.dual b]) rfl rfl
        (otensor laws (ocap laws b) (oid laws [R.dual b])))
      (ocast R (u' := [R.dual b]) (v' := [R.dual b, b, R.dual b]) rfl rfl
        (otensor laws (oid laws [R.dual b]) (letterBend laws b Θ))) :=
    eq_of_heq ((heq_mateLetter_bent hΘ).trans
      (heq_ocomp rfl rfl rfl (heq_ocast _ _ _).symm (heq_ocast _ _ _).symm))
  have hC1 := atUnit_heq (laws := laws) (u := [R.dual b, b, R.dual b]) (v := [R.dual b])
    (u' := [R.dual b, b] ++ [R.dual b]) (v' := [] ++ [R.dual b]) rfl rfl
    (heq_ocast (R := R) (u' := [R.dual b, b, R.dual b]) (v' := [R.dual b]) rfl rfl
      (otensor laws (ocap laws b) (oid laws [R.dual b])))
  have hC2 := atUnit_heq (laws := laws) (u := [R.dual b]) (v := [R.dual b, b, R.dual b])
    (u' := [R.dual b] ++ []) (v' := [R.dual b] ++ [b, R.dual b]) rfl rfl
    (heq_ocast (R := R) (u' := [R.dual b]) (v' := [R.dual b, b, R.dual b]) rfl rfl
      (otensor laws (oid laws [R.dual b]) (letterBend laws b Θ)))
  have r1 : ∀ (h : WordIdx R.letterDim [R.dual b] = WordIdx R.letterDim ([] ++ [R.dual b]))
      (v : Fin (R.letterDim (R.dual b))),
      appendEquiv R.letterDim [] [R.dual b] (cast h (v, ())) = ((), (v, ())) := fun _ _ => rfl
  have r2 : ∀ (h : WordIdx R.letterDim [R.dual b, b, R.dual b] = WordIdx R.letterDim ([R.dual b, b] ++ [R.dual b]))
      (j₁ : Fin (R.letterDim (R.dual b))) (j₂ : Fin (R.letterDim b)) (j₃ : Fin (R.letterDim (R.dual b))),
      appendEquiv R.letterDim [R.dual b, b] [R.dual b] (cast h (j₁, (j₂, (j₃, ())))) =
        ((j₁, (j₂, ())), (j₃, ())) := fun _ _ _ _ => rfl
  have r3 : ∀ (h : WordIdx R.letterDim [R.dual b, b, R.dual b] = WordIdx R.letterDim ([R.dual b] ++ [b, R.dual b]))
      (j₁ : Fin (R.letterDim (R.dual b))) (j₂ : Fin (R.letterDim b)) (j₃ : Fin (R.letterDim (R.dual b))),
      appendEquiv R.letterDim [R.dual b] [b, R.dual b] (cast h (j₁, (j₂, (j₃, ())))) =
        ((j₁, ()), (j₂, (j₃, ()))) := fun _ _ _ _ => rfl
  have r4 : ∀ (h : WordIdx R.letterDim [R.dual b] = WordIdx R.letterDim ([R.dual b] ++ []))
      (v : Fin (R.letterDim (R.dual b))),
      appendEquiv R.letterDim [R.dual b] [] (cast h (v, ())) = ((v, ()), ()) := fun _ _ => rfl
  simp only [wordTrace, Matrix.of_apply, hm]
  unfold ocomp
  rw [atUnit_compNode, hC1, hC2, atUnit_otensor laws (oid laws [R.dual b]) (letterBend laws b Θ)]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.cast_apply, Fintype.sum_prod_type, Fintype.sum_unique, atUnit_otensor_oid, r1, r2, r3, r4]
  simp only [tensorConj, Matrix.of_apply]
  rw [atUnit_oid_one laws [R.dual b], Matrix.one_mul]
  simp only [atUnit_letterBend_apply laws Θ]
  rw [atUnit_ocap laws b]
  simp only [Matrix.of_apply, Prod.mk.injEq, and_true, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hcm : ∀ (y : Fin (R.letterDim (R.dual b))) (x : Fin (R.letterDim b)),
      R.capMat [b] (y, PUnit.unit) (x, PUnit.unit) = R.cap b () (y, (x, ())) := fun y x => capMat_single b y x
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, PUnit.default_eq_unit, hcm, hcc]
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2.2.2.2, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1),
      fun q => (q.2.2.1, q.1, q.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2, q.2.2.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun p => ?_
  simp only [Equiv.coe_fn_mk]
  ring


/-- **The nested cap of a one-letter word is the cap of the letter.** -/
theorem capWord_single (b : Fin R.letters) :
    (capWord laws [b] : R.OMap (R.revDual [b] ++ [b]) []) = ocap laws b := by
  apply eq_of_heq
  have hT : R.LeftLinear (otensor laws (oid laws (R.revDual [])) (otensor laws (ocap laws b) (oid laws []))) :=
    leftLinear_otensor laws _ _
  have h1 : HEq (otensor laws (oid laws (R.revDual [])) (otensor laws (ocap laws b) (oid laws [])))
      (otensor laws (ocap laws b) (oid laws [])) :=
    heq_of_eq (oid_nil_otensor laws _ (leftLinear_otensor laws _ _))
  have h2 : HEq (otensor laws (ocap laws b) (oid laws [])) (ocap laws b) := by
    rw [otensor_oid_nil laws _ (obimod_ocap laws b).1]
    exact heq_ocast _ _ _
  exact (heq_of_eq (ocomp_oid_left laws _ (leftLinear_ocast _ _ hT))).trans ((heq_ocast _ _ _).trans (h1.trans h2))

/-- **The nested cup of a one-letter word is the cup of the letter.** -/
theorem cupWord_single (b : Fin R.letters) :
    (cupWord laws [b] : R.OMap [] ([b] ++ R.revDual [b])) = ocup laws b := by
  apply eq_of_heq
  have h3 : HEq (otensor laws (cupWord laws ([] : List (Fin R.letters))) (oid laws [R.dual b]))
      (oid laws [R.dual b]) :=
    (heq_otensor (u₂ := []) (v₂ := []) rfl rfl rfl rfl (HEq.rfl : HEq (cupWord laws ([] : List (Fin R.letters)))
      (oid laws ([] : List (Fin R.letters)))) HEq.rfl).trans
      (heq_of_eq (oid_nil_otensor laws _ (leftLinear_oid laws _)))
  exact (heq_ocast _ _ _).trans ((heq_ocomp rfl rfl (by simp [revDual])
    ((heq_otensor rfl rfl rfl (by simp [revDual]) HEq.rfl h3).trans (heq_of_eq (otensor_oid_oid laws _ _)))
    HEq.rfl).trans (heq_of_eq (ocomp_oid_left laws _ (obimod_ocup laws _).1)))

/-- **The passed partial trace of a self-adjoint idempotent bimodule map on a letter is the left multiplication by
the Gram of the adjoint of its left bend** `κ = cap (1 ⊗ Θ)` (standard bends). -/
theorem passedTrace_eq_leftMul_gram (hs : R.Snake) (hb : R.StandardBends) {b : Fin R.letters} {Θ : R.OMap [b] [b]}
    (hΘ : R.OBimod laws Θ) (hΘΘ : ocomp laws Θ Θ = Θ) (hΘs : oadj laws Θ = Θ) :
    R.passedTrace laws Θ = R.leftMul (R.gramValue (atUnit (R.regAlgebra laws)
      (oadj laws (ocomp laws (ocap laws b) (otensor laws (oid laws [R.dual b]) Θ))))) := by
  set T := otensor laws (oid laws [R.dual b]) Θ with hTdef
  set κ := ocomp laws (ocap laws b) T with hκ
  have hI := obimod_oid laws [R.dual b]
  have hT : R.OBimod laws T := obimod_otensor hI hΘ
  have hκb : R.OBimod laws κ := obimod_ocomp (obimod_ocap laws b) hT
  have hσ : R.OBimod laws (oadj laws κ) := obimod_oadj laws hκb
  have hTs : oadj laws T = T := by
    rw [hTdef, oadj_otensor laws _ _ hI.2.2 hΘ.2.1, oadj_oid, hΘs]
  have hTT : ocomp laws T T = T := by
    rw [hTdef, otensor_ocomp_obimod laws _ _ _ _ hI hΘ, ocomp_oid_right, hΘΘ]
  have hr : rbendTrace laws [b] Θ = ocomp laws (oadj laws (oadj laws κ)) (oadj laws κ) := by
    rw [oadj_oadj laws κ hκb.1, hκ, oadj_ocomp, hTs, ← ocomp_assoc, ocomp_assoc laws T T, hTT]
    unfold rbendTrace
    rw [capWord_single]
    rfl
  have hat : atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (oadj laws κ)) (oadj laws κ)) =
      R.adj (atUnit (R.regAlgebra laws) (oadj laws κ)) * atUnit (R.regAlgebra laws) (oadj laws κ) := by
    unfold ocomp
    rw [atUnit_compNode, atUnit_oadj]
  ext g g'
  rw [passedTrace_eq_rbendTrace laws hs hb [b] Θ g g', hr, hat]
  exact R.adj_mul_eq_leftMul_gramValue laws hσ.2.2 g g'

/-- **The passed partial trace has the trace of the map.** -/
theorem trace_passedTrace {u : List (Fin R.letters)} (f : R.OMap u u) :
    Matrix.trace (R.passedTrace laws f) = Matrix.trace (atUnit (R.regAlgebra laws) f) := by
  set P := wordPassage (R.refPassage laws) u
  have h : Matrix.trace (R.passedTrace laws f) = Matrix.trace (P.c * (atUnit (R.regAlgebra laws) f * P.cinv)) := by
    simp only [Matrix.trace, Matrix.diag_apply, passedTrace, Matrix.of_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [h, Matrix.trace_mul_comm, Matrix.mul_assoc, P.cinv_c, Matrix.mul_one]

variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The trace of the neutral projection of a piece** (standard bends): `tr Q_a = tr (L_G L_G)` for the Gram `G` of
the adjoint of the left bend of its reader. -/
theorem trace_pieceCorner (hs : R.Snake) (hb : R.StandardBends) {rd : R.PieceReaders base}
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (a : Fin p) :
    Matrix.trace (atUnit (R.regAlgebra laws) (pieceCorner laws rd a)) =
      Matrix.trace (R.leftMul (R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws rd a)))) *
        R.leftMul (R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws rd a))))) := by
  rw [pieceCorner_eq_otensor_mate hs hrb a, trace_atUnit_otensor, wordTrace_mateLetter laws hs hb (hrb a),
    passedTrace_eq_leftMul_gram laws hs hb (hrb a) (hri a) (hra a)]
  rfl

/-- **The two bends of a reader have Grams with left multiplications of equal traces** (standard bends):
`tr L_{gram κ^†} = tr Θ = tr L_{gram θ}` for `κ = cap (1 ⊗ Θ)` and `θ = (Θ ⊗ 1) cup`. -/
theorem trace_leftMul_gram_pieceCap (hs : R.Snake) (hb : R.StandardBends) {rd : R.PieceReaders base}
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (a : Fin p) :
    Matrix.trace (R.leftMul (R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws rd a))))) =
      Matrix.trace (R.leftMul (R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws rd a)))) := by
  have h1 := passedTrace_eq_leftMul_gram laws hs hb (hrb a) (hri a) (hra a)
  have h2 := trace_atUnit_eq_trace_leftMul_gram laws hs hb (rd a) (hrb a) (hri a) (hra a)
  rw [cupWord_single] at h2
  calc _ = Matrix.trace (R.passedTrace laws (rd a)) := by rw [h1]; rfl
    _ = Matrix.trace (atUnit (R.regAlgebra laws) (rd a)) := trace_passedTrace laws (rd a)
    _ = _ := h2

namespace WholeLifts

namespace LocalCharts

variable {laws} {W : R.WholeLifts laws} {rd : R.PieceReaders base} (Ch : W.LocalCharts rd)

/-- **The left support is `p` when the Gram of the bend of the reader is `b • p`**, `b ≠ 0` the dimension of the whole
type of the piece. -/
theorem leftSupp_eq {a : Fin p} {β : L.K} (hβ : β ≠ 0) (hdim : (W.dim (Ch.ty a) : L.K) = β) {pa : R.Reg → L.K}
    (hp : R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws rd a)) = β • pa) : Ch.leftSupp a = pa := by
  unfold leftSupp
  rw [hdim, hp, smul_smul, inv_mul_cancel₀ hβ, one_smul]

/-- **The right support is `q` when the Gram of the adjoint of the left bend of the reader is `b • q`.** -/
theorem rightSupp_eq {a : Fin p} {β : L.K} (hβ : β ≠ 0) (hdim : (W.dim (Ch.ty a) : L.K) = β) {qa : R.Reg → L.K}
    (hq : R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws rd a))) = β • qa) :
    Ch.rightSupp a = qa := by
  unfold rightSupp
  rw [hdim, hq, smul_smul, inv_mul_cancel₀ hβ, one_smul]

/-- **The left support is idempotent when `p` is.** -/
theorem leftSupp_idem_of {a : Fin p} {β : L.K} (hβ : β ≠ 0) (hdim : (W.dim (Ch.ty a) : L.K) = β)
    {pa : R.Reg → L.K} (hp : R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws rd a)) = β • pa)
    (hpp : R.prod pa pa = pa) : R.prod (Ch.leftSupp a) (Ch.leftSupp a) = Ch.leftSupp a := by
  rw [Ch.leftSupp_eq hβ hdim hp, hpp]

/-- **The right support is idempotent when `q` is.** -/
theorem rightSupp_idem_of {a : Fin p} {β : L.K} (hβ : β ≠ 0) (hdim : (W.dim (Ch.ty a) : L.K) = β)
    {qa : R.Reg → L.K} (hq : R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws rd a))) = β • qa)
    (hqq : R.prod qa qa = qa) : R.prod (Ch.rightSupp a) (Ch.rightSupp a) = Ch.rightSupp a := by
  rw [Ch.rightSupp_eq hβ hdim hq, hqq]

/-- **The trace of the projection of the whole type cut by the left support is the trace of the neutral projection
of the piece** (standard bends), when the Grams of the bends of the reader are `b • p` and `b • q` with `q`
idempotent, `b ≠ 0` the dimension of the whole type, and the projection of the whole type cut by `p` has the trace
`b² tr L_p`. -/
theorem trace_leftSupp_proj (hs : R.Snake) (hb : R.StandardBends) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) (a : Fin p) {β : L.K}
    (hβ : β ≠ 0) (hdim : (W.dim (Ch.ty a) : L.K) = β) {pa qa : R.Reg → L.K} (hqq : R.prod qa qa = qa)
    (hp : R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws rd a)) = β • pa)
    (hq : R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws rd a))) = β • qa)
    (hwhole : Matrix.trace (atUnit (R.regAlgebra laws) (ocut R pa (W.proj (Ch.ty a)))) =
      β ^ 2 * Matrix.trace (R.leftMul pa)) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocut R (Ch.leftSupp a) (W.proj (Ch.ty a)))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (pieceCorner laws rd a)) := by
  have htw := trace_leftMul_gram_pieceCap laws hs hb hrb hri hra a
  rw [hp, hq, leftMul_smul, leftMul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at htw
  have hqp : Matrix.trace (R.leftMul qa) = Matrix.trace (R.leftMul pa) := mul_left_cancel₀ hβ htw
  rw [Ch.leftSupp_eq hβ hdim hp, trace_pieceCorner laws hs hb hrb hri hra a, hq, hwhole, leftMul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, leftMul_mul_leftMul laws, hqq, hqp, smul_eq_mul,
    sq]

end LocalCharts

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
