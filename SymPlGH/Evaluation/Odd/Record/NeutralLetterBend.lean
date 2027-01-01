module

public import SymPlGH.Evaluation.Odd.Record.BendTrace
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelCaps
public import SymPlGH.Evaluation.Odd.Record.PassageTwo
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjointTensor
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace
public import SymPlGH.Evaluation.Odd.Record.ReaderDimensions

@[expose] public section

attribute [local simp] Function.swap

/-!
# The standard bend of a self-dual neutral letter

See Section 15.

For a bimodule state `η` of a word `w w` of the record, with the physical cup `κ = cupWord w` and cap `κ' = capWord w`
of `w` (snakes `R.Snake` and standard bends `R.StandardBends`):

* `leftBend`, `rightBendAdj`, `snakeOf`: `G = (κ' ⊗ 1)(1 ⊗ η)`, `H^† = (η^† ⊗ 1)(1 ⊗ κ)` and the snake
  `(η^† ⊗ 1)(1 ⊗ η)`; `eq_oid_otensor_leftBend_cupWord`: `η = (1 ⊗ G) κ`; `snakeOf_eq_leftBend_rightBendAdj`: the snake
  is `G H^†`.
* `trace_atUnit_closeRight`: closing a map of `w X` by the physical cup keeps the trace at the unit (the cup is an
  isometry passing the reference); `trace_adj_mul_leftBend`: `‖G‖² = ‖η‖²`; `adj_mul_atUnit_rightBendAdj`:
  `H H^† = tr_2 (η η^†)` (`ptrRight`, the partial trace over the second leg).
* `ptrRight_eq_of_snakeOf`: **the standard bend of the letter**: if the snake of `η` is a self-adjoint `Q` with
  `tr Q = ‖η‖²` at the unit, then `tr_2 (η η^†) = Q`. The flat cup norm: `‖G - H^†‖² = ‖G‖² + ‖H‖² - 2 tr (G H^†) =
  2 (‖η‖² - tr Q) = 0`, so `G = H^†` and `tr_2 (η η^†) = H H^† = G H^† = Q`.
* `snakeThrough_eq`: the snake `(η^† ⊗ Q)(Q ⊗ η)` through a projection compressing `η` and `η^†` is the snake.
* `closeThrough`, `trace_atUnit_closeThrough_eq`: **closing the last letter keeps the trace**: for a bimodule state
  `η` with `(1 ⊗ Q) η = η` and `tr_2 (η η^†) = Q`, a bimodule idempotent `P` and `F` with `F (P ⊗ Q) = F`,
  `tr (P ⊗ η^†)(F ⊗ Q)(P ⊗ η) = tr F` at the unit, by the partial trace over the last copy of `w` (`ptrLast`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The left bend of a state of `w w`**: `(cap_w ⊗ 1_w)(1_{w^v} ⊗ η) : w^v → w`. -/
def leftBend {w : List (Fin R.letters)} (η : R.OMap [] (w ++ w)) : R.OMap (R.revDual w) w :=
  ocomp laws (otensor laws (capWord laws w) (oid laws w))
    (ocast R (List.append_nil _) (List.append_assoc _ _ _).symm (otensor laws (oid laws (R.revDual w)) η))

/-- **The adjoint right bend of a state of `w w`**: `(η^† ⊗ 1_{w^v})(1_w ⊗ cup_w) : w → w^v`. -/
def rightBendAdj {w : List (Fin R.letters)} (η : R.OMap [] (w ++ w)) : R.OMap w (R.revDual w) :=
  ocomp laws (otensor laws (oadj laws η) (oid laws (R.revDual w)))
    (ocast R (List.append_nil _) (List.append_assoc _ _ _).symm (otensor laws (oid laws w) (cupWord laws w)))

/-- **The snake of a state of `w w`**: `(η^† ⊗ 1_w)(1_w ⊗ η) : w → w`. -/
def snakeOf {w : List (Fin R.letters)} (η : R.OMap [] (w ++ w)) : R.OMap w w :=
  ocomp laws (otensor laws (oadj laws η) (oid laws w))
    (ocast R (List.append_nil _) (List.append_assoc _ _ _).symm (otensor laws (oid laws w) η))

/-! ## Bending a state of `w w` by the nested cup and cap -/

variable {laws}

/-- **Two states side by side**: `(1_v ⊗ B) P = (P ⊗ 1_{v'}) B` for bimodule states `P` and `B`. -/
theorem ocomp_oid_otensor_state {v v' : List (Fin R.letters)} (P : R.OMap [] v) (B : R.OMap [] v')
    (hP : R.OBimod laws P) (hB : R.OBimod laws B) :
    ocomp laws (otensor laws (oid laws v) B) (ocast R rfl (List.append_nil v).symm P) =
      ocomp laws (otensor laws P (oid laws v')) B := by
  have e1 : ocast R rfl (List.append_nil v).symm P = otensor laws P (oid laws []) :=
    (otensor_oid_nil laws P hP.1).symm
  rw [e1, ocomp_oid_otensor_otensor_oid P B hP hB]
  rw [← ocomp_otensor_oid_oid_otensor P B hB, oid_nil_otensor laws B hB.1]

/-- The left bend of a bimodule state is a bimodule map. -/
theorem obimod_leftBend {w : List (Fin R.letters)} {η : R.OMap [] (w ++ w)} (hη : R.OBimod laws η) :
    R.OBimod laws (leftBend laws η) :=
  obimod_ocomp (obimod_otensor (obimod_capWord laws w) (obimod_oid laws w))
    (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hη))

/-- **A state of `w w` is the right leg of the nested cup bent by its left bend** (the snake of the word):
`η = (1_w ⊗ G)(cup_w)` for `G` the left bend of `η`. -/
theorem eq_oid_otensor_leftBend_cupWord (snake : R.Snake) {w : List (Fin R.letters)} (η : R.OMap [] (w ++ w))
    (hη : R.OBimod laws η) :
    ocomp laws (otensor laws (oid laws w) (leftBend laws η)) (cupWord laws w) = η := by
  have hκ := obimod_cupWord laws w
  have hκ' := obimod_capWord laws w
  have hK1 : R.OBimod laws (otensor laws (capWord laws w) (oid laws w)) :=
    obimod_otensor hκ' (obimod_oid laws w)
  -- the left bend distributed over the identity of `w`
  have e1 : otensor laws (oid laws w) (leftBend laws η) =
      ocomp laws (otensor laws (oid laws w) (otensor laws (capWord laws w) (oid laws w)))
        (otensor laws (oid laws w) (ocast R (List.append_nil _) (List.append_assoc _ _ _).symm
          (otensor laws (oid laws (R.revDual w)) η))) :=
    oid_otensor_ocomp _ _ hK1 w
  rw [e1, ← ocomp_assoc]
  -- the state `η` placed beside the cup
  have e2 : HEq (ocomp laws (otensor laws (oid laws w) (ocast R (List.append_nil _)
        (List.append_assoc _ _ _).symm (otensor laws (oid laws (R.revDual w)) η))) (cupWord laws w))
      (ocomp laws (otensor laws (cupWord laws w) (oid laws (w ++ w))) η) := by
    have h3 : HEq (otensor laws (oid laws w) (ocast R (List.append_nil _) (List.append_assoc _ _ _).symm
        (otensor laws (oid laws (R.revDual w)) η))) (otensor laws (oid laws (w ++ R.revDual w)) η) := by
      refine (heq_otensor rfl rfl (List.append_nil _).symm (List.append_assoc _ _ _) HEq.rfl
        (heq_ocast _ _ _)).trans ?_
      refine (heq_otensor_assoc (oid laws w) (oid laws (R.revDual w)) η).symm.trans ?_
      rw [otensor_oid_oid]
    refine (heq_ocomp rfl (by simp) (by simp) h3 (heq_ocast rfl (List.append_nil _).symm
      (cupWord laws w)).symm).trans ?_
    exact heq_of_eq (ocomp_oid_otensor_state (cupWord laws w) η hκ hη)
  -- the snake of the word on the first two legs
  have hA : w ++ ((R.revDual w ++ w) ++ w) = (w ++ R.revDual w) ++ (w ++ w) := by simp
  have e3 : HEq (ocomp laws (ocast R hA rfl (otensor laws (oid laws w) (otensor laws (capWord laws w)
        (oid laws w)))) (otensor laws (cupWord laws w) (oid laws (w ++ w))))
      (oid laws (w ++ w)) := by
    have h4 : HEq (ocast R hA rfl (otensor laws (oid laws w) (otensor laws (capWord laws w) (oid laws w))))
        (otensor laws (otensor laws (oid laws w) (capWord laws w)) (oid laws w)) :=
      (heq_ocast _ _ _).trans (heq_otensor_assoc _ _ _).symm
    have h5 : HEq (otensor laws (cupWord laws w) (oid laws (w ++ w)))
        (otensor laws (ocast R rfl (List.append_assoc w (R.revDual w) w) (otensor laws (cupWord laws w)
          (oid laws w))) (oid laws w)) := by
      rw [← otensor_oid_oid laws w w]
      refine (heq_otensor_assoc (cupWord laws w) (oid laws w) (oid laws w)).symm.trans ?_
      exact heq_otensor rfl (List.append_assoc _ _ _) rfl rfl (heq_ocast _ _ _).symm HEq.rfl
    refine (heq_ocomp (by simp) (by simp) (by simp) h4 h5).trans ?_
    rw [← otensor_ocomp_oid _ _ (obimod_ocast _ _ (obimod_otensor hκ (obimod_oid laws w))) w,
      snakeWord_left laws snake w]
    refine (heq_otensor rfl (List.append_nil w) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
    exact heq_of_eq (otensor_oid_oid laws w w)
  apply eq_of_heq
  refine (heq_ocomp rfl hA rfl (heq_ocast hA rfl _).symm e2).trans ?_
  rw [ocomp_assoc]
  refine (heq_ocomp rfl rfl rfl e3 HEq.rfl).trans ?_
  exact heq_of_eq (ocomp_oid_left laws η hη.1)

/-- **The snake of a state of `w w` is its left bend after its adjoint right bend** (the snake of the word):
`(η^† ⊗ 1)(1 ⊗ η) = G H^†`, `G` the left bend and `H^† = (η^† ⊗ 1)(1 ⊗ cup_w)`. -/
theorem snakeOf_eq_leftBend_rightBendAdj (snake : R.Snake) {w : List (Fin R.letters)} (η : R.OMap [] (w ++ w))
    (hη : R.OBimod laws η) :
    snakeOf laws η = ocomp laws (leftBend laws η) (rightBendAdj laws η) := by
  have hGb := obimod_leftBend hη
  have hD := eq_oid_otensor_leftBend_cupWord snake η hη
  have e1 : otensor laws (oid laws w) η = ocomp laws (otensor laws (oid laws w)
      (otensor laws (oid laws w) (leftBend laws η))) (otensor laws (oid laws w) (cupWord laws w)) := by
    conv_lhs => rw [← hD]
    exact oid_otensor_ocomp _ _ (obimod_otensor (obimod_oid laws w) hGb) w
  have e2 : ocomp laws (otensor laws (oadj laws η) (oid laws w))
      (otensor laws (oid laws (w ++ w)) (leftBend laws η)) =
      ocomp laws (leftBend laws η) (otensor laws (oadj laws η) (oid laws (R.revDual w))) := by
    rw [ocomp_otensor_oid_oid_otensor _ _ hGb,
      ← ocomp_oid_otensor_otensor_oid _ _ (obimod_oadj laws hη) hGb, oid_nil_otensor laws _ hGb.1]
    rfl
  have h3 : HEq (otensor laws (oid laws w) (otensor laws (oid laws w) (leftBend laws η)))
      (otensor laws (oid laws (w ++ w)) (leftBend laws η)) := by
    refine (heq_otensor_assoc (oid laws w) (oid laws w) (leftBend laws η)).symm.trans ?_
    exact heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws w w)) HEq.rfl
  unfold snakeOf rightBendAdj
  rw [e1]
  apply eq_of_heq
  refine (heq_ocomp rfl (by simp) rfl HEq.rfl ((heq_ocast _ _ _).trans
    (heq_ocomp (List.append_nil w) (by simp) (by simp) h3
      ((heq_ocast (List.append_nil w) (List.append_assoc w w (R.revDual w)).symm _).symm)))).trans ?_
  rw [ocomp_assoc, e2]
  exact heq_of_eq (ocomp_assoc laws _ _ _).symm

/-! ## The reference passing the nested cup -/

variable (laws)

/-- **The identity of a word tensored with a map**, at the unit: the loop of the map through the passage of the word. -/
theorem atUnit_oid_otensor_loop {u v v' : List (Fin R.letters)} (X : R.OMap v v') :
    atUnit (R.regAlgebra laws) (otensor laws (oid laws u) X) =
      (R.loopMap (wordPassage (R.refPassage laws) u) (atUnit (R.regAlgebra laws) X)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u v)) := by
  rw [atUnit_otensor, R.tensorConj_eq_loop laws, atUnit_oid_one, R.extendRight_one, Matrix.one_mul]

/-- **The reference passes the nested cup**: `c_{w w^v} (g ⊗ cup) = cup ⊗ g`. -/
theorem cupFlat_passage (w : List (Fin R.letters)) (z : WordIdx R.letterDim (w ++ R.revDual w)) (s g : R.Reg) :
    ∑ z', (wordPassage (R.refPassage laws) (w ++ R.revDual w)).c (z, s) (g, z') * R.cupFlat w z' () =
      if s = g then R.cupFlat w z () else 0 := by
  classical
  set PV := wordPassage (R.refPassage laws) (w ++ R.revDual w)
  have h := atUnit_cupWord laws w
  rw [cupWord_eq, ocomplete, completion_eq_leftExtend, atUnit_leftExtend, conjugate] at h
  have h' : (R.cupFlat w ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) * (wordPassage (R.refPassage laws) []).c =
      PV.c * (Matrix.of fun p q => (if p.1 = q.1 then 1 else 0) * R.cupFlat w p.2 q.2 :
        Matrix (R.Reg × WordIdx R.letterDim (w ++ R.revDual w)) (R.Reg × WordIdx R.letterDim []) L.K) := by
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, PV.c_cinv, Matrix.one_mul]
  have e := congrFun (congrFun h' (z, s)) (g, ())
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, wordPassage_c, wordC, Fintype.sum_unique] at e
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at e
  have e2 : ∑ x, ∑ x₁, (if x = g then PV.c (z, s) (x, x₁) * R.cupFlat w x₁ () else 0) =
      ∑ x₁, PV.c (z, s) (g, x₁) * R.cupFlat w x₁ () := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact e2.symm.trans e.symm

/-- **The passage of a word against the first leg of its nested cup** is the inverse passage of the reversed dual
word against the second leg: `Σ_x c_w(y₁ t, g x) cup(x, x̄) = Σ_q cup(y₁, q) c_{w^v}^{-1}(t x̄, q g)`. -/
theorem cup_passage (w : List (Fin R.letters)) (y₁ : WordIdx R.letterDim w) (t g : R.Reg)
    (xb : WordIdx R.letterDim (R.revDual w)) :
    ∑ x, (wordPassage (R.refPassage laws) w).c (y₁, t) (g, x) * R.cupMat w x xb =
      ∑ q, R.cupMat w y₁ q * (wordPassage (R.refPassage laws) (R.revDual w)).cinv (t, xb) (q, g) := by
  classical
  set Pw := wordPassage (R.refPassage laws) w
  set Pb := wordPassage (R.refPassage laws) (R.revDual w)
  set E := appendEquiv R.letterDim w (R.revDual w)
  set V : R.Reg × WordIdx R.letterDim (R.revDual w) → L.K :=
    fun p => ∑ x, Pw.c (y₁, p.1) (g, x) * R.cupMat w x p.2 with hV
  have hcV : Pb.c *ᵥ V = fun p => if p.2 = g then R.cupMat w y₁ p.1 else 0 := by
    funext ⟨q, s⟩
    have hn := cupFlat_passage laws w (E.symm (y₁, q)) s g
    have hsplit : ∀ z', (wordPassage (R.refPassage laws) (w ++ R.revDual w)).c (E.symm (y₁, q), s) (g, z') =
        ∑ t', Pw.c (y₁, t') (g, (E z').1) * Pb.c (q, s) (t', (E z').2) := by
      intro z'
      rw [wordPassage_c, wordC_append, Equiv.apply_symm_apply, wordPassage_c, wordPassage_c]
    simp only [hsplit] at hn
    rw [← Equiv.sum_comp E.symm] at hn
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type] at hn
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hV]
    have hc : ∀ x xb', R.cupFlat w (E.symm (x, xb')) () = R.cupMat w x xb' := fun x xb' => by
      simp [cupFlat, E]
    simp only [hc] at hn
    rw [← hn]
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, xb']; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun xb' _ => Finset.sum_congr rfl fun t' _ => ?_
    ring
  have h_vv : V = Pb.cinv *ᵥ (Pb.c *ᵥ V) := by
    rw [Matrix.mulVec_mulVec, Pb.cinv_c, Matrix.one_mulVec]
  have e := congrFun h_vv (t, xb)
  rw [hcV] at e
  simp only [hV, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at e
  rw [e]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single g (fun b _ hb => by simp [hb]) (by simp)]
  simp only [↓reduceIte]
  ring

/-- **The columns of the nested cup are orthonormal** (standard bends). -/
theorem cupMat_coisometry (hs : R.Snake) (hb : R.StandardBends) (w : List (Fin R.letters))
    (q q' : WordIdx R.letterDim (R.revDual w)) :
    ∑ y, R.conj (R.cupMat w y q) * R.cupMat w y q' = if q = q' then 1 else 0 := by
  have h := congrFun (congrFun (capMat_mul_cupMat hs w) q) q'
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun y _ => by rw [capMat_eq_conj hb]

/-- **Closing the loop of a map through the passage of a word against the nested cup gives its trace** (standard
bends): the reference passed through the first leg of the cup is passed back through the second leg. -/
theorem sum_cupMat_loopMap_cupMat (hs : R.Snake) (hb : R.StandardBends) (w : List (Fin R.letters))
    (M : Matrix (R.Reg × WordIdx R.letterDim (R.revDual w)) (R.Reg × WordIdx R.letterDim (R.revDual w)) L.K) :
    ∑ r, ∑ x, ∑ xb, ∑ x', ∑ xb', R.conj (R.cupMat w x xb) *
        R.loopMap (wordPassage (R.refPassage laws) w) M (r, (x, xb)) (r, (x', xb')) * R.cupMat w x' xb' =
      Matrix.trace M := by
  classical
  set Pw := wordPassage (R.refPassage laws) w with hPw
  set Pb := wordPassage (R.refPassage laws) (R.revDual w) with hPb
  set N : WordIdx R.letterDim w × (R.Reg × WordIdx R.letterDim (R.revDual w)) → R.Reg → L.K :=
    fun p r => ∑ q, R.cupMat w p.1 q * Pb.cinv p.2 (q, r) with hN
  have h1 : ∀ y₁ s r xb, ∑ x, Pw.c (y₁, s) (r, x) * R.cupMat w x xb = N (y₁, (s, xb)) r :=
    fun y₁ s r xb => cup_passage laws w y₁ s r xb
  have hcw : ∀ p q, Pw.cinv p q = R.conj (Pw.c q p) := fun p q => by
    rw [hPw, wordPassage_cinv_eq_adj laws w]; rfl
  have h2 : ∀ r y₁ s xb, ∑ x, R.conj (R.cupMat w x xb) * Pw.cinv (r, x) (y₁, s) = R.conj (N (y₁, (s, xb)) r) := by
    intro r y₁ s xb
    rw [← h1, map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hcw, map_mul]; ring
  -- the columns of `N` against each other
  have h3 : ∀ s xb s' xb', ∑ r, ∑ y₁, R.conj (N (y₁, (s, xb)) r) * N (y₁, (s', xb')) r =
      if (s, xb) = (s', xb') then 1 else 0 := by
    intro s xb s' xb'
    have hcb : ∀ p q, R.conj (Pb.cinv p q) = Pb.c q p := fun p q => by
      rw [hPb, wordPassage_cinv_eq_adj laws (R.revDual w)]
      exact R.conj_conj laws _
    have e1 : ∀ r, ∑ y₁, R.conj (N (y₁, (s, xb)) r) * N (y₁, (s', xb')) r =
        ∑ q, Pb.cinv (s', xb') (q, r) * Pb.c (q, r) (s, xb) := by
      intro r
      have e0 : ∀ y₁, R.conj (N (y₁, (s, xb)) r) * N (y₁, (s', xb')) r =
          ∑ q, ∑ q', (R.conj (R.cupMat w y₁ q) * R.cupMat w y₁ q') *
            (Pb.c (q, r) (s, xb) * Pb.cinv (s', xb') (q', r)) := by
        intro y₁
        simp only [hN, map_sum, map_mul, hcb, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => by ring
      simp only [e0]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      have e2 : ∀ q', ∑ y₁, (R.conj (R.cupMat w y₁ q) * R.cupMat w y₁ q') *
          (Pb.c (q, r) (s, xb) * Pb.cinv (s', xb') (q', r)) =
          (if q = q' then 1 else 0) * (Pb.c (q, r) (s, xb) * Pb.cinv (s', xb') (q', r)) := by
        intro q'
        rw [← Finset.sum_mul, cupMat_coisometry hs hb]
      simp only [e2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    simp only [e1]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    have e3 := congrFun (congrFun Pb.cinv_c (s', xb')) (s, xb)
    rw [Matrix.mul_apply, Matrix.one_apply] at e3
    rw [e3]
    by_cases h : (s, xb) = (s', xb')
    · simp [h]
    · simp [h, Ne.symm h]
  -- expand and regroup
  have e4 : ∀ r x xb x' xb', R.conj (R.cupMat w x xb) *
      R.loopMap Pw M (r, (x, xb)) (r, (x', xb')) * R.cupMat w x' xb' =
      ∑ y₁, ∑ s, ∑ s', (R.conj (R.cupMat w x xb) * Pw.cinv (r, x) (y₁, s)) * M (s, xb) (s', xb') *
        (Pw.c (y₁, s') (r, x') * R.cupMat w x' xb') := by
    intro r x xb x' xb'
    rw [R.loopMap_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s' _ => ?_
    ring
  simp only [e4]
  have e5 : ∑ r, ∑ x, ∑ xb, ∑ x', ∑ xb', ∑ y₁, ∑ s, ∑ s',
      (R.conj (R.cupMat w x xb) * Pw.cinv (r, x) (y₁, s)) * M (s, xb) (s', xb') *
        (Pw.c (y₁, s') (r, x') * R.cupMat w x' xb') =
      ∑ s, ∑ xb, ∑ s', ∑ xb', M (s, xb) (s', xb') *
        ∑ r, ∑ y₁, (∑ x, R.conj (R.cupMat w x xb) * Pw.cinv (r, x) (y₁, s)) *
          (∑ x', Pw.c (y₁, s') (r, x') * R.cupMat w x' xb') := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    simp only [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      ⟨fun p => (p.2.2.2.2.2.2.1, p.2.2.1, p.2.2.2.2.2.2.2, p.2.2.2.2.1, p.1, p.2.2.2.2.2.1, p.2.2.2.1, p.2.1),
        fun q => (q.2.2.2.2.1, q.2.2.2.2.2.2.2, q.2.1, q.2.2.2.2.2.2.1, q.2.2.2.1, q.2.2.2.2.2.1, q.1, q.2.2.1),
        fun _ => rfl, fun _ => rfl⟩ _ _ fun p => ?_
    simp only [Equiv.coe_fn_mk]
    ring
  rw [e5]
  simp only [h1, h2]
  have e6 : ∀ s xb s' xb', M (s, xb) (s', xb') * ∑ r, ∑ y₁, R.conj (N (y₁, (s, xb)) r) * N (y₁, (s', xb')) r =
      if (s, xb) = (s', xb') then M (s, xb) (s', xb') else 0 := by
    intro s xb s' xb'
    rw [h3, mul_ite, mul_one, mul_zero]
  simp only [e6]
  rw [Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun xb _ => ?_
  rw [← Fintype.sum_prod_type']
  rw [Finset.sum_eq_single (s, xb) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- **Closing the second leg of the nested cup through a map on the reversed dual word keeps its trace** (standard
bends): `tr cup_w^†(1_w ⊗ X) cup_w = tr X` at the unit. -/
theorem trace_atUnit_closeRight (hs : R.Snake) (hb : R.StandardBends) (w : List (Fin R.letters))
    (X : R.OMap (R.revDual w) (R.revDual w)) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (cupWord laws w))
      (ocomp laws (otensor laws (oid laws w) X) (cupWord laws w)))) =
      Matrix.trace (atUnit (R.regAlgebra laws) X) := by
  classical
  set E := appendEquiv R.letterDim w (R.revDual w)
  have e1 : atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (cupWord laws w))
      (ocomp laws (otensor laws (oid laws w) X) (cupWord laws w))) =
      R.adj (atUnit (R.regAlgebra laws) (cupWord laws w)) *
        (atUnit (R.regAlgebra laws) (otensor laws (oid laws w) X) * atUnit (R.regAlgebra laws) (cupWord laws w)) := by
    unfold ocomp
    rw [atUnit_compNode, atUnit_compNode, atUnit_oadj]
  rw [e1, atUnit_oid_otensor_loop, atUnit_cupWord laws w, ← sum_cupMat_loopMap_cupMat laws hs hb w]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, RecordDatum.adj,
    Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map, id, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [apply_ite R.conj, map_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun xb _ => ?_
  rw [Finset.mul_sum, ← E.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun xb' _ => ?_
  simp only [Equiv.apply_symm_apply, cupFlat, E]
  ring

/-- **The left bend of a self-dual state has the norm of the state** (standard bends): the state is the nested cup
with the left bend on its second leg, and closing the second leg keeps the trace. -/
theorem trace_adj_mul_leftBend (hs : R.Snake) (hb : R.StandardBends) {w : List (Fin R.letters)}
    (η : R.OMap [] (w ++ w)) (hη : R.OBimod laws η) :
    Matrix.trace (R.adj (atUnit (R.regAlgebra laws) (leftBend laws η)) * atUnit (R.regAlgebra laws) (leftBend laws η)) =
      Matrix.trace (R.adj (atUnit (R.regAlgebra laws) η) * atUnit (R.regAlgebra laws) η) := by
  have hG := obimod_leftBend hη
  have hGa := obimod_oadj laws hG
  have hD := eq_oid_otensor_leftBend_cupWord hs η hη
  have e1 : R.adj (atUnit (R.regAlgebra laws) η) * atUnit (R.regAlgebra laws) η =
      atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (cupWord laws w)) (ocomp laws (otensor laws (oid laws w)
        (ocomp laws (oadj laws (leftBend laws η)) (leftBend laws η))) (cupWord laws w))) := by
    conv_lhs => rw [← hD]
    rw [← atUnit_oadj, oadj_ocomp, oadj_otensor laws _ _ (obimod_oid laws w).2.2 hG.2.1, oadj_oid,
      oid_otensor_ocomp _ _ hGa w]
    unfold ocomp
    simp only [atUnit_compNode, Matrix.mul_assoc]
  rw [e1, trace_atUnit_closeRight laws hs hb w]
  unfold ocomp
  rw [atUnit_compNode, atUnit_oadj]

/-! ## The adjoint right bend at the unit -/

/-- **The identity of a word tensored with a map acting as the identity on the reference** acts as the identity on the
reference: the passages of the word cancel. -/
theorem atUnit_oid_otensor_flat_apply {u v v' : List (Fin R.letters)} (X : R.OMap v v')
    (M : Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim v) L.K)
    (hX : atUnit (R.regAlgebra laws) X = Matrix.of fun p q => (if p.1 = q.1 then 1 else 0) * M p.2 q.2)
    (t : R.Reg) (z : WordIdx R.letterDim (u ++ v')) (s : R.Reg) (x : WordIdx R.letterDim (u ++ v)) :
    atUnit (R.regAlgebra laws) (otensor laws (oid laws u) X) (t, z) (s, x) =
      (if t = s ∧ (appendEquiv R.letterDim u v' z).1 = (appendEquiv R.letterDim u v x).1 then 1 else 0) *
        M (appendEquiv R.letterDim u v' z).2 (appendEquiv R.letterDim u v x).2 := by
  classical
  have hc := congrFun (congrFun (wordPassage (R.refPassage laws) u).cinv_c (t, (appendEquiv R.letterDim u v' z).1))
    (s, (appendEquiv R.letterDim u v x).1)
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] at hc
  rw [atUnit_oid_otensor_loop, Matrix.submatrix_apply]
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
  rw [R.loopMap_apply, hX]
  simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  have e : ∀ y₁ : WordIdx R.letterDim u, ∀ s₁ : R.Reg,
      (wordPassage (R.refPassage laws) u).cinv (t, (appendEquiv R.letterDim u v' z).1) (y₁, s₁) *
        M (appendEquiv R.letterDim u v' z).2 (appendEquiv R.letterDim u v x).2 *
        (wordPassage (R.refPassage laws) u).c (y₁, s₁) (s, (appendEquiv R.letterDim u v x).1) =
      M (appendEquiv R.letterDim u v' z).2 (appendEquiv R.letterDim u v x).2 *
        ((wordPassage (R.refPassage laws) u).cinv (t, (appendEquiv R.letterDim u v' z).1) (y₁, s₁) *
          (wordPassage (R.refPassage laws) u).c (y₁, s₁) (s, (appendEquiv R.letterDim u v x).1)) := fun _ _ => by ring
  simp only [e, ← Finset.mul_sum, hc, Prod.mk.injEq]
  split_ifs <;> simp

/-- **The adjoint right bend at the unit**: `H^†(r ȳ, s x) = Σ_{y'} conj(η(s (x y'), r)) cup(y', ȳ)`. -/
theorem atUnit_rightBendAdj_apply {w : List (Fin R.letters)} (η : R.OMap [] (w ++ w)) (r : R.Reg)
    (yb : WordIdx R.letterDim (R.revDual w)) (s : R.Reg) (x : WordIdx R.letterDim w) :
    atUnit (R.regAlgebra laws) (rightBendAdj laws η) (r, yb) (s, x) =
      ∑ y', R.conj (atUnit (R.regAlgebra laws) η (s, (appendEquiv R.letterDim w w).symm (x, y')) (r, ())) *
        R.cupMat w y' yb := by
  classical
  set E3 := appendEquiv R.letterDim (w ++ w) (R.revDual w)
  set E2 := appendEquiv R.letterDim w w
  have hx : (appendEquiv R.letterDim w [] (cast (congrArg (WordIdx R.letterDim) (List.append_nil w).symm) x)).1 =
      x := by
    rw [appendEquiv_nil_right, ← cast_nil_eq R.letterDim w (List.append_nil w), cast_cast, cast_eq]
  have e1 : atUnit (R.regAlgebra laws) (rightBendAdj laws η) =
      atUnit (R.regAlgebra laws) (otensor laws (oadj laws η) (oid laws (R.revDual w))) *
        atUnit (R.regAlgebra laws) (ocast R (List.append_nil w) (List.append_assoc w w (R.revDual w)).symm
          (otensor laws (oid laws w) (cupWord laws w))) :=
    atUnit_compNode _ _ _
  have hF1 : ∀ (j₁ : R.Reg) (j₂ : WordIdx R.letterDim ((w ++ w) ++ R.revDual w)),
      atUnit (R.regAlgebra laws) (otensor laws (oadj laws η) (oid laws (R.revDual w))) (r, yb) (j₁, j₂) =
        R.conj (atUnit (R.regAlgebra laws) η (j₁, (E3 j₂).1) (r, ())) * (if yb = (E3 j₂).2 then 1 else 0) := by
    intro j₁ j₂
    rw [atUnit_otensor_oid, atUnit_oadj]
    rfl
  have hF2 : ∀ (j₁ : R.Reg) (j₂ : WordIdx R.letterDim ((w ++ w) ++ R.revDual w)),
      atUnit (R.regAlgebra laws) (ocast R (List.append_nil w) (List.append_assoc w w (R.revDual w)).symm
        (otensor laws (oid laws w) (cupWord laws w))) (j₁, j₂) (s, x) =
        (if j₁ = s ∧ (E2 (E3 j₂).1).1 = x then 1 else 0) * R.cupMat w (E2 (E3 j₂).1).2 (E3 j₂).2 := by
    intro j₁ j₂
    rw [atUnit_ocast]
    change castM _ _ (atUnit (R.regAlgebra laws) (otensor laws (oid laws w) (cupWord laws w))) (j₁, j₂) (s, x) = _
    rw [castM_apply]
    rw [cast_assoc_eq R.letterDim w w (R.revDual w) (List.append_assoc w w (R.revDual w)),
      atUnit_oid_otensor_flat_apply laws (cupWord laws w) (R.cupFlat w) (atUnit_cupWord laws w),
      appendEquiv_assocIdx, hx]
    simp only [cupFlat, Equiv.apply_symm_apply]
    rfl
  rw [e1, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hF1, hF2]
  rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
  rw [← E3.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [← E2.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_eq_single yb (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

variable (R) in
/-- **The partial trace over the second word** of a matrix on `F(u v)`. -/
def ptrRight {u v : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim (u ++ v)) (R.Reg × WordIdx R.letterDim (u ++ v)) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K :=
  Matrix.of fun p q => ∑ y, M (p.1, (appendEquiv R.letterDim u v).symm (p.2, y))
    (q.1, (appendEquiv R.letterDim u v).symm (q.2, y))

omit laws in
/-- **The partial trace keeps the trace.** -/
theorem trace_ptrRight {u v : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim (u ++ v)) (R.Reg × WordIdx R.letterDim (u ++ v)) L.K) :
    Matrix.trace (R.ptrRight M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag_apply, ptrRight, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← (appendEquiv R.letterDim u v).symm.sum_comp, Fintype.sum_prod_type]

/-- **The adjoint right bend after its adjoint is the partial trace of the state against its adjoint** (standard
bends): `H H^† = tr_2 (η η^†)`. -/
theorem adj_mul_atUnit_rightBendAdj (hs : R.Snake) (hb : R.StandardBends) {w : List (Fin R.letters)}
    (η : R.OMap [] (w ++ w)) :
    R.adj (atUnit (R.regAlgebra laws) (rightBendAdj laws η)) * atUnit (R.regAlgebra laws) (rightBendAdj laws η) =
      R.ptrRight (atUnit (R.regAlgebra laws) η * R.adj (atUnit (R.regAlgebra laws) η)) := by
  classical
  set E := appendEquiv R.letterDim w w
  set A : R.Reg → WordIdx R.letterDim w → WordIdx R.letterDim w → R.Reg → L.K :=
    fun s x y r => atUnit (R.regAlgebra laws) η (s, E.symm (x, y)) (r, ()) with hA
  ext ⟨s, x⟩ ⟨s', x'⟩
  have hL : (R.adj (atUnit (R.regAlgebra laws) (rightBendAdj laws η)) *
      atUnit (R.regAlgebra laws) (rightBendAdj laws η)) (s, x) (s', x') =
      ∑ r, ∑ yb, (∑ y', A s x y' r * R.conj (R.cupMat w y' yb)) *
        (∑ y'', R.conj (A s' x' y'' r) * R.cupMat w y'' yb) := by
    simp only [Matrix.mul_apply, RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
      atUnit_rightBendAdj_apply, map_sum, map_mul, R.conj_conj laws, hA, E]
  have hR : R.ptrRight (atUnit (R.regAlgebra laws) η * R.adj (atUnit (R.regAlgebra laws) η)) (s, x) (s', x') =
      ∑ y, ∑ r, A s x y r * R.conj (A s' x' y r) := by
    simp only [ptrRight, Matrix.of_apply, Matrix.mul_apply, RecordDatum.adj, Matrix.map_apply,
      Matrix.transpose_apply, Fintype.sum_prod_type, Fintype.sum_unique, hA, E]
  rw [hL, hR]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e1 : ∀ yb, (∑ y', A s x y' r * R.conj (R.cupMat w y' yb)) *
      (∑ y'', R.conj (A s' x' y'' r) * R.cupMat w y'' yb) =
      ∑ y', ∑ y'', (A s x y' r * R.conj (A s' x' y'' r)) * (R.cupMat w y'' yb * R.conj (R.cupMat w y' yb)) := by
    intro yb
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y'' _ => by ring
  simp only [e1]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  have e2 : ∀ y'', ∑ yb, (A s x y' r * R.conj (A s' x' y'' r)) * (R.cupMat w y'' yb * R.conj (R.cupMat w y' yb)) =
      (A s x y' r * R.conj (A s' x' y'' r)) * (if y'' = y' then 1 else 0) := by
    intro y''
    rw [← Finset.mul_sum, cupMat_isometry hs hb w y'' y']
  simp only [e2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **The standard bend of a self-dual neutral letter** (Lemma 15.17, the flat-cup argument): when the snake of a
bimodule state `η` of `w w` is a self-adjoint `Q` whose trace is the squared norm of `η`, the partial trace of
`η η^†` over the second leg is `Q`. The left bend `G` and the adjoint right bend `H^†` factor the snake, `Q = G H^†`,
and both bends have the norm of `η` (`trace_adj_mul_leftBend`, `adj_mul_atUnit_rightBendAdj`), so
`‖G − H‖² = 2 (‖η‖² − tr Q) = 0`: `G = H` and `Q = H H^† = tr_2 (η η^†)`. -/
theorem ptrRight_eq_of_snakeOf (hs : R.Snake) (hb : R.StandardBends) {w : List (Fin R.letters)}
    (η : R.OMap [] (w ++ w)) (hη : R.OBimod laws η) (Q : R.OMap w w) (hS : snakeOf laws η = Q)
    (hQ : oadj laws Q = Q)
    (htr : Matrix.trace (atUnit (R.regAlgebra laws) Q) =
      Matrix.trace (R.adj (atUnit (R.regAlgebra laws) η) * atUnit (R.regAlgebra laws) η)) :
    R.ptrRight (atUnit (R.regAlgebra laws) η * R.adj (atUnit (R.regAlgebra laws) η)) =
      atUnit (R.regAlgebra laws) Q := by
  set G := atUnit (R.regAlgebra laws) (leftBend laws η) with hGdef
  set Hd := atUnit (R.regAlgebra laws) (rightBendAdj laws η) with hHdef
  set E := atUnit (R.regAlgebra laws) η
  have hQG : atUnit (R.regAlgebra laws) Q = G * Hd := by
    rw [← hS, snakeOf_eq_leftBend_rightBendAdj hs η hη]
    exact atUnit_compNode _ _ _
  have hN : Matrix.trace (R.adj G * G) = Matrix.trace (R.adj E * E) := trace_adj_mul_leftBend laws hs hb η hη
  have hH : Matrix.trace (Hd * R.adj Hd) = Matrix.trace (R.adj E * E) := by
    rw [Matrix.trace_mul_comm, adj_mul_atUnit_rightBendAdj laws hs hb η, trace_ptrRight, Matrix.trace_mul_comm]
  have hQr : R.conj (Matrix.trace (atUnit (R.regAlgebra laws) Q)) = Matrix.trace (atUnit (R.regAlgebra laws) Q) := by
    rw [← R.trace_adj, ← atUnit_oadj, hQ]
  have hD : G - R.adj Hd = 0 := by
    refine R.eq_zero_of_trace_adj_mul_self laws _ ?_
    have e1 : R.adj (G - R.adj Hd) * (G - R.adj Hd) =
        R.adj G * G - R.adj G * R.adj Hd - Hd * G + Hd * R.adj Hd := by
      have ha : R.adj (G - R.adj Hd) = R.adj G - Hd := by
        ext i j
        simp [RecordDatum.adj, Matrix.sub_apply, R.conj_conj laws]
      rw [ha, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      abel
    have e2 : Matrix.trace (R.adj G * R.adj Hd) = R.conj (Matrix.trace (Hd * G)) := by
      rw [← R.trace_adj, R.adj_mul]
    have e3 : Matrix.trace (Hd * G) = Matrix.trace (atUnit (R.regAlgebra laws) Q) := by
      rw [Matrix.trace_mul_comm, hQG]
    rw [e1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hN, e2, e3, hQr, hH, htr]
    ring
  have hGH : G = R.adj Hd := sub_eq_zero.mp hD
  rw [hQG, hGH, adj_mul_atUnit_rightBendAdj laws hs hb η]

/-! ## States compressed by a projection -/

/-- **A state compressed by `Q ⊗ Q` is compressed by `1 ⊗ Q`.** -/
theorem ocomp_oid_otensor_of_compressed {w : List (Fin R.letters)} {Q : R.OMap w w} (hQ : R.OBimod laws Q)
    (hQQ : ocomp laws Q Q = Q) {η : R.OMap [] (w ++ w)} (hηQ : ocomp laws (otensor laws Q Q) η = η) :
    ocomp laws (otensor laws (oid laws w) Q) η = η := by
  rw [← hηQ, ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hQ hQ, ocomp_oid_left laws _ hQ.1, hQQ]

/-- **A costate compressed by `Q ⊗ Q` is compressed by `Q ⊗ 1`.** -/
theorem ocomp_otensor_oid_of_compressed_adj {w : List (Fin R.letters)} {Q : R.OMap w w} (hQ : R.OBimod laws Q)
    (hQQ : ocomp laws Q Q = Q) {ε : R.OMap (w ++ w) []} (hεQ : ocomp laws ε (otensor laws Q Q) = ε) :
    ocomp laws ε (otensor laws Q (oid laws w)) = ε := by
  rw [← hεQ, ← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hQ hQ, ocomp_oid_right, hQQ]

/-- **The snake of a state of `w w` through an endomorphism `Q` of `w`**: `(η^† ⊗ Q)(Q ⊗ η) : w → w`. -/
def snakeThrough {w : List (Fin R.letters)} (η : R.OMap [] (w ++ w)) (Q : R.OMap w w) : R.OMap w w :=
  ocomp laws (otensor laws (oadj laws η) Q)
    (ocast R (List.append_nil _) (List.append_assoc _ _ _).symm (otensor laws Q η))

/-- **The snake through a projection compressing the state and its adjoint is the snake**:
`(η^† ⊗ Q)(Q ⊗ η) = (η^† ⊗ 1)(1 ⊗ η)` when `(Q ⊗ Q) η = η` and `η^† (Q ⊗ Q) = η^†`. -/
theorem snakeThrough_eq {w : List (Fin R.letters)} {Q : R.OMap w w} (hQ : R.OBimod laws Q)
    (hQQ : ocomp laws Q Q = Q) {η : R.OMap [] (w ++ w)} (hη : R.OBimod laws η)
    (hηQ : ocomp laws (otensor laws Q Q) η = η) (hεQ : ocomp laws (oadj laws η) (otensor laws Q Q) = oadj laws η) :
    snakeThrough laws η Q = snakeOf laws η := by
  have k1 : ocast R (List.append_nil w) (List.append_assoc w w w).symm (otensor laws Q η) =
      ocomp laws (ocast R (List.append_nil w) (List.append_assoc w w w).symm (otensor laws (oid laws w) η)) Q := by
    rw [← ocomp_oid_otensor_otensor_oid Q η hQ hη,
      ocast_ocomp laws (List.append_nil w) (List.append_nil w) (List.append_assoc w w w).symm,
      otensor_oid_nil laws Q hQ.1, ocast_ocast]
    rfl
  have k2 : otensor laws (oadj laws η) Q =
      ocomp laws (otensor laws (oadj laws η) (oid laws w)) (otensor laws (oid laws (w ++ w)) Q) :=
    (ocomp_otensor_oid_oid_otensor (oadj laws η) Q hQ).symm
  have k3 : ocomp laws (otensor laws (oid laws (w ++ w)) Q)
      (ocast R (List.append_nil w) (List.append_assoc w w w).symm (otensor laws (oid laws w) η)) =
      ocast R (List.append_nil w) (List.append_assoc w w w).symm (otensor laws (oid laws w) η) := by
    have e : otensor laws (oid laws (w ++ w)) Q = ocast R (List.append_assoc w w w).symm
        (List.append_assoc w w w).symm (otensor laws (oid laws w) (otensor laws (oid laws w) Q)) := by
      rw [← otensor_oid_oid laws w w, otensor_assoc]
    rw [e, ← ocast_ocomp laws (List.append_nil w) (List.append_assoc w w w).symm (List.append_assoc w w w).symm,
      ← oid_otensor_ocomp _ _ (obimod_otensor (obimod_oid laws w) hQ) w,
      ocomp_oid_otensor_of_compressed laws hQ hQQ hηQ]
  have k4 : ocomp laws (snakeOf laws η) Q = snakeOf laws η := by
    have e : ocast R (List.append_assoc w w w).symm (List.append_assoc w w w).symm
        (otensor laws Q (oid laws (w ++ w))) = otensor laws (otensor laws Q (oid laws w)) (oid laws w) := by
      rw [otensor_assoc, otensor_oid_oid]
    unfold snakeOf
    rw [← ocomp_assoc, ← k1, ← ocomp_otensor_oid_oid_otensor Q η hη,
      ocast_ocomp laws (List.append_nil w) (List.append_assoc w w w).symm (List.append_assoc w w w).symm, e,
      ocomp_assoc, ← otensor_ocomp_oid _ _ (obimod_otensor hQ (obimod_oid laws w)) w,
      ocomp_otensor_oid_of_compressed_adj laws hQ hQQ hεQ]
  unfold snakeThrough
  rw [k2, k1, ← ocomp_assoc, ocomp_assoc laws (otensor laws (oid laws (w ++ w)) Q), k3, ocomp_assoc]
  exact k4

/-! ## Closing the last letter through projections -/

/-- **The closure of the last letter of an endomorphism through projections** by a state of `w w`:
`(P ⊗ η^†)(F ⊗ Q)(P ⊗ η)`, for endomorphisms `P` of `u` and `Q` of `w`. -/
def closeThrough {u w : List (Fin R.letters)} (P : R.OMap u u) (Q : R.OMap w w) (η : R.OMap [] (w ++ w))
    (F : R.OMap (u ++ w) (u ++ w)) : R.OMap (u ++ []) (u ++ []) :=
  ocomp laws (otensor laws P (oadj laws η))
    (ocomp laws (ocast R (List.append_assoc u w w) (List.append_assoc u w w) (otensor laws F Q))
      (otensor laws P η))

variable (R) in
/-- The coordinates of `u (w w)` read from those of `u w` and a last letter of `w`. -/
def lastIdx (u w : List (Fin R.letters)) :
    WordIdx R.letterDim (u ++ w) × WordIdx R.letterDim w ≃ WordIdx R.letterDim (u ++ (w ++ w)) :=
  (appendEquiv R.letterDim (u ++ w) w).symm.trans
    (Equiv.cast (congrArg (WordIdx R.letterDim) (List.append_assoc u w w)))

variable (R) in
/-- **The partial trace over the last copy of `w`** of a matrix on `F(u (w w))`. -/
def ptrLast {u w : List (Fin R.letters)}
    (N : Matrix (R.Reg × WordIdx R.letterDim (u ++ (w ++ w))) (R.Reg × WordIdx R.letterDim (u ++ (w ++ w))) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim (u ++ w)) (R.Reg × WordIdx R.letterDim (u ++ w)) L.K :=
  Matrix.of fun p q => ∑ y, N (p.1, R.lastIdx u w (p.2, y)) (q.1, R.lastIdx u w (q.2, y))

omit laws in
/-- Splitting the last-letter index of `u ++ w` at `u` gives the pair of its parts on `u` and `w ++
w`. -/
theorem appendEquiv_lastIdx (u w : List (Fin R.letters)) (a : WordIdx R.letterDim (u ++ w))
    (y : WordIdx R.letterDim w) :
    appendEquiv R.letterDim u (w ++ w) (R.lastIdx u w (a, y)) =
      ((appendEquiv R.letterDim u w a).1,
        (appendEquiv R.letterDim w w).symm ((appendEquiv R.letterDim u w a).2, y)) := by
  simp only [lastIdx, Equiv.trans_apply, Equiv.cast_apply]
  rw [cast_assoc_eq R.letterDim u w w (List.append_assoc u w w), appendEquiv_assocIdx, Equiv.apply_symm_apply]

/-- **The trace against `B ⊗ 1` is the trace of `B` against the partial trace**, for any identification `J` of the
indices of `A` with pairs. -/
theorem trace_mul_of_kron_one {K Λ ι κ ν : Type*} [CommSemiring K] [Fintype Λ] [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq κ] (J : ι × κ ≃ ν) (A N : Matrix (Λ × ν) (Λ × ν) K) (B : Matrix (Λ × ι) (Λ × ι) K)
    (hA : ∀ p a y q b y', A (p, J (a, y)) (q, J (b, y')) = B (p, a) (q, b) * if y = y' then 1 else 0) :
    Matrix.trace (A * N) =
      Matrix.trace (B * Matrix.of fun p q => ∑ y, N (p.1, J (p.2, y)) (q.1, J (q.2, y))) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← J.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm, ← J.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp only [hA, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- **The trace against an endomorphism tensored with the identity of `w` is the trace against the partial trace.** -/
theorem trace_atUnit_otensor_oid_mul {u w : List (Fin R.letters)} (F : R.OMap (u ++ w) (u ++ w))
    (N : Matrix (R.Reg × WordIdx R.letterDim (u ++ (w ++ w))) (R.Reg × WordIdx R.letterDim (u ++ (w ++ w))) L.K) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocast R (List.append_assoc u w w) (List.append_assoc u w w)
      (otensor laws F (oid laws w))) * N) =
      Matrix.trace (atUnit (R.regAlgebra laws) F * R.ptrLast N) := by
  refine trace_mul_of_kron_one (R.lastIdx u w) _ N _ fun p₁ a y q₁ b y' => ?_
  rw [atUnit_ocast]
  change castM _ _ (atUnit (R.regAlgebra laws) (otensor laws F (oid laws w))) (p₁, R.lastIdx u w (a, y))
    (q₁, R.lastIdx u w (b, y')) = _
  rw [castM_apply, atUnit_otensor_oid]
  simp only [lastIdx, Equiv.trans_apply, Equiv.cast_apply, cast_cast, cast_eq, Equiv.apply_symm_apply]

/-- **The partial trace over the last copy of `w` of `1_u ⊗ X`** is `1_u ⊗ Q` when the partial trace of `X` over its
second leg is `Q`. -/
theorem ptrLast_atUnit_oid_otensor {u w : List (Fin R.letters)} (X : R.OMap (w ++ w) (w ++ w)) (Q : R.OMap w w)
    (hX : R.ptrRight (atUnit (R.regAlgebra laws) X) = atUnit (R.regAlgebra laws) Q) :
    R.ptrLast (atUnit (R.regAlgebra laws) (otensor laws (oid laws u) X)) =
      atUnit (R.regAlgebra laws) (otensor laws (oid laws u) Q) := by
  ext ⟨r, a⟩ ⟨r', a'⟩
  simp only [ptrLast, Matrix.of_apply, atUnit_oid_otensor_loop, Matrix.submatrix_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map, id, appendEquiv_lastIdx, R.loopMap_apply]
  rw [← hX]
  simp only [ptrRight, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]

/-- **The partial trace of `(B ⊗ 1) N` is `B` times the partial trace of `N`**, for any identification `J` of the
indices of `A` with pairs. -/
theorem partialTrace_kron_one_mul {K Λ ι κ ν : Type*} [CommSemiring K] [Fintype Λ] [Fintype ι] [Fintype κ]
    [Fintype ν] [DecidableEq κ] (J : ι × κ ≃ ν) (A N : Matrix (Λ × ν) (Λ × ν) K) (B : Matrix (Λ × ι) (Λ × ι) K)
    (hA : ∀ p a y q b y', A (p, J (a, y)) (q, J (b, y')) = B (p, a) (q, b) * if y = y' then 1 else 0) :
    (Matrix.of fun p q => ∑ y, (A * N) (p.1, J (p.2, y)) (q.1, J (q.2, y))) =
      B * Matrix.of fun p q => ∑ y, N (p.1, J (p.2, y)) (q.1, J (q.2, y)) := by
  ext ⟨r, a⟩ ⟨r', a'⟩
  have h : ∀ y q, ∑ z, A (r, J (a, y)) (q, z) * N (q, z) (r', J (a', y)) =
      ∑ b, B (r, a) (q, b) * N (q, J (b, y)) (r', J (a', y)) := by
    intro y q
    rw [← J.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hA, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

/-- **`P ⊗ 1_{w w}` at the unit is `(P ⊗ 1_w) ⊗ 1` in the coordinates of the last letter.** -/
theorem atUnit_otensor_oid_lastIdx {u w : List (Fin R.letters)} (P : R.OMap u u) (p : R.Reg)
    (a : WordIdx R.letterDim (u ++ w)) (y : WordIdx R.letterDim w) (q : R.Reg) (b : WordIdx R.letterDim (u ++ w))
    (y' : WordIdx R.letterDim w) :
    atUnit (R.regAlgebra laws) (otensor laws P (oid laws (w ++ w))) (p, R.lastIdx u w (a, y))
        (q, R.lastIdx u w (b, y')) =
      atUnit (R.regAlgebra laws) (otensor laws P (oid laws w)) (p, a) (q, b) * if y = y' then 1 else 0 := by
  rw [atUnit_otensor_oid, atUnit_otensor_oid]
  simp only [appendEquiv_lastIdx, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- **The partial trace over the last copy of `w` of `(P ⊗ 1_{w w}) N`** is `(P ⊗ 1_w)` times the partial trace of
`N`. -/
theorem ptrLast_atUnit_otensor_oid_mul {u w : List (Fin R.letters)} (P : R.OMap u u)
    (N : Matrix (R.Reg × WordIdx R.letterDim (u ++ (w ++ w))) (R.Reg × WordIdx R.letterDim (u ++ (w ++ w))) L.K) :
    R.ptrLast (atUnit (R.regAlgebra laws) (otensor laws P (oid laws (w ++ w))) * N) =
      atUnit (R.regAlgebra laws) (otensor laws P (oid laws w)) * R.ptrLast N :=
  partialTrace_kron_one_mul (R.lastIdx u w) _ N _ (atUnit_otensor_oid_lastIdx laws P)

/-- **Closing the last letter through projections by a state whose partial trace is the projection of the letter
keeps the trace**: for a bimodule state `η` of `w w` with `(1 ⊗ Q) η = η` and `tr_2 (η η^†) = Q`, a bimodule
idempotent `P` of `u` and an endomorphism `F` of `u w` with `F (P ⊗ Q) = F`, `tr (P ⊗ η^†)(F ⊗ Q)(P ⊗ η) = tr F` at the
unit. -/
theorem trace_atUnit_closeThrough_eq {u w : List (Fin R.letters)} {P : R.OMap u u} (hP : R.OBimod laws P)
    (hPP : ocomp laws P P = P) {Q : R.OMap w w} (hQ : R.OBimod laws Q) {η : R.OMap [] (w ++ w)}
    (hη : R.OBimod laws η) (hηQ : ocomp laws (otensor laws (oid laws w) Q) η = η)
    (hX : R.ptrRight (atUnit (R.regAlgebra laws) η * R.adj (atUnit (R.regAlgebra laws) η)) =
      atUnit (R.regAlgebra laws) Q)
    (F : R.OMap (u ++ w) (u ++ w)) (hFQ : ocomp laws F (otensor laws P Q) = F) :
    Matrix.trace (atUnit (R.regAlgebra laws) (closeThrough laws P Q η F)) =
      Matrix.trace (atUnit (R.regAlgebra laws) F) := by
  have hXb : R.OBimod laws (ocomp laws η (oadj laws η)) := obimod_ocomp hη (obimod_oadj laws hη)
  have hX' : R.ptrRight (atUnit (R.regAlgebra laws) (ocomp laws η (oadj laws η))) =
      atUnit (R.regAlgebra laws) Q := by
    rw [← hX]
    unfold ocomp
    rw [atUnit_compNode, atUnit_oadj]
  -- `(P ⊗ η)(P ⊗ η^†) = P ⊗ η η^†`
  have e31 : ocomp laws (otensor laws P η) (otensor laws P (oadj laws η)) =
      otensor laws P (ocomp laws η (oadj laws η)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hP hη, hPP]
  -- `1_{u w} ⊗ Q` is absorbed by `P ⊗ η η^†`
  have eQ : ocomp laws (ocast R (List.append_assoc u w w) (List.append_assoc u w w)
      (otensor laws (oid laws (u ++ w)) Q)) (otensor laws P (ocomp laws η (oadj laws η))) =
      otensor laws P (ocomp laws η (oadj laws η)) := by
    have e : ocast R (List.append_assoc u w w) (List.append_assoc u w w) (otensor laws (oid laws (u ++ w)) Q) =
        otensor laws (oid laws u) (otensor laws (oid laws w) Q) := by
      rw [← otensor_oid_oid laws u w, otensor_assoc, ocast_ocast]
      rfl
    rw [e, otensor_ocomp_obimod laws _ _ _ _ hP (obimod_otensor (obimod_oid laws w) hQ), ocomp_oid_left laws _ hP.1,
      ocomp_assoc, hηQ]
  -- `F ⊗ Q = (F ⊗ 1)(1 ⊗ Q)`
  have eF : ocast R (List.append_assoc u w w) (List.append_assoc u w w) (otensor laws F Q) =
      ocomp laws (ocast R (List.append_assoc u w w) (List.append_assoc u w w) (otensor laws F (oid laws w)))
        (ocast R (List.append_assoc u w w) (List.append_assoc u w w) (otensor laws (oid laws (u ++ w)) Q)) := by
    rw [← ocast_ocomp, ocomp_otensor_oid_oid_otensor F Q hQ]
  generalize hXd : ocomp laws η (oadj laws η) = X at hXb hX' e31 eQ
  -- the partial trace of `P ⊗ η η^†`
  have hPX : R.ptrLast (atUnit (R.regAlgebra laws) (otensor laws P X)) =
      atUnit (R.regAlgebra laws) (otensor laws P Q) := by
    have e1 : atUnit (R.regAlgebra laws) (otensor laws P X) =
        atUnit (R.regAlgebra laws) (otensor laws P (oid laws (w ++ w))) *
          atUnit (R.regAlgebra laws) (otensor laws (oid laws u) X) := by
      rw [← ocomp_otensor_oid_oid_otensor P X hXb]
      unfold ocomp
      rw [atUnit_compNode]
    rw [e1, ptrLast_atUnit_otensor_oid_mul laws P, ptrLast_atUnit_oid_otensor laws X Q hX',
      ← ocomp_otensor_oid_oid_otensor P Q hQ]
    unfold ocomp
    rw [atUnit_compNode]
  have h31 : atUnit (R.regAlgebra laws) (otensor laws P η) * atUnit (R.regAlgebra laws) (otensor laws P (oadj laws η)) =
      atUnit (R.regAlgebra laws) (otensor laws P X) := by
    rw [← e31]
    unfold ocomp
    rw [atUnit_compNode]
  have hQ2 : atUnit (R.regAlgebra laws) (ocast R (List.append_assoc u w w) (List.append_assoc u w w)
      (otensor laws (oid laws (u ++ w)) Q)) * atUnit (R.regAlgebra laws) (otensor laws P X) =
      atUnit (R.regAlgebra laws) (otensor laws P X) := by
    conv_rhs => rw [← eQ]
    unfold ocomp
    rw [atUnit_compNode]
  have hF2 : atUnit (R.regAlgebra laws) F * atUnit (R.regAlgebra laws) (otensor laws P Q) =
      atUnit (R.regAlgebra laws) F := by
    conv_rhs => rw [← hFQ]
    unfold ocomp
    rw [atUnit_compNode]
  unfold closeThrough
  rw [eF]
  unfold ocomp
  rw [atUnit_compNode, atUnit_compNode, atUnit_compNode, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
    h31, hQ2, trace_atUnit_otensor_oid_mul laws F, hPX, hF2]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
