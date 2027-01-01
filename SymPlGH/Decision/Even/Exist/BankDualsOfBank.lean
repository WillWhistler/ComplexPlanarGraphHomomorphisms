module

public import SymPlGH.Decision.Even.Exist.BankCurrents
public import SymPlGH.Even.Support.BankInverseLabel
public import SymPlGH.Even.Direct.Table.TableStrandLawsClosed
public import SymPlGH.Even.Direct.Table.TableSingleChain
public import SymPlGH.Even.Direct.Table.TableWordStates
public import SymPlGH.Decision.Spaces.Pair.UnitaryMatrices

@[expose] public section

attribute [local simp] Function.swap

/-!
# The inverse currents of the banks

Section 14: `M^v := M^* = {X^* : X in M}` is a saturated current, the
inverse current of `M`, with vacuum `omega_(M^v) = omega_M^*`. The trace pairing `(T, X) -> Tr(T X)` of `M^v` with `M`
is the genuine evaluation of the dual `M^v` of `M`, and the bank is closed under `M -> M^v`; the genuine mate of the own
passage `p_(L,M)` is the own passage `p_(L,N)`, and
the genuine mate of `p_(R,M)` is the restriction to `N` of the cable (Section 14).

The inverse current of a current `M` of a bank is the inverse label `N` of its label (`exists_inverseLabel`): its
chart contains the conjugate transposed chart of `M` and its root column is the conjugate transposed root column. The
coordinates `X_a` of the letter of `M` and `Y_b` of the letter of `N` are matrices on the colours of the shore (the
chart of the current changed by the unitary comparison of the letter coordinates with the chart), and the change of
coordinates `U_M = Y^* τX` (`bankDualU`) is unitary with `conj Y_b(u, v) = Σ_a U_M(b, a) X_a(v, u)`. Through it the own
blocks of `N` (Section 14) are the mates of the own blocks of `M` and the opposite blocks of `N` (the restricted cable
of
the crossing, Section 14) are the mates of those of `M`; the conjugate canonical vacuum of `M` goes to the
canonical vacuum of `N`; and `U_M` is, up to a nonzero scale, the actual state of the trace pairing on the word of the
two letters: the genuine cup of the cut of `M` with its dual leg carried into the cut of `N`.

* `bankInverse`, `bankDualU`: the inverse current and the change of coordinates.
* `bankCoordMatrix_read`, `bankCoord_iso`, `bankCoord_range`: the coordinates on the charts.
* `bankDualU_iso`, `bankDualU_coiso`, `bankDualU_own`, `bankDualU_opposite`, `bankDualU_vacuum`, `bankDualU_actual`.
* `bankDuals`: the bank contains the inverse currents (`BankDuals`).
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Even.Support
open scoped BigOperators Matrix Kronecker

/-- A matrix changed by a bijection of its rows keeps its unitarity. -/
theorem unitary_submatrix_equiv {S S' A : Type} [Fintype S] [Fintype S'] [Fintype A] [DecidableEq S]
    [DecidableEq S'] [DecidableEq A] (B : Matrix S A ℂ) (e : S' ≃ S) (iso : Bᴴ * B = 1) (coiso : B * Bᴴ = 1) :
    (B.submatrix e id)ᴴ * B.submatrix e id = 1 ∧ B.submatrix e id * (B.submatrix e id)ᴴ = 1 :=
  SymPlGH.Decision.Spaces.Pair.unitary_submatrix ⟨iso, coiso⟩ e

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-! ### The inverse current and the charts -/

/-- **The inverse current of a current of a bank** (Section 14): the inverse label of its label. -/
def bankInverse : (s : Bool) → TableBank DL DR s → TableBank DL DR s
  | false, M => (exists_inverseLabel D DL M).choose
  | true, M => (exists_inverseLabel D DR M).choose

/-- The atom chart of a current of the bank of a shore. -/
def bankAtomChart : (s : Bool) → TableBank DL DR s →
    Matrix (Fin q × Fin q) (Fin (bankDimS (L := L) (T := T) s)) ℂ
  | false, M => labelAtomChart D DL M
  | true, M => labelAtomChart D DR M

/-- The root atom of the chart of a shore. -/
def bankRoot : (s : Bool) → Fin (bankDimS (L := L) (T := T) s)
  | false => DL.root
  | true => DR.root

/-- The atom chart of every bank is an isometry. -/
theorem bankAtomChart_iso : ∀ (s : Bool) (M : TableBank DL DR s),
    (bankAtomChart s M)ᴴ * bankAtomChart s M = 1
  | false, M => L.carriedAtomProbeChart_isometry _ (show DL.Label from M).selected.iso
      (show DL.Label from M).selected.coiso DL.root
  | true, M => T.carriedAtomProbeChart_isometry _ (show DR.Label from M).selected.iso
      (show DR.Label from M).selected.coiso DR.root

/-- **The chart of the inverse current contains the conjugate transposed chart, with the conjugate transposed root
column** (Section 14). -/
theorem bankInverse_spec : ∀ (s : Bool) (M : TableBank DL DR s),
    bankAtomChart s (bankInverse s M) * (bankAtomChart s (bankInverse s M))ᴴ * swapConj (bankAtomChart s M) =
        swapConj (bankAtomChart s M) ∧
      ∀ p, bankAtomChart s (bankInverse s M) p (bankRoot (DL := DL) (DR := DR) s) =
        swapConj (bankAtomChart s M) p (bankRoot (DL := DL) (DR := DR) s)
  | false, M => (exists_inverseLabel D DL M).choose_spec
  | true, M => (exists_inverseLabel D DR M).choose_spec

variable (E : EvenTableLetters D DL DR C)

/-- The coordinates of a bank letter numbered by the atoms of the chart of its shore. -/
def bankEquiv (s : Bool) (M : TableBank DL DR s) :
    Fin (bankDimS (L := L) (T := T) s) ≃ E.S (bankKey (period := period) (phasePeriod := phasePeriod) DL DR s M) :=
  (finCongr (dim_bankN E s M).symm).trans (E.coordEquiv (bankKey DL DR s M))

/-- The comparison of the coordinates of a bank letter with the chart of its current. -/
def bankB : (s : Bool) → (M : TableBank DL DR s) →
    Matrix (E.S (bankKey (period := period) (phasePeriod := phasePeriod) DL DR s M))
      (Fin (bankDimS (L := L) (T := T) s)) ℂ
  | false, M => E.bankBL M
  | true, M => E.bankBR M

/-- The bank comparison matrix `bankB` is an isometry. -/
theorem bankB_iso : ∀ (s : Bool) (M : TableBank DL DR s), (bankB E s M)ᴴ * bankB E s M = 1
  | false, M => E.bankBL_iso M
  | true, M => E.bankBR_iso M

/-- The bank comparison matrix `bankB` is a coisometry. -/
theorem bankB_coiso : ∀ (s : Bool) (M : TableBank DL DR s), bankB E s M * (bankB E s M)ᴴ = 1
  | false, M => E.bankBL_coiso M
  | true, M => E.bankBR_coiso M

/-- The comparison of the coordinates with the chart, numbered by the atoms. -/
def bankCompare (s : Bool) (M : TableBank DL DR s) :
    Matrix (Fin (bankDimS (L := L) (T := T) s)) (Fin (bankDimS (L := L) (T := T) s)) ℂ :=
  (bankB E s M).submatrix (bankEquiv E s M) id

/-- The bank comparison is an isometry. -/
theorem bankCompare_iso (s : Bool) (M : TableBank DL DR s) : (bankCompare E s M)ᴴ * bankCompare E s M = 1 :=
  (unitary_submatrix_equiv _ _ (bankB_iso E s M) (bankB_coiso E s M)).1

/-- The bank comparison is a coisometry. -/
theorem bankCompare_coiso (s : Bool) (M : TableBank DL DR s) : bankCompare E s M * (bankCompare E s M)ᴴ = 1 :=
  (unitary_submatrix_equiv _ _ (bankB_iso E s M) (bankB_coiso E s M)).2

/-- The coordinates of the letter of a current of a bank, as matrices on the pairs of colours of the shore. -/
def bankCoordMatrix (s : Bool) (M : TableBank DL DR s) :
    Matrix (Fin q × Fin q) (Fin (bankDimS (L := L) (T := T) s)) ℂ :=
  Matrix.of fun p a => E.K.complexEmbedding (E.tableBankCoord s M a.val p.1.val p.2.val)

/-- **The coordinates are the chart changed by the comparison** (Section 14). -/
theorem bankCoordMatrix_read : ∀ (s : Bool) (M : TableBank DL DR s),
    bankCoordMatrix E s M = bankAtomChart s M * (bankCompare E s M)ᴴ
  | false, M => by
    ext p a
    have h := E.bankCoordL_read M (Fin.cast (dim_bankN E false M).symm a) p.1 p.2
    simp only [bankCoordMatrix, Matrix.of_apply, E.tableBankCoord_fin]
    refine h.trans ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bankCompare, Matrix.submatrix_apply, id_eq]
    rfl
  | true, M => by
    ext p a
    have h := E.bankCoordR_read M (Fin.cast (dim_bankN E true M).symm a) p.1 p.2
    simp only [bankCoordMatrix, Matrix.of_apply, E.tableBankCoord_fin]
    refine h.trans ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bankCompare, Matrix.submatrix_apply, id_eq]
    rfl

/-- The canonical vacuum is the root column of the comparison. -/
theorem canonVac_compare : ∀ (s : Bool) (M : TableBank DL DR s) (a : Fin (bankDimS (L := L) (T := T) s)),
    canonVac E s M a.val = bankCompare E s M a (bankRoot (DL := DL) (DR := DR) s)
  | false, M, a => canonVac_readL E M (Fin.cast (dim_bankN E false M).symm a)
  | true, M, a => canonVac_readR E M (Fin.cast (dim_bankN E true M).symm a)

/-- The coordinates are orthonormal. -/
theorem bankCoord_iso (s : Bool) (M : TableBank DL DR s) :
    (bankCoordMatrix E s M)ᴴ * bankCoordMatrix E s M = 1 := by
  rw [bankCoordMatrix_read E s M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc bankCompare E s M * (bankAtomChart s M)ᴴ * (bankAtomChart s M * (bankCompare E s M)ᴴ)
      = bankCompare E s M * ((bankAtomChart s M)ᴴ * bankAtomChart s M) * (bankCompare E s M)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [bankAtomChart_iso, Matrix.mul_one, bankCompare_coiso E]

/-- **The coordinates of the inverse current contain the conjugate transposed coordinates** (Section 14). -/
theorem bankCoord_range (s : Bool) (M : TableBank DL DR s) :
    bankCoordMatrix E s (bankInverse s M) * (bankCoordMatrix E s (bankInverse s M))ᴴ *
        swapConj (bankCoordMatrix E s M) = swapConj (bankCoordMatrix E s M) := by
  rw [bankCoordMatrix_read E s (bankInverse s M), bankCoordMatrix_read E s M]
  exact dualComparison_range_of_charts _ _ _ _ (bankCompare_iso E s (bankInverse s M)) (bankInverse_spec s M).1

/-! ### The change of coordinates -/

/-- **The change of coordinates to the inverse current** (Section 14):
`U_M(b, a) = Σ_(u v) conj N_b(u, v) conj M_a(v, u)`,
the coordinates of the letter of the inverse current paired with the conjugate transposed coordinates of `M`. -/
def bankDualU (s : Bool) (M : TableBank DL DR s) (b a : ℕ) : ℂ :=
  ∑ u : Fin q, ∑ v : Fin q, star (E.K.complexEmbedding (E.tableBankCoord s (bankInverse s M) b u v)) *
    star (E.K.complexEmbedding (E.tableBankCoord s M a v u))

/-- The dual unitary of a bank is the dual comparison of the coordinate matrices of the bank and
    its inverse. -/
theorem bankDualU_eq (s : Bool) (M : TableBank DL DR s) (b a : ℕ) (hb : b < bankDimS (L := L) (T := T) s)
    (ha : a < bankDimS (L := L) (T := T) s) :
    bankDualU E s M b a =
      dualComparison (bankCoordMatrix E s (bankInverse s M)) (bankCoordMatrix E s M) ⟨b, hb⟩ ⟨a, ha⟩ := by
  simp only [bankDualU, dualComparison, Matrix.mul_apply, Matrix.conjTranspose_apply, swapConj, Matrix.of_apply,
    bankCoordMatrix, Fintype.sum_prod_type, Prod.swap_prod_mk]

/-- **The coordinates of the inverse current through the change of coordinates** (Section 14):
`conj N_b(u, v) = Σ_a U_M(b, a) M_a(v, u)`. -/
theorem bankRel (s : Bool) (M : TableBank DL DR s) (b : Fin (bankDimS (L := L) (T := T) s)) (u v : Fin q) :
    star (bankCoordMatrix E s (bankInverse s M) (u, v) b) =
      ∑ c, dualComparison (bankCoordMatrix E s (bankInverse s M)) (bankCoordMatrix E s M) b c *
        bankCoordMatrix E s M (v, u) c :=
  star_coord_eq_dualComparison _ _ (bankCoord_iso E s M) (bankCoord_range E s M) b u v

/-- **The change of coordinates is an isometry.** -/
theorem bankDualU_iso (s : Bool) (M : TableBank DL DR s) (a b : ℕ) (ha : a < E.dim (E.bankN s M))
    (hb : b < E.dim (E.bankN s M)) :
    ∑ c : Fin (E.dim (E.bankN s M)), star (bankDualU E s M c.val a) * bankDualU E s M c.val b =
      if a = b then 1 else 0 := by
  have hd : E.dim (E.bankN s M) = bankDimS (L := L) (T := T) s := dim_bankN E s M
  have ha' : a < bankDimS (L := L) (T := T) s := lt_of_lt_of_eq ha hd
  have hb' : b < bankDimS (L := L) (T := T) s := lt_of_lt_of_eq hb hd
  rw [sum_fin_congr_dim hd (fun c => star (bankDualU E s M c a) * bankDualU E s M c b)]
  have key := congrFun (congrFun (dualComparison_iso _ _ (bankCoord_iso E s M) (bankCoord_range E s M))
    ⟨a, ha'⟩) ⟨b, hb'⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at key
  simp only [Matrix.conjTranspose_apply, Fin.mk.injEq] at key
  rw [← key]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [bankDualU_eq E s M c.val a c.isLt ha', bankDualU_eq E s M c.val b c.isLt hb']

/-- **The change of coordinates is a coisometry.** -/
theorem bankDualU_coiso (s : Bool) (M : TableBank DL DR s) (a b : ℕ) (ha : a < E.dim (E.bankN s M))
    (hb : b < E.dim (E.bankN s M)) :
    ∑ c : Fin (E.dim (E.bankN s M)), bankDualU E s M a c.val * star (bankDualU E s M b c.val) =
      if a = b then 1 else 0 := by
  have hd : E.dim (E.bankN s M) = bankDimS (L := L) (T := T) s := dim_bankN E s M
  have ha' : a < bankDimS (L := L) (T := T) s := lt_of_lt_of_eq ha hd
  have hb' : b < bankDimS (L := L) (T := T) s := lt_of_lt_of_eq hb hd
  rw [sum_fin_congr_dim hd (fun c => bankDualU E s M a c * star (bankDualU E s M b c))]
  have key := congrFun (congrFun (dualComparison_coiso _ _ (bankCoord_iso E s M) (bankCoord_range E s M))
    ⟨a, ha'⟩) ⟨b, hb'⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at key
  simp only [Matrix.conjTranspose_apply, Fin.mk.injEq] at key
  rw [← key]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [bankDualU_eq E s M a c.val ha' c.isLt, bankDualU_eq E s M b c.val hb' c.isLt]

/-- **The own passage of the inverse current is the mate of the own passage, changed by `U_M`** (Section 14 and
Lemma 14.20). -/
theorem bankDualU_own (s : Bool) (M : TableBank DL DR s) (j i a b : ℕ) (hj : j < q) (hi : i < q)
    (ha : a < E.dim (E.bankN s M)) (hb : b < E.dim (E.bankN s M)) :
    E.K.complexEmbedding (E.pass s (E.bankN s (bankInverse s M), false) j i a b) =
      ∑ c : Fin (E.dim (E.bankN s M)), ∑ d : Fin (E.dim (E.bankN s M)),
        bankDualU E s M a c.val * E.K.complexEmbedding (E.pass s (E.bankN s M, true) j i c.val d.val) *
          star (bankDualU E s M b d.val) := by
  have hd : E.dim (E.bankN s M) = bankDimS (L := L) (T := T) s := dim_bankN E s M
  have hdN : E.dim (E.bankN s (bankInverse s M)) = bankDimS (L := L) (T := T) s := dim_bankN E s (bankInverse s M)
  have ha' : a < bankDimS (L := L) (T := T) s := lt_of_lt_of_eq ha hd
  have hb' : b < bankDimS (L := L) (T := T) s := lt_of_lt_of_eq hb hd
  have hM : E.bankN s M ∈ E.oldLetters := (E.mem_oldLetters _).mpr ⟨bankKey DL DR s M, rfl⟩
  have dualBlock : ∀ c d : Fin (bankDimS (L := L) (T := T) s),
      E.K.complexEmbedding (E.pass s (E.bankN s M, true) j i c.val d.val) =
        (q : ℂ) * star (bankCoordMatrix E s M (⟨j, hj⟩, ⟨i, hi⟩) d) * bankCoordMatrix E s M (⟨j, hj⟩, ⟨i, hi⟩) c := by
    intro c d
    have m : E.pass s (E.bankN s M, true) j i c.val d.val = E.pass s (E.bankN s M, false) i j d.val c.val :=
      E.mate s (E.bankN s M, false) hM j i c.val d.val
    rw [m, E.ownBankBlocks s M i j d.val c.val hi hj (lt_of_lt_of_eq d.isLt hd.symm)
      (lt_of_lt_of_eq c.isLt hd.symm)]
    simp only [map_mul, map_natCast, E.star_emb]
    rfl
  rw [E.ownBankBlocks s (bankInverse s M) j i a b hj hi (lt_of_lt_of_eq ha' hdN.symm) (lt_of_lt_of_eq hb' hdN.symm)]
  simp only [map_mul, map_natCast, E.star_emb]
  refine (ownBlock_dualComparison _ _ _ (bankRel E s M) (q : ℂ) ⟨a, ha'⟩ ⟨b, hb'⟩ ⟨i, hi⟩ ⟨j, hj⟩).trans ?_
  rw [sum_fin_congr_dim hd (fun c => ∑ d : Fin (E.dim (E.bankN s M)), bankDualU E s M a c *
    E.K.complexEmbedding (E.pass s (E.bankN s M, true) j i c d.val) * star (bankDualU E s M b d.val))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_fin_congr_dim hd (fun d => bankDualU E s M a c.val *
    E.K.complexEmbedding (E.pass s (E.bankN s M, true) j i c.val d) * star (bankDualU E s M b d))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [dualBlock c d, bankDualU_eq E s M a c.val ha' c.isLt, bankDualU_eq E s M b d.val hb' d.isLt]

/-- **The opposite passage of the inverse current is the mate of the opposite passage, changed by `U_M`**
(Section 14 and Lemma 14.20). -/
theorem bankDualU_opposite (s : Bool) (M : TableBank DL DR s) (j i a b : ℕ) (hj : j < q) (hi : i < q)
    (ha : a < E.dim (E.bankN s M)) (hb : b < E.dim (E.bankN s M)) :
    E.K.complexEmbedding (E.pass (!s) (E.bankN s (bankInverse s M), false) j i a b) =
      ∑ c : Fin (E.dim (E.bankN s M)), ∑ d : Fin (E.dim (E.bankN s M)),
        bankDualU E s M a c.val * E.K.complexEmbedding (E.pass (!s) (E.bankN s M, true) j i c.val d.val) *
          star (bankDualU E s M b d.val) := by
  have hd : E.dim (E.bankN s M) = bankDimS (L := L) (T := T) s := dim_bankN E s M
  have hdN : E.dim (E.bankN s (bankInverse s M)) = bankDimS (L := L) (T := T) s := dim_bankN E s (bankInverse s M)
  have ha' : a < bankDimS (L := L) (T := T) s := lt_of_lt_of_eq ha hd
  have hb' : b < bankDimS (L := L) (T := T) s := lt_of_lt_of_eq hb hd
  have hM : E.bankN s M ∈ E.oldLetters := (E.mem_oldLetters _).mpr ⟨bankKey DL DR s M, rfl⟩
  have dualBlock : ∀ c d : Fin (bankDimS (L := L) (T := T) s),
      E.K.complexEmbedding (E.pass (!s) (E.bankN s M, true) j i c.val d.val) =
        ∑ u : Fin q, ∑ v : Fin q, star (bankCoordMatrix E s M (u, v) d) *
          ∑ l : Fin q, ∑ u' : Fin q, ∑ v' : Fin q,
            E.K.complexEmbedding (E.bankCross s 1 l.val j u.val u'.val) * bankCoordMatrix E s M (u', v') c *
              E.K.complexEmbedding (E.bankCross s 1 l.val i v'.val v.val) := by
    intro c d
    have m : E.pass (!s) (E.bankN s M, true) j i c.val d.val = E.pass (!s) (E.bankN s M, false) i j d.val c.val :=
      E.mate (!s) (E.bankN s M, false) hM j i c.val d.val
    rw [m, E.oppositeBankBlocks s M i j d.val c.val hi hj (lt_of_lt_of_eq d.isLt hd.symm)
      (lt_of_lt_of_eq c.isLt hd.symm), TransportLabel.currentOpposite, TransportLabel.currentCode,
      E.strandCoord_bankLetter]
    simp only [map_sum, map_mul, E.star_emb]
    rfl
  rw [E.oppositeBankBlocks s (bankInverse s M) j i a b hj hi (lt_of_lt_of_eq ha' hdN.symm)
    (lt_of_lt_of_eq hb' hdN.symm), TransportLabel.currentOpposite, TransportLabel.currentCode,
    E.strandCoord_bankLetter]
  simp only [map_sum, map_mul, E.star_emb]
  refine (cableBlock_dualComparison _ _ _ (bankRel E s M)
    (fun l u u' => E.K.complexEmbedding (E.bankCross s 1 l.val i u.val u'.val))
    (fun l u u' => E.K.complexEmbedding (E.bankCross s 1 l.val j u.val u'.val)) ⟨a, ha'⟩ ⟨b, hb'⟩).trans ?_
  rw [sum_fin_congr_dim hd (fun c => ∑ d : Fin (E.dim (E.bankN s M)), bankDualU E s M a c *
    E.K.complexEmbedding (E.pass (!s) (E.bankN s M, true) j i c d.val) * star (bankDualU E s M b d.val))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_fin_congr_dim hd (fun d => bankDualU E s M a c.val *
    E.K.complexEmbedding (E.pass (!s) (E.bankN s M, true) j i c.val d) * star (bankDualU E s M b d))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [dualBlock c d, bankDualU_eq E s M a c.val ha' c.isLt, bankDualU_eq E s M b d.val hb' d.isLt]

/-- **The change of coordinates carries the flagged vacuum to a multiple of the vacuum of the inverse current**
(Section 14): `ω_(M^v) = ω_M^*`. -/
theorem bankDualU_vacuum (s : Bool) (M : TableBank DL DR s) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a < E.dim (E.bankN s M),
      ∑ b : Fin (E.dim (E.bankN s M)), bankDualU E s M a b.val * E.K.complexEmbedding (bankVacState E s M [b.val]) =
        c * E.K.complexEmbedding (bankVacMap E s (bankInverse s M) [a] []) := by
  refine ⟨star (bankVacScale (DL := DL) (DR := DR) s M) *
      (bankVacScale (DL := DL) (DR := DR) s (bankInverse s M))⁻¹,
    mul_ne_zero (star_ne_zero.2 (bankVacScale_ne_zero s M)) (inv_ne_zero (bankVacScale_ne_zero s _)),
    fun a ha => ?_⟩
  have hd : E.dim (E.bankN s M) = bankDimS (L := L) (T := T) s := dim_bankN E s M
  have ha' : a < bankDimS (L := L) (T := T) s := lt_of_lt_of_eq ha hd
  have e1 : ∀ b : Fin (E.dim (E.bankN s M)),
      bankDualU E s M a b.val * E.K.complexEmbedding (bankVacState E s M [b.val]) =
        star (bankVacScale (DL := DL) (DR := DR) s M) * (bankDualU E s M a b.val * star (canonVac E s M b.val)) :=
    fun b => by rw [bankVacState_read E s M b]; ring
  rw [Finset.sum_congr rfl fun b _ => e1 b, ← Finset.mul_sum,
    sum_fin_congr_dim hd (fun b => bankDualU E s M a b * star (canonVac E s M b))]
  have e2 : ∀ b : Fin (bankDimS (L := L) (T := T) s),
      bankDualU E s M a b.val * star (canonVac E s M b.val) =
        dualComparison (bankAtomChart s (bankInverse s M) * (bankCompare E s (bankInverse s M))ᴴ)
          (bankAtomChart s M * (bankCompare E s M)ᴴ) ⟨a, ha'⟩ b *
          star (bankCompare E s M b (bankRoot (DL := DL) (DR := DR) s)) := fun b => by
    rw [bankDualU_eq E s M a b.val ha' b.isLt, canonVac_compare, bankCoordMatrix_read E s (bankInverse s M),
      bankCoordMatrix_read E s M]
  rw [Finset.sum_congr rfl fun b _ => e2 b, dualComparison_root_of_charts _ _ _ _ _ (bankAtomChart_iso s _)
    (bankCompare_iso E s M) (bankInverse_spec s M).2 ⟨a, ha'⟩, ← canonVac_compare E s (bankInverse s M) ⟨a, ha'⟩]
  simp only [canonVac]
  ring

/-- **The trace pairing of a current and of its inverse current is an actual state** (Section 14): the
genuine cup of the cut of `M` with its dual leg carried into the cut of `M^v`, compressed by the coordinates of the two
letters, reads `B_N J_N^* τJ_M B_M^T` up to a nonzero scale. -/
theorem bankPair_actual : ∀ (s : Bool) (M : TableBank DL DR s),
    ∃ (e : List ℕ → E.K.K) (c : ℂ), c ≠ 0 ∧
      E.ActualState [(E.bankN s M, false), (E.bankN s (bankInverse s M), false)] e ∧
      ∀ a b : Fin (bankDimS (L := L) (T := T) s),
        (bankCompare E s (bankInverse s M) * (bankAtomChart s (bankInverse s M))ᴴ * swapConj (bankAtomChart s M) *
          (bankCompare E s M)ᵀ) b a = c * E.K.complexEmbedding (e [a.val, b.val])
  | false, M => by
    let N := bankInverse false M
    have range := (bankInverse_spec false M).1
    let g : ℂ := (((DL.labelPacketCut M).dual.gauge / (DL.labelPacketCut N).gauge : ℂˣ) : ℂ)
    let first := E.singleChain (E.bankN false M, false)
      (orientedSegment D DL DR C (bankKey DL DR false M) false).packet (E.orientedCoord (bankKey DL DR false M) false)
      (E.orientedSegment_spec (bankKey DL DR false M) false).1 (E.orientedSegment_spec (bankKey DL DR false M) false).2.1
      (E.orientedSegment_spec (bankKey DL DR false M) false).2.2.1
      (E.orientedSegment_spec (bankKey DL DR false M) false).2.2.2
    let last := E.singleChain (E.bankN false N, false)
      (orientedSegment D DL DR C (bankKey DL DR false N) false).packet (E.orientedCoord (bankKey DL DR false N) false)
      (E.orientedSegment_spec (bankKey DL DR false N) false).1 (E.orientedSegment_spec (bankKey DL DR false N) false).2.1
      (E.orientedSegment_spec (bankKey DL DR false N) false).2.2.1
      (E.orientedSegment_spec (bankKey DL DR false N) false).2.2.2
    let Y := E.appendChain first last
    let v : Y.Index → ℂ := fun w => g * ((labelAtomChart D DL N)ᴴ * swapConj (labelAtomChart D DL M)) w.2 w.1
    let st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap Y.packet.cut
        (Matrix.of fun x (_ : Unit) => v x) := inversePairState D DL M N range
    obtain ⟨mult, hm⟩ : ∃ m : ℂ, m = (NativePacketCut.empty D.residuePalette
        D.presentation.field.complexEmbedding).multiplier Y.packet.cut st.scale := ⟨_, rfl⟩
    have hmult : mult ≠ 0 := by
      rw [hm]
      unfold NativePacketCut.multiplier
      exact mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) (Units.ne_zero _)
    have hg : g ≠ 0 := Units.ne_zero _
    refine ⟨Y.stateEntry st, (mult * g)⁻¹, inv_ne_zero (mul_ne_zero hmult hg), Y.stateEntry_actual st,
      fun a b => ?_⟩
    have ha : a.val < E.dim (E.bankN false M) := lt_of_lt_of_eq a.isLt (dim_bankN E false M).symm
    have hb : b.val < E.dim (E.bankN false N) := lt_of_lt_of_eq b.isLt (dim_bankN E false N).symm
    set t : WordAssign E.dim ([(E.bankN false M, false)] ++ [(E.bankN false N, false)]) :=
      (assignAppend (dim := E.dim) [(E.bankN false M, false)] [(E.bankN false N, false)]).symm
        ((⟨a.val, ha⟩, ()), (⟨b.val, hb⟩, ())) with ht_def
    have hlist : WordAssign.toList ([(E.bankN false M, false)] ++ [(E.bankN false N, false)]) t = [a.val, b.val] := by
      rw [ht_def, toList_assignAppend_symm]
      rfl
    have ht : (assignAppend (dim := E.dim) [(E.bankN false M, false)] [(E.bankN false N, false)]) t =
        ((⟨a.val, ha⟩, ()), (⟨b.val, hb⟩, ())) := by
      rw [ht_def]
      exact Equiv.apply_symm_apply _ _
    have read := Y.stateEntry_read st t
    rw [hlist, ← hm] at read
    have hY : ∀ w : Y.Index, Y.coord t w = bankCompare E false M a w.1 * bankCompare E false N b w.2 := by
      intro w
      change ((first.coord ⊗ₖ last.coord).submatrix (assignAppend (dim := E.dim) [(E.bankN false M, false)]
        [(E.bankN false N, false)]) id) t w = _
      rw [Matrix.submatrix_apply, ht]
      rfl
    have hsum : (Y.coord *ᵥ v) t = ∑ x : Fin (bankDimS (L := L) (T := T) false),
        ∑ n : Fin (bankDimS (L := L) (T := T) false), bankCompare E false M a x * bankCompare E false N b n *
          (g * ((bankAtomChart false N)ᴴ * swapConj (bankAtomChart false M)) n x) := by
      simp only [Matrix.mulVec, dotProduct]
      refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun n _ => ?_)
      rw [hY]
      rfl
    have hcoord : (Y.coord *ᵥ v) t = g * (bankCompare E false N * (bankAtomChart false N)ᴴ *
        swapConj (bankAtomChart false M) * (bankCompare E false M)ᵀ) b a := by
      rw [hsum, Matrix.mul_assoc (bankCompare E false N), Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [read, hcoord, ← mul_assoc mult g, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hmult hg), one_mul]

  | true, M => by
    let N := bankInverse true M
    have range := (bankInverse_spec true M).1
    let g : ℂ := (((DR.labelPacketCut M).dual.gauge / (DR.labelPacketCut N).gauge : ℂˣ) : ℂ)
    let first := E.singleChain (E.bankN true M, false)
      (orientedSegment D DL DR C (bankKey DL DR true M) false).packet (E.orientedCoord (bankKey DL DR true M) false)
      (E.orientedSegment_spec (bankKey DL DR true M) false).1 (E.orientedSegment_spec (bankKey DL DR true M) false).2.1
      (E.orientedSegment_spec (bankKey DL DR true M) false).2.2.1
      (E.orientedSegment_spec (bankKey DL DR true M) false).2.2.2
    let last := E.singleChain (E.bankN true N, false)
      (orientedSegment D DL DR C (bankKey DL DR true N) false).packet (E.orientedCoord (bankKey DL DR true N) false)
      (E.orientedSegment_spec (bankKey DL DR true N) false).1 (E.orientedSegment_spec (bankKey DL DR true N) false).2.1
      (E.orientedSegment_spec (bankKey DL DR true N) false).2.2.1
      (E.orientedSegment_spec (bankKey DL DR true N) false).2.2.2
    let Y := E.appendChain first last
    let v : Y.Index → ℂ := fun w => g * ((labelAtomChart D DR N)ᴴ * swapConj (labelAtomChart D DR M)) w.2 w.1
    let st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap Y.packet.cut
        (Matrix.of fun x (_ : Unit) => v x) := inversePairState D DR M N range
    obtain ⟨mult, hm⟩ : ∃ m : ℂ, m = (NativePacketCut.empty D.residuePalette
        D.presentation.field.complexEmbedding).multiplier Y.packet.cut st.scale := ⟨_, rfl⟩
    have hmult : mult ≠ 0 := by
      rw [hm]
      unfold NativePacketCut.multiplier
      exact mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) (Units.ne_zero _)
    have hg : g ≠ 0 := Units.ne_zero _
    refine ⟨Y.stateEntry st, (mult * g)⁻¹, inv_ne_zero (mul_ne_zero hmult hg), Y.stateEntry_actual st,
      fun a b => ?_⟩
    have ha : a.val < E.dim (E.bankN true M) := lt_of_lt_of_eq a.isLt (dim_bankN E true M).symm
    have hb : b.val < E.dim (E.bankN true N) := lt_of_lt_of_eq b.isLt (dim_bankN E true N).symm
    set t : WordAssign E.dim ([(E.bankN true M, false)] ++ [(E.bankN true N, false)]) :=
      (assignAppend (dim := E.dim) [(E.bankN true M, false)] [(E.bankN true N, false)]).symm
        ((⟨a.val, ha⟩, ()), (⟨b.val, hb⟩, ())) with ht_def
    have hlist : WordAssign.toList ([(E.bankN true M, false)] ++ [(E.bankN true N, false)]) t = [a.val, b.val] := by
      rw [ht_def, toList_assignAppend_symm]
      rfl
    have ht : (assignAppend (dim := E.dim) [(E.bankN true M, false)] [(E.bankN true N, false)]) t =
        ((⟨a.val, ha⟩, ()), (⟨b.val, hb⟩, ())) := by
      rw [ht_def]
      exact Equiv.apply_symm_apply _ _
    have read := Y.stateEntry_read st t
    rw [hlist, ← hm] at read
    have hY : ∀ w : Y.Index, Y.coord t w = bankCompare E true M a w.1 * bankCompare E true N b w.2 := by
      intro w
      change ((first.coord ⊗ₖ last.coord).submatrix (assignAppend (dim := E.dim) [(E.bankN true M, false)]
        [(E.bankN true N, false)]) id) t w = _
      rw [Matrix.submatrix_apply, ht]
      rfl
    have hsum : (Y.coord *ᵥ v) t = ∑ x : Fin (bankDimS (L := L) (T := T) true),
        ∑ n : Fin (bankDimS (L := L) (T := T) true), bankCompare E true M a x * bankCompare E true N b n *
          (g * ((bankAtomChart true N)ᴴ * swapConj (bankAtomChart true M)) n x) := by
      simp only [Matrix.mulVec, dotProduct]
      refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun n _ => ?_)
      rw [hY]
      rfl
    have hcoord : (Y.coord *ᵥ v) t = g * (bankCompare E true N * (bankAtomChart true N)ᴴ *
        swapConj (bankAtomChart true M) * (bankCompare E true M)ᵀ) b a := by
      rw [hsum, Matrix.mul_assoc (bankCompare E true N), Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [read, hcoord, ← mul_assoc mult g, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hmult hg), one_mul]

/-- **The change of coordinates is, up to a nonzero scale, an actual state** (Section 14). -/
theorem bankDualU_actual (s : Bool) (M : TableBank DL DR s) :
    ∃ (e : List ℕ → E.K.K) (c : ℂ), c ≠ 0 ∧
      E.ActualState [(E.bankN s M, false), (E.bankN s (bankInverse s M), false)] e ∧
      ∀ a b, a < E.dim (E.bankN s M) → b < E.dim (E.bankN s M) →
        bankDualU E s M b a = c * E.K.complexEmbedding (e [a, b]) := by
  obtain ⟨e, c, hc, act, read⟩ := bankPair_actual E s M
  refine ⟨e, c, hc, act, fun a b ha hb => ?_⟩
  have hd : E.dim (E.bankN s M) = bankDimS (L := L) (T := T) s := dim_bankN E s M
  have ha' : a < bankDimS (L := L) (T := T) s := lt_of_lt_of_eq ha hd
  have hb' : b < bankDimS (L := L) (T := T) s := lt_of_lt_of_eq hb hd
  rw [bankDualU_eq E s M b a hb' ha', bankCoordMatrix_read E s (bankInverse s M), bankCoordMatrix_read E s M,
    dualComparison_charts]
  exact read ⟨a, ha'⟩ ⟨b, hb'⟩

/-- **The bank contains the inverse currents** (Section 14 and Lemma 14.20): the inverse current of each current, the
unitary change of coordinates `U_M` carrying the mate passages of both strands to the passages of the inverse current
and the flagged vacuum to a multiple of the vacuum of the inverse current, and, up to a nonzero scale, an actual
state of the table. -/
def bankDuals : BankDuals E where
  dual := bankInverse
  dim_dual s M := (dim_bankN E s (bankInverse s M)).trans (dim_bankN E s M).symm
  U := bankDualU E
  iso s M a b ha hb := bankDualU_iso E s M a b ha hb
  coiso s M a b ha hb := bankDualU_coiso E s M a b ha hb
  pass s M t j i a b hj hi ha hb := by
    cases s <;> cases t
    · exact bankDualU_own E false M j i a b hj hi ha hb
    · exact bankDualU_opposite E false M j i a b hj hi ha hb
    · exact bankDualU_opposite E true M j i a b hj hi ha hb
    · exact bankDualU_own E true M j i a b hj hi ha hb
  vacuum s M := bankDualU_vacuum E s M
  actual s M := bankDualU_actual E s M

end SymPlGH.Decision.Even.Exist
