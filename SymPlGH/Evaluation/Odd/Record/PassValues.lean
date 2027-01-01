module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutWordMul
public import SymPlGH.Evaluation.Odd.Record.Renew
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerSpan
public import SymPlGH.Evaluation.Odd.Record.BendTrace

/-!
# The passage coefficients on values

Lemma 15.24 (the passage coefficients, from a left-module frame `g'_l, f_l` on the outgoing mover:
`Π_{lk}(v) = (1 ⊗ f_l) p(g_k ⊗_R v)` and `p(g_k ⊗_R v) = ∑_l Π_{lk}(v) ⊗_R g'_l`; the return to columns; receiving
projections are right-linear, so they commute through the extraction).

The free left module `F(w)` has the coordinate values `1 ⊗ e_t` (`unitVec`); a value of `F(w₁ w₂)` is the sum over
the coordinates `t` of the second factor of its slice at `t` (`slice`) tensored with `1 ⊗ e_t`
(`eq_sum_chainComp_unitVec`). For the letter `a` crossing the receiving word `U` with the mover `g`:

* `frameSt a t`: the outgoing frame, the neutral projection of `1 ⊗ e_t`, an open-end element (`isOE_frameSt`).
* `passCoeff U a g t`: **the passage coefficient**, the rows `(·, (·, t))` of the matrix of
  `passN U [a] ∘ stIn U g`; on values it is `v ↦ (1 ⊗ f_t) p(g ⊗ v)` with `f_t` the coordinate row.
* `passN_stIn_frame` (B3): **`passN (g ⋆ X) = ∑_t N(Π_t X) ⋆ g'_t`** for an open-end mover `g` and a right-linear
  column `X`, with `N` the renewal.
* `passCoeff_comm_cut` (B5): **`Π_t S = S Π_t`** for the action `S` of a cut neutral state of `U` (the class average,
  a placed three-cycle), from the passage square `passN_stIn_comm_act_cut`; hence `stateMat_renew_passCoeff`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RightLinVec
open scoped BigOperators Kronecker

namespace RightLinVec

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The coordinate value `1 ⊗ e_t` of the free left module `F(w)`. -/
def unitVec {w : List (Fin R.letters)} (t : WordIdx R.letterDim w) : R.Reg × WordIdx R.letterDim w → L.K :=
  fun q => R.unit q.1 * if q.2 = t then 1 else 0

/-- The slice of a value of `F(w₁ w₂)` at the coordinate `e_t` of the second factor, a value of `F(w₁)`. -/
def slice {w₁ w₂ : List (Fin R.letters)} (t : WordIdx R.letterDim w₂)
    (z : R.Reg × WordIdx R.letterDim (w₁ ++ w₂) → L.K) : R.Reg × WordIdx R.letterDim w₁ → L.K :=
  fun p => z (p.1, (appendEquiv R.letterDim w₁ w₂).symm (p.2, t))

omit laws in
/-- Selecting rows commutes with multiplication on the right. -/
theorem submatrix_mul_row {m n k p : Type} [Fintype n] (M : Matrix m n L.K) (S : Matrix n k L.K) (f : p → m) :
    M.submatrix f id * S = (M * S).submatrix f id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

omit laws in
/-- The value of a finite sum is the sum of the values. -/
theorem value_sum {Y : Type} [Fintype Y] {ι : Type} (s : Finset ι)
    (X : ι → Matrix (R.Reg × Y) (R.Reg × Unit) L.K) : value (∑ i ∈ s, X i) = ∑ i ∈ s, value (X i) := by
  funext p
  simp only [value, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Right linear vectors are closed under finite sums. -/
theorem rightLinVec_sum {w : List (Fin R.letters)} {ι : Type} (s : Finset ι)
    (X : ι → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (hX : ∀ i ∈ s, R.RightLinVec laws (X i)) :
    R.RightLinVec laws (∑ i ∈ s, X i) := by
  intro z
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i hi => hX i hi z

/-- The value of a chain composite with a coordinate value: `x ⊗ (1 ⊗ e_t)` has the value of `x` at the coordinates
`t` of the second factor and zero elsewhere. -/
theorem value_chainComp_unitVec {w₁ w₂ : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K) (t : WordIdx R.letterDim w₂)
    (q : R.Reg × WordIdx R.letterDim (w₁ ++ w₂)) :
    value (R.chainComp X (RightLinVec.extend laws (wordPassage (R.refPassage laws) w₂) (unitVec t))) q =
      value X (q.1, (appendEquiv R.letterDim w₁ w₂ q.2).1) *
        if (appendEquiv R.letterDim w₁ w₂ q.2).2 = t then 1 else 0 := by
  rw [value_chainComp, value_extend]
  simp only [unitVec, value]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **The coordinate expansion in the second factor** (the free left module `F(w₂)`): a right-linear column `Z` of
`w₁ w₂` is `∑_t N(slice_t Z) ⋆ (1 ⊗ e_t)`. -/
theorem eq_sum_chainComp_unitVec {w₁ w₂ : List (Fin R.letters)}
    (Z : Matrix (R.Reg × WordIdx R.letterDim (w₁ ++ w₂)) (R.Reg × Unit) L.K) (hZ : R.RightLinVec laws Z) :
    Z = ∑ t, R.chainComp (RightLinVec.extend laws (wordPassage (R.refPassage laws) w₁) (slice t (value Z)))
      (RightLinVec.extend laws (wordPassage (R.refPassage laws) w₂) (unitVec t)) := by
  have hR : R.RightLinVec laws (∑ t, R.chainComp (RightLinVec.extend laws (wordPassage (R.refPassage laws) w₁)
      (slice t (value Z))) (RightLinVec.extend laws (wordPassage (R.refPassage laws) w₂) (unitVec t))) :=
    rightLinVec_sum laws _ _ fun t _ =>
      rightLinVec_chainComp laws (rightLin_extend laws _ _) (rightLin_extend laws _ _)
  have hv : value Z = value (∑ t, R.chainComp (RightLinVec.extend laws (wordPassage (R.refPassage laws) w₁)
      (slice t (value Z))) (RightLinVec.extend laws (wordPassage (R.refPassage laws) w₂) (unitVec t))) := by
    rw [value_sum]
    funext q
    rw [Finset.sum_apply]
    simp only [value_chainComp_unitVec laws, value_extend, slice, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Prod.mk.eta, Equiv.symm_apply_apply]
  calc Z = RightLinVec.extend laws (wordPassage (R.refPassage laws) (w₁ ++ w₂)) (value Z) := rightLin_eq_extend laws _ Z hZ
    _ = _ := (congrArg (RightLinVec.extend laws _) hv).trans (rightLin_eq_extend laws _ _ hR).symm

end RightLinVec

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A map tensored with an identity on the rows of a coordinate of the identity factor**: the rows `(·, (·, t))` of
`(A ⊗ 1_w) N` are `A` applied to the rows `(·, (·, t))` of `N`. -/
theorem atUnit_otensor_oid_mul_slice {u v w : List (Fin R.letters)} {κ : Type} (A : R.OMap u v)
    (t : WordIdx R.letterDim w) (N : Matrix (R.Reg × WordIdx R.letterDim (u ++ w)) κ L.K) :
    (atUnit (R.regAlgebra laws) (otensor laws A (oid laws w)) * N).submatrix
        (fun p => (p.1, (appendEquiv R.letterDim v w).symm (p.2, t))) id =
      atUnit (R.regAlgebra laws) A * N.submatrix (fun p => (p.1, (appendEquiv R.letterDim u w).symm (p.2, t))) id := by
  ext p q
  show (∑ j, atUnit (R.regAlgebra laws) (otensor laws A (oid laws w)) (p.1, (appendEquiv R.letterDim v w).symm (p.2, t))
      j * N j q) = ∑ k, atUnit (R.regAlgebra laws) A p k * N (k.1, (appendEquiv R.letterDim u w).symm (k.2, t)) q
  rw [Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim u w)) _
    (fun k' : R.Reg × (WordIdx R.letterDim u × WordIdx R.letterDim w) =>
      atUnit (R.regAlgebra laws) (otensor laws A (oid laws w)) (p.1, (appendEquiv R.letterDim v w).symm (p.2, t))
        (k'.1, (appendEquiv R.letterDim u w).symm k'.2) * N (k'.1, (appendEquiv R.letterDim u w).symm k'.2) q)
    (fun k => by simp)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [atUnit_otensor_oid, Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Prod.mk.eta]

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The outgoing frame of the letter `a`**: the neutral projection of the coordinate value `1 ⊗ e_t`. -/
def frameSt (a : Fin V.pieces) (t : WordIdx R.letterDim (R.jflat V.base [a])) : R.OMap [] (R.jflat V.base [a]) :=
  ocomp laws (projWord laws V.proj [a])
    (leftExtend (R.regAlgebra laws) (RightLinVec.extend laws (wordPassage (R.refPassage laws) (R.jflat V.base [a]))
      (RightLinVec.unitVec t)) : R.OMap [] (R.jflat V.base [a]))

/-- The unit reading of the frame state of a piece at `t` is the unit reading of the word
    projection of the piece times the extended unit vector of `t`. -/
theorem atUnit_frameSt (a : Fin V.pieces) (t : WordIdx R.letterDim (R.jflat V.base [a])) :
    atUnit (R.regAlgebra laws) (V.frameSt a t) = atUnit (R.regAlgebra laws) (projWord laws V.proj [a]) *
      RightLinVec.extend laws (wordPassage (R.refPassage laws) (R.jflat V.base [a])) (RightLinVec.unitVec t) := by
  unfold frameSt
  rw [ocomp_leftExtend_state _ (V.obimod_projWord0 [a]).1, atUnit_leftExtend]

/-- **The frame vectors are open-end elements.** -/
theorem isOE_frameSt (a : Fin V.pieces) (t : WordIdx R.letterDim (R.jflat V.base [a])) :
    V.IsOE [a] (V.frameSt a t) := by
  have hP := V.obimod_projWord0 [a]
  have hE : R.OLin laws (leftExtend (R.regAlgebra laws) (RightLinVec.extend laws
      (wordPassage (R.refPassage laws) (R.jflat V.base [a])) (RightLinVec.unitVec t)) : R.OMap [] (R.jflat V.base [a])) :=
    olin_leftExtend_state (RightLinVec.rightLin_extend laws _ _)
  have h1 : R.LeftLinear (V.frameSt a t) := R.leftLinear_compNode laws hP.1 _
  have h2 : R.OLin laws (V.frameSt a t) := olin_ocomp hP.2.2 hE
  have h3 : ocomp laws (projWord laws V.proj [a]) (V.frameSt a t) = V.frameSt a t := by
    unfold frameSt
    rw [ocomp_assoc, V.projWord_idem']
  exact ⟨h1, h2, h3⟩

/-- **The passage coefficient** of the letter `a` crossing `U` with the mover `g`, at the coordinate `t` of the
outgoing letter: the rows `(·, (·, t))` of the matrix of `passN U [a] ∘ stIn U g`. -/
def passCoeff (U : List (Fin V.pieces)) (a : Fin V.pieces) (g : R.OMap [] (R.jflat V.base [a]))
    (t : WordIdx R.letterDim (R.jflat V.base [a])) :
    Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K :=
  (atUnit (R.regAlgebra laws) (ocomp laws (V.passN U [a]) (V.stIn U g))).submatrix
    (fun p => (p.1, (appendEquiv R.letterDim (U.map V.base) (R.jflat V.base [a])).symm (p.2, t))) id

/-- The value of a coefficient applied to a column is the slice of the value of the passage. -/
theorem value_passCoeff_mul (U : List (Fin V.pieces)) (a : Fin V.pieces) (g : R.OMap [] (R.jflat V.base [a]))
    (t : WordIdx R.letterDim (R.jflat V.base [a]))
    (X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) :
    RightLinVec.value (V.passCoeff U a g t * X) =
      RightLinVec.slice t (RightLinVec.value
        (atUnit (R.regAlgebra laws) (ocomp laws (V.passN U [a]) (V.stIn U g)) * X)) := by
  funext p
  simp only [passCoeff, RightLinVec.slice, RightLinVec.value, Matrix.mul_apply, Matrix.submatrix_apply, id]

/-- **(B3) The passage of a moving letter expands in the frame** (Lemma 15.24, the passage
coefficients): for an open-end
mover `g` and a right-linear column `X` of `U`, `passN (g ⋆ X) = ∑_t N(Π_t X) ⋆ g'_t`. -/
theorem passN_stIn_frame (U : List (Fin V.pieces)) (a : Fin V.pieces) {g : R.OMap [] (R.jflat V.base [a])}
    (hg : V.IsOE [a] g) (X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hX : R.RightLinVec laws X) :
    atUnit (R.regAlgebra laws) (V.passN U [a]) * R.chainComp (atUnit (R.regAlgebra laws) g) X =
      ∑ t, R.chainComp (renew laws (U.map V.base) (V.passCoeff U a g t * X))
        (atUnit (R.regAlgebra laws) (V.frameSt a t)) := by
  have hcomp : ∀ {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v),
      atUnit (R.regAlgebra laws) (ocomp laws g f) = atUnit (R.regAlgebra laws) g * atUnit (R.regAlgebra laws) f :=
    fun g f => atUnit_compNode _ g f
  have hpN := V.obimod_passN U [a]
  have hP := V.obimod_projWord0 [a]
  have hF : R.OLin laws (ocomp laws (V.passN U [a]) (V.stIn U g)) :=
    olin_ocomp hpN.2.2 (olin_ocast _ _ (olin_otensor hg.2.1 (olin_oid _)))
  have hZ : atUnit (R.regAlgebra laws) (V.passN U [a]) * R.chainComp (atUnit (R.regAlgebra laws) g) X =
      atUnit (R.regAlgebra laws) (ocomp laws (V.passN U [a]) (V.stIn U g)) * X := by
    rw [← V.atUnit_stIn_mul U g hg.1 X, ← Matrix.mul_assoc, ← hcomp]
  have hZr : R.RightLinVec laws (atUnit (R.regAlgebra laws) (ocomp laws (V.passN U [a]) (V.stIn U g)) * X) :=
    RightLin.mul hF hX
  -- the output lies in the range of `1 ⊗ P_a`
  have hPo : atUnit (R.regAlgebra laws) (otensor laws (oid laws (U.map V.base)) (projWord laws V.proj [a])) *
        atUnit (R.regAlgebra laws) (ocomp laws (V.passN U [a]) (V.stIn U g)) =
      atUnit (R.regAlgebra laws) (ocomp laws (V.passN U [a]) (V.stIn U g)) := by
    rw [← hcomp, ocomp_assoc, V.passN_projWord_out]
  have hE : ∀ t, R.RightLinVec laws (RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map V.base))
      (RightLinVec.slice t (RightLinVec.value
        (atUnit (R.regAlgebra laws) (ocomp laws (V.passN U [a]) (V.stIn U g)) * X)))) :=
    fun t => RightLinVec.rightLin_extend laws _ _
  calc atUnit (R.regAlgebra laws) (V.passN U [a]) * R.chainComp (atUnit (R.regAlgebra laws) g) X
      = atUnit (R.regAlgebra laws) (otensor laws (oid laws (U.map V.base)) (projWord laws V.proj [a])) *
          (atUnit (R.regAlgebra laws) (ocomp laws (V.passN U [a]) (V.stIn U g)) * X) := by
        rw [hZ, ← Matrix.mul_assoc, hPo]
    _ = atUnit (R.regAlgebra laws) (otensor laws (oid laws (U.map V.base)) (projWord laws V.proj [a])) *
          ∑ t, R.chainComp (RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map V.base))
            (RightLinVec.slice t (RightLinVec.value
              (atUnit (R.regAlgebra laws) (ocomp laws (V.passN U [a]) (V.stIn U g)) * X))))
            (RightLinVec.extend laws (wordPassage (R.refPassage laws) (R.jflat V.base [a])) (RightLinVec.unitVec t)) :=
        congrArg (atUnit (R.regAlgebra laws) (otensor laws (oid laws (U.map V.base)) (projWord laws V.proj [a])) * ·)
          (RightLinVec.eq_sum_chainComp_unitVec laws _ hZr)
    _ = _ := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [atUnit_otensor_chainComp _ _ (obimod_oid laws _) hP _ _ (hE t), atUnit_oid_one, Matrix.one_mul,
          ← V.atUnit_frameSt a t, ← V.value_passCoeff_mul U a g t X]
        rfl

/-- **The coefficients commute with a map of the receiving word commuting with the passage**: if
`passN ∘ stIn g ∘ A = (A ⊗ 1) ∘ passN ∘ stIn g`, then `Π_t A = A Π_t`. -/
theorem passCoeff_comm_of (U : List (Fin V.pieces)) (a : Fin V.pieces) (g : R.OMap [] (R.jflat V.base [a]))
    (t : WordIdx R.letterDim (R.jflat V.base [a])) (A : R.OMap (U.map V.base) (U.map V.base))
    (h : ocomp laws (ocomp laws (V.passN U [a]) (V.stIn U g)) A =
      ocomp laws (otensor laws A (oid laws (R.jflat V.base [a]))) (ocomp laws (V.passN U [a]) (V.stIn U g))) :
    V.passCoeff U a g t * atUnit (R.regAlgebra laws) A = atUnit (R.regAlgebra laws) A * V.passCoeff U a g t := by
  have hcomp : ∀ {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v),
      atUnit (R.regAlgebra laws) (ocomp laws g f) = atUnit (R.regAlgebra laws) g * atUnit (R.regAlgebra laws) f :=
    fun g f => atUnit_compNode _ g f
  have h' : atUnit (R.regAlgebra laws) (ocomp laws (V.passN U [a]) (V.stIn U g)) * atUnit (R.regAlgebra laws) A =
      atUnit (R.regAlgebra laws) (otensor laws A (oid laws (R.jflat V.base [a]))) *
        atUnit (R.regAlgebra laws) (ocomp laws (V.passN U [a]) (V.stIn U g)) :=
    ((hcomp _ _).symm.trans (congrArg (atUnit (R.regAlgebra laws)) h)).trans (hcomp _ _)
  have hrow := RightLinVec.submatrix_mul_row
    (atUnit (R.regAlgebra laws) (ocomp laws (V.passN U [a]) (V.stIn U g))) (atUnit (R.regAlgebra laws) A)
    (fun p : R.Reg × WordIdx R.letterDim (U.map V.base) =>
      (p.1, (appendEquiv R.letterDim (U.map V.base) (R.jflat V.base [a])).symm (p.2, t)))
  exact hrow.trans ((congrArg (fun M => M.submatrix (fun p : R.Reg × WordIdx R.letterDim (U.map V.base) =>
      (p.1, (appendEquiv R.letterDim (U.map V.base) (R.jflat V.base [a])).symm (p.2, t))) id) h').trans
    (atUnit_otensor_oid_mul_slice laws A t _))

/-- **(B5) The coefficients commute with the action of a cut neutral state of the receiving word** (Lemma 15.24:
receiving projections are right-linear, so they commute through the extraction): for a neutral state `s₀` of `U`
(the class average `D_U = e D′_U`, a placed three-cycle) and an open-end mover `g`, `Π_t S = S Π_t` with `S` the action
of `e s₀`, from the passage square `passN_stIn_comm_act_cut`. -/
theorem passCoeff_comm_cut (snake : R.Snake) (U : List (Fin V.pieces)) (a : Fin V.pieces)
    {s₀ : R.OMap (R.jflat V.base []) (R.jflat V.base U)} (hs₀ : s₀ ∈ V.neutral [] U)
    {g : R.OMap [] (R.jflat V.base [a])} (hg : V.IsOE [a] g) (hU : V.UnitLaws U) (ha : V.UnitLaws [a])
    (t : WordIdx R.letterDim (R.jflat V.base [a])) :
    V.passCoeff U a g t * atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass U (ocut R V.comp s₀)) =
      atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass U (ocut R V.comp s₀)) * V.passCoeff U a g t :=
  V.passCoeff_comm_of U a g t _ (V.passN_stIn_comm_act_cut snake U a hs₀ hg hU ha)

/-- **The corner keeps the renewed coefficients** (Lemma 15.24, the return to columns): for a state `D` of `U` with
`D = e s₀`, `s₀` neutral, and a column `v` fixed by the action of `D`, the renewed coefficient column `N(Π_t v)` is
fixed by the action of `D`. -/
theorem stateMat_renew_passCoeff (snake : R.Snake) (U : List (Fin V.pieces)) (a : Fin V.pieces) (D : V.NMor [] U)
    {s₀ : R.OMap (R.jflat V.base []) (R.jflat V.base U)} (hs₀ : s₀ ∈ V.neutral [] U) (hD : D.1 = ocut R V.comp s₀)
    {g : R.OMap [] (R.jflat V.base [a])} (hg : V.IsOE [a] g) (hU : V.UnitLaws U) (ha : V.UnitLaws [a])
    (t : WordIdx R.letterDim (R.jflat V.base [a]))
    (v : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hDv : V.stateMat U D * v = v) :
    V.stateMat U D * renew laws (U.map V.base) (V.passCoeff U a g t * v) =
      renew laws (U.map V.base) (V.passCoeff U a g t * v) := by
  have hS : V.stateMat U D = atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass U (ocut R V.comp s₀)) :=
    congrArg (fun y => atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass U y)) hD
  have hSr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) (U.map V.base))
      (wordPassage (R.refPassage laws) (U.map V.base))
      (atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass U (ocut R V.comp s₀))) :=
    hS ▸ (V.obimod_act_state' U (V.obimod_actual D.2)).2.2
  have hv : atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass U (ocut R V.comp s₀)) * v = v :=
    (congrArg (· * v) hS).symm.trans hDv
  have hc := V.passCoeff_comm_cut snake U a hs₀ hg hU ha t
  refine (congrArg (· * renew laws (U.map V.base) (V.passCoeff U a g t * v)) hS).trans ?_
  refine (renew_mul laws hSr _).trans ?_
  refine congrArg (renew laws (U.map V.base)) ?_
  refine (Matrix.mul_assoc _ _ _).symm.trans ?_
  refine (congrArg (· * v) hc.symm).trans ?_
  exact (Matrix.mul_assoc _ _ _).trans (congrArg (V.passCoeff U a g t * ·) hv)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
