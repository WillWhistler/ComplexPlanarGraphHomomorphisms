module

public import SymPlGH.Even.Direct.CupSelLines
public import SymPlGH.Even.Direct.Route.RouteTypedImage
public import SymPlGH.Evaluation.Odd.Record.Core.CoreProbeMatrix

/-!
# The range condition and the kill of a gate at the lifts

Lemma 14.37: the map `D` is unitary between these spaces on the selected lines (the gate and `χ` by
Lemma 14.34). So `T_c` is a unitary image of the column `t_b` tensored with a nonzero map, and the update is
linear on the whole column: no nonzero row cancels, read in the labelled frame of Lemma 14.34.

The range condition and the kill of a node hold for any matrix in place of its twisted value at the unit
(`MultLines.compProgram_lmatM_eq_zero_of_range`, `MultLines.compProgram_lmatM_eq_zero_of_kill`): a probe row supported on the basis
indices of the selected words satisfying `P` is not cancelled by a matrix whose image covers the range of the summed
readers `E` of those words (`E (V Z) = E`), and is sent to zero by a matrix that `E` kills (`E V = 0`).

At the lifts the value of an untwisted node at the list `1`, in typed coordinates, is the value at the unit of its typed
image at its typed labels (`LiftedLetters.typedVal_one_typedImage`), and the value at any input list is that value
followed by the input list, which has a right inverse (`typedVal_eq_mul_twistMat`, `twistMat_mul_inv`). So the range
condition and the kill of the typed image give those of the node at every input list
(`LiftedLetters.typedVal_range_of_typed`, `LiftedLetters.typedVal_kill_of_typed`), and the rows of the node read at the
far and the dual slot of its output satisfy them (`LiftedLetters.compProgram_typedVal_eq_zero_of_range`,
`LiftedLetters.compProgram_typedVal_eq_zero_of_kill`). The selected words with the typed far letter at a slot and the typed
dual letter at a slot are those of `EndSelP` once the typed letters are named (`endSelP_of_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The selected words with given end letters at given slots, the letters named by equations**: the slots carried
along the equations keep their values. -/
theorem endSelP_of_eq {y y' y₀ y₀' : Fin R.letters} (hy : y = y₀) (hy' : y' = y₀') (i : Fin (R.readerCount y))
    (j : Fin (R.readerCount y')) :
    ∃ (sf : Fin (R.readerCount y₀)) (sd : Fin (R.readerCount y₀')), sf.val = i.val ∧ sd.val = j.val ∧
      ∀ (v : List (Fin R.letters)) (s : SelOver R v), (∃ σ : SelWord R, s.1 = ⟨y, i⟩ :: (σ ++ [⟨y', j⟩])) →
        EndSelP y₀ y₀' sf sd v s := by
  subst hy hy'
  exact ⟨i, j, rfl, rfl, fun _ _ hs => hs⟩

namespace MultLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- The row of a matrix at a combination of the basis is the coefficient of the image of the combination. -/
theorem sum_basisCoef_mul_basisRow {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (x : R.Reg × WordIdx R.letterDim u → L.K) (r : M.BasisIdx v) :
    ∑ p : M.BasisIdx u, ML.basisCoef p x * ML.basisRow V p r = ML.basisCoef r (V *ᵥ x) := by
  conv_rhs => rw [ML.basis_expand x]
  rw [Matrix.mulVec_sum, ML.basisCoef_finsetSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mulVec_smul, ML.basisCoef_smul]
  rfl

/-- **A matrix that the summed readers kill reads no row supported on them** (Lemma 14.37 off the matched positions):
if `E V = 0` for the summed readers `E` of the selected words satisfying `P`, the composite of a probe row supported on
their basis indices with the local matrix of `V` is zero. -/
theorem compProgram_lmatM_eq_zero_of_kill {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (P : SelOver R v → Prop)
    (hK : R.selOn laws v P * V = 0) (G : M.PRow) (hG : ∀ r o q, G ⟨v, r⟩ o q ≠ 0 → P r.1) :
    M.compP v (ML.lmatM V) G = 0 := by
  funext ⟨u', p⟩ o q
  unfold MoritaLines.compP
  rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : P r.1
  · by_cases hu : u' = u
    · subst hu
      rw [ML.lmatM_mk]
      have hsel := ML.basisCoef_selOn P r (V *ᵥ M.basisVec hsize p)
      rw [ite_eq_left hr, Matrix.mulVec_mulVec, hK, Matrix.zero_mulVec, ML.basisCoef_zero] at hsel
      have ht : ML.basisRow V p r = 0 := hsel.symm
      rw [ht, mul_zero]
    · have hl : ML.lmatM V ⟨u', p⟩ ⟨v, r⟩ = 0 := by
        unfold lmatM
        exact dite_eq_right hu
      rw [hl, mul_zero]
  · have hG0 : G ⟨v, r⟩ o q = 0 := by
      by_contra hG0
      exact hr (hG r o q hG0)
    rw [hG0, zero_mul]

/-- **The range condition for a matrix** (Lemma 14.37): when the image of `V` covers the range of the summed readers of
the selected words satisfying `P` (`E (V Z) = E`), a probe row supported on the basis indices of those selected words
and killed by the local matrix of `V` is zero on the basis of the output word. -/
theorem compProgram_lmatM_eq_zero_of_range {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (P : SelOver R v → Prop)
    (Z : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim v) L.K)
    (hZ : R.selOn laws v P * (V * Z) = R.selOn laws v P) (G : M.PRow)
    (hG : ∀ r o q, G ⟨v, r⟩ o q ≠ 0 → P r.1) (h0 : M.compP v (ML.lmatM V) G = 0) :
    ∀ r o q, G ⟨v, r⟩ o q = 0 := by
  intro r₀ o q
  by_contra hne
  have hP₀ : P r₀.1 := hG r₀ o q hne
  set x₀ : R.Reg × WordIdx R.letterDim u → L.K := Z *ᵥ M.basisVec hsize r₀ with hx₀
  have hcoef : ∀ r : M.BasisIdx v, P r.1 → ML.basisCoef r (V *ᵥ x₀) = if r₀ = r then 1 else 0 := by
    intro r hr
    have hsel := ML.basisCoef_selOn P r (V *ᵥ x₀)
    rw [ite_eq_left hr] at hsel
    rw [← hsel, hx₀, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hZ, ML.selOn_basisVec P r₀,
      ite_eq_left hP₀, ML.basisCoef_basisVec]
  have hzero : ∑ p : M.BasisIdx u, ML.basisCoef p x₀ * M.compP v (ML.lmatM V) G ⟨u, p⟩ o q = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [h0]
    exact mul_zero _
  have hsum : ∑ p : M.BasisIdx u, ML.basisCoef p x₀ * M.compP v (ML.lmatM V) G ⟨u, p⟩ o q =
      G ⟨v, r₀⟩ o q := by
    unfold MoritaLines.compP
    simp only [ML.lmatM_mk, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ r : M.BasisIdx v, ∑ p : M.BasisIdx u, ML.basisCoef p x₀ * (G ⟨v, r⟩ o q * ML.basisRow V p r)
        = ∑ r : M.BasisIdx v, G ⟨v, r⟩ o q * ∑ p : M.BasisIdx u, ML.basisCoef p x₀ * ML.basisRow V p r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ r : M.BasisIdx v, if r₀ = r then G ⟨v, r⟩ o q else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [ML.sum_basisCoef_mul_basisRow V x₀ r]
          by_cases hr : P r.1
          · rw [hcoef r hr]
            split_ifs <;> simp
          · have hG0 : G ⟨v, r⟩ o q = 0 := by
              by_contra hG0
              exact hr (hG r o q hG0)
            rw [hG0, zero_mul]
            split_ifs <;> rfl
      _ = G ⟨v, r₀⟩ o q := by
          rw [Finset.sum_ite_eq]
          simp
  exact hne (hsum.symm.trans hzero)

end MultLines

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The value of an untwisted node at the list `1` in typed coordinates is the value at the unit of its typed
image** at its typed labels (Lemma 14.34). -/
theorem typedVal_one_typedImage (I : CouponImage T mat) (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) (h : Expr.Untwisted T.σ e) (ℓ : Expr.Labels R.Perms readers e) :
    T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ 1 1 =
      R.unitOf laws (typedImage I ρ e h) (typedLabel I readers hreaders ρ e h ℓ) := by
  rw [T.typedVal_one hA, unitL, liftUnitOf_typedImage I laws readers hreaders A hA.one ρ e h ℓ,
    Matrix.submatrix_submatrix]
  have h1 : (renumRow (T.wordEquiv v (leftLift T.σ v ρ)).symm ∘
      (Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv v (leftLift T.σ v ρ)))) = id := by
    funext ⟨_, _⟩
    simp [renumRow]
  have h2 : (renumRow (T.wordEquiv u (leftLift T.σ u ρ)).symm ∘
      (Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv u (leftLift T.σ u ρ)))) = id := by
    funext ⟨_, _⟩
    simp [renumRow]
  rw [h1, h2, Matrix.submatrix_id_id]

/-- **The range condition of a typed image gives that of the node at every input list**: the input list has a right
inverse. -/
theorem typedVal_range_of_typed (I : CouponImage T mat) (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) (h : Expr.Untwisted T.σ e) (ℓ : Expr.Labels R.Perms readers e)
    (P : SelOver R (T.word v (leftLift T.σ v ρ)) → Prop)
    (hZ : ∃ Z : Matrix (R.Reg × WordIdx R.letterDim (T.word u (leftLift T.σ u ρ)))
        (R.Reg × WordIdx R.letterDim (T.word v (leftLift T.σ v ρ))) L.K,
      R.selOn laws _ P * (R.unitOf laws (typedImage I ρ e h) (typedLabel I readers hreaders ρ e h ℓ) * Z) =
        R.selOn laws _ P)
    (lin : H) (g : R.Perms) (s : H) :
    ∃ Z' : Matrix (R.Reg × WordIdx R.letterDim (T.word u lin))
        (R.Reg × WordIdx R.letterDim (T.word v (leftLift T.σ v ρ))) L.K,
      R.selOn laws _ P * (T.typedVal laws mat A readers hreaders lin ρ e ℓ g s * Z') = R.selOn laws _ P := by
  obtain ⟨Z, hZ⟩ := hZ
  refine ⟨T.twistMatInv A u (leftLift T.σ u ρ) lin g s * Z, ?_⟩
  rw [T.typedVal_eq_mul_twistMat hA, T.typedVal_one_typedImage I hA ρ e h ℓ, Matrix.mul_assoc,
    ← Matrix.mul_assoc (T.twistMat A u (leftLift T.σ u ρ) lin g s), T.twistMat_mul_inv (laws := laws) hA,
    Matrix.one_mul, hZ]

/-- **The kill of a typed image gives that of the node at every input list.** -/
theorem typedVal_kill_of_typed (I : CouponImage T mat) (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) (h : Expr.Untwisted T.σ e) (ℓ : Expr.Labels R.Perms readers e)
    (P : SelOver R (T.word v (leftLift T.σ v ρ)) → Prop)
    (hK : R.selOn laws _ P * R.unitOf laws (typedImage I ρ e h) (typedLabel I readers hreaders ρ e h ℓ) = 0)
    (lin : H) (g : R.Perms) (s : H) :
    R.selOn laws _ P * T.typedVal laws mat A readers hreaders lin ρ e ℓ g s = 0 := by
  rw [T.typedVal_eq_mul_twistMat hA, T.typedVal_one_typedImage I hA ρ e h ℓ, ← Matrix.mul_assoc, hK,
    Matrix.zero_mul]

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The rows of a node at the lifts satisfy the range condition of its typed image** (Lemma 14.37 at the lifts): a
probe row supported on the selected words satisfying `P` and killed by the local matrix of the node at any input list
is zero on the basis of the typed output word. -/
theorem compProgram_typedVal_eq_zero_of_range (I : CouponImage T mat) (hA : TwistLaws R A act) (ρ : H)
    {u v : List (Fin n)} (e : Expr S u v) (h : Expr.Untwisted T.σ e) (ℓ : Expr.Labels R.Perms readers e)
    (P : SelOver R (T.word v (leftLift T.σ v ρ)) → Prop)
    (hZ : ∃ Z : Matrix (R.Reg × WordIdx R.letterDim (T.word u (leftLift T.σ u ρ)))
        (R.Reg × WordIdx R.letterDim (T.word v (leftLift T.σ v ρ))) L.K,
      R.selOn laws _ P * (R.unitOf laws (typedImage I ρ e h) (typedLabel I readers hreaders ρ e h ℓ) * Z) =
        R.selOn laws _ P)
    (lin : H) (g : R.Perms) (s : H) (G : M.PRow)
    (hG : ∀ r o q, G ⟨T.word v (leftLift T.σ v ρ), r⟩ o q ≠ 0 → P r.1)
    (h0 : M.compP (T.word v (leftLift T.σ v ρ)) (ML.lmatM (T.typedVal laws mat A readers hreaders lin ρ e ℓ g s))
      G = 0) :
    ∀ r o q, G ⟨T.word v (leftLift T.σ v ρ), r⟩ o q = 0 := by
  obtain ⟨Z', hZ'⟩ := T.typedVal_range_of_typed I hA ρ e h ℓ P hZ lin g s
  exact ML.compProgram_lmatM_eq_zero_of_range _ P Z' hZ' G hG h0

/-- **The rows of a node at the lifts satisfy the kill of its typed image**: the composite of a probe row supported on
the selected words satisfying `P` with the local matrix of the node at any input list is zero. -/
theorem compProgram_typedVal_eq_zero_of_kill (I : CouponImage T mat) (hA : TwistLaws R A act) (ρ : H)
    {u v : List (Fin n)} (e : Expr S u v) (h : Expr.Untwisted T.σ e) (ℓ : Expr.Labels R.Perms readers e)
    (P : SelOver R (T.word v (leftLift T.σ v ρ)) → Prop)
    (hK : R.selOn laws _ P * R.unitOf laws (typedImage I ρ e h) (typedLabel I readers hreaders ρ e h ℓ) = 0)
    (lin : H) (g : R.Perms) (s : H) (G : M.PRow)
    (hG : ∀ r o q, G ⟨T.word v (leftLift T.σ v ρ), r⟩ o q ≠ 0 → P r.1) :
    M.compP (T.word v (leftLift T.σ v ρ)) (ML.lmatM (T.typedVal laws mat A readers hreaders lin ρ e ℓ g s)) G = 0 :=
  ML.compProgram_lmatM_eq_zero_of_kill _ P (T.typedVal_kill_of_typed I hA ρ e h ℓ P hK lin g s) G hG

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
