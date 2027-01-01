module

public import SymPlGH.Evaluation.Odd.Fine.HostLoopReading

/-!
# Crossed centrality of the loop projection, read flat; literal passage on a range of scalar blocks
(Lemma 15.17)

See Lemma 15.17.

* `CutVacuumCentre.hostFlat_crossed`: the crossed centrality of the range of the loop projection of the whole host,
  `(P ⊗ Λ) m = (P ⊗ Λ) c m` (`whole_crossed`), read flat with the flat cable `Eb c Ebᴴ` (`hostFlatCable`); on vectors,
  `b · a = m (c (b ⊗ a))` for `b` in the vacuum and `a` fixed by `Λ` (`hostFlat_crossed_vec`).
* `kron_flip_of_scalar`: if a passage `c` acts on `u ⊗ a` as the balanced `a ⊗ M u` for `a` in a set `Q` (its blocks
  act on `Q` as the scalars of `M`), and passes one `a₀ ∈ Q` literally, with `Pb (a₀ ⊗ w) = 0` forcing
  `Pb (a ⊗ w) = 0` on `Q`, then it passes every `a ∈ Q` literally: `c (u ⊗ a) = Pb (a ⊗ u)`, with `Pb = Eb Ebᴴ`
  the balanced projection (`cutFlatBal`).
* `leftAction_comm_of_crossed`: crossed centrality and a literal passage give literal commutation, `b · a = a · b`,
  since the product kills the unbalanced part (`cutFlatMul_bal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

section Vectors

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The left multiplication of a vector, applied to a vector, is the product of their Kronecker product. -/
theorem leftAction_mul_eq_kron (m : Matrix X (X × X) ℂ) (b a : Matrix X Unit ℂ) (i : X) :
    (frobeniusLeftAction m b * a) i () = (m * (b ⊗ₖ a)) i ((), ()) := by
  simp only [frobeniusLeftAction, insertLeftUnit, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id_eq, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **A passage acting by scalars on a set that passes one vector literally passes it literally**: with a projection
`Pb` onto the balanced vectors, if `c (u ⊗ a) = Pb (a ⊗ M u)` for `u ∈ U`, `a ∈ Q`, `c (u ⊗ a₀) = Pb (a₀ ⊗ u)` for
some `a₀ ∈ Q`, and `Pb (a₀ ⊗ w) = 0` forces `Pb (a ⊗ w) = 0` for `a ∈ Q`, then `c (u ⊗ a) = Pb (a ⊗ u)`. -/
theorem kron_flip_of_scalar (c Pb : Matrix (X × X) (X × X) ℂ) (M : Matrix X X ℂ) (U Q : Set (Matrix X Unit ℂ))
    (hM : ∀ u ∈ U, ∀ a ∈ Q, c * (u ⊗ₖ a) = Pb * (a ⊗ₖ (M * u))) {a₀ : Matrix X Unit ℂ} (ha₀ : a₀ ∈ Q)
    (hinj : ∀ w : Matrix X Unit ℂ, Pb * (a₀ ⊗ₖ w) = 0 → ∀ a ∈ Q, Pb * (a ⊗ₖ w) = 0)
    (hlit : ∀ u ∈ U, c * (u ⊗ₖ a₀) = Pb * (a₀ ⊗ₖ u)) : ∀ u ∈ U, ∀ a ∈ Q, c * (u ⊗ₖ a) = Pb * (a ⊗ₖ u) := by
  intro u hu a ha
  have hs : ∀ x : Matrix X Unit ℂ, x ⊗ₖ (M * u - u) = x ⊗ₖ (M * u) - x ⊗ₖ u := fun x => by
    ext ⟨i, j⟩ ⟨v, w⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]
  have h0 : Pb * (a₀ ⊗ₖ (M * u - u)) = 0 := by
    rw [hs, Matrix.mul_sub, (hM u hu a₀ ha₀).symm.trans (hlit u hu), sub_self]
  have h1 := hinj _ h0 a ha
  rw [hs, Matrix.mul_sub, sub_eq_zero] at h1
  rw [hM u hu a ha, h1]

/-- **Crossed centrality with a literal passage is literal commutation**: if `b · a = m (c (b ⊗ a))`,
`c (b ⊗ a) = Pb (a ⊗ b)` and `m Pb = m`, then `b · a = a · b`. -/
theorem leftAction_comm_of_crossed (m : Matrix X (X × X) ℂ) (c Pb : Matrix (X × X) (X × X) ℂ) (hPb : m * Pb = m)
    {a b : Matrix X Unit ℂ} (hcr : m * (b ⊗ₖ a) = m * c * (b ⊗ₖ a)) (hflip : c * (b ⊗ₖ a) = Pb * (a ⊗ₖ b)) :
    frobeniusLeftAction m b * a = frobeniusLeftAction m a * b := by
  ext i v; cases v
  rw [leftAction_mul_eq_kron, leftAction_mul_eq_kron, hcr, Matrix.mul_assoc, hflip, ← Matrix.mul_assoc, hPb]

end Vectors

section Cut

open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {R : PositiveRead (BalObj.monoidalDagger A)} {Ks : CutStrands R}

/-- The flat product of the host of a cut, in the coordinates of its object. -/
def cutFlatMul (Ks : CutStrands R) : Matrix Ks.hostObj.bo.bim.ι (Ks.hostObj.bo.bim.ι × Ks.hostObj.bo.bim.ι) ℂ :=
  hostFlatMul Ks.host

/-- **The cable of the host through itself, read flat**: `Eb c Ebᴴ`. -/
def hostFlatCable (Cr : CutCrossingsCore Ks) :
    Matrix (Ks.hostObj.bo.bim.ι × Ks.hostObj.bo.bim.ι) (Ks.hostObj.bo.bim.ι × Ks.hostObj.bo.bim.ι) ℂ :=
  Eb Ks.hostObj.bo Ks.hostObj.bo * mat (BalObj.hom Cr.hostCable) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ

variable {Cr : CutCrossingsCore Ks}

/-- **Crossed centrality of the range of the loop projection, read flat** (Lemma 15.17): `m (P ⊗ Λ) = m c (P ⊗ Λ)`
for the flat product, the flat vacuum projection `P`, the flat loop projection `Λ` and the flat cable `c`. -/
theorem CutVacuumCentre.hostFlat_crossed (W : CutVacuumCentre Cr) :
    cutFlatMul Ks * (mat (BalObj.hom W.V.e) ⊗ₖ mat (BalObj.hom W.whole.loopProjH)) =
      cutFlatMul Ks * hostFlatCable Cr * (mat (BalObj.hom W.V.e) ⊗ₖ mat (BalObj.hom W.whole.loopProjH)) := by
  have e0 : mat (BalObj.hom Ks.hostMul) * mat (BalObj.hom W.V.e ⊗ₘ BalObj.hom W.whole.loopProjH) =
      mat (BalObj.hom Ks.hostMul) * mat (BalObj.hom Cr.hostCable) *
        mat (BalObj.hom W.V.e ⊗ₘ BalObj.hom W.whole.loopProjH) := by
    have h := congrArg (fun f => mat (BalObj.hom f)) W.whole_crossed
    exact h
  have k := Eb_adj_kron (BalObj.hom W.V.e) (BalObj.hom W.whole.loopProjH)
  have iso := Eb_iso Ks.hostObj.bo Ks.hostObj.bo
  change mat (BalObj.hom Ks.hostMul) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ *
      (mat (BalObj.hom W.V.e) ⊗ₖ mat (BalObj.hom W.whole.loopProjH)) =
    mat (BalObj.hom Ks.hostMul) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ * hostFlatCable Cr *
      (mat (BalObj.hom W.V.e) ⊗ₖ mat (BalObj.hom W.whole.loopProjH))
  unfold hostFlatCable
  calc mat (BalObj.hom Ks.hostMul) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ *
        (mat (BalObj.hom W.V.e) ⊗ₖ mat (BalObj.hom W.whole.loopProjH))
      = mat (BalObj.hom Ks.hostMul) * mat (BalObj.hom W.V.e ⊗ₘ BalObj.hom W.whole.loopProjH) *
          (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ := by
        rw [Matrix.mul_assoc, k, ← Matrix.mul_assoc]
    _ = mat (BalObj.hom Ks.hostMul) * mat (BalObj.hom Cr.hostCable) *
          mat (BalObj.hom W.V.e ⊗ₘ BalObj.hom W.whole.loopProjH) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ := by
        rw [e0]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [k, ← Matrix.mul_assoc (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ (Eb Ks.hostObj.bo Ks.hostObj.bo), iso,
          Matrix.one_mul]

/-- **Crossed centrality on vectors** (Lemma 15.17): for `b` in the vacuum and `a` fixed by the loop projection,
`m (b ⊗ a) = m (c (b ⊗ a))`. -/
theorem CutVacuumCentre.hostFlat_crossed_vec (W : CutVacuumCentre Cr) {a b : Matrix Ks.hostObj.bo.bim.ι Unit ℂ}
    (hb : mat (BalObj.hom W.V.e) * b = b) (ha : mat (BalObj.hom W.whole.loopProjH) * a = a) :
    cutFlatMul Ks * (b ⊗ₖ a) = cutFlatMul Ks * hostFlatCable Cr * (b ⊗ₖ a) := by
  have e : b ⊗ₖ a = (mat (BalObj.hom W.V.e) ⊗ₖ mat (BalObj.hom W.whole.loopProjH)) * (b ⊗ₖ a) := by
    rw [← mul_kronecker_mul, hb, ha]
  rw [e, ← Matrix.mul_assoc, W.hostFlat_crossed, Matrix.mul_assoc]

/-- The projection of the flat host's square onto its balanced vectors, `Eb Ebᴴ`. -/
def cutFlatBal (Ks : CutStrands R) :
    Matrix (Ks.hostObj.bo.bim.ι × Ks.hostObj.bo.bim.ι) (Ks.hostObj.bo.bim.ι × Ks.hostObj.bo.bim.ι) ℂ :=
  Eb Ks.hostObj.bo Ks.hostObj.bo * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ

theorem cutFlatMul_bal : cutFlatMul Ks * cutFlatBal Ks = cutFlatMul Ks := by
  change mat (BalObj.hom Ks.hostMul) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ *
      (Eb Ks.hostObj.bo Ks.hostObj.bo * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ) =
    mat (BalObj.hom Ks.hostMul) * (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Eb Ks.hostObj.bo Ks.hostObj.bo)ᴴ, Eb_iso, Matrix.one_mul]

/-- **The vectors of a range of scalar passage blocks commute** (Lemma 15.17): if the flat cable acts on
`u ⊗ a` as the balanced `a ⊗ M u` for `u` in a set `U` of vacuum vectors and `a` in a set `Q` of vectors fixed by the
loop projection, and passes one `a₀ ∈ Q` literally, with `Pb (a₀ ⊗ w) = 0` forcing `Pb (a ⊗ w) = 0` on `Q`
(`Pb = Eb Ebᴴ`), then `b · a = a · b` for `a ∈ Q` and `b ∈ U`. -/
theorem CutVacuumCentre.hostFlat_comm_of_scalar (W : CutVacuumCentre Cr)
    (U Q : Set (Matrix Ks.hostObj.bo.bim.ι Unit ℂ)) (hU : ∀ u ∈ U, mat (BalObj.hom W.V.e) * u = u)
    (hQ : ∀ a ∈ Q, mat (BalObj.hom W.whole.loopProjH) * a = a)
    (M : Matrix Ks.hostObj.bo.bim.ι Ks.hostObj.bo.bim.ι ℂ)
    (hM : ∀ u ∈ U, ∀ a ∈ Q, hostFlatCable Cr * (u ⊗ₖ a) = cutFlatBal Ks * (a ⊗ₖ (M * u)))
    {a₀ : Matrix Ks.hostObj.bo.bim.ι Unit ℂ} (ha₀ : a₀ ∈ Q)
    (hinj : ∀ w : Matrix Ks.hostObj.bo.bim.ι Unit ℂ, cutFlatBal Ks * (a₀ ⊗ₖ w) = 0 →
      ∀ a ∈ Q, cutFlatBal Ks * (a ⊗ₖ w) = 0)
    (hlit : ∀ u ∈ U, hostFlatCable Cr * (u ⊗ₖ a₀) = cutFlatBal Ks * (a₀ ⊗ₖ u))
    {a b : Matrix Ks.hostObj.bo.bim.ι Unit ℂ} (ha : a ∈ Q) (hb : b ∈ U) :
    frobeniusLeftAction (cutFlatMul Ks) b * a = frobeniusLeftAction (cutFlatMul Ks) a * b :=
  leftAction_comm_of_crossed _ _ _ cutFlatMul_bal (W.hostFlat_crossed_vec (hU b hb) (hQ a ha))
    (kron_flip_of_scalar (hostFlatCable Cr) (cutFlatBal Ks) M U Q hM ha₀ hinj hlit b hb a ha)

end Cut

end SymPlGH.Evaluation.Odd.Fine
