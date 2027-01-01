module

public import SymPlGH.Evaluation.Odd.Codes.FrobReader
public import SymPlGH.Evaluation.Odd.Codes.FrobCarrierTensor
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Core.ProbeHalfBraidRestriction
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Evaluation.Frames.CodeOpeningFamily

/-!
# The reader of a pair carrier by a passed partition (Section 15)

Lemma 15.17 (`J` is brought through `Wᵛ`, the two `C` legs act by the right action on `Sᵛ` and the
left action on `S` at the matching cut, and the action is natural for the code passages by the action squares and
the braid relation), Section 15 (`X` is brought from the exterior past `Vᵛ` by its half-passage and acts in the
middle), Lemma 13.19 (opened points: a reader which is a natural dagger action of a code splits a strand into
orthogonal bimodule projections summing to the identity).

On a pair `Y₁ ⊗ Y₂` of carriers, a code `J` passes the first letter by `S`, and a family `Q_l` of operators indexed by
the labels `l` of the reference points `ι l` of `J` acts in the middle of the pair. The **passed partition**
`Θ_x = Σ_l Q_l (S_(ι l, x) ⊗ 1)` (`refPassedPartition`) brings the point `x` past the first letter to a reference point
and acts there. It is natural for the passage `π` of a code `t` through the pair and the crossing `L` of `t` through `J`
(`refPassedPartition_natural`) when

* `L` satisfies the braid relation with the passages of `t` and `J` through the first letter (the half-braid of the
  carrier of that letter);
* the crossing keeps the reference points, `L_((ι l', u), (i, y)) = Σ_l [y = ι l] M_((l', u), (i, l))`, for a crossing
  `M` of `t` through the labels;
* the action in the middle is natural for `t` passing the first letter, the labels by `M` and the second letter.

In operators: `π (1 ⊗ Θ) = (Q ⊗ 1) R₂ M R₁ (1 ⊗ ε S) = (Q ⊗ 1) R₂ (ε S ⊗ 1) (1 ⊗ R₁) (L ⊗ 1) = (Θ ⊗ 1)(1 ⊗ π)(L ⊗ 1)`,
`ε` the restriction to the reference points. The passage of a COPY code has blocks a magic array of projections
(`FrobPassLaws.magic_of_isCopy`). When the blocks of `S` are a magic array of projections commuting with
the `Q_l` beside the second letter, and the `Q_l` are a partition of unity, the `Θ_x` are orthogonal self-adjoint
projections summing to the identity (`refPassedPartition_herm`, `_orth`, `_sum`), so a COPY code with these data is a
reader of the pair (`FrobCodeFamily.Reader.ofPassedPartition`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Even.Record
open scoped Kronecker

/-- **The passage of a COPY code is a magic array of projections** (Lemma 13.15, the diagonal lemma): the product law
for the COPY product makes the blocks along a row orthogonal projections, and the unit law makes them sum to the
identity. -/
theorem FrobPassLaws.magic_of_isCopy {K : FrobCode} {Y : Type} [Fintype Y] [DecidableEq Y]
    {T : Matrix (Y × K.H) (K.H × Y) ℂ} (L : FrobPassLaws K T) (h : K.IsCopy) : CheckerboardBlockProjections T := by
  have hm := L.mul
  have hu := L.unit
  rw [h.2.1, copyProduct_eq_coordinateCopy] at hm
  rw [h.2.2] at hu
  exact checkerboardBlockProjections_of_copyNatural T L.iso L.coiso hm
    (SymPlGH.Evaluation.Frames.passageBlock_rowSum_of_unitNatural T hu)

section Passed

variable {Y₁ Y₂ U H Λ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype U]
  [DecidableEq U] [Fintype H] [DecidableEq H] [Fintype Λ] [DecidableEq Λ]

private theorem sum_kron_left {ι m n p r : Type} [Fintype ι] (A : ι → Matrix m n ℂ) (B : Matrix p r ℂ) :
    (∑ i, A i) ⊗ₖ B = ∑ i, A i ⊗ₖ B := by
  ext x y
  simp [Matrix.sum_apply, Finset.sum_mul]

private theorem smul_kron_left {m n p r : Type} (c : ℂ) (A : Matrix m n ℂ) (B : Matrix p r ℂ) :
    (c • A) ⊗ₖ B = c • (A ⊗ₖ B) := by
  ext x y
  simp [mul_assoc]

/-- **The passed partition** `Θ_x = Σ_l Q_l (S_(ι l, x) ⊗ 1)`: the point `x` brought past the first letter to the
reference points `ι l`, acted on there by `Q_l`. -/
def refPassedPartition (S : Matrix (Y₁ × H) (H × Y₁) ℂ) (ι : Λ → H) (Q : Λ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (x : H) : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ :=
  ∑ l, Q l * (passageBlock S (ι l) x ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))

variable {S : Matrix (Y₁ × H) (H × Y₁) ℂ} {ι : Λ → H} {Q : Λ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ}

/-- **The braid relation at the reference points** (Lemma 15.17): the passage of `t` through the first letter and the
labels by `M`, after `J` passes the letter to a reference point, is `J` passing after `t` passed the letter and `J`. -/
theorem braid_ref {R₁ : Matrix (Y₁ × U) (U × Y₁) ℂ} {L : Matrix (H × U) (U × H) ℂ} {M : Matrix (Λ × U) (U × Λ) ℂ}
    (braid : ProbeHalfBraid L R₁ S)
    (href : ∀ l' u i y, L (ι l', u) (i, y) = ∑ l, if y = ι l then M (l', u) (i, l) else 0) (l' : Λ) (u p : U)
    (q : H) :
    ∑ i, ∑ l, M (l', u) (i, l) • (passageBlock R₁ i p * passageBlock S (ι l) q) =
      ∑ j : H × U, L j (p, q) • (passageBlock S (ι l') j.1 * passageBlock R₁ u j.2) := by
  rw [← braid p u q (ι l')]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [href, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_ite_eq']
  simp

private theorem sum4_perm {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] {N : Type}
    [AddCommMonoid N] (f : α → β → γ → δ → N) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun d _ => Finset.sum_comm

/-- **The passed partition is natural** (Lemma 15.17: natural for the code passages by the action squares and
the braid relation). -/
theorem refPassedPartition_natural {R₁ : Matrix (Y₁ × U) (U × Y₁) ℂ} {R₂ : Matrix (Y₂ × U) (U × Y₂) ℂ}
    {L : Matrix (H × U) (U × H) ℂ} {M : Matrix (Λ × U) (U × Λ) ℂ} (braid : ProbeHalfBraid L R₁ S)
    (href : ∀ l' u i y, L (ι l', u) (i, y) = ∑ l, if y = ι l then M (l', u) (i, l) else 0)
    (hQ : ∀ a c l, passageBlock (successiveCarrierPassage R₁ R₂) a c * Q l =
      ∑ h₁, ∑ h₂, ∑ l', M (l', h₂) (h₁, l) • (Q l' * (passageBlock R₁ h₁ c ⊗ₖ passageBlock R₂ a h₂))) :
    PassReaderNatural (successiveCarrierPassage R₁ R₂) L (refPassedPartition S ι Q) := by
  intro a c x
  have step : ∀ l h₁ h₂ l', M (l', h₂) (h₁, l) • (Q l' * (passageBlock R₁ h₁ c ⊗ₖ passageBlock R₂ a h₂)) *
      (passageBlock S (ι l) x ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) =
      Q l' * ((M (l', h₂) (h₁, l) • (passageBlock R₁ h₁ c * passageBlock S (ι l) x)) ⊗ₖ passageBlock R₂ a h₂) := by
    intro l h₁ h₂ l'
    rw [Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, smul_kron_left,
      Matrix.mul_smul]
  have lhs : passageBlock (successiveCarrierPassage R₁ R₂) a c * refPassedPartition S ι Q x =
      ∑ h₂, ∑ l', Q l' * ((∑ h₁, ∑ l, M (l', h₂) (h₁, l) •
        (passageBlock R₁ h₁ c * passageBlock S (ι l) x)) ⊗ₖ passageBlock R₂ a h₂) := by
    unfold refPassedPartition
    rw [Finset.mul_sum]
    simp only [← Matrix.mul_assoc, hQ, Finset.sum_mul, step]
    simp only [sum_kron_left, Matrix.mul_sum]
    exact (sum4_perm (fun l h₁ h₂ l' => Q l' * ((M (l', h₂) (h₁, l) •
      (passageBlock R₁ h₁ c * passageBlock S (ι l) x)) ⊗ₖ passageBlock R₂ a h₂))).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun l' _ => Finset.sum_comm))
  rw [lhs]
  simp only [braid_ref braid href, sum_kron_left, smul_kron_left, Matrix.mul_sum, Matrix.mul_smul]
  unfold refPassedPartition
  simp only [passageBlock_successiveCarrierPassage, Finset.sum_mul, Matrix.mul_sum, Finset.smul_sum,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Fintype.sum_prod_type]
  exact (sum4_perm (fun h₂ l' x' b => L (x', b) (c, x) • (Q l' *
    ((passageBlock S (ι l') x' * passageBlock R₁ h₂ b) ⊗ₖ passageBlock R₂ a h₂)))).trans
    (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x' _ => Finset.sum_comm)

/-- The passed partition is self-adjoint. -/
theorem refPassedPartition_herm (blocks : CheckerboardBlockProjections S) (hQh : ∀ l, (Q l).IsHermitian)
    (hcomm : ∀ o i l, Q l * (passageBlock S o i ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) = (passageBlock S o i ⊗ₖ 1) * Q l)
    (x : H) : (refPassedPartition S ι Q x).IsHermitian := by
  unfold refPassedPartition Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [conjTranspose_mul, (hQh l).eq, conjTranspose_kronecker, (blocks.hermitian _ _).eq, conjTranspose_one, hcomm]

/-- The passed partition consists of orthogonal idempotents. -/
theorem refPassedPartition_orth (blocks : CheckerboardBlockProjections S)
    (hQo : ∀ l l', Q l * Q l' = if l = l' then Q l else 0)
    (hcomm : ∀ o i l, Q l * (passageBlock S o i ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) = (passageBlock S o i ⊗ₖ 1) * Q l)
    (x x' : H) :
    refPassedPartition S ι Q x * refPassedPartition S ι Q x' =
      if x = x' then refPassedPartition S ι Q x else 0 := by
  unfold refPassedPartition
  have term : ∀ l₁ l₂, Q l₁ * (passageBlock S (ι l₁) x ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) *
      (Q l₂ * (passageBlock S (ι l₂) x' ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) =
      if l₁ = l₂ then (if x = x' then Q l₁ * (passageBlock S (ι l₁) x ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) else 0) else 0 := by
    intro l₁ l₂
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (Q l₂), ← hcomm, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, ← Matrix.mul_assoc, hQo]
    by_cases h₁ : l₁ = l₂
    · subst h₁
      rw [blocks.rowProduct]
      split_ifs <;> simp
    · simp [h₁]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, term, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : x = x'
  · simp [h]
  · simp [h]

/-- The passed partition sums to the identity. -/
theorem refPassedPartition_sum (blocks : CheckerboardBlockProjections S) (hQ : ∑ l, Q l = 1) :
    ∑ x, refPassedPartition S ι Q x = 1 := by
  unfold refPassedPartition
  rw [Finset.sum_comm]
  have h : ∀ l, ∑ x, Q l * (passageBlock S (ι l) x ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) = Q l := by
    intro l
    rw [← Finset.mul_sum, ← sum_kron_left, blocks.rowSum, Matrix.one_kronecker_one, Matrix.mul_one]
  simp only [h, hQ]

end Passed

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Y₁ Y₂ Λ : Type} [Fintype Y₁]
  [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype Λ] [DecidableEq Λ]

/-- **The reader of a pair carrier by a passed partition** (Lemmas 15.17 and 13.19): a COPY code `s` passing the first
letter by a magic array of projections, brought to its reference points `ι l` and acted on there by a partition of
unity `Q_l` of self-adjoint projections commuting with the blocks beside the second letter, natural for every code
`t` by the braid relation at the reference points (`refPassedPartition_natural`); the blocks of the passage of a COPY
code are a magic array (`FrobPassLaws.magic_of_isCopy`). -/
def Reader.ofPassedPartition (V₁ : F.Carrier Y₁) (V₂ : F.Carrier Y₂) (s : σ) (copy : (F.code s).IsCopy)
    (ι : Λ → (F.code s).H) (Q : Λ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (hQh : ∀ l, (Q l).IsHermitian)
    (hQo : ∀ l l', Q l * Q l' = if l = l' then Q l else 0) (hQs : ∑ l, Q l = 1)
    (hcomm : ∀ o i l, Q l * (passageBlock (V₁.pass s) o i ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) =
      (passageBlock (V₁.pass s) o i ⊗ₖ 1) * Q l)
    (M : ∀ t, Matrix (Λ × (F.code t).H) ((F.code t).H × Λ) ℂ)
    (href : ∀ t l' u i y, F.T t s (ι l', u) (i, y) = ∑ l, if y = ι l then M t (l', u) (i, l) else 0)
    (hQ : ∀ t a c l, passageBlock ((V₁.tensor V₂).pass t) a c * Q l =
      ∑ h₁, ∑ h₂, ∑ l', M t (l', h₂) (h₁, l) •
        (Q l' * (passageBlock (V₁.pass t) h₁ c ⊗ₖ passageBlock (V₂.pass t) a h₂))) :
    F.Reader (V₁.tensor V₂) s where
  copy := copy
  proj := refPassedPartition (V₁.pass s) ι Q
  herm := refPassedPartition_herm ((V₁.laws s).magic_of_isCopy copy) hQh hcomm
  orth := refPassedPartition_orth ((V₁.laws s).magic_of_isCopy copy) hQo hcomm
  sum := refPassedPartition_sum ((V₁.laws s).magic_of_isCopy copy) hQs
  natural t := refPassedPartition_natural (V₁.braid t s) (href t) (hQ t)

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
