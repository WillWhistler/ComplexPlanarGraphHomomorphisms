module

public import SymPlGH.Paper.Section15PiecesChartRegularPairSigned

/-!
# The Koszul sign in the product of two pairs

The first pair passes the next first letter. Its total parity therefore
multiplies the parity of that letter. The first factors multiply in
reverse order and the second factors in forward order.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace ChartRegularPair

private theorem coeff {A B C D : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [Fintype D]
    (r : B ≃ A × A) (u : C ≃ B × A) (v : C ≃ A × B)
    (w : D ≃ B × B) (s : D ≃ C × A)
    (h3 : ∀ x, ((v x).1, r (v x).2) = ((r (u x).1).1, (r (u x).1).2, (u x).2))
    (h4 : ∀ x, ((w x).1, r (w x).2) = ((u (s x).1).1, (u (s x).1).2, (s x).2))
    (p : B → ZMod 2) (q : A → ZMod 2) (m : Matrix A B ℂ) (z a b : B) :
    ((m ⊗ₖ m).submatrix r w *
      (((superSwap p q).submatrix v u ⊗ₖ (1 : Matrix A A ℂ)).submatrix s s)) z (w.symm (a,b)) =
      (-1 : ℂ) ^ (p a * q (r b).1).val *
        m (r z).1 (r.symm ((r b).1, (r a).1)) * m (r z).2 (r.symm ((r a).2, (r b).2)) := by
  let y := v.symm ((r b).1, a)
  let t := s.symm (y, (r b).2)
  have hin : s (w.symm (a,b)) = (u.symm (a, (r b).1), (r b).2) := by
    have h := (h4 (w.symm (a,b))).symm
    rw [w.apply_symm_apply] at h
    simp only [Prod.ext_iff] at h
    apply Prod.ext
    · apply u.injective
      rw [u.apply_symm_apply]
      exact Prod.ext h.1 h.2.1
    · exact h.2.2
  have hmid : u y = (r.symm ((r b).1,(r a).1), (r a).2) := by
    have h := (h3 y).symm
    have hv : v y = ((r b).1, a) := v.apply_symm_apply _
    rw [hv] at h
    simp only [Prod.ext_iff] at h
    apply Prod.ext
    · apply r.injective
      rw [r.apply_symm_apply]
      exact Prod.ext h.1 h.2.1
    · exact h.2.2
  have ht : s t = (y,(r b).2) := s.apply_symm_apply _
  have hout : w t = (r.symm ((r b).1, (r a).1), r.symm ((r a).2, (r b).2)) := by
    have h := h4 t
    rw [ht] at h
    change ((w t).1, r (w t).2) = ((u y).1, (u y).2, (r b).2) at h
    rw [hmid] at h
    simp only [Prod.mk.injEq] at h
    apply Prod.ext h.1
    apply r.injective
    rw [r.apply_symm_apply]
    exact h.2
  rw [Matrix.mul_apply, Finset.sum_eq_single t]
  · simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hout, ht, hin,
      u.apply_symm_apply, superSwap, Matrix.of_apply, y, v.apply_symm_apply, and_self,
      ite_true, Matrix.one_apply_eq, mul_one]
    ring
  · intro x _ hx
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hin,
      u.apply_symm_apply, superSwap, Matrix.of_apply, Matrix.one_apply]
    split_ifs with h h' <;> simp
    exfalso
    apply hx
    apply s.injective
    rw [ht]
    apply Prod.ext _ h'
    apply v.injective
    change v (s x).1 = v y
    rw [show v y = ((r b).1, a) from v.apply_symm_apply _]
    exact Prod.ext h.2 h.1
  · simp

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

variable {M xfer roots conj keep positive d lxfer hpc hper R}
  {e : Fin k → ℂ} (ω : CutSignedCoords (CL e)) (B : LO)

local notation "s₂" => ω.split [B] [B]
local notation "u₃" => ω.split [B,B] [B]
local notation "v₃" => ω.split [B] [B,B]
local notation "w₄" => ω.split [B,B] [B,B]
local notation "s₄" => ω.split [B,B,B] [B]

/-- The two instances of associativity of the coordinate splitting needed
to identify the four legs. They are definitional for word coordinates. -/
structure Coherent : Prop where
  three : ∀ x : ω.S [B,B,B], ((v₃ x).1, s₂ (v₃ x).2) =
    ((s₂ (u₃ x).1).1, (s₂ (u₃ x).1).2, (u₃ x).2)
  four : ∀ x : ω.S [B,B,B,B], ((w₄ x).1, s₂ (w₄ x).2) =
    ((u₃ (s₄ x).1).1, (u₃ (s₄ x).1).2, (s₄ x).2)

/-- The coefficient with the Koszul sign from the first pair and the new first leg. -/
theorem product_apply (h : Coherent ω B) (m : Matrix (ω.S [B]) (ω.S [B,B]) ℂ) (z a b : ω.S [B,B]) :
    product ω B m z ((w₄).symm (a,b)) =
      (-1 : ℂ) ^ (ω.par [B,B] a * ω.par [B] (s₂ b).1).val *
        m (s₂ z).1 ((s₂).symm ((s₂ b).1, (s₂ a).1)) *
        m (s₂ z).2 ((s₂).symm ((s₂ a).2, (s₂ b).2)) :=
  coeff s₂ u₃ v₃ w₄ s₄ h.three h.four (ω.par [B,B]) (ω.par [B]) m z a b

/-- Swapping the two complete inputs with the total Koszul sign
gives the convention with the second factor super-opposite. -/
theorem product_op_apply (h : Coherent ω B) (m : Matrix (ω.S [B]) (ω.S [B,B]) ℂ)
    (z a b : ω.S [B,B]) :
    (product ω B m *
      (show Matrix (ω.S [B,B,B,B]) (ω.S [B,B,B,B]) ℂ from (superSwap (ω.par [B,B]) (ω.par [B,B])).submatrix w₄ w₄)) z ((w₄).symm (a,b)) =
      (-1 : ℂ) ^ (ω.par [B] (s₂ a).2 * ω.par [B,B] b).val *
        m (s₂ z).1 ((s₂).symm ((s₂ a).1, (s₂ b).1)) *
        m (s₂ z).2 ((s₂).symm ((s₂ b).2, (s₂ a).2)) := by
  erw [Matrix.mul_apply, Finset.sum_eq_single ((w₄).symm (b,a))]
  · rw [product_apply ω B h]
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, superSwap, Matrix.of_apply,
      and_self, ite_true]
    have hs : (-1 : ℂ) ^ (ω.par [B,B] b * ω.par [B] (s₂ a).1).val *
        (-1 : ℂ) ^ (ω.par [B,B] a * ω.par [B,B] b).val =
        (-1 : ℂ) ^ (ω.par [B] (s₂ a).2 * ω.par [B,B] b).val := by
      erw [← SignedFrobData.negOnePow_add, ω.par_split [B] [B] a]
      congr 2
      erw [add_mul, mul_comm (ω.par [B,B] b), ← add_assoc, ← two_mul,
        show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    erw [← hs]
    ring
  · intro t _ ht
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, superSwap, Matrix.of_apply]
    erw [ite_eq_right (fun h => ht ((w₄).eq_symm_apply.mpr (Prod.ext h.2 h.1))), mul_zero]
  · simp

private theorem tensor_apply {X Y P Q : Type} [Fintype X] [Fintype Y] [Fintype P] [Fintype Q]
    (u : P ≃ X × X) (v : Q ≃ Y × Y) (j : Matrix Y X ℂ) (a b : X → ℂ) :
    ((j ⊗ₖ j).submatrix v u *ᵥ fun t => a (u t).1 * b (u t).2) =
      fun t => (j *ᵥ a) (v t).1 * (j *ᵥ b) (v t).2 := by
  funext t
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [← Equiv.sum_comp u.symm]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

variable {ω B} {Z : LO}
    {p : Matrix (ω.S [Z]) (ω.S [Z,Z]) ℂ} {j : Matrix (ω.S [Z]) (ω.S [B,B]) ℂ}
    {m : Matrix (ω.S [B]) (ω.S [B,B]) ℂ}

/-- Applied to vectors, the joined product is the image of the
product on the separate signed legs. -/
theorem SignedLaw.mulVec (h : SignedLaw ω B Z p j m) (a b : ω.S [B,B] → ℂ) :
    (p *ᵥ fun s => (j *ᵥ a) (ω.split [Z] [Z] s).1 * (j *ᵥ b) (ω.split [Z] [Z] s).2) =
      j *ᵥ (product ω B m *ᵥ fun t => a (w₄ t).1 * b (w₄ t).2) := by
  erw [← tensor_apply (P := ω.S [B,B,B,B]) (Q := ω.S [Z,Z]) w₄ (ω.split [Z] [Z]) j a b, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact congrArg (fun X => X *ᵥ fun t => a (w₄ t).1 * b (w₄ t).2) h

end SymPlGH.Paper.Section15Steps.ChartRegularPair

