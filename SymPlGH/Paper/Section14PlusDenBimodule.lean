module

public import SymPlGH.Paper.Section14PlusPartialDenInterchange
public import SymPlGH.Paper.Section14PlusPartialSim
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimodule
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.TermRight
public import SymPlGH.Even.Direct.Route.RouteTypedImage

/-!
# Bimodule parts at the unit move past each other (proof of Lemma 14.36, with Lemma 14.43)

The summed term at the unit of a part is **right-linear** when it intertwines the right actions transported through the
passages of its words at their lifts (`DenRightLin`), and it **commutes with the left action** when it commutes with
every left multiplication on the register (`DenLeftComm`); these are the two halves of a bimodule map of Lemma 13.19.
By the interchange law of opened maps (Lemma 13.25), a right-linear first arm of a tensor product moves before a
second arm commuting with the left action (`partDen_tensor_comm_left_bimod`): carried past its words, the first arm
commutes with every right multiplication, so it is of left-multiplication type (`eq_leftType_of_comm_rightMul`), and
such an operator passes a map commuting with the left multiplications (`denFacK_comm_of_rightLin`).

* `denRightLin_comp`, `denRightLin_tensor`, `denRightLin_free`, `denRightLin_read`: right-linearity is kept by
  composites and tensor products (under the product law of the passages, Lemma 13.19) and holds for parts with no
  prescribed code and for readers that are right-linear;
* `denLeftComm_comp`, `denLeftComm_tensor`, `denLeftComm_id`, `denLeftComm_read`: the commutation with the left action
  is kept by composites and by tensor products whose second arm keeps the permutation of its words;
* `PTData.BimodLaws`: the product law of the passages, the readers right-linear and commuting with the left action,
  and the coupons with no prescribed code commuting with the left action (Lemma 13.19, Lemma 13.25).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators Kronecker

attribute [local instance] Classical.propDecidable

/-! ## Operators of left-multiplication type pass maps commuting with the left action -/

section Den

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {U V Y' V' : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y']
  [Fintype V'] [DecidableEq V']

/-- **A right-linear map carried past its words passes a map commuting with the left action** (the commutation of
`partDen_tensor_comm_left`). -/
theorem denFacK_comm_of_rightLin (A : RegAlgebra Λ 𝕜) (PU : RefPassage Λ U 𝕜) (PV : RefPassage Λ V 𝕜)
    {F : Matrix (Λ × V) (Λ × U) 𝕜} (hF : RightLin A PU PV F) {G : Matrix (Λ × V') (Λ × Y') 𝕜}
    (hG : ∀ x, (leftMulR A x ⊗ₖ (1 : Matrix V' V' 𝕜)) * G = G * (leftMulR A x ⊗ₖ (1 : Matrix Y' Y' 𝕜))) :
    denFacK (W := V') (PV.c * F * PU.cinv) * denFacM (Y := U) G =
      denFacM (Y := V) G * denFacK (W := Y') (PV.c * F * PU.cinv) := by
  set T := PV.c * F * PU.cinv with hTdef
  have hT : ∀ z, T * ((1 : Matrix U U 𝕜) ⊗ₖ rightMulR A z) = ((1 : Matrix V V 𝕜) ⊗ₖ rightMulR A z) * T := by
    intro z
    have h := hF z
    unfold passRightAct at h
    calc PV.c * F * PU.cinv * ((1 : Matrix U U 𝕜) ⊗ₖ rightMulR A z)
          = PV.c * (F * (PU.cinv * ((1 : Matrix U U 𝕜) ⊗ₖ rightMulR A z) * PU.c)) * PU.cinv := by
            simp only [Matrix.mul_assoc, PU.c_cinv, Matrix.mul_one]
      _ = PV.c * (PV.cinv * ((1 : Matrix V V 𝕜) ⊗ₖ rightMulR A z) * PV.c * F) * PU.cinv := by rw [h]
      _ = ((1 : Matrix V V 𝕜) ⊗ₖ rightMulR A z) * (PV.c * F * PU.cinv) := by
            simp only [← Matrix.mul_assoc, PV.c_cinv, Matrix.one_mul]
  have hTe := eq_leftType_of_comm_rightMul A hT
  refine denFacK_mul_denFacM_comm_of_sum T (fun t => Matrix.of fun v y => ∑ u, A.unit u * T (v, t) (y, u))
    (fun t => leftMulR A (Pi.single t 1)) ?_ G (fun t => hG _)
  ext ⟨v, a⟩ ⟨y, b⟩
  rw [hTe v a y b, Matrix.sum_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, leftMulR_single]

end Den

/-! ## Right-linearity and the left action at the unit -/

section Laws

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
  {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {H : Type} [Group H] (σ : Fin n → H)
  (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
  (B : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ}
  (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

local notation "𝐃" => partDen R laws dim σ P mat B Θ code hr
local notation "𝐀" => R.regAlgebra laws

/-- **The summed term at the unit of a part is right-linear** for the passages of its words at their lifts. -/
def DenRightLin (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (c : ℕ → Option (Fin d)) : Prop :=
  RightLin 𝐀 (wordPassageAt σ P u (leftLift σ u ρ)) (wordPassageAt σ P v (leftLift σ v ρ)) (𝐃 ρ e c)

variable {R} in
/-- **A matrix on the register and a word commutes with the left action**: with every left multiplication on the
register. -/
def DenLeftComm (laws : R.Laws) {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
    (M : Matrix (R.Reg × V) (R.Reg × Y) L.K) : Prop :=
  ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V V L.K)) * M =
    M * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K))

/-- The zero map commutes with the left action. -/
theorem denLeftComm_zero {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] :
    DenLeftComm laws (0 : Matrix (R.Reg × V) (R.Reg × Y) L.K) := by
  intro x
  rw [Matrix.mul_zero, Matrix.zero_mul]

/-- The identity commutes with the left action. -/
theorem denLeftComm_one {V : Type} [Fintype V] [DecidableEq V] :
    DenLeftComm laws (1 : Matrix (R.Reg × V) (R.Reg × V) L.K) := by
  intro x
  rw [Matrix.mul_one, Matrix.one_mul]

/-- Products of maps commuting with the left action commute with it. -/
theorem DenLeftComm.mul {V W Y : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype Y]
    [DecidableEq Y] {M : Matrix (R.Reg × V) (R.Reg × W) L.K} {N : Matrix (R.Reg × W) (R.Reg × Y) L.K}
    (hM : DenLeftComm laws M) (hN : DenLeftComm laws N) : DenLeftComm laws (M * N) := by
  intro x
  rw [← Matrix.mul_assoc, hM x, Matrix.mul_assoc, hN x, Matrix.mul_assoc]

variable (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1)

include complete

/-- **Right-linearity is kept by composites.** -/
theorem denRightLin_comp (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (c : ℕ → Option (Fin d)) (h0 : c 0 = none)
    (hf : DenRightLin R laws dim σ P mat B Θ code hr ρ f (cArmL f c))
    (hg : DenRightLin R laws dim σ P mat B Θ code hr ρ g (cArmR f c)) :
    DenRightLin R laws dim σ P mat B Θ code hr ρ (Expr.comp f g) c := by
  unfold DenRightLin
  rw [partDen_comp R laws dim σ P mat B Θ code hr complete ρ f g c h0]
  exact hg.mul hf

/-- **The commutation with the left action is kept by composites.** -/
theorem denLeftComm_comp (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (c : ℕ → Option (Fin d)) (h0 : c 0 = none) (hf : DenLeftComm laws (𝐃 ρ f (cArmL f c)))
    (hg : DenLeftComm laws (𝐃 ρ g (cArmR f c))) : DenLeftComm laws (𝐃 ρ (Expr.comp f g) c) := by
  rw [partDen_comp R laws dim σ P mat B Θ code hr complete ρ f g c h0]
  exact DenLeftComm.mul R laws hg hf

/-- **Right-linearity is kept by tensor products**, under the product law of the passages (Lemma 13.19). -/
theorem denRightLin_tensor (hP : ∀ l a, (P l a).PassLeft 𝐀) (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v)
    (g : Expr S u' v') (c : ℕ → Option (Fin d)) (h0 : c 0 = none)
    (hf : DenRightLin R laws dim σ P mat B Θ code hr (leftLift σ v' ρ) f (cArmL f c))
    (hg : DenRightLin R laws dim σ P mat B Θ code hr ρ g (cArmR f c)) :
    DenRightLin R laws dim σ P mat B Θ code hr ρ (Expr.tensor f g) c := by
  unfold DenRightLin
  rw [partDen_tensor R laws dim σ P mat B Θ code hr complete ρ f g c h0]
  have hPV' : (wordPassageAt σ P v' (leftLift σ v' ρ)).PassLeft 𝐀 := passLeft_wordPassageAt σ 𝐀 P hP v' _
  have h := rightLin_tensorConjAt 𝐀 (R.regAlgebra_assoc laws) (wordPassageAt σ P u (leftLift σ (u ++ u') ρ))
    (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ))) (wordPassageAt σ P u' (leftLift σ u' ρ))
    (wordPassageAt σ P v (leftLift σ v (leftLift σ v' ρ))) (wordPassageAt σ P v' (leftLift σ v' ρ)) hPV' _ _ hf hg
  refine RightLin.reindex (appendEquiv dim u u') (appendEquiv dim v v') (fun z => ?_) (fun z => ?_) h
  · exact passRightAct_reindex 𝐀 _ _ _
      (wordPassageAt_append_c σ P u u' _ _ (wordPerm_mul_leftLift_append σ u u' ρ).symm)
      (wordPassageAt_append_cinv σ P u u' _ _ (wordPerm_mul_leftLift_append σ u u' ρ).symm) z
  · rw [← leftLift_append]
    exact passRightAct_reindex 𝐀 _ _ _
      (wordPassageAt_append_c σ P v v' _ _ (wordPerm_mul_leftLift_append σ v v' ρ).symm)
      (wordPassageAt_append_cinv σ P v v' _ _ (wordPerm_mul_leftLift_append σ v v' ρ).symm) z

/-- **The commutation with the left action is kept by tensor products whose second arm keeps the permutation of its
words**, under the product law of the passages (Lemma 13.19): the left word passes forward and back at one lift. -/
theorem denLeftComm_tensor (hP : ∀ l a, (P l a).PassLeft 𝐀) (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v)
    (g : Expr S u' v') (c : ℕ → Option (Fin d)) (h0 : c 0 = none) (hperm : wordPerm σ u' = wordPerm σ v')
    (hf : DenLeftComm laws (𝐃 (leftLift σ v' ρ) f (cArmL f c)))
    (hg : DenLeftComm laws (𝐃 ρ g (cArmR f c))) : DenLeftComm laws (𝐃 ρ (Expr.tensor f g) c) := by
  have hl : leftLift σ u' ρ = leftLift σ v' ρ := by simp [leftLift, hperm]
  intro x
  rw [partDen_tensor R laws dim σ P mat B Θ code hr complete ρ f g c h0, leftLift_append, hl]
  have h := tensorConj_leftMul_comm 𝐀 (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)))
    (passLeft_wordPassageAt σ 𝐀 P hP u _) _ _ hf hg x
  rw [← kron_mul_submatrix, ← submatrix_mul_kron]
  exact congrArg (fun M => M.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv dim v v'))
    (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv dim u u'))) h

/-- **A part with no prescribed code is right-linear** (Lemma 13.25: completed coupons are right-linear). -/
theorem denRightLin_free (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) : DenRightLin R laws dim σ P mat B Θ code hr ρ e noCodes := by
  unfold DenRightLin
  rw [show (noCodes : ℕ → Option (Fin d)) = fun _ => none from rfl,
    partDen_free R laws dim σ P mat B Θ code hr complete readers_complete]
  exact rightLin_conjugate 𝐀 _ _ _

/-- **A reader with its slot prescribed is right-linear** when the readers are. -/
theorem denRightLin_read
    (hΘ : ∀ l a i, RightLin 𝐀 (wordPassageAt σ P [a] l) (wordPassageAt σ P [a] l) (Θ l a i))
    (ρ : H) (a : Fin n) (i : Fin (readers a)) (c : ℕ → Option (Fin d)) (h0 : c 0 = none)
    (h1 : c 1 = some (Expr.readerLetter hr i)) (hc : ∀ j, 1 < j → c j = none) :
    DenRightLin R laws dim σ P mat B Θ code hr ρ (Expr.read a) c := by
  unfold DenRightLin
  rw [partDen_read R laws dim σ P mat B Θ code hr complete ρ a i c h0 h1 hc]
  exact hΘ _ a i

/-- **A reader with its slot prescribed commutes with the left action** when the readers do. -/
theorem denLeftComm_read (hΘ : ∀ l a i, DenLeftComm laws (Θ l a i))
    (ρ : H) (a : Fin n) (i : Fin (readers a)) (c : ℕ → Option (Fin d)) (h0 : c 0 = none)
    (h1 : c 1 = some (Expr.readerLetter hr i)) (hc : ∀ j, 1 < j → c j = none) :
    DenLeftComm laws (𝐃 ρ (Expr.read a) c) := by
  rw [partDen_read R laws dim σ P mat B Θ code hr complete ρ a i c h0 h1 hc]
  exact hΘ _ a i

/-- An identity with no prescribed code commutes with the left action. -/
theorem denLeftComm_id (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H) (w : List (Fin n)) :
    DenLeftComm laws (𝐃 ρ (Expr.id (S := S) w) noCodes) := by
  rw [partDen_id_noCodes R laws dim σ P mat B Θ code hr complete readers_complete]
  exact denLeftComm_one R laws

/-- **(6b) for bimodule parts**: a right-linear first arm moves before a second arm commuting with the left action
and keeping the permutation of its words. -/
theorem partDen_tensor_comm_left_bimod (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H)
    {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (cf cg : ℕ → Option (Fin d))
    (hperm : wordPerm σ u' = wordPerm σ v')
    (hf : DenRightLin R laws dim σ P mat B Θ code hr (leftLift σ u' ρ) f (cutCodes (Expr.arity f) cf))
    (hg : DenLeftComm laws (𝐃 ρ g cg)) :
    𝐃 ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) cf cg) =
      𝐃 ρ (Expr.comp (Expr.tensor f (Expr.id u')) (Expr.tensor (Expr.id v) g))
        (nodeCodes (Expr.arity (Expr.tensor f (Expr.id (S := S) u'))) (nodeCodes (Expr.arity f) cf noCodes)
          (nodeCodes 1 noCodes cg)) :=
  partDen_tensor_comm_left R laws dim σ P mat B Θ code hr complete readers_complete ρ f g cf cg hperm
    (denFacK_comm_of_rightLin 𝐀 _ _ hf hg)

end Laws

/-! ## The bimodule laws of the data of the summed terms -/

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

attribute [local instance] PTData.grp

/-- **The bimodule laws of the data** (Lemma 13.19, Lemma 13.25): the passages satisfy the product law, the readers
are right-linear for the passage of their letter and commute with the left action, and the coupons with no prescribed
code commute with the left action (their values are natural for the passages at their lifts). -/
structure PTData.BimodLaws (Dt : PTData S d) : Prop where
  passLeft : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws)
  read_rightLin : ∀ l a i, RightLin (Dt.R.regAlgebra Dt.laws) (wordPassageAt Dt.σ Dt.P [a] l)
    (wordPassageAt Dt.σ Dt.P [a] l) (Dt.Θ l a i)
  read_leftComm : ∀ l a i, DenLeftComm Dt.laws (Dt.Θ l a i)
  coupon_leftComm : ∀ (ρ : Dt.H) (k : Fin S.coupons), DenLeftComm Dt.laws (Dt.den ρ (Expr.coupon k) noCodes)

end SymPlGH.Paper.Section14Record
