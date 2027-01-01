module

public import SymPlGH.Paper.Section13FamilyOfLabelWires
public import SymPlGH.Paper.Section13CarriedPassage

/-!
# Lemma 13.29(e) in full: closures at every label wire that the family passes

Lemma 13.29(e) carries Lemma 13.24 (closure and trace) to a family of label wires: for a label wire `Y` that the
wires of the family pass (a carrier `P : F.Carrier Y`, the passages satisfying the Yang–Baxter relation with the
passages of the family), each passage being a passage between label wires (`IsLabelPassage`), the closure of a map
of `N ⊗ Y` that commutes with both actions of `N` is the multiplication by a central element of `N`, with the trace
formula and the positivity.

* `blocks_adjoint_of_isLabelPassage`: the inverse of a passage between label wires has a magic array of entries
  (Lemma 13.4, for the inverse passage of `Y` through the wire).
* `famCup_carrier`: the passage of the list wire through `Y`, restricted to `N`, carries the cup of `Y` across.
* `e_closure_printed`: **Lemma 13.29(e)** at every such wire `Y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.StepsFamilyClosure

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Opened SymPlGH.Paper.CarriedPassage
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsSingleParts
open scoped Matrix Kronecker ComplexOrder

section Adjoint

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The entries of a conjugated passage are the conjugated entries; magic arrays are kept. -/
theorem blocks_map_star_printed {c : Matrix (B × A) (A × B) ℂ} (hc : CheckerboardBlockProjections c) :
    CheckerboardBlockProjections (c.map star) := by
  have hb : ∀ a x, passageBlock (c.map star) a x = (passageBlock c a x).map star := fun _ _ => rfl
  have hm : ∀ M N : Matrix B B ℂ, M.map star * N.map star = (M * N).map star := by
    intro M N; ext i j; simp [Matrix.mul_apply]
  refine ⟨fun a x => ?_, fun a x z => ?_, fun x a c' => ?_, fun a => ?_, fun x => ?_⟩
  · rw [hb]
    have ht : (passageBlock c a x).map star = (passageBlock c a x)ᵀ := by
      ext i j
      have e := congrFun (congrFun (hc.hermitian a x).eq j) i
      simpa [Matrix.conjTranspose_apply] using e
    rw [ht]
    exact (hc.hermitian a x).transpose
  · rw [hb, hb, hm, hc.rowProduct a x z]
    split_ifs
    · rfl
    · ext; simp
  · rw [hb, hb, hm, hc.columnProduct x a c']
    split_ifs
    · rfl
    · ext; simp
  · simp only [hb]
    ext i j
    have e := congrFun (congrFun (hc.rowSum a) i) j
    simp only [Matrix.sum_apply, Matrix.map_apply] at e ⊢
    rw [← star_sum, e]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · simp only [hb]
    ext i j
    have e := congrFun (congrFun (hc.columnSum x) i) j
    simp only [Matrix.sum_apply, Matrix.map_apply] at e ⊢
    rw [← star_sum, e]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- **The inverse of a passage between label wires has a magic array of entries** (Lemma 13.4 for the inverse
passage): `Cᴴ` is the conjugate of the passage read with the other wire moving, whose entries are projections by
the copying tensor of the wire passed. -/
theorem blocks_adjoint_of_isLabelPassage {C : Matrix (B × A) (A × B) ℂ} (hC : IsLabelPassage C) :
    CheckerboardBlockProjections Cᴴ := by
  have hs : CheckerboardBlockProjections (secondProbeExchange C) := by
    have u := reindexPassage_unitary (Equiv.prodComm A B) (Equiv.prodComm B A) C hC.iso hC.coiso
    refine checkerboardBlockProjections_of_copyNatural _ u.1 u.2 hC.copySecond fun a => ?_
    ext y y'
    simp only [Matrix.sum_apply, passageBlock, secondProbeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Matrix.one_apply]
    exact hC.units.second a y y'
  have reflect := probeExchange_reflection C hC.iso hC.coiso hC.copyFirst hC.copySecond
  have he : Cᴴ = (secondProbeExchange C).map star := by
    ext ⟨y, o⟩ ⟨i, y'⟩
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, secondProbeExchange, Matrix.submatrix_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact congrArg star (reflect (i, y') (y, o))
  rw [he]
  exact blocks_map_star_printed hs

end Adjoint

section Family

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **The passage of the list wire through a label wire `Y` of the family carries its cup across**: when each wire
of the family passes `Y` by a passage between label wires, the inverse of the cable of the passages of the slots
through `Y` is magic, and the regular projection commutes with its blocks. -/
theorem famCup_carrier {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (hP : ∀ s, IsLabelPassage (P.pass s)) : CupN (famAlg R) (F.compPass P sort R.ι) := by
  set c := F.framePassage P sort with hc
  have magic : CheckerboardBlockProjections cᴴ :=
    cablePass_adj_magic _ fun i => blocks_adjoint_of_isLabelPassage (hP (sort i))
  set p := R.ι * R.ιᴴ with hp
  have hpH : pᴴ = p := by rw [hp, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h0 : (p ⊗ₖ (1 : Matrix (Y) (Y) ℂ)) * cᴴ = cᴴ * ((1 : Matrix (Y) (Y) ℂ) ⊗ₖ p) := by
    have h := congrArg Matrix.conjTranspose (R.comm P)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at h
    rw [← hpH]
    exact h
  have comm : ∀ a b, p * passageBlock cᴴ a b = passageBlock cᴴ a b * p := by
    intro a b
    ext i j
    have e := congrFun (congrFun h0 (i, a)) (b, j)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    simp only [passageBlock, Matrix.mul_apply]
    exact e
  have cinv : ∀ (u : Fin k) (a y : Y) (h : Fin k), (F.compPass P sort R.ι)ᴴ (u, a) (y, h) =
      (R.ιᴴ * passageBlock cᴴ a y * R.ι) u h := by
    intro u a y h
    simp only [CodeFamily.compPass, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_apply,
      Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, passageBlock, ← hc]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have pι : p * R.ι = R.ι := by rw [hp, Matrix.mul_assoc, R.iso, Matrix.mul_one]
  have prod2 : ∀ (a b a' b' : Y) (u v : Fin k), ∑ h, (R.ιᴴ * passageBlock cᴴ a b * R.ι) u h *
      (R.ιᴴ * passageBlock cᴴ a' b' * R.ι) h v =
        (R.ιᴴ * (passageBlock cᴴ a b * passageBlock cᴴ a' b') * R.ι) u v := by
    intro a b a' b' u v
    rw [← Matrix.mul_apply]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R.ι R.ιᴴ, ← hp, ← Matrix.mul_assoc p, comm a' b',
      Matrix.mul_assoc (passageBlock cᴴ a' b') p R.ι, pι]
  refine ⟨fun u b y₁ y₂ => ?_, fun u b y₁ y₂ => ?_⟩
  · simp only [cinv, prod2, magic.columnProduct]
    by_cases h : y₁ = y₂
    · subst h
      simp only [ite_true]
      rw [← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum, magic.rowSum, Matrix.mul_one, R.iso]
      rfl
    · simp [h]
  · simp only [cinv, prod2, magic.rowProduct]
    by_cases h : y₁ = y₂
    · subst h
      simp only [ite_true]
      rw [← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum, magic.columnSum, Matrix.mul_one, R.iso]
      rfl
    · simp [h]


/-- **Lemma 13.29(e) (closures), at every label wire that the family passes.** Let `Y` be a label wire that the
wires of the family pass (`P : F.Carrier Y`: unitary passages with magic arrays, satisfying the Yang–Baxter
relation with the passages of the family), each passage being a passage between label wires. For a map `T` of
`N ⊗ Y` that commutes with both actions of the algebra of numberings `N` of the family, the closure `cl(T)` is
the multiplication by the central element `z = cl(T) 1_N`, `tr(T lm_k) = tr_N(lm_{k z})` for every central `k`,
and if `T` is positive semidefinite and `k` a central projection, this trace is a nonnegative real that vanishes
only if `T lm_k = 0`. -/
theorem e_closure_printed {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (hP : ∀ s, IsLabelPassage (P.pass s)) (T : Matrix (Fin k × Y) (Fin k × Y) ℂ)
    (hT : (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) T) :
    (famAlg R).IsCentralNum (closedN T *ᵥ (famAlg R).u) ∧
      closedN T = leftMulM (famAlg R).m (closedN T *ᵥ (famAlg R).u) * (famAlg R).O ∧
      (∀ k', (famAlg R).IsCentralNum k' →
        (T * (famAlg R).lact k').trace =
          (leftMulM (famAlg R).m ((famAlg R).mul k' (closedN T *ᵥ (famAlg R).u)) * (famAlg R).O).trace) ∧
      (T.PosSemidef → ∀ k', IsCentralProjN (famAlg R) k' →
        0 ≤ (leftMulM (famAlg R).m ((famAlg R).mul k' (closedN T *ᵥ (famAlg R).u)) * (famAlg R).O).trace ∧
        ((leftMulM (famAlg R).m ((famAlg R).mul k' (closedN T *ᵥ (famAlg R).u)) * (famAlg R).O).trace = 0 →
          T * (famAlg R).lact k' = 0)) := by
  have pvIn : ∀ y' y w, (famAlg R).InNum w →
      (famAlg R).InNum (listPv (F.compPass P sort R.ι) y' y w) :=
    fun _ _ _ _ => by simp [NumAlg.InNum, famAlg]
  obtain ⟨h1, h2, h3⟩ := closureN (famAlg R) _ (famCup_carrier R P hP) pvIn T hT
  exact ⟨h1, h2, h3, fun hpos k' hk =>
    closureN_nonneg (famAlg R) _ (famCup_carrier R P hP) pvIn T hT hpos k' hk⟩

end Family

end SymPlGH.Paper.StepsFamilyClosure
