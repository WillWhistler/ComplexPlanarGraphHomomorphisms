module

public import SymPlGH.Evaluation.Odd.Record.WordMulAppend
public import SymPlGH.Evaluation.Odd.Record.ElemChain
public import SymPlGH.Evaluation.Odd.Record.RightLinVectors

/-!
# States carried past letter algebras, and the involution of the cabled symmetry at the component

Lemma 15.17 (the neutral maps pass the physical letters; the symmetry by cabling), Lemma 15.17
(`e` passes the ranges of the letter algebras), Lemma 15.16 (the faithful fibre `ω`),
Lemma 15.24.

* `mlc_state`: **a state of `H_U` passing `H_a` on the passed side is carried unchanged**:
  `mlc_a (y ⊗ P_a) = P_a ⊗ y`, for instance for a neutral `y` (`passLetter_state_neutral`).
* `moveBlock0_states`, `mlc_states`: `moveBlock0 ν μ (y ⊗ x) = x ⊗ y` for such a state `y` of `H_μ` and an open-end
  element `x` of `ν` (`IsOE`), and `mlc_b (y ⊗ g) = g ⊗ y` for such a state `y` of `H_ν` and an open-end element `g`
  of `b`.
* `comp_comm_isOE`, `tensJ_ocut_right_isOE`: **the component `e` passes an open-end element** (its value is in the
  range of the neutral projection, which `e` passes), so `g ⊗ e y = e (g ⊗ y)`.
* `symm0_invol_cut`, `moveBlock0_mlc_cut`: **the cabled symmetry is involutive at the component `e`** (`ω` is faithful
  and sends the symmetry to the graded flip).
* `moveBlock0_cross_cut`: `moveBlock0 ν [b] (g ⊗ e s₀) = e s₀ ⊗ g` for an open-end element `g` of `b` and a neutral
  state `s₀` of `H_ν`, by the involution at `e`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (WordSiteIdx siteSwap siteParity sgn)
open RecordDatum
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The cut passes the second factor of a tensor product** when the central element passes the word passage of
the first source and commutes with the value of the first factor: `f ⊗ z f' = z (f ⊗ f')`. -/
theorem otensor_ocut_right_of {u v u' v' : List (Fin R.letters)} {z : R.Reg → L.K} (hzc : R.IsCentral z)
    (hz : Passes (R.leftMul z) (wordPassage (R.refPassage laws) u)) (f : R.OMap u v) (f' : R.OMap u' v')
    (hfz : (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
        atUnit (R.regAlgebra laws) f = atUnit (R.regAlgebra laws) f *
          (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) :
    otensor laws f (ocut R z f') = ocut R z (otensor laws f f') := by
  rw [otensor, otensor, tensorNode, tensorNode, R.leftExtend_submatrix laws, R.leftExtend_submatrix laws,
    ocut_leftExtend laws hzc]
  congr 1
  have hcinv := passes_cinv hz
  rw [tensorConj_eq, tensorConj_eq, atUnit_ocut, ← onSecond_mul, onSecond_kron_eq_kronFirst,
    ← Matrix.mul_assoc (onFirst _ _) (kronFirst _ _), onFirst_mul_kronFirst,
    Matrix.mul_assoc (atUnit _ f), ← hcinv, ← Matrix.mul_assoc (atUnit _ f), ← hfz,
    Matrix.mul_assoc (R.leftMul z ⊗ₖ _), onFirst_leftMul, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]
  exact kron_one_mul_submatrix z _ _ _

end RecordDatum

section Sites

variable {S : Overlap.SiteAlphabet}

/-- **The graded flip is an involution**: `flip_{c a} flip_{a c} = 1`. -/
theorem siteSwap_mul_siteSwap (a c : Fin S.types) :
    siteSwap (𝕜 := ℂ) (S := S) c a * siteSwap (𝕜 := ℂ) (S := S) a c = 1 := by
  ext ⟨y₁, y₂, ⟨⟩⟩ ⟨x₁, x₂, ⟨⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x₂]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single x₁]
    · simp only [siteSwap, Matrix.of_apply, Fintype.univ_unit, Finset.sum_singleton, and_self, ite_true]
      by_cases h : y₁ = x₁ ∧ y₂ = x₂
      · obtain ⟨rfl, rfl⟩ := h
        simp only [and_self, ite_true, Matrix.one_apply_eq]
        rw [mul_comm (siteParity S y₂) (siteParity S y₁), sgn_sq_eq_one]
      · have hne : ((y₁, y₂, ()) : WordSiteIdx S [a, c]) ≠ (x₁, x₂, ()) := by
          intro e; apply h; simp only [Prod.mk.injEq] at e; exact ⟨e.1, e.2.1⟩
        rw [Matrix.one_apply_ne hne]
        by_cases h1 : y₁ = x₁ <;> by_cases h2 : y₂ = x₂ <;> simp_all
    · intro z _ hz
      simp [siteSwap, hz]
    · simp
  · intro z _ hz
    rw [Finset.sum_eq_zero]
    intro w _
    simp [siteSwap, hz]
  · simp

end Sites

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The clean move of `H_a` past `U` is the passage of `H_U` past the letter algebra of `a`, on the neutral range. -/
theorem mlc_eq_passLetter (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (V.mlc a U) (ocomp laws (passLetter laws V.pass a U)
      (ocast R rfl (by simp [jflat]) (projWord laws V.proj (U ++ [a])) :
        R.OMap (R.jflat V.base (U ++ [a])) (R.jflat V.base U ++ [V.base a, R.dual (V.base a)]))) := by
  have hT := obimod_passTwo V.pass V.obimod_pass (V.base a) U
  have hg : HEq (otensor laws (passTwo laws V.pass (V.base a) U) (oid laws (R.jflat V.base [])))
      (passLetter laws V.pass a U) :=
    ((heq_of_eq (otensor_oid_nil laws _ hT.1)).trans (heq_ocast _ _ _)).trans (V.passLetter_heq a U).symm
  refine (V.heq_mlc a U).trans ((V.moveLeft0_val a U []).trans ?_)
  exact heq_ocomp (by wsimp) (by wsimp) (by wsimp) hg ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)

/-- **A neutral state of `H_U` passes the letter algebra of `a`** (Lemma 15.17: every neutral map passes every
physical letter): `passLetter_a (y ⊗ Q_a) = Q_a ⊗ y`. -/
theorem passLetter_state_neutral (a : Fin V.pieces) {U : List (Fin V.pieces)}
    {y : R.OMap (R.jflat V.base []) (R.jflat V.base U)} (hy : y ∈ V.neutral [] U) :
    HEq (ocomp laws (passLetter laws V.pass a U) (otensor laws y (V.proj a))) (otensor laws (V.proj a) y) := by
  have hyb := V.obimod_neutral hy
  have hWv := obimod_passWord laws V.pass V.obimod_pass (R.dual (V.base a)) U
  have hQ := V.obimod_proj a
  have pws : ∀ b : Fin R.letters, ocomp laws (passWord laws V.pass b U) (otensor laws y (oid laws [b])) =
      otensor laws (oid laws [b]) y := fun b => (V.pass_natural (U := []) y b hy).trans (ocomp_oid_right laws _)
  -- the state passes the letter and then its dual
  have s1 : ocomp laws (otensor laws (passWord laws V.pass (V.base a) U) (oid laws [R.dual (V.base a)]))
      (otensor laws (otensor laws y (oid laws [V.base a])) (oid laws [R.dual (V.base a)])) =
      otensor laws (otensor laws (oid laws [V.base a]) y) (oid laws [R.dual (V.base a)]) := by
    rw [← otensor_ocomp_oid (passWord laws V.pass (V.base a) U) (otensor laws y (oid laws [V.base a]))
      (obimod_otensor hyb (obimod_oid laws _)), pws]
    rfl
  have s2 : ocomp laws (otensor laws (oid laws [V.base a]) (passWord laws V.pass (R.dual (V.base a)) U))
      (otensor laws (oid laws [V.base a]) (otensor laws y (oid laws [R.dual (V.base a)]))) =
      otensor laws (oid laws [V.base a]) (otensor laws (oid laws [R.dual (V.base a)]) y) := by
    rw [← oid_otensor_ocomp _ _ hWv, pws]
    rfl
  have k1 : HEq (ocomp laws (passLetter laws V.pass a U) (otensor laws y (oid laws [V.base a, R.dual (V.base a)])))
      (otensor laws (oid laws [V.base a, R.dual (V.base a)]) y) := by
    unfold passLetter
    have kB : HEq (ocomp laws (ocast R rfl (List.append_assoc [V.base a] (R.jflat V.base U) [R.dual (V.base a)])
          (otensor laws (passWord laws V.pass (V.base a) U) (oid laws [R.dual (V.base a)])))
          (ocast R (u' := (R.jflat V.base [] ++ [V.base a]) ++ [R.dual (V.base a)]) (by simp [jflat]) (by simp [jflat])
            (otensor laws y (oid laws [V.base a, R.dual (V.base a)]))))
        (otensor laws (oid laws [V.base a]) (otensor laws y (oid laws [R.dual (V.base a)]))) := by
      refine (heq_ocomp rfl (by simp [jflat]) (by simp [jflat]) (heq_ocast _ _ _) ((heq_ocast _ _ _).trans ?_)).trans
        ((heq_of_eq s1).trans (heq_otensor_assoc _ _ _))
      refine HEq.trans ?_ (heq_otensor_assoc _ _ _).symm
      exact heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl
        (heq_of_eq (otensor_oid_oid laws [V.base a] [R.dual (V.base a)])).symm
    refine (heq_ocomp (by simp [jflat]) (by simp [jflat]) (by simp [jflat]) (heq_ocast _ _ _)
      (heq_ocast (R := R) (u' := (R.jflat V.base [] ++ [V.base a]) ++ [R.dual (V.base a)]) (by simp [jflat]) (by simp [jflat])
        _).symm).trans ?_
    rw [← ocomp_assoc]
    refine (heq_ocomp (by simp [jflat]) (by simp [jflat]) rfl HEq.rfl kB).trans ((heq_of_eq s2).trans ?_)
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    exact heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl
      (heq_of_eq (otensor_oid_oid laws [V.base a] [R.dual (V.base a)])) HEq.rfl
  -- the projection of the letter algebra comes first
  have e1 : otensor laws y (V.proj a) =
      ocomp laws (otensor laws y (oid laws [V.base a, R.dual (V.base a)]))
        (otensor laws (oid laws (R.jflat V.base [])) (V.proj a) :
          R.OMap (R.jflat V.base [] ++ [V.base a, R.dual (V.base a)])
            (R.jflat V.base [] ++ [V.base a, R.dual (V.base a)])) := by
    rw [otensor_ocomp laws _ _ _ _ (olin_oid _) (leftComm_oid laws _), ocomp_oid_right, ocomp_oid_left laws _ hQ.1]
  have e2 : HEq (ocomp laws (otensor laws (oid laws [V.base a, R.dual (V.base a)]) y)
      (otensor laws (oid laws (R.jflat V.base [])) (V.proj a) :
        R.OMap (R.jflat V.base [] ++ [V.base a, R.dual (V.base a)])
          (R.jflat V.base [] ++ [V.base a, R.dual (V.base a)]))) (otensor laws (V.proj a) y) := by
    have e3 : ocomp laws (otensor laws (oid laws [V.base a, R.dual (V.base a)]) y)
        (otensor laws (V.proj a) (oid laws (R.jflat V.base []))) = otensor laws (V.proj a) y := by
      rw [otensor_ocomp laws _ _ _ _ hQ.2.2 hyb.2.1, ocomp_oid_left laws _ hQ.1, ocomp_oid_right]
    refine HEq.trans ?_ (heq_of_eq e3)
    refine heq_ocomp (by simp [jflat]) (by simp [jflat]) rfl HEq.rfl ?_
    show HEq (otensor laws (oid laws ([] : List (Fin R.letters))) (V.proj a))
      (otensor laws (V.proj a) (oid laws ([] : List (Fin R.letters))))
    rw [oid_nil_otensor laws _ hQ.1, otensor_oid_nil laws _ hQ.1]
    exact (heq_ocast _ _ _).symm
  rw [e1, ocomp_assoc]
  exact (heq_ocomp rfl (by simp [jflat]) rfl k1 HEq.rfl).trans e2

/-- **A state carried past `H_a` on the passed side is unchanged**: if the state `y` of `H_U` passes the letter
algebra of `a`, then `mlc_a (y ⊗ P_a) = P_a ⊗ y`. -/
theorem mlc_state (a : Fin V.pieces) (U : List (Fin V.pieces)) {y : R.OMap (R.jflat V.base []) (R.jflat V.base U)}
    (hyb : R.OBimod laws y) (hPy : ocomp laws (projWord laws V.proj U) y = y)
    (hnat : HEq (ocomp laws (passLetter laws V.pass a U) (otensor laws y (V.proj a))) (otensor laws (V.proj a) y)) :
    ocomp laws (V.mlc a U) (V.tensJ (X := [] ++ [a]) (Y := U ++ [a]) rfl rfl y (projWord laws V.proj [a])) =
      V.tensJ (X := [a] ++ []) (Y := a :: U) rfl rfl (projWord laws V.proj [a]) y := by
  have s2 : ocomp laws (projWord laws V.proj (U ++ [a]))
      (V.tensJ (X := [] ++ [a]) (Y := U ++ [a]) rfl rfl y (projWord laws V.proj [a])) =
      V.tensJ (X := [] ++ [a]) (Y := U ++ [a]) rfl rfl y (projWord laws V.proj [a]) := by
    rw [← V.tensJ_proj (U := U) (U' := [a]) rfl, ← V.tensJ_comp rfl rfl rfl hyb.2.2 (V.obimod_projWord0 [a]).2.1, hPy,
      V.projWord_idem']
  apply eq_of_heq
  refine (heq_ocomp rfl rfl (by simp [jflat]) (V.mlc_eq_passLetter a U) HEq.rfl).trans ?_
  rw [← ocomp_assoc]
  have k : HEq (ocomp laws (ocast R rfl (by simp [jflat]) (projWord laws V.proj (U ++ [a])) :
        R.OMap (R.jflat V.base (U ++ [a])) (R.jflat V.base U ++ [V.base a, R.dual (V.base a)]))
        (V.tensJ (X := [] ++ [a]) (Y := U ++ [a]) rfl rfl y (projWord laws V.proj [a])))
      (otensor laws y (V.proj a)) := by
    refine (heq_ocomp rfl rfl (by simp [jflat]) (heq_ocast _ _ _) HEq.rfl).trans ?_
    rw [s2]
    refine (V.heq_tensJ _ _ _ _).trans ?_
    rw [V.projWord_single a]
    exact HEq.rfl
  refine (heq_ocomp (by simp [jflat]) rfl rfl HEq.rfl k).trans (hnat.trans ?_)
  refine HEq.symm ((V.heq_tensJ _ _ _ _).trans ?_)
  rw [V.projWord_single a]
  exact HEq.rfl

/-- Moving the empty block is the transported word projection. -/
theorem moveBlock0_nil (μ : List (Fin V.pieces)) :
    V.moveBlock0 [] μ = ocast R (congrArg (R.jflat V.base) (List.append_nil μ).symm) rfl (projWord laws V.proj μ) :=
  rfl

/-- **A state of `H_μ` passing the letter algebras of `ν` is carried unchanged by the block move**:
`moveBlock0 ν μ (y ⊗ P_ν) = P_ν ⊗ y`. -/
theorem moveBlock0_state (μ : List (Fin V.pieces)) {y : R.OMap (R.jflat V.base []) (R.jflat V.base μ)}
    (hyb : R.OBimod laws y) (hPy : ocomp laws (projWord laws V.proj μ) y = y)
    (hnat : ∀ a : Fin V.pieces,
      HEq (ocomp laws (passLetter laws V.pass a μ) (otensor laws y (V.proj a))) (otensor laws (V.proj a) y)) :
    ∀ ν : List (Fin V.pieces),
    ocomp laws (V.moveBlock0 ν μ) (V.tensJ (X := ν) (Y := μ ++ ν) rfl rfl y (projWord laws V.proj ν)) =
      V.tensJ (X := ν) (Y := ν ++ μ) (List.append_nil ν) rfl (projWord laws V.proj ν) y
  | [] => by
    apply eq_of_heq
    have hy0 : HEq (V.tensJ (X := []) (Y := μ ++ []) rfl rfl y (projWord laws V.proj [])) y := by
      refine (V.heq_tensJ _ _ _ _).trans ?_
      show HEq (otensor laws y (oid laws ([] : List (Fin R.letters)))) y
      rw [otensor_oid_nil laws _ hyb.1]
      exact heq_ocast _ _ _
    have hy1 : HEq (V.tensJ (X := []) (Y := [] ++ μ) (List.append_nil []) rfl (projWord laws V.proj []) y) y := by
      refine (V.heq_tensJ _ _ _ _).trans ?_
      show HEq (otensor laws (oid laws ([] : List (Fin R.letters))) y) y
      rw [oid_nil_otensor laws _ hyb.1]
    rw [V.moveBlock0_nil μ]
    refine HEq.trans ?_ hy1.symm
    refine (heq_ocomp rfl (by simp) rfl (heq_ocast _ _ _) hy0).trans ?_
    rw [hPy]
  | a :: ν => by
    have ih := moveBlock0_state μ hyb hPy hnat ν
    have hm := V.mlc_state a μ hyb hPy (hnat a)
    have hMB := V.obimod_neutral (V.moveBlock0_mem ν μ)
    -- the state with the projection of `a ν`, regrouped
    have e1 : V.tensJ (X := a :: ν) (Y := μ ++ a :: ν) rfl rfl y (projWord laws V.proj (a :: ν)) =
        V.tensJ (X := a :: ν) (Y := μ ++ a :: ν) (by simp) (by simp)
          (V.tensJ (X := [] ++ [a]) (Y := μ ++ [a]) rfl rfl y (projWord laws V.proj [a])) (projWord laws V.proj ν) := by
      apply eq_of_heq
      refine (V.heq_tensJ _ _ _ _).trans ?_
      refine HEq.trans ?_ (V.heq_tensJ_tensJ' _ _ _ _ _ _ _).symm
      exact heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl (V.heq_projWord_append [a] ν)
    have e2 : V.tensJ (X := a :: ν) (Y := [a] ++ (μ ++ ν)) (by simp) (by simp)
          (V.tensJ (X := [a] ++ []) (Y := a :: μ) rfl rfl (projWord laws V.proj [a]) y) (projWord laws V.proj ν) =
        V.tensJ (X := a :: ν) (Y := [a] ++ (μ ++ ν)) rfl rfl (projWord laws V.proj [a])
          (V.tensJ (X := ν) (Y := μ ++ ν) rfl rfl y (projWord laws V.proj ν)) := by
      apply eq_of_heq
      refine (V.heq_tensJ_tensJ' _ _ _ _ _ _ _).trans (V.heq_tensJ_tensJ _ _ _ _ _ _ _).symm
    have e3 : V.tensJ (X := a :: ν) (Y := a :: (ν ++ μ)) rfl rfl (projWord laws V.proj [a])
          (V.tensJ (X := ν) (Y := ν ++ μ) (List.append_nil ν) rfl (projWord laws V.proj ν) y) =
        V.tensJ (X := a :: ν) (Y := (a :: ν) ++ μ) (List.append_nil (a :: ν)) rfl (projWord laws V.proj (a :: ν)) y := by
      apply eq_of_heq
      refine (V.heq_tensJ_tensJ _ _ _ _ _ _ _).trans ?_
      refine HEq.trans ?_ (V.heq_tensJ _ _ _ _).symm
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      exact heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl (V.heq_projWord_append [a] ν).symm HEq.rfl
    rw [V.moveBlock0_cons a ν μ, ← ocomp_assoc, e1,
      ← V.tensJ_comp (by simp) (by simp) (by simp) (V.obimod_tensJ _ _ hyb (V.obimod_projWord0 [a])).2.2
        (V.obimod_projWord0 ν).2.1,
      hm, V.projWord_idem', e2,
      ← V.tensJ_comp rfl rfl rfl (V.obimod_projWord0 [a]).2.2 hMB.2.1, V.projWord_idem', ih, e3]

/-- **The block move carries a passing state of `H_μ` past an open-end element of `ν`**:
`moveBlock0 ν μ (y ⊗ x) = x ⊗ y` for a state `y` of `H_μ` passing the letter algebras of `ν`. -/
theorem moveBlock0_states (ν μ : List (Fin V.pieces)) {y : R.OMap (R.jflat V.base []) (R.jflat V.base μ)}
    (hyb : R.OBimod laws y) (hPy : ocomp laws (projWord laws V.proj μ) y = y)
    (hnat : ∀ a : Fin V.pieces,
      HEq (ocomp laws (passLetter laws V.pass a μ) (otensor laws y (V.proj a))) (otensor laws (V.proj a) y))
    {x : R.OMap (R.jflat V.base []) (R.jflat V.base ν)} (hx : V.IsOE ν x) :
    ocomp laws (V.moveBlock0 ν μ) (V.tensJ (X := [] ++ []) (Y := μ ++ ν) rfl rfl y x) =
      V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl x y := by
  replace hx : R.LeftLinear x ∧ R.OLin laws x ∧ ocomp laws (projWord laws V.proj ν) x = x := hx
  have hP := V.obimod_projWord0 ν
  have k1 : V.tensJ (X := [] ++ []) (Y := μ ++ ν) rfl rfl y x =
      ocomp laws (V.tensJ (X := ν) (Y := μ ++ ν) rfl rfl y (projWord laws V.proj ν)) x := by
    apply eq_of_heq
    have e : ocomp laws (otensor laws y (projWord laws V.proj ν)) (otensor laws (oid laws (R.jflat V.base [])) x) =
        otensor laws y x := by
      rw [otensor_ocomp laws _ _ _ _ (olin_oid _) hP.2.1, ocomp_oid_right, hx.2.2]
    refine (V.heq_tensJ _ _ _ _).trans ((heq_of_eq e).symm.trans ?_)
    have h1 : HEq (otensor laws y (projWord laws V.proj ν))
        (V.tensJ (X := ν) (Y := μ ++ ν) rfl rfl y (projWord laws V.proj ν)) := (V.heq_tensJ _ _ _ _).symm
    have h2 : HEq (otensor laws (oid laws (R.jflat V.base [])) x) x := by
      show HEq (otensor laws (oid laws ([] : List (Fin R.letters))) x) x
      rw [oid_nil_otensor laws _ hx.1]
    exact heq_ocomp (by wsimp) (by wsimp) (by wsimp) h1 h2
  have k2 : ocomp laws (V.tensJ (X := ν) (Y := ν ++ μ) (List.append_nil ν) rfl (projWord laws V.proj ν) y) x =
      V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl x y := by
    apply eq_of_heq
    have e : ocomp laws (otensor laws (projWord laws V.proj ν) y) (otensor laws x (oid laws (R.jflat V.base []))) =
        otensor laws x y := by
      rw [otensor_ocomp laws _ _ _ _ hx.2.1 hyb.2.1, ocomp_oid_right, hx.2.2]
    refine HEq.trans ?_ ((heq_of_eq e).trans (V.heq_tensJ _ _ _ _).symm)
    have h1 : HEq (V.tensJ (X := ν) (Y := ν ++ μ) (List.append_nil ν) rfl (projWord laws V.proj ν) y)
        (otensor laws (projWord laws V.proj ν) y) := V.heq_tensJ _ _ _ _
    have h2 : HEq x (otensor laws x (oid laws (R.jflat V.base []))) := by
      show HEq x (otensor laws x (oid laws ([] : List (Fin R.letters))))
      rw [otensor_oid_nil laws _ hx.1]
      exact (heq_ocast _ _ _).symm
    exact heq_ocomp (by wsimp) (by wsimp) (by wsimp) h1 h2
  rw [k1, ocomp_assoc, V.moveBlock0_state μ hyb hPy hnat ν, k2]

/-! ### The involution of the cabled symmetry at the component -/

/-- **The cabled symmetry is involutive at the component `e`** (Lemma 15.16: `ω` is faithful and sends the
symmetry of live pieces to the graded flip, an involution; on a word with a dead piece both sides are zero):
`e (symm0_{c a} symm0_{a c}) = e P_{a c}`. -/
theorem symm0_invol_cut (a c : Fin V.pieces) :
    ocut R V.comp (ocomp laws (V.symm0 c a) (V.symm0 a c)) = ocut R V.comp (projWord laws V.proj [a, c]) := by
  have h : (NMor.symm V c a).comp (NMor.symm V a c) = NMor.id V [a, c] := by
    by_cases hl : V.LiveWord [a, c]
    · have ha : V.Live a := hl a (by simp)
      have hc : V.Live c := hl c (by simp)
      apply NMor.ω_injective
      rw [NMor.ω_comp, NMor.ω_symm c a hc ha, NMor.ω_symm a c ha hc, NMor.ω_id [a, c] hl]
      exact siteSwap_mul_siteSwap (S := pieceSites V.spin V.parity) a c
    · exact Subtype.ext ((NMor.eq_zero_of_not_liveWord_tgt _ hl).trans (NMor.eq_zero_of_not_liveWord_tgt _ hl).symm)
  have h1 := congrArg Subtype.val h
  simp only [NMor.comp, NMor.symm, NMor.id] at h1
  rwa [V.cut_ocomp _ _ (V.obimod_neutral (V.neutral_symm c a))] at h1

/-- The clean move of a letter algebra past one letter algebra is the neutral symmetry. -/
theorem mlc_single (a c : Fin V.pieces) : V.mlc a [c] = V.symm0 c a := by
  apply eq_of_heq
  refine (V.heq_mlc a [c]).trans ?_
  rw [V.moveLeft0_cons_tensJ a c [] []]
  have hS := V.obimod_neutral (V.neutral_symm c a)
  have e1 : HEq (V.tensJ (X := [c, a] ++ ([] ++ [])) (Y := [a, c] ++ ([] ++ [])) rfl rfl (V.symm0 c a)
      (projWord laws V.proj ([] ++ []))) (V.symm0 c a) := by
    refine (V.heq_tensJ _ _ _ _).trans ?_
    show HEq (otensor laws (V.symm0 c a) (oid laws ([] : List (Fin R.letters)))) (V.symm0 c a)
    rw [otensor_oid_nil laws _ hS.1]
    exact heq_ocast _ _ _
  have e2 : HEq (V.tensJ (X := [c] ++ ([] ++ a :: [])) (Y := [c] ++ (a :: ([] ++ []))) rfl rfl
      (projWord laws V.proj [c]) (V.moveLeft0 a [] [])) (projWord laws V.proj [c, a]) := by
    refine (V.heq_tensJ _ _ _ _).trans ?_
    show HEq (otensor laws (projWord laws V.proj [c]) (projWord laws V.proj [a])) _
    exact (V.heq_projWord_append [c] [a]).symm
  refine (heq_ocomp (by wsimp) (by wsimp) (by wsimp) e1 e2).trans ?_
  rw [V.ocomp_projWord_neutral (V.neutral_symm c a)]

/-- The cut by a central `z` of a tensor product on given words is the cut of the first factor. -/
theorem ocut_tensJ {U W U' W' X Y : List (Fin V.pieces)} (hX : U ++ U' = X) (hY : W ++ W' = Y) {z : R.Reg → L.K}
    (hz : R.IsCentral z) (f : R.OMap (R.jflat V.base U) (R.jflat V.base W))
    (g : R.OMap (R.jflat V.base U') (R.jflat V.base W')) :
    ocut R z (V.tensJ hX hY f g) = V.tensJ hX hY (ocut R z f) g := by
  unfold tensJ
  rw [ocut_ocast, otensor_ocut_left laws hz]

/-- The cut by `e` of the second factor of a tensor product with a compressed first factor is the cut of the
tensor product. -/
theorem tensJ_ocut_right {U W U' W' X Y : List (Fin V.pieces)} (hX : U ++ U' = X) (hY : W ++ W' = Y)
    {f : R.OMap (R.jflat V.base U) (R.jflat V.base W)} (hf : compress laws V.proj f = f) (hfb : R.OBimod laws f)
    (g : R.OMap (R.jflat V.base U') (R.jflat V.base W')) :
    V.tensJ hX hY f (ocut R V.comp g) = ocut R V.comp (V.tensJ hX hY f g) := by
  unfold tensJ
  rw [V.otensor_ocut_compressed f g hf hfb, ocut_ocast]

/-- **The component passes an open-end element** (Lemma 15.17: `e` passes the ranges of the letter algebras): the value
`x` of an open-end element of `U` satisfies `e x = x e`, as the commutation of its matrix with the left multiplication
by `e`. -/
theorem comp_comm_isOE (U : List (Fin V.pieces)) {x : R.OMap (R.jflat V.base []) (R.jflat V.base U)}
    (hx : V.IsOE U x) :
    (R.leftMul V.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (R.jflat V.base U))
        (WordIdx R.letterDim (R.jflat V.base U)) L.K)) * atUnit (R.regAlgebra laws) x =
      atUnit (R.regAlgebra laws) x * (R.leftMul V.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (R.jflat V.base []))
        (WordIdx R.letterDim (R.jflat V.base [])) L.K)) := by
  replace hx : R.LeftLinear x ∧ R.OLin laws x ∧ ocomp laws (projWord laws V.proj U) x = x := hx
  have hcen : R.leftMul V.comp = R.rightMul V.comp := V.comp_central
  have hfix : atUnit (R.regAlgebra laws) (projWord laws V.proj U) * atUnit (R.regAlgebra laws) x =
      atUnit (R.regAlgebra laws) x :=
    (atUnit_compNode _ (projWord laws V.proj U) x).symm.trans (congrArg (atUnit (R.regAlgebra laws)) hx.2.2)
  -- the right action of `e` on the reference line is the left multiplication by `e`
  have htriv0 : passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) V.comp =
      R.leftMul V.comp ⊗ₖ (1 : Matrix Unit Unit L.K) := by
    ext ⟨s, u⟩ ⟨t, u'⟩
    cases u
    cases u'
    rw [RightLinVec.passRightAct_trivial laws, ← hcen]
    simp [Matrix.kroneckerMap_apply]
  have htriv : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (R.jflat V.base [])) V.comp =
      R.leftMul V.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (R.jflat V.base []))
        (WordIdx R.letterDim (R.jflat V.base [])) L.K) := htriv0
  -- on the range of the neutral projection the right action of `e` is the left multiplication by `e`
  have hQ : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (R.jflat V.base U)) V.comp *
        atUnit (R.regAlgebra laws) (projWord laws V.proj U) =
      (R.leftMul V.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (R.jflat V.base U))
        (WordIdx R.letterDim (R.jflat V.base U)) L.K)) * atUnit (R.regAlgebra laws) (projWord laws V.proj U) := by
    have hPo := (V.obimod_projWord0 U).2.2 V.comp
    have hpass := V.comp_passes_words U
    unfold PassesOn at hpass
    have hr : rightMulR (R.regAlgebra laws) V.comp = R.leftMul V.comp := hcen.symm
    rw [← hPo]
    unfold passRightAct
    rw [hr, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hpass, Matrix.mul_assoc, Matrix.mul_assoc,
      RefPassage.cinv_c, Matrix.mul_one]
  calc (R.leftMul V.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (R.jflat V.base U))
        (WordIdx R.letterDim (R.jflat V.base U)) L.K)) * atUnit (R.regAlgebra laws) x
      = (R.leftMul V.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (R.jflat V.base U))
          (WordIdx R.letterDim (R.jflat V.base U)) L.K)) * atUnit (R.regAlgebra laws) (projWord laws V.proj U) *
          atUnit (R.regAlgebra laws) x := by rw [Matrix.mul_assoc, hfix]
    _ = passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (R.jflat V.base U)) V.comp *
          atUnit (R.regAlgebra laws) x := by rw [← hQ, Matrix.mul_assoc, hfix]
    _ = atUnit (R.regAlgebra laws) x *
          passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (R.jflat V.base [])) V.comp :=
        (hx.2.1 V.comp).symm
    _ = _ := by rw [htriv]

/-- **The cut by `e` passes an open-end element on the left of a tensor product**: `g ⊗ e y = e (g ⊗ y)`. -/
theorem tensJ_ocut_right_isOE {U U' W' X Y : List (Fin V.pieces)} (hX : [] ++ U' = X) (hY : U ++ W' = Y)
    {g : R.OMap (R.jflat V.base []) (R.jflat V.base U)} (hg : V.IsOE U g)
    (y : R.OMap (R.jflat V.base U') (R.jflat V.base W')) :
    V.tensJ hX hY g (ocut R V.comp y) = ocut R V.comp (V.tensJ hX hY g y) := by
  have hp : Passes (R.leftMul V.comp) (wordPassage (R.refPassage laws) (R.jflat V.base [])) := V.comp_passes_nil
  unfold tensJ
  rw [otensor_ocut_right_of laws (u := R.jflat V.base []) V.comp_central hp g y (V.comp_comm_isOE U hg),
    ocut_ocast]

/-- The induction step of `moveBlock0_mlc_cut`. -/
theorem moveBlock0_mlc_cut_step (b a : Fin V.pieces) (ν : List (Fin V.pieces))
    (ih : ocut R V.comp (ocomp laws (V.moveBlock0 ν [b]) (V.mlc b ν)) =
      ocut R V.comp (projWord laws V.proj (ν ++ [b]))) :
    ocut R V.comp (ocomp laws (V.moveBlock0 (a :: ν) [b]) (V.mlc b (a :: ν))) =
      ocut R V.comp (projWord laws V.proj ((a :: ν) ++ [b])) := by
    have hc := V.comp_central
    have hMB := V.moveBlock0_mem ν [b]
    have hmb := V.mlc_mem b ν
    have hPa := V.obimod_projWord0 [a]
    -- the composite with the two neutral symmetries side by side
    obtain ⟨C₀, hC₀⟩ : ∃ C₀ : R.OMap (R.jflat V.base ((a :: ν) ++ [b])) (R.jflat V.base ([a] ++ (b :: ν))),
        C₀ = V.tensJ (by simp) rfl (projWord laws V.proj [a]) (V.mlc b ν) := ⟨_, rfl⟩
    obtain ⟨M₀, hM₀⟩ : ∃ M₀ : R.OMap (R.jflat V.base ([a] ++ (b :: ν))) (R.jflat V.base ([a] ++ (b :: ν))),
        M₀ = V.tensJ (X := [a] ++ (b :: ν)) (Y := [a] ++ (b :: ν)) (by simp) (by simp)
          (ocomp laws (V.symm0 b a) (V.symm0 a b)) (projWord laws V.proj ν) := ⟨_, rfl⟩
    obtain ⟨A₀, hA₀⟩ : ∃ A₀ : R.OMap (R.jflat V.base ([a] ++ (b :: ν))) (R.jflat V.base ((a :: ν) ++ [b])),
        A₀ = V.tensJ rfl (by simp) (projWord laws V.proj [a]) (V.moveBlock0 ν [b]) := ⟨_, rfl⟩
    have hG : ocomp laws (V.moveBlock0 (a :: ν) [b]) (V.mlc b (a :: ν)) = ocomp laws A₀ (ocomp laws M₀ C₀) := by
      have hma : V.mlc b (a :: ν) = ocomp laws (V.tensJ (X := ([a] ++ [b]) ++ ν) (Y := b :: ([a] ++ ν)) rfl rfl
          (V.mlc b [a]) (projWord laws V.proj ν))
          (V.tensJ (X := ([a] ++ ν) ++ [b]) (Y := ([a] ++ [b]) ++ ν) (by simp) (by simp)
            (projWord laws V.proj [a]) (V.mlc b ν)) := V.mlc_append b [a] ν
      rw [hma, V.moveBlock0_cons a ν [b], V.mlc_single a b, V.mlc_single b a]
      apply eq_of_heq
      rw [← ocomp_assoc, ocomp_assoc _ (V.tensJ _ _ (V.symm0 b a) _)]
      refine heq_ocomp ?w1 ?w2 ?w3 ?hA (heq_ocomp ?w4 ?w5 ?w6 ?hM ?hC)
      case hA => rw [hA₀]
      case hM =>
        rw [hM₀]
        refine HEq.trans ?_ (V.heq_tensJ _ _ _ _).symm
        have e : otensor laws (ocomp laws (V.symm0 b a) (V.symm0 a b)) (projWord laws V.proj ν) =
            ocomp laws (otensor laws (V.symm0 b a) (projWord laws V.proj ν))
              (otensor laws (V.symm0 a b) (projWord laws V.proj ν)) := by
          rw [otensor_ocomp_obimod laws _ _ _ _ (V.obimod_neutral (V.neutral_symm a b)) (V.obimod_projWord0 ν),
            V.projWord_idem']
        rw [e]
        refine heq_ocomp ?u1 ?u2 ?u3 (V.heq_tensJ _ _ _ _) (V.heq_tensJ _ _ _ _)
        all_goals simp [jflat]
      case hC => rw [hC₀]
      all_goals simp [jflat]
    have hM : ocut R V.comp M₀ = ocut R V.comp (projWord laws V.proj ([a] ++ (b :: ν))) := by
      rw [hM₀, V.ocut_tensJ _ _ hc, V.symm0_invol_cut a b, ← V.ocut_tensJ _ _ hc]
      congr 1
      apply eq_of_heq
      exact (V.heq_tensJ _ _ _ _).trans ((V.heq_projWord_append [a, b] ν).symm.trans (V.heq_projWord_of_eq (by simp)))
    have hA0 : R.OBimod laws A₀ := by
      rw [hA₀]
      exact V.obimod_tensJ _ _ hPa (V.obimod_neutral hMB)
    have hC0 : C₀ ∈ V.neutral ((a :: ν) ++ [b]) ([a] ++ (b :: ν)) := by
      rw [hC₀]
      exact V.tensJ_mem _ _ (V.neutral_id [a]) hmb
    have hAC : ocomp laws A₀ C₀ = V.tensJ (X := (a :: ν) ++ [b]) (Y := (a :: ν) ++ [b]) (by simp) (by simp)
        (projWord laws V.proj [a]) (ocomp laws (V.moveBlock0 ν [b]) (V.mlc b ν)) := by
      have e := V.tensJ_comp (U := [a]) (W := [a]) (Z := [a]) (U' := ν ++ [b]) (W' := b :: ν) (Z' := ν ++ [b])
        (X := (a :: ν) ++ [b]) (Y := [a] ++ (b :: ν)) (T := (a :: ν) ++ [b]) (by simp) rfl (by simp)
        (f := projWord laws V.proj [a]) (g := projWord laws V.proj [a]) (f' := V.mlc b ν)
        (g' := V.moveBlock0 ν [b]) hPa.2.2 (V.obimod_neutral hMB).2.1
      rw [V.projWord_idem'] at e
      rw [hA₀, hC₀, e]
    have hPc : compress laws V.proj (projWord laws V.proj [a]) = projWord laws V.proj [a] :=
      V.neutral_proj _ (V.neutral_id [a])
    have s1 : ocut R V.comp (ocomp laws (V.moveBlock0 (a :: ν) [b]) (V.mlc b (a :: ν))) =
        ocomp laws A₀ (ocomp laws (ocut R V.comp M₀) C₀) := by
      rw [hG, ← ocut_ocomp, ocomp_ocut_right laws hc _ _ hA0.1 hA0.2.1]
    have s2 : ocomp laws A₀ (ocomp laws (ocut R V.comp M₀) C₀) = ocut R V.comp (ocomp laws A₀ C₀) := by
      rw [hM, ← ocut_ocomp, V.projWord_ocomp_neutral hC0, ocomp_ocut_right laws hc _ _ hA0.1 hA0.2.1]
    have s3 : ocut R V.comp (ocomp laws A₀ C₀) = V.tensJ (X := (a :: ν) ++ [b]) (Y := (a :: ν) ++ [b]) (by simp)
        (by simp) (projWord laws V.proj [a]) (ocut R V.comp (projWord laws V.proj (ν ++ [b]))) := by
      rw [hAC, ← V.tensJ_ocut_right _ _ hPc hPa, ih]
    have s4 : V.tensJ (X := (a :: ν) ++ [b]) (Y := (a :: ν) ++ [b]) (by simp) (by simp) (projWord laws V.proj [a])
        (ocut R V.comp (projWord laws V.proj (ν ++ [b]))) = ocut R V.comp (projWord laws V.proj ((a :: ν) ++ [b])) := by
      rw [V.tensJ_ocut_right _ _ hPc hPa]
      exact congrArg (ocut R V.comp) (V.tensJ_proj _)
    exact s1.trans (s2.trans (s3.trans s4))

/-- **The cabled symmetry is involutive at the component `e`** (Lemma 15.16): carrying `H_b` left past `H_ν` and
then the letter algebras of `ν` left past `H_b` is the identity of the neutral range, cut by `e`. -/
theorem moveBlock0_mlc_cut (b : Fin V.pieces) : ∀ ν : List (Fin V.pieces),
    ocut R V.comp (ocomp laws (V.moveBlock0 ν [b]) (V.mlc b ν)) = ocut R V.comp (projWord laws V.proj (ν ++ [b]))
  | [] => by
    congr 1
    apply eq_of_heq
    rw [V.moveBlock0_nil [b]]
    refine (heq_ocomp rfl (by wsimp) rfl (heq_ocast _ _ _) (V.heq_mlc b [])).trans ?_
    show HEq (ocomp laws (projWord laws V.proj [b]) (projWord laws V.proj [b])) _
    rw [V.projWord_idem']
    rfl
  | a :: ν => V.moveBlock0_mlc_cut_step b a ν (moveBlock0_mlc_cut b ν)

/-- **A passing state of `H_ν` is carried unchanged past `H_b`**: `mlc_b (y ⊗ g) = g ⊗ y` for a bimodule state `y`
of `H_ν` fixed by `P_ν` passing the letter algebra of `b` and an open-end element `g` of `b`. -/
theorem mlc_states (b : Fin V.pieces) (ν : List (Fin V.pieces))
    {y : R.OMap (R.jflat V.base []) (R.jflat V.base ν)} (hyb : R.OBimod laws y)
    (hPy : ocomp laws (projWord laws V.proj ν) y = y)
    (hnat : HEq (ocomp laws (passLetter laws V.pass b ν) (otensor laws y (V.proj b))) (otensor laws (V.proj b) y))
    {g : R.OMap (R.jflat V.base []) (R.jflat V.base [b])} (hg : V.IsOE [b] g) :
    ocomp laws (V.mlc b ν) (V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl y g) =
      V.tensJ (X := [] ++ []) (Y := b :: ν) rfl rfl g y := by
  replace hg : R.LeftLinear g ∧ R.OLin laws g ∧ ocomp laws (projWord laws V.proj [b]) g = g := hg
  have hP := V.obimod_projWord0 [b]
  have k1 : V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl y g =
      ocomp laws (V.tensJ (X := [] ++ [b]) (Y := ν ++ [b]) rfl rfl y (projWord laws V.proj [b])) g := by
    apply eq_of_heq
    have e : ocomp laws (otensor laws y (projWord laws V.proj [b])) (otensor laws (oid laws (R.jflat V.base [])) g) =
        otensor laws y g := by
      rw [otensor_ocomp laws _ _ _ _ (olin_oid _) hP.2.1, ocomp_oid_right, hg.2.2]
    refine (V.heq_tensJ _ _ _ _).trans ((heq_of_eq e).symm.trans ?_)
    have h1 : HEq (otensor laws y (projWord laws V.proj [b]))
        (V.tensJ (X := [] ++ [b]) (Y := ν ++ [b]) rfl rfl y (projWord laws V.proj [b])) := (V.heq_tensJ _ _ _ _).symm
    have h2 : HEq (otensor laws (oid laws (R.jflat V.base [])) g) g := by
      show HEq (otensor laws (oid laws ([] : List (Fin R.letters))) g) g
      rw [oid_nil_otensor laws _ hg.1]
    exact heq_ocomp (by wsimp) (by wsimp) (by wsimp) h1 h2
  have k2 : ocomp laws (V.tensJ (X := [b] ++ []) (Y := b :: ν) rfl rfl (projWord laws V.proj [b]) y) g =
      V.tensJ (X := [] ++ []) (Y := b :: ν) rfl rfl g y := by
    apply eq_of_heq
    have e : ocomp laws (otensor laws (projWord laws V.proj [b]) y) (otensor laws g (oid laws (R.jflat V.base []))) =
        otensor laws g y := by
      rw [otensor_ocomp laws _ _ _ _ hg.2.1 hyb.2.1, ocomp_oid_right, hg.2.2]
    refine HEq.trans ?_ ((heq_of_eq e).trans (V.heq_tensJ _ _ _ _).symm)
    have h1 : HEq (V.tensJ (X := [b] ++ []) (Y := b :: ν) rfl rfl (projWord laws V.proj [b]) y)
        (otensor laws (projWord laws V.proj [b]) y) := V.heq_tensJ _ _ _ _
    have h2 : HEq g (otensor laws g (oid laws (R.jflat V.base []))) := by
      show HEq g (otensor laws g (oid laws ([] : List (Fin R.letters))))
      rw [otensor_oid_nil laws _ hg.1]
      exact (heq_ocast _ _ _).symm
    exact heq_ocomp (by wsimp) (by wsimp) (by wsimp) h1 h2
  rw [k1, ocomp_assoc, V.mlc_state b ν hyb hPy hnat, k2]

/-- **The crossing of an open-end element of `b` with a neutral state of `H_ν` cut by `e`** (Lemma 15.24:
naturality of the symmetry at the state): `moveBlock0 ν [b] (g ⊗ e s₀) = e s₀ ⊗ g`. The neutral state passes `H_b`
on the passed side (`mlc_states`, `passLetter_state_neutral`), the cut passes the open-end element
(`tensJ_ocut_right_isOE`), and the cabled symmetry is involutive at `e` (`moveBlock0_mlc_cut`). -/
theorem moveBlock0_cross_cut (ν : List (Fin V.pieces)) (b : Fin V.pieces)
    {s₀ : R.OMap (R.jflat V.base []) (R.jflat V.base ν)} (hs₀ : s₀ ∈ V.neutral [] ν)
    {g : R.OMap (R.jflat V.base []) (R.jflat V.base [b])} (hg : V.IsOE [b] g) :
    ocomp laws (V.moveBlock0 ν [b]) (V.tensJ (X := [] ++ []) (Y := [b] ++ ν) rfl rfl g (ocut R V.comp s₀)) =
      V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl (ocut R V.comp s₀) g := by
  have hgP : ocomp laws (projWord laws V.proj [b]) g = g := hg.2.2
  have hc := V.comp_central
  have hs₀b := V.obimod_neutral hs₀
  have hsb : R.OBimod laws (ocut R V.comp s₀) := obimod_ocut hc hs₀b
  have hPs : ocomp laws (projWord laws V.proj ν) (ocut R V.comp s₀) = ocut R V.comp s₀ := by
    rw [ocomp_ocut_right laws hc _ _ (V.obimod_projWord0 ν).1 (V.obimod_projWord0 ν).2.1,
      V.projWord_ocomp_neutral hs₀]
  have hml := V.obimod_neutral (V.mlc_mem b ν)
  have hMm := V.obimod_neutral (V.neutral_comp _ _ (V.mlc_mem b ν) (V.moveBlock0_mem ν [b]))
  have hm := V.mlc_states b ν hs₀b (V.projWord_ocomp_neutral hs₀) (V.passLetter_state_neutral b hs₀) hg
  have e1 : V.tensJ (X := [] ++ []) (Y := [b] ++ ν) rfl rfl g (ocut R V.comp s₀) =
      ocomp laws (V.mlc b ν) (V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl (ocut R V.comp s₀) g) := by
    rw [← V.ocut_tensJ _ _ hc, ocomp_ocut_right laws hc _ _ hml.1 hml.2.1, hm, V.tensJ_ocut_right_isOE _ _ hg]
  have e2 : ocomp laws (projWord laws V.proj (ν ++ [b]))
      (V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl (ocut R V.comp s₀) g) =
      V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl (ocut R V.comp s₀) g := by
    rw [← V.tensJ_proj (U := ν) (U' := [b]) rfl, ← V.tensJ_comp rfl rfl rfl hsb.2.2 (V.obimod_projWord0 [b]).2.1,
      hPs, hgP]
  have hj : V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl (ocut R V.comp s₀) g =
      ocut R V.comp (V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl (ocut R V.comp s₀) g) := by
    rw [V.ocut_tensJ _ _ hc, ocut_ocut laws, V.comp_idem]
  calc ocomp laws (V.moveBlock0 ν [b]) (V.tensJ (X := [] ++ []) (Y := [b] ++ ν) rfl rfl g (ocut R V.comp s₀))
      = ocomp laws (ocomp laws (V.moveBlock0 ν [b]) (V.mlc b ν))
          (ocut R V.comp (V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl (ocut R V.comp s₀) g)) := by
        rw [e1, ocomp_assoc, ← hj]
    _ = ocomp laws (ocut R V.comp (ocomp laws (V.moveBlock0 ν [b]) (V.mlc b ν)))
          (V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl (ocut R V.comp s₀) g) := by
        rw [ocomp_ocut_right laws hc _ _ hMm.1 hMm.2.1, ocut_ocomp]
    _ = V.tensJ (X := [] ++ []) (Y := ν ++ [b]) rfl rfl (ocut R V.comp s₀) g := by
        rw [V.moveBlock0_mlc_cut b ν, ← ocut_ocomp, e2, ← hj]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
