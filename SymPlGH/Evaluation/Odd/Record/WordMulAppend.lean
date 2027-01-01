module

public import SymPlGH.Evaluation.Odd.Record.NeutralWord

/-!
# The product of the neutral algebra of a concatenation

See Section 15.

* `moveLeft0_extend`, `moveLeft0_append`: the letter algebra `H_a` carried left past `U` with more letters on the
  right is the same move tensored with their neutral projection; carried past `U₁ U₂` it passes `U₂`, then `U₁`.
* `moveBlock0 ν μ : H_μ H_ν → H_ν H_μ`: the letter algebras of `ν` carried left past `μ`, one after the other.
* `wordMul0_append`: **the neutral product of `ν μ` is the product of `ν` tensored with the product of `μ`, after the
  second factor's `H_ν` is carried left past the first factor's `H_μ`**:
  `m_{ν μ} = (m_ν ⊗ m_μ)(P_ν ⊗ moveBlock0 ν μ ⊗ P_μ)`.
* `wordMul0_append_states`: on right-linear states, `(x₁ ⊗ y₁)(x₂ ⊗ y₂) = (x₁ x₂) ⊗ (y₁ y₂)` when `x₂` crosses `y₁`
  unchanged; the interchange law `tensJ_comp` needs only a right-linear lower first factor and an upper second factor
  commuting with the left action.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace VerificationData

/-- Equalities of words of letters by definitional unfolding or by flattening. -/
scoped macro "wsimp" : tactic => `(tactic| first | rfl | simp [jflat])

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **A move with more letters on the right** is the move tensored with their neutral projection. -/
theorem moveLeft0_extend (a : Fin V.pieces) : ∀ (U W W' : List (Fin V.pieces)),
    HEq (V.moveLeft0 a U (W ++ W')) (otensor laws (V.moveLeft0 a U W) (projWord laws V.proj W'))
  | [], W, W' => by
    show HEq (projWord laws V.proj (a :: (W ++ W')))
      (otensor laws (projWord laws V.proj (a :: W)) (projWord laws V.proj W'))
    exact (V.heq_projWord_of_eq (by simp)).trans (V.heq_projWord_append (a :: W) W')
  | b :: U, W, W' => by
    have ih := moveLeft0_extend a U W W'
    have hPW' := V.obimod_projWord0 W'
    have hY : R.OBimod laws (ocast R (jflat_append V.base [b] (U ++ a :: W)).symm
        (jflat_append V.base [b] (a :: (U ++ W))).symm
        (otensor laws (projWord laws V.proj [b]) (V.moveLeft0 a U W))) :=
      obimod_ocast _ _ (obimod_otensor (V.obimod_projWord0 [b]) (V.obimod_neutral (V.moveLeft0_mem a U W)))
    simp only [moveLeft0]
    rw [← V.projWord_idem' W', ← otensor_ocomp_obimod laws _ _ _ _ hY hPW']
    refine heq_ocomp (by simp [jflat]) (by simp [jflat]) (by simp [jflat]) ?_ ?_
    · refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl
        ((V.heq_projWord_of_eq (List.append_assoc U W W').symm).trans (V.heq_projWord_append (U ++ W) W'))).trans ?_
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      exact heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl (heq_ocast _ _ _).symm HEq.rfl
    · refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl ih).trans ?_
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      exact heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl (heq_ocast _ _ _).symm HEq.rfl

/-- **A move past a concatenation** passes the right part first: `H_a` carried left past `U₁ U₂` is `H_a` carried
past `U₂`, then past `U₁`. -/
theorem moveLeft0_append (a : Fin V.pieces) : ∀ (U₁ U₂ W : List (Fin V.pieces)),
    HEq (V.moveLeft0 a (U₁ ++ U₂) W)
      (ocomp laws (V.moveLeft0 a U₁ (U₂ ++ W))
        (ocast R (jflat_append V.base U₁ (U₂ ++ a :: W)).symm (jflat_append V.base U₁ (a :: (U₂ ++ W))).symm
          (otensor laws (projWord laws V.proj U₁) (V.moveLeft0 a U₂ W))))
  | [], U₂, W => by
    have hM := V.moveLeft0_mem a U₂ W
    have e : HEq (ocast R (jflat_append V.base [] (U₂ ++ a :: W)).symm (jflat_append V.base [] (a :: (U₂ ++ W))).symm
        (otensor laws (projWord laws V.proj []) (V.moveLeft0 a U₂ W))) (V.moveLeft0 a U₂ W) := by
      refine (heq_ocast _ _ _).trans ?_
      show HEq (otensor laws (oid laws ([] : List (Fin R.letters))) (V.moveLeft0 a U₂ W)) (V.moveLeft0 a U₂ W)
      rw [oid_nil_otensor laws _ (V.obimod_neutral hM).1]
    refine HEq.symm ((heq_ocomp (by simp [jflat]) rfl rfl HEq.rfl e).trans ?_)
    exact heq_of_eq (V.projWord_ocomp_neutral hM)
  | b :: U₁, U₂, W => by
    have ih := moveLeft0_append a U₁ U₂ W
    have hPb := V.obimod_projWord0 [b]
    have hX := V.obimod_neutral (V.moveLeft0_mem a U₁ (U₂ ++ W))
    have hZ : R.OBimod laws (ocast R (jflat_append V.base U₁ (U₂ ++ a :: W)).symm
        (jflat_append V.base U₁ (a :: (U₂ ++ W))).symm
        (otensor laws (projWord laws V.proj U₁) (V.moveLeft0 a U₂ W))) :=
      obimod_ocast _ _ (obimod_otensor (V.obimod_projWord0 U₁) (V.obimod_neutral (V.moveLeft0_mem a U₂ W)))
    -- the move of `H_a` past `U₁ U₂` inside the tensor with `P_b`
    have inner : HEq (otensor laws (projWord laws V.proj [b]) (V.moveLeft0 a (U₁ ++ U₂) W))
        (ocomp laws (otensor laws (projWord laws V.proj [b]) (V.moveLeft0 a U₁ (U₂ ++ W)))
          (otensor laws (projWord laws V.proj [b]) (ocast R (jflat_append V.base U₁ (U₂ ++ a :: W)).symm
            (jflat_append V.base U₁ (a :: (U₂ ++ W))).symm
            (otensor laws (projWord laws V.proj U₁) (V.moveLeft0 a U₂ W))))) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hPb hX, V.projWord_idem']
      exact heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ih
    have hPZ : HEq (otensor laws (projWord laws V.proj [b]) (ocast R (jflat_append V.base U₁ (U₂ ++ a :: W)).symm
            (jflat_append V.base U₁ (a :: (U₂ ++ W))).symm
            (otensor laws (projWord laws V.proj U₁) (V.moveLeft0 a U₂ W))))
        (ocast R (jflat_append V.base (b :: U₁) (U₂ ++ a :: W)).symm (jflat_append V.base (b :: U₁) (a :: (U₂ ++ W))).symm
          (otensor laws (projWord laws V.proj (b :: U₁)) (V.moveLeft0 a U₂ W))) := by
      refine (heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl (heq_ocast _ _ _)).trans ?_
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      refine HEq.trans ?_ (heq_ocast _ _ _).symm
      exact heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl (V.heq_projWord_append [b] U₁).symm HEq.rfl
    simp only [moveLeft0]
    rw [← ocomp_assoc]
    refine heq_ocomp (by simp [jflat]) (by simp [jflat]) (by simp [jflat]) ?_ ?_
    · refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      exact heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl
        (V.heq_projWord_of_eq (List.append_assoc U₁ U₂ W))
    · refine (heq_ocast _ _ _).trans (inner.trans ?_)
      exact heq_ocomp (by simp [jflat]) (by simp [jflat]) (by simp [jflat]) (heq_ocast _ _ _).symm hPZ

/-! ### Tensor products on given words -/

/-- The tensor product of two maps between words of pieces, on given words equal to the concatenations. -/
def tensJ {U W U' W' X Y : List (Fin V.pieces)} (hX : U ++ U' = X) (hY : W ++ W' = Y)
    (f : R.OMap (R.jflat V.base U) (R.jflat V.base W)) (g : R.OMap (R.jflat V.base U') (R.jflat V.base W')) :
    R.OMap (R.jflat V.base X) (R.jflat V.base Y) :=
  ocast R ((jflat_append V.base U U').symm.trans (congrArg (R.jflat V.base) hX))
    ((jflat_append V.base W W').symm.trans (congrArg (R.jflat V.base) hY)) (otensor laws f g)

/-- The joined tensor is heterogeneously the tensor product. -/
theorem heq_tensJ {U W U' W' X Y : List (Fin V.pieces)} (hX : U ++ U' = X) (hY : W ++ W' = Y)
    (f : R.OMap (R.jflat V.base U) (R.jflat V.base W)) (g : R.OMap (R.jflat V.base U') (R.jflat V.base W')) :
    HEq (V.tensJ hX hY f g) (otensor laws f g) :=
  heq_ocast _ _ _

/-- The joined tensor of bimodule maps is a bimodule map. -/
theorem obimod_tensJ {U W U' W' X Y : List (Fin V.pieces)} (hX : U ++ U' = X) (hY : W ++ W' = Y)
    {f : R.OMap (R.jflat V.base U) (R.jflat V.base W)} {g : R.OMap (R.jflat V.base U') (R.jflat V.base W')}
    (hf : R.OBimod laws f) (hg : R.OBimod laws g) : R.OBimod laws (V.tensJ hX hY f g) :=
  obimod_ocast _ _ (obimod_otensor hf hg)

/-- The joined tensor of opened linear maps is opened linear. -/
theorem olin_tensJ {U W U' W' X Y : List (Fin V.pieces)} (hX : U ++ U' = X) (hY : W ++ W' = Y)
    {f : R.OMap (R.jflat V.base U) (R.jflat V.base W)} {g : R.OMap (R.jflat V.base U') (R.jflat V.base W')}
    (hf : R.OLin laws f) (hg : R.OLin laws g) : R.OLin laws (V.tensJ hX hY f g) :=
  olin_ocast _ _ (olin_otensor hf hg)

/-- The joined tensor of neutral maps is neutral. -/
theorem tensJ_mem {U W U' W' X Y : List (Fin V.pieces)} (hX : U ++ U' = X) (hY : W ++ W' = Y)
    {f : R.OMap (R.jflat V.base U) (R.jflat V.base W)} {g : R.OMap (R.jflat V.base U') (R.jflat V.base W')}
    (hf : f ∈ V.neutral U W) (hg : g ∈ V.neutral U' W') : V.tensJ hX hY f g ∈ V.neutral X Y := by
  subst hX hY
  exact V.neutral_tensor f g hf hg

/-- The interchange law for `tensJ`, for a right-linear lower first factor `f` and an upper second factor `g'` commuting
with the left action. -/
theorem tensJ_comp {U W Z U' W' Z' X Y T : List (Fin V.pieces)} (hX : U ++ U' = X) (hY : W ++ W' = Y)
    (hT : Z ++ Z' = T) {f : R.OMap (R.jflat V.base U) (R.jflat V.base W)}
    {g : R.OMap (R.jflat V.base W) (R.jflat V.base Z)} {f' : R.OMap (R.jflat V.base U') (R.jflat V.base W')}
    {g' : R.OMap (R.jflat V.base W') (R.jflat V.base Z')} (hf : R.OLin laws f) (hg' : R.LeftComm laws g') :
    V.tensJ hX hT (ocomp laws g f) (ocomp laws g' f') = ocomp laws (V.tensJ hY hT g g') (V.tensJ hX hY f f') := by
  subst hX hY hT
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans ?_
  rw [← otensor_ocomp laws g g' f f' hf hg']
  exact heq_ocomp (jflat_append V.base U U').symm (jflat_append V.base W W').symm (jflat_append V.base Z Z').symm
    (heq_ocast _ _ _).symm (heq_ocast _ _ _).symm

/-- The tensor product of two neutral projections is the neutral projection. -/
theorem tensJ_proj {U U' X : List (Fin V.pieces)} (hX : U ++ U' = X) :
    V.tensJ hX hX (projWord laws V.proj U) (projWord laws V.proj U') = projWord laws V.proj X := by
  subst hX
  exact eq_of_heq ((heq_ocast _ _ _).trans (V.heq_projWord_append U U').symm)

/-- `tensJ` of a composite and a neutral map: the neutral map goes with the outer factor. -/
theorem tensJ_comp_l {U W Z U' Z' X Y T : List (Fin V.pieces)} (hX : U ++ U' = X) (hY : W ++ U' = Y)
    (hT : Z ++ Z' = T) {f : R.OMap (R.jflat V.base U) (R.jflat V.base W)}
    {g : R.OMap (R.jflat V.base W) (R.jflat V.base Z)} {h : R.OMap (R.jflat V.base U') (R.jflat V.base Z')}
    (hf : R.OBimod laws f) (hh : h ∈ V.neutral U' Z') :
    V.tensJ hX hT (ocomp laws g f) h =
      ocomp laws (V.tensJ hY hT g h) (V.tensJ hX hY f (projWord laws V.proj U')) := by
  have e := V.tensJ_comp hX hY hT (g := g) (g' := h) (f' := projWord laws V.proj U') hf.2.2 (V.obimod_neutral hh).2.1
  rwa [V.ocomp_projWord_neutral hh] at e

/-- `tensJ` of a neutral map and a composite: the neutral map goes with the outer factor. -/
theorem tensJ_comp_r {U Z U' W' Z' X Y T : List (Fin V.pieces)} (hX : U ++ U' = X) (hY : U ++ W' = Y)
    (hT : Z ++ Z' = T) {h : R.OMap (R.jflat V.base U) (R.jflat V.base Z)}
    {f : R.OMap (R.jflat V.base U') (R.jflat V.base W')} {g : R.OMap (R.jflat V.base W') (R.jflat V.base Z')}
    (hh : h ∈ V.neutral U Z) (hg : R.OBimod laws g) :
    V.tensJ hX hT h (ocomp laws g f) =
      ocomp laws (V.tensJ hY hT h g) (V.tensJ hX hY (projWord laws V.proj U) f) := by
  have e := V.tensJ_comp hX hY hT (f := projWord laws V.proj U) (g := h) (f' := f) (V.obimod_projWord0 U).2.2 hg.2.1
  rwa [V.ocomp_projWord_neutral hh] at e

/-- `tensJ` of a neutral projection and a composite. -/
theorem tensJ_proj_comp {U U' W' Z' X Y T : List (Fin V.pieces)} (hX : U ++ U' = X) (hY : U ++ W' = Y)
    (hT : U ++ Z' = T) {f : R.OMap (R.jflat V.base U') (R.jflat V.base W')}
    {g : R.OMap (R.jflat V.base W') (R.jflat V.base Z')} (hg : R.OBimod laws g) :
    V.tensJ hX hT (projWord laws V.proj U) (ocomp laws g f) =
      ocomp laws (V.tensJ hY hT (projWord laws V.proj U) g) (V.tensJ hX hY (projWord laws V.proj U) f) := by
  have e := V.tensJ_comp hX hY hT (f := projWord laws V.proj U) (g := projWord laws V.proj U) (f' := f) (g' := g)
    (V.obimod_projWord0 U).2.2 hg.2.1
  rwa [V.projWord_idem'] at e

/-- Three factors: `tensJ f (tensJ g h)` is `f ⊗ (g ⊗ h)`. -/
theorem heq_tensJ_tensJ {U₁ W₁ U₂ W₂ U₃ W₃ C D X Y : List (Fin V.pieces)}
    (f : R.OMap (R.jflat V.base U₁) (R.jflat V.base W₁)) (g : R.OMap (R.jflat V.base U₂) (R.jflat V.base W₂))
    (h : R.OMap (R.jflat V.base U₃) (R.jflat V.base W₃)) (hC : U₂ ++ U₃ = C) (hD : W₂ ++ W₃ = D)
    (hX : U₁ ++ C = X) (hY : W₁ ++ D = Y) :
    HEq (V.tensJ hX hY f (V.tensJ hC hD g h)) (otensor laws f (otensor laws g h)) := by
  subst hC hD
  exact (V.heq_tensJ _ _ _ _).trans (heq_otensor rfl rfl (jflat_append V.base U₂ U₃) (jflat_append V.base W₂ W₃)
    HEq.rfl (V.heq_tensJ _ _ _ _))

/-- Three factors: `tensJ (tensJ f g) h` is `f ⊗ (g ⊗ h)`. -/
theorem heq_tensJ_tensJ' {U₁ W₁ U₂ W₂ U₃ W₃ A B X Y : List (Fin V.pieces)}
    (f : R.OMap (R.jflat V.base U₁) (R.jflat V.base W₁)) (g : R.OMap (R.jflat V.base U₂) (R.jflat V.base W₂))
    (h : R.OMap (R.jflat V.base U₃) (R.jflat V.base W₃)) (hA : U₁ ++ U₂ = A) (hB : W₁ ++ W₂ = B)
    (hX : A ++ U₃ = X) (hY : B ++ W₃ = Y) :
    HEq (V.tensJ hX hY (V.tensJ hA hB f g) h) (otensor laws f (otensor laws g h)) := by
  subst hA hB
  exact (V.heq_tensJ _ _ _ _).trans ((heq_otensor (jflat_append V.base U₁ U₂) (jflat_append V.base W₁ W₂) rfl rfl
    (V.heq_tensJ _ _ _ _) HEq.rfl).trans (heq_otensor_assoc f g h))

/-! ### The moves in the `tensJ` form -/

/-- Moving `a` left across `b :: U` is the move of `a` across `U` beside the projection of `b`,
    followed by the symmetry of `b` and `a` beside the projection of the rest. -/
theorem moveLeft0_cons_tensJ (a b : Fin V.pieces) (U W : List (Fin V.pieces)) :
    V.moveLeft0 a (b :: U) W =
      ocomp laws (V.tensJ (X := [b, a] ++ (U ++ W)) (Y := [a, b] ++ (U ++ W)) rfl rfl (V.symm0 b a)
          (projWord laws V.proj (U ++ W)))
        (V.tensJ (X := [b] ++ (U ++ a :: W)) (Y := [b] ++ (a :: (U ++ W))) rfl rfl (projWord laws V.proj [b])
          (V.moveLeft0 a U W)) := rfl

/-- The uncut word product of `a :: U` is the move of the second `a` across `U` beside the
    projection of `a`, followed by the product of `a` beside the uncut word product of `U`. -/
theorem wordMul0_cons_tensJ (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    V.wordMul0 (a :: U) =
      ocomp laws (V.tensJ (X := [a, a] ++ (U ++ U)) (Y := [a] ++ U) rfl rfl (V.mul0 a) (V.wordMul0 U))
        (V.tensJ (X := [a] ++ (U ++ a :: U)) (Y := [a] ++ (a :: (U ++ U))) rfl rfl (projWord laws V.proj [a])
          (V.moveLeft0 a U U)) := rfl

/-- **The letter algebra `H_a` carried left past `U`**, `H_U H_a → H_a H_U`, on the clean words. -/
def mlc (a : Fin V.pieces) (U : List (Fin V.pieces)) : R.OMap (R.jflat V.base (U ++ [a])) (R.jflat V.base (a :: U)) :=
  ocast R rfl (congrArg (R.jflat V.base) (by simp)) (V.moveLeft0 a U [])

/-- Moving a piece to the front of a word is neutral. -/
theorem mlc_mem (a : Fin V.pieces) (U : List (Fin V.pieces)) : V.mlc a U ∈ V.neutral (U ++ [a]) (a :: U) := by
  have key : ∀ (X : List (Fin V.pieces)) (h : a :: (U ++ []) = X),
      ocast R rfl (congrArg (R.jflat V.base) h) (V.moveLeft0 a U []) ∈ V.neutral (U ++ [a]) X := by
    rintro X rfl
    exact V.moveLeft0_mem a U []
  exact key _ (by simp)

/-- Moving a piece to the front is heterogeneously moving it left with nothing after. -/
theorem heq_mlc (a : Fin V.pieces) (U : List (Fin V.pieces)) : HEq (V.mlc a U) (V.moveLeft0 a U []) :=
  heq_ocast _ _ _

/-- A move is the clean move tensored with the neutral projection of the letters on its right. -/
theorem moveLeft0_eq_tensJ (a : Fin V.pieces) (U W : List (Fin V.pieces)) :
    V.moveLeft0 a U W = V.tensJ (X := U ++ a :: W) (Y := a :: (U ++ W)) (by simp) (by simp)
      (V.mlc a U) (projWord laws V.proj W) := by
  apply eq_of_heq
  refine (V.moveLeft0_extend a U [] W).trans ?_
  refine HEq.trans ?_ (V.heq_tensJ _ _ _ _).symm
  exact heq_otensor rfl (by simp) rfl rfl (V.heq_mlc a U).symm HEq.rfl

/-- **A clean move past a concatenation** passes the right part first. -/
theorem mlc_append (a : Fin V.pieces) (U₁ U₂ : List (Fin V.pieces)) :
    V.mlc a (U₁ ++ U₂) =
      ocomp laws (V.tensJ (X := (U₁ ++ [a]) ++ U₂) (Y := a :: (U₁ ++ U₂)) rfl rfl (V.mlc a U₁)
          (projWord laws V.proj U₂))
        (V.tensJ (X := (U₁ ++ U₂) ++ [a]) (Y := (U₁ ++ [a]) ++ U₂) (by simp) (by simp) (projWord laws V.proj U₁)
          (V.mlc a U₂)) := by
  apply eq_of_heq
  refine (V.heq_mlc a (U₁ ++ U₂)).trans ((V.moveLeft0_append a U₁ U₂ []).trans ?_)
  refine heq_ocomp (by simp) (by simp) (by simp) ?_ ?_
  · rw [V.moveLeft0_eq_tensJ a U₁ (U₂ ++ [])]
    exact (V.heq_tensJ _ _ _ _).trans ((heq_otensor rfl rfl (by simp) (by simp) HEq.rfl
      (V.heq_projWord_of_eq (List.append_nil U₂))).trans (V.heq_tensJ _ _ _ _).symm)
  · refine (heq_ocast _ _ _).trans (HEq.trans ?_ (V.heq_tensJ _ _ _ _).symm)
    exact heq_otensor rfl rfl rfl (by simp) HEq.rfl (V.heq_mlc a U₂).symm

/-- **The letter algebras of `ν` carried left past `μ`**, one after the other: `H_μ H_ν → H_ν H_μ`. -/
def moveBlock0 : ∀ ν μ : List (Fin V.pieces), R.OMap (R.jflat V.base (μ ++ ν)) (R.jflat V.base (ν ++ μ))
  | [], μ => ocast R (congrArg (R.jflat V.base) (List.append_nil μ).symm) rfl (projWord laws V.proj μ)
  | a :: ν, μ =>
      ocomp laws (V.tensJ (X := [a] ++ (μ ++ ν)) (Y := [a] ++ (ν ++ μ)) rfl rfl (projWord laws V.proj [a])
          (moveBlock0 ν μ))
        (V.tensJ (X := μ ++ a :: ν) (Y := [a] ++ (μ ++ ν)) (by simp) (by simp) (V.mlc a μ) (projWord laws V.proj ν))

/-- Moving a block to the front is neutral. -/
theorem moveBlock0_mem : ∀ ν μ : List (Fin V.pieces), V.moveBlock0 ν μ ∈ V.neutral (μ ++ ν) (ν ++ μ)
  | [], μ => by
    have key : ∀ (X : List (Fin V.pieces)) (h : μ = X),
        ocast R (congrArg (R.jflat V.base) h) rfl (projWord laws V.proj μ) ∈ V.neutral X μ := by
      rintro X rfl
      exact V.neutral_id μ
    exact key _ (List.append_nil μ).symm
  | a :: ν, μ => V.neutral_comp _ _ (V.tensJ_mem _ _ (V.mlc_mem a μ) (V.neutral_id ν))
      (V.tensJ_mem _ _ (V.neutral_id [a]) (moveBlock0_mem ν μ))

/-- Moving a block `a :: ν` to the front is moving `a`, then the rest. -/
theorem moveBlock0_cons (a : Fin V.pieces) (ν μ : List (Fin V.pieces)) :
    V.moveBlock0 (a :: ν) μ =
      ocomp laws (V.tensJ (X := [a] ++ (μ ++ ν)) (Y := [a] ++ (ν ++ μ)) rfl rfl (projWord laws V.proj [a])
          (V.moveBlock0 ν μ))
        (V.tensJ (X := μ ++ a :: ν) (Y := [a] ++ (μ ++ ν)) (by simp) (by simp) (V.mlc a μ) (projWord laws V.proj ν)) :=
  rfl

/-- **The product of the neutral algebra of a concatenation** (Lemma 15.24: the endomorphism algebra of a word is
the ordered product of the letter algebras by the supplied crossings): the second factor's `H_ν` is carried left past
the first factor's `H_μ`, then the products of `ν` and of `μ` are taken:
`m_{ν μ} = (m_ν ⊗ m_μ)(P_ν ⊗ moveBlock0 ν μ ⊗ P_μ)`. -/
theorem wordMul0_append : ∀ ν μ : List (Fin V.pieces),
    V.wordMul0 (ν ++ μ) =
      ocomp laws (V.tensJ (X := (ν ++ ν) ++ (μ ++ μ)) (Y := ν ++ μ) rfl rfl (V.wordMul0 ν) (V.wordMul0 μ))
        (V.tensJ (X := (ν ++ μ) ++ (ν ++ μ)) (Y := (ν ++ ν) ++ (μ ++ μ)) (by simp) (by simp)
          (projWord laws V.proj ν)
          (V.tensJ (X := (μ ++ ν) ++ μ) (Y := (ν ++ μ) ++ μ) rfl rfl (V.moveBlock0 ν μ) (projWord laws V.proj μ)))
  | [], μ => by
    have hWm := V.wordMul0_mem μ
    have hZ : R.OBimod laws (V.tensJ (X := (μ ++ []) ++ μ) (Y := ([] ++ μ) ++ μ) rfl rfl (V.moveBlock0 [] μ)
        (projWord laws V.proj μ)) :=
      V.obimod_tensJ _ _ (V.obimod_neutral (V.moveBlock0_mem [] μ)) (V.obimod_projWord0 μ)
    have e1 : HEq (V.tensJ (X := ([] ++ []) ++ (μ ++ μ)) (Y := [] ++ μ) rfl rfl (V.wordMul0 []) (V.wordMul0 μ))
        (V.wordMul0 μ) := by
      refine (V.heq_tensJ _ _ _ _).trans ?_
      show HEq (otensor laws (oid laws ([] : List (Fin R.letters))) (V.wordMul0 μ)) (V.wordMul0 μ)
      rw [oid_nil_otensor laws _ (V.obimod_neutral hWm).1]
    have e2 : HEq (V.tensJ (X := ([] ++ μ) ++ ([] ++ μ)) (Y := ([] ++ []) ++ (μ ++ μ)) (by simp) (by simp)
          (projWord laws V.proj []) (V.tensJ (X := (μ ++ []) ++ μ) (Y := ([] ++ μ) ++ μ) rfl rfl (V.moveBlock0 [] μ)
            (projWord laws V.proj μ)))
        (projWord laws V.proj (μ ++ μ)) := by
      refine (V.heq_tensJ _ _ _ _).trans ?_
      have z1 : HEq (otensor laws (oid laws ([] : List (Fin R.letters)))
          (V.tensJ (X := (μ ++ []) ++ μ) (Y := ([] ++ μ) ++ μ) rfl rfl (V.moveBlock0 [] μ) (projWord laws V.proj μ)))
          (V.tensJ (X := (μ ++ []) ++ μ) (Y := ([] ++ μ) ++ μ) rfl rfl (V.moveBlock0 [] μ) (projWord laws V.proj μ)) := by
        rw [oid_nil_otensor laws _ hZ.1]
      refine z1.trans ((V.heq_tensJ _ _ _ _).trans ?_)
      refine (heq_otensor (by simp) rfl rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
      exact (V.heq_projWord_append μ μ).symm
    apply eq_of_heq
    refine HEq.symm ((heq_ocomp (by simp) (by simp) rfl e1 e2).trans ?_)
    exact heq_of_eq (V.ocomp_projWord_neutral hWm)
  | a :: n, μ => by
    have ih := wordMul0_append n μ
    have hm := V.neutral_mul a
    have hWn := V.wordMul0_mem n
    have hWm := V.wordMul0_mem μ
    have hMB := V.moveBlock0_mem n μ
    have hln := V.mlc_mem a n
    have hlm := V.mlc_mem a μ
    -- the three factors of the common form `D ∘ T ∘ A`
    obtain ⟨A, hA⟩ : ∃ A : R.OMap (R.jflat V.base ((a :: (n ++ μ)) ++ (a :: (n ++ μ))))
        (R.jflat V.base ([a] ++ ((n ++ [a]) ++ ((μ ++ n) ++ μ)))),
        A = V.tensJ (by simp) (by simp) (projWord laws V.proj [a])
          (V.tensJ (X := n ++ (μ ++ a :: (n ++ μ))) (Y := n ++ (a :: (μ ++ (n ++ μ)))) rfl rfl
            (projWord laws V.proj n)
            (V.tensJ (X := μ ++ a :: (n ++ μ)) (Y := a :: (μ ++ (n ++ μ))) (by simp) rfl (V.mlc a μ)
              (projWord laws V.proj (n ++ μ)))) := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T : R.OMap (R.jflat V.base ([a] ++ ((n ++ [a]) ++ ((μ ++ n) ++ μ))))
        (R.jflat V.base ([a] ++ ((a :: n) ++ ((n ++ μ) ++ μ)))),
        T = V.tensJ rfl rfl (projWord laws V.proj [a])
          (V.tensJ rfl rfl (V.mlc a n) (V.tensJ rfl rfl (V.moveBlock0 n μ) (projWord laws V.proj μ))) := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D : R.OMap (R.jflat V.base ([a] ++ ((a :: n) ++ ((n ++ μ) ++ μ))))
        (R.jflat V.base (a :: (n ++ μ))),
        D = V.tensJ (by simp) rfl (V.mul0 a)
          (V.tensJ (X := n ++ (n ++ (μ ++ μ))) (Y := n ++ μ) (by simp) rfl (V.wordMul0 n) (V.wordMul0 μ)) := ⟨_, rfl⟩
    -- the left side in four factors
    have hL : HEq (V.wordMul0 ((a :: n) ++ μ)) (ocomp laws D (ocomp laws T A)) := by
      show HEq (V.wordMul0 (a :: (n ++ μ))) _
      rw [V.wordMul0_cons_tensJ a (n ++ μ), ih, V.moveLeft0_eq_tensJ a (n ++ μ) (n ++ μ), V.mlc_append a n μ]
      have bE : R.OBimod laws (V.tensJ (X := (n ++ n) ++ (μ ++ μ)) (Y := n ++ μ) rfl rfl (V.wordMul0 n)
          (V.wordMul0 μ)) := V.obimod_tensJ _ _ (V.obimod_neutral hWn) (V.obimod_neutral hWm)
      have bH : R.OBimod laws (V.tensJ (X := (n ++ μ) ++ [a]) (Y := (n ++ [a]) ++ μ) (by simp) (by simp)
          (projWord laws V.proj n) (V.mlc a μ)) := V.obimod_tensJ _ _ (V.obimod_projWord0 n) (V.obimod_neutral hlm)
      have bG : R.OBimod laws (V.tensJ (X := ((n ++ [a]) ++ μ) ++ (n ++ μ)) (Y := a :: ((n ++ μ) ++ (n ++ μ))) rfl
          (by simp) (V.tensJ (X := (n ++ [a]) ++ μ) (Y := a :: (n ++ μ)) rfl rfl (V.mlc a n) (projWord laws V.proj μ))
          (projWord laws V.proj (n ++ μ))) :=
        V.obimod_tensJ _ _ (V.obimod_tensJ _ _ (V.obimod_neutral hln) (V.obimod_projWord0 μ)) (V.obimod_projWord0 _)
      rw [V.tensJ_comp_r (Y := [a, a] ++ ((n ++ n) ++ (μ ++ μ))) rfl rfl rfl hm bE,
        V.tensJ_comp_l (Y := ((n ++ [a]) ++ μ) ++ (n ++ μ)) _ rfl _ bH (V.neutral_id (n ++ μ)),
        V.tensJ_proj_comp (Y := [a] ++ (((n ++ [a]) ++ μ) ++ (n ++ μ))) rfl rfl rfl bG, ← ocomp_assoc]
      refine heq_ocomp (by simp) (by simp) rfl ?h4 ?_
      case h4 =>
        rw [hD]
        exact (V.heq_tensJ_tensJ _ _ _ _ _ _ _).trans (V.heq_tensJ_tensJ _ _ _ _ _ _ _).symm
      rw [ocomp_assoc]
      refine heq_ocomp (by wsimp) (by wsimp)
        (by wsimp) ?h32 ?h1
      case h1 =>
        rw [hA]
        refine (V.heq_tensJ_tensJ _ _ _ _ _ _ _).trans (HEq.trans ?_ ((V.heq_tensJ _ _ _ _).trans
          (heq_otensor rfl rfl (by wsimp) (by wsimp) HEq.rfl
            (V.heq_tensJ_tensJ _ _ _ _ _ _ _))).symm)
        exact heq_otensor rfl rfl (by wsimp) (by wsimp) HEq.rfl
          ((heq_otensor (by wsimp) (by wsimp) rfl rfl (V.heq_tensJ _ _ _ _) HEq.rfl).trans
            (heq_otensor_assoc _ _ _))
      case h32 =>
        -- the passage of `a` past `n` and that of `n` past `μ` act on disjoint letters
        have e : ocomp laws (V.tensJ (X := [a] ++ ((a :: n) ++ ((μ ++ n) ++ μ)))
              (Y := [a] ++ ((a :: n) ++ ((n ++ μ) ++ μ))) rfl rfl (projWord laws V.proj [a])
              (V.tensJ rfl rfl (projWord laws V.proj (a :: n)) (V.tensJ rfl rfl (V.moveBlock0 n μ) (projWord laws V.proj μ))))
            (V.tensJ (X := [a] ++ ((n ++ [a]) ++ ((μ ++ n) ++ μ))) (Y := [a] ++ ((a :: n) ++ ((μ ++ n) ++ μ))) rfl rfl
              (projWord laws V.proj [a]) (V.tensJ rfl rfl (V.mlc a n) (projWord laws V.proj ((μ ++ n) ++ μ)))) = T := by
          rw [hT, ← V.tensJ_comp rfl rfl rfl (V.obimod_projWord0 [a]).2.2
              (V.obimod_tensJ _ _ (V.obimod_projWord0 (a :: n))
                (V.obimod_tensJ _ _ (V.obimod_neutral hMB) (V.obimod_projWord0 μ))).2.1,
            ← V.tensJ_comp rfl rfl rfl (V.obimod_neutral hln).2.2
              (V.obimod_tensJ _ _ (V.obimod_neutral hMB) (V.obimod_projWord0 μ)).2.1,
            V.projWord_idem', V.projWord_ocomp_neutral hln,
            V.ocomp_projWord_neutral (V.tensJ_mem _ _ hMB (V.neutral_id μ))]
        refine HEq.trans ?_ (heq_of_eq e)
        refine heq_ocomp (by wsimp) (by wsimp)
          (by wsimp) ?h3 ?h2
        case h3 =>
          refine (V.heq_tensJ _ _ _ _).trans (HEq.trans ?_ (V.heq_tensJ _ _ _ _).symm)
          refine (heq_otensor rfl rfl (by wsimp) (by wsimp)
            (V.heq_projWord_append [a] [a]) (V.heq_tensJ_tensJ _ _ _ _ _ _ _)).trans ?_
          refine (heq_otensor_assoc _ _ _).trans ?_
          refine heq_otensor rfl rfl (by wsimp) (by wsimp) HEq.rfl ?_
          refine (heq_otensor_assoc _ _ _).symm.trans ?_
          refine HEq.trans ?_ (V.heq_tensJ _ _ _ _).symm
          exact heq_otensor (by wsimp) (by wsimp) (by wsimp)
            (by wsimp) (V.heq_projWord_append [a] n).symm (V.heq_tensJ _ _ _ _).symm
        case h2 =>
          refine (V.heq_tensJ_tensJ _ _ _ _ _ _ _).trans (HEq.trans ?_ (V.heq_tensJ_tensJ _ _ _ _ _ _ _).symm)
          refine heq_otensor rfl rfl (by wsimp) (by wsimp) HEq.rfl ?_
          refine (heq_otensor (by wsimp) (by wsimp) rfl rfl (V.heq_tensJ _ _ _ _)
            HEq.rfl).trans ?_
          refine (heq_otensor_assoc _ _ _).trans ?_
          refine heq_otensor rfl rfl (by wsimp) (by wsimp) HEq.rfl ?_
          exact (V.heq_projWord_append μ (n ++ μ)).symm.trans (V.heq_projWord_of_eq (by simp))
    -- the right side in four factors
    have hR : HEq (ocomp laws (V.tensJ (X := ((a :: n) ++ (a :: n)) ++ (μ ++ μ)) (Y := (a :: n) ++ μ) rfl rfl
          (V.wordMul0 (a :: n)) (V.wordMul0 μ))
        (V.tensJ (X := ((a :: n) ++ μ) ++ ((a :: n) ++ μ)) (Y := ((a :: n) ++ (a :: n)) ++ (μ ++ μ)) (by simp)
          (by simp) (projWord laws V.proj (a :: n))
          (V.tensJ (X := (μ ++ (a :: n)) ++ μ) (Y := ((a :: n) ++ μ) ++ μ) rfl rfl (V.moveBlock0 (a :: n) μ)
            (projWord laws V.proj μ)))) (ocomp laws D (ocomp laws T A)) := by
      rw [V.wordMul0_cons_tensJ a n, V.moveLeft0_eq_tensJ a n n, V.moveBlock0_cons a n μ]
      have bF : R.OBimod laws (V.tensJ (X := [a] ++ (n ++ a :: n)) (Y := [a] ++ (a :: (n ++ n))) rfl rfl
          (projWord laws V.proj [a]) (V.tensJ (X := n ++ a :: n) (Y := a :: (n ++ n)) (by simp) (by simp)
            (V.mlc a n) (projWord laws V.proj n))) :=
        V.obimod_tensJ _ _ (V.obimod_projWord0 [a]) (V.obimod_tensJ _ _ (V.obimod_neutral hln) (V.obimod_projWord0 n))
      have bM : R.OBimod laws (V.tensJ (X := μ ++ a :: n) (Y := [a] ++ (μ ++ n)) (by simp) (by simp) (V.mlc a μ)
          (projWord laws V.proj n)) := V.obimod_tensJ _ _ (V.obimod_neutral hlm) (V.obimod_projWord0 n)
      have bQ : R.OBimod laws (V.tensJ (X := ([a] ++ (μ ++ n)) ++ μ) (Y := ((a :: n) ++ μ) ++ μ) rfl rfl
          (V.tensJ (X := [a] ++ (μ ++ n)) (Y := [a] ++ (n ++ μ)) rfl rfl (projWord laws V.proj [a]) (V.moveBlock0 n μ))
          (projWord laws V.proj μ)) :=
        V.obimod_tensJ _ _ (V.obimod_tensJ _ _ (V.obimod_projWord0 [a]) (V.obimod_neutral hMB)) (V.obimod_projWord0 μ)
      rw [V.tensJ_comp_l (Y := ([a] ++ (a :: (n ++ n))) ++ (μ ++ μ)) rfl rfl rfl bF hWm,
        V.tensJ_comp_l (Y := ([a] ++ (μ ++ n)) ++ μ) rfl rfl rfl bM (V.neutral_id μ),
        V.tensJ_proj_comp (Y := (a :: n) ++ (([a] ++ (μ ++ n)) ++ μ)) _ rfl _ bQ, ← ocomp_assoc]
      refine heq_ocomp (by wsimp) (by wsimp)
        (by wsimp) ?r4 ?_
      case r4 =>
        rw [hD]
        exact (V.heq_tensJ_tensJ' _ _ _ _ _ _ _).trans (V.heq_tensJ_tensJ _ _ _ _ _ _ _).symm
      rw [ocomp_assoc]
      refine heq_ocomp (by wsimp) (by wsimp)
        (by wsimp) ?r32 ?r1
      case r1 =>
        rw [hA]
        refine (V.heq_tensJ _ _ _ _).trans ?_
        refine (heq_otensor rfl rfl (by wsimp) (by wsimp) HEq.rfl
          (V.heq_tensJ_tensJ' _ _ _ _ _ _ _)).trans ?_
        refine (heq_otensor (by wsimp) (by wsimp) rfl rfl
          (V.heq_projWord_append [a] n) HEq.rfl).trans ?_
        refine (heq_otensor_assoc _ _ _).trans ?_
        refine HEq.trans ?_ ((V.heq_tensJ _ _ _ _).trans (heq_otensor rfl rfl (by wsimp)
          (by wsimp) HEq.rfl (V.heq_tensJ_tensJ _ _ _ _ _ _ _))).symm
        refine heq_otensor rfl rfl (by wsimp) (by wsimp) HEq.rfl ?_
        refine heq_otensor rfl rfl (by wsimp) (by wsimp) HEq.rfl ?_
        exact heq_otensor rfl rfl (by wsimp) (by wsimp) HEq.rfl
          (V.heq_projWord_append n μ).symm
      case r32 =>
        have e : ocomp laws (V.tensJ (X := [a] ++ ((n ++ [a]) ++ ((n ++ μ) ++ μ)))
              (Y := [a] ++ ((a :: n) ++ ((n ++ μ) ++ μ))) rfl rfl (projWord laws V.proj [a])
              (V.tensJ rfl rfl (V.mlc a n) (projWord laws V.proj ((n ++ μ) ++ μ))))
            (V.tensJ (X := [a] ++ ((n ++ [a]) ++ ((μ ++ n) ++ μ))) (Y := [a] ++ ((n ++ [a]) ++ ((n ++ μ) ++ μ))) rfl rfl
              (projWord laws V.proj [a])
              (V.tensJ rfl rfl (projWord laws V.proj (n ++ [a])) (V.tensJ rfl rfl (V.moveBlock0 n μ)
                (projWord laws V.proj μ)))) = T := by
          rw [hT, ← V.tensJ_comp rfl rfl rfl (V.obimod_projWord0 [a]).2.2
              (V.obimod_tensJ _ _ (V.obimod_neutral hln) (V.obimod_projWord0 _)).2.1,
            ← V.tensJ_comp rfl rfl rfl (V.obimod_projWord0 (n ++ [a])).2.2 (V.obimod_projWord0 _).2.1,
            V.projWord_idem', V.ocomp_projWord_neutral hln,
            V.projWord_ocomp_neutral (V.tensJ_mem _ _ hMB (V.neutral_id μ))]
        refine HEq.trans ?_ (heq_of_eq e)
        refine heq_ocomp (by wsimp) (by wsimp)
          (by wsimp) ?r3 ?r2
        case r3 =>
          refine (V.heq_tensJ_tensJ' _ _ _ _ _ _ _).trans (HEq.trans ?_ (V.heq_tensJ_tensJ _ _ _ _ _ _ _).symm)
          refine heq_otensor rfl rfl (by wsimp) (by wsimp) HEq.rfl ?_
          refine (heq_otensor (by wsimp) (by wsimp) rfl rfl
            (V.heq_tensJ _ _ _ _) HEq.rfl).trans ?_
          refine (heq_otensor_assoc _ _ _).trans ?_
          refine heq_otensor rfl rfl (by wsimp) (by wsimp) HEq.rfl ?_
          exact (V.heq_projWord_append n (μ ++ μ)).symm.trans (V.heq_projWord_of_eq (by simp))
        case r2 =>
          refine (V.heq_tensJ _ _ _ _).trans ?_
          refine (heq_otensor rfl rfl (by wsimp) (by wsimp) HEq.rfl
            (V.heq_tensJ_tensJ' _ _ _ _ _ _ _)).trans ?_
          refine (heq_otensor (by wsimp) (by wsimp) rfl rfl
            (V.heq_projWord_append [a] n) HEq.rfl).trans ?_
          refine (heq_otensor_assoc _ _ _).trans ?_
          refine HEq.trans ?_ ((V.heq_tensJ _ _ _ _).trans (heq_otensor rfl rfl (by wsimp)
            (by wsimp) HEq.rfl (V.heq_tensJ_tensJ _ _ _ _ _ _ _))).symm
          refine heq_otensor rfl rfl (by wsimp) (by wsimp) HEq.rfl ?_
          refine (heq_otensor_assoc _ _ _).symm.trans ?_
          exact heq_otensor (by wsimp) (by wsimp)
            (by wsimp) (by wsimp) (V.heq_projWord_append n [a]).symm
            HEq.rfl
    exact eq_of_heq (hL.trans hR.symm)

/-- **The product of tensor products of states** (Section 15): for right-linear states `x₁ x₂` of `H_ν` and `y₁` of
`H_μ`, `x₁` and `y₂` fixed by the neutral projections, when the second factor's state `x₂` is carried left past the
first factor's state `y₁` unchanged, `(x₁ ⊗ y₁)(x₂ ⊗ y₂) = (x₁ x₂) ⊗ (y₁ y₂)`. -/
theorem wordMul0_append_states (ν μ : List (Fin V.pieces)) {x₁ x₂ : R.OMap (R.jflat V.base []) (R.jflat V.base ν)}
    {y₁ y₂ : R.OMap (R.jflat V.base []) (R.jflat V.base μ)} (hx₁ : R.OLin laws x₁) (hx₂ : R.OLin laws x₂)
    (hy₁ : R.OLin laws y₁) (hPx₁ : ocomp laws (projWord laws V.proj ν) x₁ = x₁) (hPy₂ : ocomp laws (projWord laws V.proj μ) y₂ = y₂)
    (hcross : ocomp laws (V.moveBlock0 ν μ) (V.tensJ (X := [] ++ []) (Y := μ ++ ν) rfl rfl y₁ x₂) =
      V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl x₂ y₁) :
    ocomp laws (V.wordMul0 (ν ++ μ)) (V.tensJ (X := [] ++ []) (Y := (ν ++ μ) ++ (ν ++ μ)) rfl rfl
        (V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl x₁ y₁) (V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl x₂ y₂)) =
      V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl
        (ocomp laws (V.wordMul0 ν) (V.tensJ (X := [] ++ []) (Y := ν ++ ν) rfl rfl x₁ x₂))
        (ocomp laws (V.wordMul0 μ) (V.tensJ (X := [] ++ []) (Y := μ ++ μ) rfl rfl y₁ y₂)) := by
  have hMB := V.obimod_neutral (V.moveBlock0_mem ν μ)
  have hP := V.obimod_projWord0
  -- the middle factor applied to the four states
  have hFS : ocomp laws (V.tensJ (X := (ν ++ μ) ++ (ν ++ μ)) (Y := (ν ++ ν) ++ (μ ++ μ)) (by simp) (by simp)
        (projWord laws V.proj ν)
        (V.tensJ (X := (μ ++ ν) ++ μ) (Y := (ν ++ μ) ++ μ) rfl rfl (V.moveBlock0 ν μ) (projWord laws V.proj μ)))
        (V.tensJ (X := [] ++ []) (Y := (ν ++ μ) ++ (ν ++ μ)) rfl rfl
          (V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl x₁ y₁) (V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl x₂ y₂)) =
      V.tensJ (X := [] ++ []) (Y := (ν ++ ν) ++ (μ ++ μ)) rfl rfl
        (V.tensJ (X := [] ++ []) (Y := ν ++ ν) rfl rfl x₁ x₂) (V.tensJ (X := [] ++ []) (Y := μ ++ μ) rfl rfl y₁ y₂) := by
    have e : ocomp laws (V.tensJ (X := ν ++ ((μ ++ ν) ++ μ)) (Y := (ν ++ ν) ++ (μ ++ μ)) rfl (by simp)
          (projWord laws V.proj ν)
          (V.tensJ (X := (μ ++ ν) ++ μ) (Y := (ν ++ μ) ++ μ) rfl rfl (V.moveBlock0 ν μ) (projWord laws V.proj μ)))
          (V.tensJ (X := [] ++ []) (Y := ν ++ ((μ ++ ν) ++ μ)) rfl rfl x₁
            (V.tensJ (X := [] ++ []) (Y := (μ ++ ν) ++ μ) rfl rfl (V.tensJ (X := [] ++ []) (Y := μ ++ ν) rfl rfl y₁ x₂)
              y₂)) =
        V.tensJ (X := [] ++ []) (Y := (ν ++ ν) ++ (μ ++ μ)) (by simp) (by simp) x₁
          (V.tensJ (X := [] ++ []) (Y := (ν ++ μ) ++ μ) rfl rfl (V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl x₂ y₁)
            y₂) := by
      rw [← V.tensJ_comp rfl rfl (by simp) hx₁ (V.obimod_tensJ _ _ hMB (hP μ)).2.1,
        ← V.tensJ_comp rfl rfl rfl (V.olin_tensJ _ _ hy₁ hx₂) (hP μ).2.1, hPx₁, hPy₂, hcross]
    have k1 : HEq (V.tensJ (X := (ν ++ μ) ++ (ν ++ μ)) (Y := (ν ++ ν) ++ (μ ++ μ)) (by simp) (by simp)
          (projWord laws V.proj ν)
          (V.tensJ (X := (μ ++ ν) ++ μ) (Y := (ν ++ μ) ++ μ) rfl rfl (V.moveBlock0 ν μ) (projWord laws V.proj μ)))
        (V.tensJ (X := ν ++ ((μ ++ ν) ++ μ)) (Y := (ν ++ ν) ++ (μ ++ μ)) rfl (by simp)
          (projWord laws V.proj ν)
          (V.tensJ (X := (μ ++ ν) ++ μ) (Y := (ν ++ μ) ++ μ) rfl rfl (V.moveBlock0 ν μ) (projWord laws V.proj μ))) :=
      (V.heq_tensJ _ _ _ _).trans (V.heq_tensJ _ _ _ _).symm
    have k2 : HEq (V.tensJ (X := [] ++ []) (Y := (ν ++ μ) ++ (ν ++ μ)) rfl rfl
          (V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl x₁ y₁) (V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl x₂ y₂))
        (V.tensJ (X := [] ++ []) (Y := ν ++ ((μ ++ ν) ++ μ)) rfl rfl x₁
          (V.tensJ (X := [] ++ []) (Y := (μ ++ ν) ++ μ) rfl rfl (V.tensJ (X := [] ++ []) (Y := μ ++ ν) rfl rfl y₁ x₂)
            y₂)) := by
      refine (V.heq_tensJ _ _ _ _).trans ?_
      refine (heq_otensor rfl (by wsimp) rfl (by wsimp) (V.heq_tensJ _ _ _ _) (V.heq_tensJ _ _ _ _)).trans ?_
      refine (heq_otensor_assoc _ _ _).trans ?_
      refine HEq.trans ?_ ((V.heq_tensJ _ _ _ _).trans (heq_otensor rfl rfl rfl (by wsimp) HEq.rfl
        (V.heq_tensJ_tensJ' _ _ _ _ _ _ _))).symm
      exact heq_otensor rfl rfl rfl (by wsimp) HEq.rfl HEq.rfl
    have k3 : HEq (V.tensJ (X := [] ++ []) (Y := (ν ++ ν) ++ (μ ++ μ)) (by simp) (by simp) x₁
          (V.tensJ (X := [] ++ []) (Y := (ν ++ μ) ++ μ) rfl rfl (V.tensJ (X := [] ++ []) (Y := ν ++ μ) rfl rfl x₂ y₁)
            y₂))
        (V.tensJ (X := [] ++ []) (Y := (ν ++ ν) ++ (μ ++ μ)) rfl rfl
          (V.tensJ (X := [] ++ []) (Y := ν ++ ν) rfl rfl x₁ x₂) (V.tensJ (X := [] ++ []) (Y := μ ++ μ) rfl rfl y₁ y₂)) := by
      refine (V.heq_tensJ _ _ _ _).trans ?_
      refine (heq_otensor rfl rfl rfl (by wsimp) HEq.rfl (V.heq_tensJ_tensJ' _ _ _ _ _ _ _)).trans ?_
      refine HEq.trans ?_ ((V.heq_tensJ _ _ _ _).trans (heq_otensor rfl (by wsimp) rfl (by wsimp)
        (V.heq_tensJ _ _ _ _) (V.heq_tensJ _ _ _ _))).symm
      exact (heq_otensor_assoc _ _ _).symm
    exact eq_of_heq ((heq_ocomp rfl (by simp) rfl k1 k2).trans ((heq_of_eq e).trans k3))
  rw [V.wordMul0_append ν μ, ← ocomp_assoc, hFS,
    ← V.tensJ_comp rfl rfl rfl (V.olin_tensJ _ _ hx₁ hx₂) (V.obimod_neutral (V.wordMul0_mem μ)).2.1]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
