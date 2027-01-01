module

public import SymPlGH.Evaluation.Odd.Record.TransportPasses

/-!
# The right multiplication by a central element on a piece, read in the letter algebra

Lemma 15.17 and its proof (its vector is `M_k θ` with `θ` the bend of `Θ` and
`M_k = 1_b ⊗ k 1_{b^∨}` the middle cut, an actual vector on the neutral range; the right
multiplication by a central `k` commutes with every right `R`-linear endomorphism, so it is crossed-central in
`H_Y`).

For a reader `Θ` of a letter `b` and a central `k`, the vector in the letter algebra `[b, b^v]` of the right
multiplication by `k` on the piece is the bend `θ_k = (Θ k ⊗ 1) η` of `Θ k`; it is the middle cut `M_k = 1 ⊗ k 1` of
the unit `θ = (Θ ⊗ 1) η` of the piece (`letterBend_rcut`). Its left and right multiplications are `L_θ M_k` and
`M_k R_θ` (`physLMul_bent_rcut`, `physRMul_bent_rcut`), and `M_k` commutes with `L_θ` and `R_θ`; so after the corner
`C = L_θ R_θ` of the piece both are `C M_k` (`letterCorner_physLMul_bent_rcut`, `letterCorner_physRMul_bent_rcut`):
the vector `θ_k` is central in the letter algebra of the piece. For an idempotent `k` it is idempotent
(`stateMul_bent_rcut_self`). The corner sends the cup to `θ` (`letterCorner_ocup`).

The bend is undone by the cap, `(1 ⊗ cap)(θ ⊗ 1) = Θ` (`unbend_letterBend`), so it is injective on bimodule maps
(`letterBend_injective`), and a bimodule map with zero mate is zero (`eq_zero_of_mateLetter_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {b : Fin R.letters}

variable (laws) in
/-- **The middle cut of a letter algebra** by `k`: `1 ⊗ k 1` on `[b, b^v]`, the cut between the letter and its
dual. -/
def middleCut (b : Fin R.letters) (k : R.Reg → L.K) : R.OMap [b, R.dual b] [b, R.dual b] :=
  otensor laws (oid laws [b]) (ocut R k (oid laws [R.dual b]))

/-- The mate of a bimodule map is a bimodule map. -/
theorem obimod_mateLetter {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) : R.OBimod laws (mateLetter laws b Θ) := by
  unfold mateLetter
  exact obimod_ocast _ _ (obimod_ocomp (obimod_ocast _ _ (obimod_otensor (obimod_ocap laws b) (obimod_oid laws _)))
    (obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_otensor hΘ (obimod_oid laws _)))
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_ocup laws b)))))

/-- The middle cut by a central element is a bimodule map. -/
theorem obimod_middleCut {k : R.Reg → L.K} (hk : R.IsCentral k) : R.OBimod laws (middleCut laws b k) :=
  obimod_otensor (obimod_oid laws _) (obimod_ocut hk (obimod_oid laws _))

/-- **The bend of the right cut is the middle cut of the bend**: `(Θ k ⊗ 1) η = M_k (Θ ⊗ 1) η`. -/
theorem letterBend_rcut {Θ : R.OMap [b] [b]} {k : R.Reg → L.K} (hk : R.IsCentral k) (hΘ : R.OBimod laws Θ) :
    letterBend laws b (rcut laws k Θ) = ocomp laws (middleCut laws b k) (letterBend laws b Θ) := by
  have hc : R.OBimod laws (ocut R k (oid laws [R.dual b])) := obimod_ocut hk (obimod_oid laws _)
  show ocomp laws (otensor laws (rcut laws k Θ) (oid laws [R.dual b])) (ocup laws b) =
    ocomp laws (otensor laws (oid laws [b]) (ocut R k (oid laws [R.dual b])))
      (ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b))
  rw [otensor_rcut_left laws hk _ _ (leftLinear_oid laws _), ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ hΘ hc, ocomp_oid_left laws _ hΘ.1, ocomp_oid_right]

/-- **Left multiplication by the bend of a right cut**: `L_{θ_k} = L_θ M_k`. -/
theorem physLMul_bent_rcut (snake : R.Snake) {Θ : R.OMap [b] [b]} {k : R.Reg → L.K} (hk : R.IsCentral k)
    (hΘ : R.OBimod laws Θ) :
    physLMul laws b (letterBend laws b (rcut laws k Θ)) =
      ocomp laws (physLMul laws b (letterBend laws b Θ)) (middleCut laws b k) := by
  have hc : R.OBimod laws (ocut R k (oid laws [R.dual b])) := obimod_ocut hk (obimod_oid laws _)
  have e1 : physLMul laws b (letterBend laws b (rcut laws k Θ)) = otensor laws (rcut laws k Θ) (oid laws [R.dual b]) :=
    physLMul_bent snake (obimod_rcut hk hΘ)
  have e2 : physLMul laws b (letterBend laws b Θ) = otensor laws Θ (oid laws [R.dual b]) := physLMul_bent snake hΘ
  rw [e1, e2, otensor_rcut_left laws hk _ _ (leftLinear_oid laws _)]
  unfold middleCut
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
    ocomp_oid_left laws _ hc.1]

/-- **Right multiplication by the bend of a right cut**: `R_{θ_k} = M_k R_θ`. -/
theorem physRMul_bent_rcut {Θ : R.OMap [b] [b]} {k : R.Reg → L.K} (hk : R.IsCentral k) (hΘ : R.OBimod laws Θ) :
    physRMul laws b (letterBend laws b (rcut laws k Θ)) =
      ocomp laws (middleCut laws b k) (physRMul laws b (letterBend laws b Θ)) := by
  have hc : R.OBimod laws (ocut R k (oid laws [R.dual b])) := obimod_ocut hk (obimod_oid laws _)
  rw [physRMul_bent (obimod_rcut hk hΘ), physRMul_bent hΘ, mateLetter_rcut hk hΘ]
  unfold middleCut
  rw [← oid_otensor_ocomp _ _ hc, ← ocut_ocomp, ocomp_oid_left laws _ (leftLinear_mateLetter laws _ _)]

/-- The middle cut commutes with left multiplication by the bend of a map. -/
theorem middleCut_physLMul_bent (snake : R.Snake) {Θ : R.OMap [b] [b]} {k : R.Reg → L.K} (hk : R.IsCentral k)
    (hΘ : R.OBimod laws Θ) :
    ocomp laws (middleCut laws b k) (physLMul laws b (letterBend laws b Θ)) =
      ocomp laws (physLMul laws b (letterBend laws b Θ)) (middleCut laws b k) := by
  have hc : R.OBimod laws (ocut R k (oid laws [R.dual b])) := obimod_ocut hk (obimod_oid laws _)
  have e2 : physLMul laws b (letterBend laws b Θ) = otensor laws Θ (oid laws [R.dual b]) := physLMul_bent snake hΘ
  rw [e2]
  unfold middleCut
  have l : ocomp laws (otensor laws (oid laws [b]) (ocut R k (oid laws [R.dual b])))
      (otensor laws Θ (oid laws [R.dual b])) = otensor laws Θ (ocut R k (oid laws [R.dual b])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hΘ hc, ocomp_oid_left laws _ hΘ.1, ocomp_oid_right]
  have r : ocomp laws (otensor laws Θ (oid laws [R.dual b]))
      (otensor laws (oid laws [b]) (ocut R k (oid laws [R.dual b]))) =
        otensor laws Θ (ocut R k (oid laws [R.dual b])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hc.1]
  exact l.trans r.symm

/-- The middle cut commutes with right multiplication by the bend of a map. -/
theorem middleCut_physRMul_bent {Θ : R.OMap [b] [b]} {k : R.Reg → L.K} (hk : R.IsCentral k)
    (hΘ : R.OBimod laws Θ) :
    ocomp laws (middleCut laws b k) (physRMul laws b (letterBend laws b Θ)) =
      ocomp laws (physRMul laws b (letterBend laws b Θ)) (middleCut laws b k) := by
  have hc : R.OBimod laws (ocut R k (oid laws [R.dual b])) := obimod_ocut hk (obimod_oid laws _)
  rw [physRMul_bent hΘ]
  unfold middleCut
  rw [← oid_otensor_ocomp _ _ hc, ← oid_otensor_ocomp _ _ (obimod_mateLetter hΘ), ← ocut_ocomp,
    ocomp_ocut_right laws hk _ _ (leftLinear_mateLetter laws _ _) (obimod_mateLetter hΘ).2.1,
    ocomp_oid_left laws _ (leftLinear_mateLetter laws _ _), ocomp_oid_right]

/-- The middle cut by a central idempotent is idempotent. -/
theorem middleCut_idem {k : R.Reg → L.K} (hk : R.IsCentral k) (hkk : R.prod k k = k) :
    ocomp laws (middleCut laws b k) (middleCut laws b k) = middleCut laws b k := by
  have hc : R.OBimod laws (ocut R k (oid laws [R.dual b])) := obimod_ocut hk (obimod_oid laws _)
  unfold middleCut
  rw [← oid_otensor_ocomp _ _ hc, ← ocut_ocomp, ocomp_oid_left laws _ hc.1, ocut_ocut laws, hkk]

/-- **The vector of the right multiplication by an idempotent `k` is idempotent**: `θ_k θ_k = θ_k`. -/
theorem stateMul_bent_rcut_self (snake : R.Snake) {Θ : R.OMap [b] [b]} {k : R.Reg → L.K} (hk : R.IsCentral k)
    (hkk : R.prod k k = k) (hΘ : R.OBimod laws Θ) (hΘi : ocomp laws Θ Θ = Θ) :
    stateMul laws b (letterBend laws b (rcut laws k Θ)) (letterBend laws b (rcut laws k Θ)) =
      letterBend laws b (rcut laws k Θ) := by
  have hb : R.OBimod laws (letterBend laws b (rcut laws k Θ)) := obimod_bent (obimod_rcut hk hΘ)
  have hθ : R.OBimod laws (letterBend laws b Θ) := obimod_bent hΘ
  have hs : stateMul laws b (letterBend laws b Θ) (letterBend laws b Θ) = letterBend laws b Θ :=
    stateMul_bent_self snake hΘ hΘi
  rw [← physLMul_ocomp_state _ hb.1, physLMul_bent_rcut snake hk hΘ, letterBend_rcut hk hΘ]
  have e1 : ocomp laws (ocomp laws (physLMul laws b (letterBend laws b Θ)) (middleCut laws b k))
      (ocomp laws (middleCut laws b k) (letterBend laws b Θ)) =
      ocomp laws (middleCut laws b k) (ocomp laws (physLMul laws b (letterBend laws b Θ)) (letterBend laws b Θ)) := by
    rw [ocomp_assoc, ← ocomp_assoc laws (physLMul laws b (letterBend laws b Θ)), middleCut_idem hk hkk,
      ← middleCut_physLMul_bent snake hk hΘ, ocomp_assoc]
  rw [e1, physLMul_ocomp_state _ hθ.1, hs]

/-- **The corner absorbs left multiplication by its state**: `Q L_θ = Q`. -/
theorem letterCorner_physLMul_self {θ : R.OMap [] [b, R.dual b]} (hθ : R.OBimod laws θ)
    (hθθ : stateMul laws b θ θ = θ) :
    ocomp laws (letterCorner laws b θ) (physLMul laws b θ) = letterCorner laws b θ := by
  unfold letterCorner
  rw [← ocomp_assoc, ← physLMul_physRMul_comm hθ hθ, ocomp_assoc, physLMul_comp hθ hθ, hθθ]

/-- **The corner absorbs right multiplication by its state**: `Q R_θ = Q`. -/
theorem letterCorner_physRMul_self {θ : R.OMap [] [b, R.dual b]} (hθ : R.OBimod laws θ)
    (hθθ : stateMul laws b θ θ = θ) :
    ocomp laws (letterCorner laws b θ) (physRMul laws b θ) = letterCorner laws b θ := by
  unfold letterCorner
  rw [← ocomp_assoc, physRMul_comp hθ hθ, hθθ]

/-- **After the corner, left multiplication by `θ_k` is the middle cut**: `Q L_{θ_k} = Q M_k`. -/
theorem letterCorner_physLMul_bent_rcut (snake : R.Snake) {Θ : R.OMap [b] [b]} {k : R.Reg → L.K}
    (hk : R.IsCentral k) (hΘ : R.OBimod laws Θ) (hΘi : ocomp laws Θ Θ = Θ) :
    ocomp laws (letterCorner laws b (letterBend laws b Θ)) (physLMul laws b (letterBend laws b (rcut laws k Θ))) =
      ocomp laws (letterCorner laws b (letterBend laws b Θ)) (middleCut laws b k) := by
  have hθ : R.OBimod laws (letterBend laws b Θ) := obimod_bent hΘ
  have hs : stateMul laws b (letterBend laws b Θ) (letterBend laws b Θ) = letterBend laws b Θ :=
    stateMul_bent_self snake hΘ hΘi
  rw [physLMul_bent_rcut snake hk hΘ, ocomp_assoc, letterCorner_physLMul_self hθ hs]

/-- **After the corner, right multiplication by `θ_k` is the middle cut**: `Q R_{θ_k} = Q M_k`. -/
theorem letterCorner_physRMul_bent_rcut (snake : R.Snake) {Θ : R.OMap [b] [b]} {k : R.Reg → L.K}
    (hk : R.IsCentral k) (hΘ : R.OBimod laws Θ) (hΘi : ocomp laws Θ Θ = Θ) :
    ocomp laws (letterCorner laws b (letterBend laws b Θ)) (physRMul laws b (letterBend laws b (rcut laws k Θ))) =
      ocomp laws (letterCorner laws b (letterBend laws b Θ)) (middleCut laws b k) := by
  have hθ : R.OBimod laws (letterBend laws b Θ) := obimod_bent hΘ
  have hs : stateMul laws b (letterBend laws b Θ) (letterBend laws b Θ) = letterBend laws b Θ :=
    stateMul_bent_self snake hΘ hΘi
  rw [physRMul_bent_rcut hk hΘ, middleCut_physRMul_bent hk hΘ, ocomp_assoc, letterCorner_physRMul_self hθ hs]

/-- **The corner at an idempotent state sends the cup to the state**: `θ η θ = θ`. -/
theorem letterCorner_ocup (snake : R.Snake) {θ : R.OMap [] [b, R.dual b]} (hθ : R.OBimod laws θ)
    (hθθ : stateMul laws b θ θ = θ) : ocomp laws (letterCorner laws b θ) (ocup laws b) = θ := by
  have hη : physLMul laws b (ocup laws b) = oid laws [b, R.dual b] := phys_unitL laws b snake
  unfold letterCorner
  rw [← ocomp_assoc, physRMul_ocomp_state hθ (obimod_ocup laws b), ← physLMul_ocomp_state _ hθ.1, hη,
    ocomp_oid_left laws _ hθ.1, physLMul_ocomp_state _ hθ.1, hθθ]

/-- The cut by a central element passes the bend: `(e Θ ⊗ 1) η = e (Θ ⊗ 1) η`. -/
theorem letterBend_ocut {Θ : R.OMap [b] [b]} {e : R.Reg → L.K} (he : R.IsCentral e) :
    letterBend laws b (ocut R e Θ) = ocut R e (letterBend laws b Θ) := by
  unfold letterBend
  rw [otensor_ocut_left laws he, ← ocut_ocomp]

/-- **The bend is undone by the cap**: `(1 ⊗ cap)((Θ ⊗ 1) η ⊗ 1) = Θ` (the snake identity on the letter). -/
theorem unbend_letterBend (snake : R.Snake) {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) :
    ocomp laws (u := [b]) (v := [b, R.dual b, b]) (w := [b])
        (otensor laws (u := [b]) (v := [b]) (u' := [R.dual b, b]) (v' := []) (oid laws [b]) (ocap laws b))
        (otensor laws (u := []) (v := [b, R.dual b]) (u' := [b]) (v' := [b]) (letterBend laws b Θ) (oid laws [b])) =
      Θ := by
  have hcup := obimod_ocup laws b
  have hcap := obimod_ocap laws b
  have s1 : otensor laws (u := []) (v := [b, R.dual b]) (u' := [b]) (v' := [b]) (letterBend laws b Θ) (oid laws [b]) =
      ocomp laws (u := [b]) (v := [b, R.dual b, b]) (w := [b, R.dual b, b])
        (otensor laws (u := [b, R.dual b]) (v := [b, R.dual b]) (u' := [b]) (v' := [b])
          (otensor laws (u := [b]) (v := [b]) (u' := [R.dual b]) (v' := [R.dual b]) Θ (oid laws [R.dual b]))
          (oid laws [b]))
        (otensor laws (u := []) (v := [b, R.dual b]) (u' := [b]) (v' := [b]) (ocup laws b) (oid laws [b])) :=
    otensor_ocomp_oid _ _ hcup [b]
  have a1 : otensor laws (u := [b, R.dual b]) (v := [b, R.dual b]) (u' := [b]) (v' := [b])
        (otensor laws (u := [b]) (v := [b]) (u' := [R.dual b]) (v' := [R.dual b]) Θ (oid laws [R.dual b]))
        (oid laws [b]) =
      otensor laws (u := [b]) (v := [b]) (u' := [R.dual b, b]) (v' := [R.dual b, b]) Θ (oid laws [R.dual b, b]) := by
    apply eq_of_heq
    refine (heq_otensor_assoc Θ (oid laws [R.dual b]) (oid laws [b])).trans ?_
    rw [otensor_oid_oid]
    exact HEq.rfl
  have s2 : ocomp laws (u := [b, R.dual b, b]) (v := [b, R.dual b, b]) (w := [b])
        (otensor laws (u := [b]) (v := [b]) (u' := [R.dual b, b]) (v' := []) (oid laws [b]) (ocap laws b))
        (otensor laws (u := [b, R.dual b]) (v := [b, R.dual b]) (u' := [b]) (v' := [b])
          (otensor laws (u := [b]) (v := [b]) (u' := [R.dual b]) (v' := [R.dual b]) Θ (oid laws [R.dual b]))
          (oid laws [b])) =
      ocomp laws (u := [b, R.dual b, b]) (v := [b]) (w := [b])
        (otensor laws (u := [b]) (v := [b]) (u' := []) (v' := []) Θ (oid laws []))
        (otensor laws (u := [b]) (v := [b]) (u' := [R.dual b, b]) (v' := []) (oid laws [b]) (ocap laws b)) := by
    rw [a1]
    exact (ocomp_oid_otensor_otensor_oid Θ (ocap laws b) hΘ hcap).trans
      (ocomp_otensor_oid_oid_otensor Θ (ocap laws b) hcap).symm
  have s3 : ocomp laws (u := [b]) (v := [b, R.dual b, b]) (w := [b])
        (otensor laws (u := [b]) (v := [b]) (u' := [R.dual b, b]) (v' := []) (oid laws [b]) (ocap laws b))
        (otensor laws (u := []) (v := [b, R.dual b]) (u' := [b]) (v' := [b]) (ocup laws b) (oid laws [b])) =
      oid laws [b] :=
    snake_opened laws snake b
  have s4 : otensor laws (u := [b]) (v := [b]) (u' := []) (v' := []) Θ (oid laws []) = Θ := by
    rw [otensor_oid_nil laws Θ hΘ.1]
    exact eq_of_heq (heq_ocast _ _ _)
  rw [s1, ocomp_assoc, s2, ← ocomp_assoc, s3, ocomp_oid_right, s4]

/-- **The bend is injective on bimodule maps** (by the snake identity). -/
theorem letterBend_injective (snake : R.Snake) {Θ Θ' : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ)
    (hΘ' : R.OBimod laws Θ') (h : letterBend laws b Θ = letterBend laws b Θ') : Θ = Θ' := by
  have h1 := unbend_letterBend snake hΘ
  have h2 := unbend_letterBend snake hΘ'
  rw [h] at h1
  exact h1.symm.trans h2

/-- A bimodule map with zero bend is zero. -/
theorem eq_zero_of_letterBend_eq_zero (snake : R.Snake) {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ)
    (h : letterBend laws b Θ = 0) : Θ = 0 := by
  have h1 := unbend_letterBend snake hΘ
  rw [h, otensor_zero_left, ocomp_zero_right] at h1
  exact h1.symm

/-- **A bimodule map with zero mate is zero**: `R_θ = 1 ⊗ Θ^∨` and `θ = R_θ η`. -/
theorem eq_zero_of_mateLetter_eq_zero (snake : R.Snake) {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ)
    (h : mateLetter laws b Θ = 0) : Θ = 0 := by
  have hθ : R.OBimod laws (letterBend laws b Θ) := obimod_bent hΘ
  have hη : physLMul laws b (ocup laws b) = oid laws [b, R.dual b] := phys_unitL laws b snake
  have e1 : ocomp laws (physRMul laws b (letterBend laws b Θ)) (ocup laws b) = letterBend laws b Θ := by
    rw [physRMul_ocomp_state hθ (obimod_ocup laws b), ← physLMul_ocomp_state _ hθ.1, hη, ocomp_oid_left laws _ hθ.1]
  rw [physRMul_bent hΘ, h, otensor_zero_right, ocomp_zero_left] at e1
  exact eq_zero_of_letterBend_eq_zero snake hΘ e1.symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
