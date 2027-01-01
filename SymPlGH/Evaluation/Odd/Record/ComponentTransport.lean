module

public import SymPlGH.Evaluation.Odd.Record.NeutralCategory
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyTransport
public import SymPlGH.Evaluation.Odd.Record.NeutralWord
public import SymPlGH.Evaluation.Odd.Record.LetterLawsWords
public import SymPlGH.Evaluation.Odd.Record.MiddleCut
public import SymPlGH.Evaluation.Odd.Record.Support.SupportProjections
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceDual
public import SymPlGH.Evaluation.Odd.Record.LiveMaps

/-!
# The transport of the components through the pieces

Lemma 15.17 (on every verifying component H_Y is the matrix superalgebra End(S_Y)), Theorem 15.20 and Lemma 15.17
(the dual pieces and the mates of the readers).

The vector of the right multiplication by a central idempotent `k` on a piece `a` is the bend
`θ_k = (Θ_a k ⊗ 1) η` (`VerificationData.bentRcut`). On a neutral range `Q` inside the corner of the piece the vector
`θ_k` is central and, for idempotent `k`, idempotent in the letter algebra (`physMul_proj_bent_rcut_comm`,
`physMul_proj_bent_rcut_self`), and the compressed unit is the unit `θ` of the piece (`proj_ocup_eq_bent`). At a
component `e` with its verification data the reading of `e θ_k` commutes with every element of `End(S_a)`, so it is
zero or the unit (`eq_smul_siteUnit_of_mul_comm`, `VerificationData.NMor.eq_zero_or_unit_of_central`); the bend
being injective, `e Θ k` is zero or `e Θ` (`VerificationData.reader_rcut_eq_zero_or`,
`VerificationData.zeroOrSelf_reader`). Here the full centre of `End(S_a)` is used, the vector being central for the
ordinary product; the text uses the even supercentre of the graded-simple `H_Y`.

Over a decomposition of the unit into components (`VerComponents`) this relation (`VerComponents.ZeroOrSelf`) gives,
at a component `e` with `e Θ ≠ 0`, one component `k` with `e Θ k = e Θ` (`VerComponents.exists_move`). The relation
at `k` for the mate `Θ^∨`, which the dual pieces carry (`VerComponents.zeroOrSelf_mate`), kills `e' Θ k` for the other
components `e'`, since `(e' Θ k)^∨ = k Θ^∨ e'`; so `e Θ = Θ k` (`VerComponents.ocut_eq_rcut_of_dual`). On a class of
components closed under the components so reached this is the transport `h Y = Y k`
(`VerComponents.exists_transport`); on all components, the moves of `ComponentMoves` (`ComponentMoves.ofZeroOrSelf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SiteIdx WordSiteIdx SiteMatrix siteKron siteMul siteUnit
  siteAppendEquiv)
open RecordDatum
open scoped BigOperators Kronecker

section Site

variable {S : SiteAlphabet} {t : Fin S.types}

/-- Left multiplication by a state of a site, in coordinates: `E_{ab}` goes to `Y E_{ab}`. -/
theorem siteMul_kron_left_apply (Y : SiteMatrix ℂ S [] [t]) (y x : WordSiteIdx S [t]) :
    (siteMul (𝕜 := ℂ) t * (show SiteMatrix ℂ S [t] [t, t] from siteKron Y (1 : SiteMatrix ℂ S [t] [t]))) y x =
      if y.1.2 = x.1.2 then Y ((y.1.1, x.1.1), ()) () else 0 := by
  obtain ⟨⟨y1, y2⟩, ⟨⟩⟩ := y
  obtain ⟨⟨x1, x2⟩, ⟨⟩⟩ := x
  simp only [Matrix.mul_apply, siteMul, siteKron, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (((y1, x1), ((x1, x2), ())) : WordSiteIdx S [t, t])]
  · simp only [siteAppendEquiv, Equiv.trans_apply, Equiv.prodAssoc_symm_apply]
    by_cases h : y2 = x2 <;> simp [h]
  · rintro ⟨⟨z1, z2⟩, ⟨⟨w1, w2⟩, ⟨⟩⟩⟩ _ hz
    simp only [siteAppendEquiv, Equiv.trans_apply, Equiv.prodAssoc_symm_apply]
    by_cases hw : (w1, w2) = (x1, x2)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hw
      have : ¬ (z2 = w1 ∧ y1 = z1 ∧ y2 = w2) := by
        rintro ⟨rfl, rfl, rfl⟩
        exact hz rfl
      simp [this]
    · simp [hw]
  · simp

/-- Right multiplication by a state of a site, in coordinates: `E_{ab}` goes to `E_{ab} Y`. -/
theorem siteMul_kron_right_apply (Y : SiteMatrix ℂ S [] [t]) (y x : WordSiteIdx S [t]) :
    (siteMul (𝕜 := ℂ) t * (show SiteMatrix ℂ S [t] [t, t] from siteKron (1 : SiteMatrix ℂ S [t] [t]) Y)) y x =
      if y.1.1 = x.1.1 then Y ((x.1.2, y.1.2), ()) () else 0 := by
  obtain ⟨⟨y1, y2⟩, ⟨⟩⟩ := y
  obtain ⟨⟨x1, x2⟩, ⟨⟩⟩ := x
  simp only [Matrix.mul_apply, siteMul, siteKron, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (((x1, x2), ((x2, y2), ())) : WordSiteIdx S [t, t])]
  · simp only [siteAppendEquiv, Equiv.trans_apply, Equiv.prodAssoc_symm_apply]
    by_cases h : y1 = x1 <;> simp [h]
  · rintro ⟨⟨z1, z2⟩, ⟨⟨w1, w2⟩, ⟨⟩⟩⟩ _ hz
    simp only [siteAppendEquiv, Equiv.trans_apply, Equiv.prodAssoc_symm_apply]
    by_cases hw : (z1, z2) = (x1, x2)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hw
      have : ¬ (z2 = w1 ∧ y1 = z1 ∧ y2 = w2) := by
        rintro ⟨rfl, rfl, rfl⟩
        exact hz rfl
      simp [this]
    · simp [hw]
  · simp

/-- **A state of a site commuting with every element is a scalar multiple of the unit.** -/
theorem eq_smul_siteUnit_of_mul_comm (Y : SiteMatrix ℂ S [] [t])
    (h : siteMul (𝕜 := ℂ) t * (show SiteMatrix ℂ S [t] [t, t] from siteKron Y (1 : SiteMatrix ℂ S [t] [t])) =
      siteMul (𝕜 := ℂ) t * (show SiteMatrix ℂ S [t] [t, t] from siteKron (1 : SiteMatrix ℂ S [t] [t]) Y)) :
    ∃ c : ℂ, Y = c • siteUnit t := by
  have key : ∀ i k j l : Fin (S.spin t),
      (if j = l then Y ((i, k), ()) () else 0) = (if i = k then Y ((l, j), ()) () else 0) := by
    intro i k j l
    have := congrFun (congrFun h ((i, j), ())) ((k, l), ())
    rw [siteMul_kron_left_apply, siteMul_kron_right_apply] at this
    exact this
  by_cases hn : Nonempty (Fin (S.spin t))
  · obtain ⟨i₀⟩ := hn
    refine ⟨Y ((i₀, i₀), ()) (), ?_⟩
    ext ⟨⟨i, k⟩, ⟨⟩⟩ ⟨⟩
    simp only [Matrix.smul_apply, siteUnit, Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hik : i = k
    · subst hik
      have := key i₀ i₀ i i
      simp only [eq_self, ite_true] at this
      simp only [eq_self, ite_true]
      exact this.symm
    · have := key i k i₀ i₀
      simp only [eq_self, ite_true, hik, ite_false] at this
      simp only [hik, ite_false]
      exact this
  · refine ⟨0, ?_⟩
    ext ⟨⟨i, k⟩, ⟨⟩⟩ ⟨⟩
    exact absurd ⟨i⟩ hn

/-- The product of two multiples of the unit of a site, in coordinates. -/
theorem siteMul_kron_smul_siteUnit (c d : ℂ) :
    siteMul (𝕜 := ℂ) t * (show SiteMatrix ℂ S [] [t, t] from
      siteKron (c • siteUnit (𝕜 := ℂ) t) (d • siteUnit (𝕜 := ℂ) t)) = (c * d) • siteUnit (𝕜 := ℂ) t := by
  ext ⟨⟨y1, y2⟩, ⟨⟩⟩ ⟨⟩
  simp only [Matrix.mul_apply, siteMul, siteKron, siteUnit, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (((y1, y1), ((y1, y2), ())) : WordSiteIdx S [t, t])]
  · simp only [siteAppendEquiv, Equiv.trans_apply, Equiv.prodAssoc_symm_apply]
    by_cases h : y1 = y2 <;> simp [h]
  · rintro ⟨⟨z1, z2⟩, ⟨⟨w1, w2⟩, ⟨⟩⟩⟩ _ hz
    simp only [siteAppendEquiv, Equiv.trans_apply, Equiv.prodAssoc_symm_apply]
    by_cases h1 : z1 = z2
    · subst h1
      by_cases h2 : w1 = w2
      · subst h2
        have : ¬ (z1 = w1 ∧ y1 = z1 ∧ y2 = w1) := by
          rintro ⟨rfl, rfl, rfl⟩
          exact hz rfl
        simp [this]
      · simp [h2]
    · simp [h1]
  · simp

end Site

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {b : Fin R.letters}

section LetterRange

variable {Q : R.OMap [b, R.dual b] [b, R.dual b]}

/-- The compressed product applied to a state of the range tensored with the projection is the left multiplication:
`μ (Q ⊗ Q)(x ⊗ Q) = L_x Q` for a state `x = Q x`. -/
theorem physMul_proj_otensor_left (hQ : R.OBimod laws Q) (hQi : ocomp laws Q Q = Q)
    {x : R.OMap [] [b, R.dual b]} (hx : R.OBimod laws x) (hQx : ocomp laws Q x = x) :
    ocomp laws (ocomp laws (physMul laws b) (otensor laws Q Q)) (otensor laws x Q) =
      ocomp laws (physLMul laws b x) Q := by
  have t1 : ocomp laws (otensor laws x (oid laws [b, R.dual b])) Q = otensor laws x Q := by
    have a1 := otensor_ocomp_obimod laws x (oid laws [b, R.dual b]) (oid laws []) Q (obimod_oid laws [])
      (obimod_oid laws _)
    rw [ocomp_oid_right, ocomp_oid_left laws _ hQ.1, oid_nil_otensor laws _ hQ.1] at a1
    exact a1
  rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hx hQ, hQx, hQi, ← t1]
  exact ocomp_assoc laws _ _ _

/-- The compressed product applied to the projection tensored with a state of the range is the right
multiplication: `μ (Q ⊗ Q)(Q ⊗ x) = R_x Q` for a state `x = Q x`. -/
theorem physMul_proj_otensor_right (hQ : R.OBimod laws Q) (hQi : ocomp laws Q Q = Q)
    {x : R.OMap [] [b, R.dual b]} (hx : R.OBimod laws x) (hQx : ocomp laws Q x = x) :
    ocomp laws (ocomp laws (physMul laws b) (otensor laws Q Q)) (otensor laws Q x) =
      ocomp laws (physRMul laws b x) Q := by
  have t2 : ocomp laws (otensor laws (oid laws [b, R.dual b]) x) Q = otensor laws Q x := by
    have a2 := otensor_ocomp_obimod laws (oid laws [b, R.dual b]) x Q (oid laws []) hQ hx
    rw [ocomp_oid_left laws _ hQ.1, ocomp_oid_right, otensor_oid_nil laws _ hQ.1] at a2
    exact a2
  rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hQ hQ, hQi, hQx, ← t2]
  exact ocomp_assoc laws _ _ _

/-- **The vector of the right multiplication by `k` is central in the neutral letter algebra of the piece**
(Lemma 15.17): on a range `Q` closed under the product and contained in the corner of the piece (`Q C = Q`), with
`θ_k = (Θ k ⊗ 1) η` in the range, `μ (Q ⊗ Q)(θ_k ⊗ Q) = μ (Q ⊗ Q)(Q ⊗ θ_k)`: both are `Q C M_k Q`. -/
theorem physMul_proj_bent_rcut_comm (snake : R.Snake) {Θ : R.OMap [b] [b]} {k : R.Reg → L.K}
    (hk : R.IsCentral k) (hΘ : R.OBimod laws Θ) (hΘi : ocomp laws Θ Θ = Θ) (hQ : R.OBimod laws Q)
    (hQi : ocomp laws Q Q = Q)
    (hmul : ocomp laws Q (ocomp laws (physMul laws b) (otensor laws Q Q)) =
      ocomp laws (physMul laws b) (otensor laws Q Q))
    (hQC : ocomp laws Q (letterCorner laws b (letterBend laws b Θ)) = Q)
    (hQθ : ocomp laws Q (letterBend laws b (rcut laws k Θ)) = letterBend laws b (rcut laws k Θ)) :
    ocomp laws (ocomp laws (physMul laws b) (otensor laws Q Q)) (otensor laws (letterBend laws b (rcut laws k Θ)) Q) =
      ocomp laws (ocomp laws (physMul laws b) (otensor laws Q Q))
        (otensor laws Q (letterBend laws b (rcut laws k Θ))) := by
  have hθk : R.OBimod laws (letterBend laws b (rcut laws k Θ)) := obimod_bent (obimod_rcut hk hΘ)
  have eL := physMul_proj_otensor_left hQ hQi hθk hQθ
  have eR := physMul_proj_otensor_right hQ hQi hθk hQθ
  have cL := letterCorner_physLMul_bent_rcut snake hk hΘ hΘi
  have cR := letterCorner_physRMul_bent_rcut snake hk hΘ hΘi
  have fL : ocomp laws Q (ocomp laws (physLMul laws b (letterBend laws b (rcut laws k Θ))) Q) =
      ocomp laws Q (ocomp laws (ocomp laws (letterCorner laws b (letterBend laws b Θ)) (middleCut laws b k)) Q) := by
    calc ocomp laws Q (ocomp laws (physLMul laws b (letterBend laws b (rcut laws k Θ))) Q)
        = ocomp laws (ocomp laws Q (letterCorner laws b (letterBend laws b Θ)))
            (ocomp laws (physLMul laws b (letterBend laws b (rcut laws k Θ))) Q) := by rw [hQC]
      _ = ocomp laws Q (ocomp laws (ocomp laws (letterCorner laws b (letterBend laws b Θ))
            (physLMul laws b (letterBend laws b (rcut laws k Θ)))) Q) := by simp only [ocomp_assoc]
      _ = ocomp laws Q (ocomp laws (ocomp laws (letterCorner laws b (letterBend laws b Θ))
            (middleCut laws b k)) Q) := by rw [cL]
  have fR : ocomp laws Q (ocomp laws (physRMul laws b (letterBend laws b (rcut laws k Θ))) Q) =
      ocomp laws Q (ocomp laws (ocomp laws (letterCorner laws b (letterBend laws b Θ)) (middleCut laws b k)) Q) := by
    calc ocomp laws Q (ocomp laws (physRMul laws b (letterBend laws b (rcut laws k Θ))) Q)
        = ocomp laws (ocomp laws Q (letterCorner laws b (letterBend laws b Θ)))
            (ocomp laws (physRMul laws b (letterBend laws b (rcut laws k Θ))) Q) := by rw [hQC]
      _ = ocomp laws Q (ocomp laws (ocomp laws (letterCorner laws b (letterBend laws b Θ))
            (physRMul laws b (letterBend laws b (rcut laws k Θ)))) Q) := by simp only [ocomp_assoc]
      _ = ocomp laws Q (ocomp laws (ocomp laws (letterCorner laws b (letterBend laws b Θ))
            (middleCut laws b k)) Q) := by rw [cR]
  have gL : ocomp laws (ocomp laws (physMul laws b) (otensor laws Q Q))
      (otensor laws (letterBend laws b (rcut laws k Θ)) Q) =
      ocomp laws Q (ocomp laws (physLMul laws b (letterBend laws b (rcut laws k Θ))) Q) := by
    rw [← eL, ocomp_assoc, hmul]
  have gR : ocomp laws (ocomp laws (physMul laws b) (otensor laws Q Q))
      (otensor laws Q (letterBend laws b (rcut laws k Θ))) =
      ocomp laws Q (ocomp laws (physRMul laws b (letterBend laws b (rcut laws k Θ))) Q) := by
    rw [← eR, ocomp_assoc, hmul]
  exact gL.trans (fL.trans (fR.symm.trans gR.symm))

/-- **The vector of the right multiplication by an idempotent `k` is idempotent in the neutral letter algebra**:
`μ (Q ⊗ Q)(θ_k ⊗ θ_k) = θ_k θ_k = θ_k`. -/
theorem physMul_proj_bent_rcut_self (snake : R.Snake) {Θ : R.OMap [b] [b]} {k : R.Reg → L.K}
    (hk : R.IsCentral k) (hkk : R.prod k k = k) (hΘ : R.OBimod laws Θ) (hΘi : ocomp laws Θ Θ = Θ)
    (hQ : R.OBimod laws Q)
    (hQθ : ocomp laws Q (letterBend laws b (rcut laws k Θ)) = letterBend laws b (rcut laws k Θ)) :
    ocomp laws (ocomp laws (physMul laws b) (otensor laws Q Q))
        (otensor laws (letterBend laws b (rcut laws k Θ)) (letterBend laws b (rcut laws k Θ))) =
      letterBend laws b (rcut laws k Θ) := by
  have hθk : R.OBimod laws (letterBend laws b (rcut laws k Θ)) := obimod_bent (obimod_rcut hk hΘ)
  rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hθk hQ, hQθ]
  exact stateMul_bent_rcut_self snake hk hkk hΘ hΘi

/-- **The compressed unit is the unit of the piece**: `Q η = Q C η = Q θ = θ` for a range in the corner of the
piece containing its unit `θ = (Θ ⊗ 1) η`. -/
theorem proj_ocup_eq_bent (snake : R.Snake) {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ)
    (hΘi : ocomp laws Θ Θ = Θ) (hQC : ocomp laws Q (letterCorner laws b (letterBend laws b Θ)) = Q)
    (hQθ : ocomp laws Q (letterBend laws b Θ) = letterBend laws b Θ) :
    ocomp laws Q (ocup laws b) = letterBend laws b Θ := by
  have hθ : R.OBimod laws (letterBend laws b Θ) := obimod_bent hΘ
  have hs : stateMul laws b (letterBend laws b Θ) (letterBend laws b Θ) = letterBend laws b Θ :=
    stateMul_bent_self snake hΘ hΘi
  rw [← hQC, ← ocomp_assoc, letterCorner_ocup snake hθ hs, hQθ]

end LetterRange


section Components

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The cut by a sum is the sum of the cuts. -/
theorem ocut_add_cuts {u v : List (Fin R.letters)} (z z' : R.Reg → L.K) (f : R.OMap u v) :
    ocut R (z + z') f = ocut R z f + ocut R z' f := by
  ext p q
  simp only [ocut, leftMul, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]

/-- The cut by a finite sum is the sum of the cuts. -/
theorem ocut_finsum_left {ι : Type} (s : Finset ι) (z : ι → R.Reg → L.K) {u v : List (Fin R.letters)}
    (f : R.OMap u v) : ocut R (∑ i ∈ s, z i) f = ∑ i ∈ s, ocut R (z i) f :=
  map_sum (AddMonoidHom.mk' (fun z => ocut R z f) fun z z' => ocut_add_cuts z z' f) z s

/-- The cut of a finite sum of maps is the sum of the cuts. -/
theorem ocut_finsum_right {ι : Type} (s : Finset ι) (z : R.Reg → L.K) {u v : List (Fin R.letters)}
    (f : ι → R.OMap u v) : ocut R z (∑ i ∈ s, f i) = ∑ i ∈ s, ocut R z (f i) :=
  map_sum (AddMonoidHom.mk' (ocut R z) (ocut_add z) : R.OMap u v →+ R.OMap u v) f s

/-- The right cut by a sum is the sum of the right cuts. -/
theorem rcut_add_cuts {u v : List (Fin R.letters)} (k k' : R.Reg → L.K) (f : R.OMap u v) :
    rcut laws (k + k') f = rcut laws k f + rcut laws k' f := by
  unfold rcut
  rw [ocut_add_cuts, otensor_add_right, ocast_add]

/-- The right cut by a finite sum is the sum of the right cuts. -/
theorem rcut_finsum_left {ι : Type} (s : Finset ι) (k : ι → R.Reg → L.K) {u v : List (Fin R.letters)}
    (f : R.OMap u v) : rcut laws (∑ i ∈ s, k i) f = ∑ i ∈ s, rcut laws (k i) f :=
  map_sum (AddMonoidHom.mk' (fun k => rcut laws k f) fun k k' => rcut_add_cuts k k' f) k s

/-- The right cut by the unit is the identity on left-linear maps. -/
theorem rcut_unit_left {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.LeftLinear f) :
    rcut laws R.unit f = f := by
  unfold rcut
  rw [ocut_unit laws, otensor_oid_nil laws f hf]
  exact eq_of_heq ((heq_ocast _ _ _).trans (heq_ocast _ _ _))

/-- **Successive right cuts are the right cut by the product**: `(f k') k = f (k' k)`. -/
theorem rcut_rcut {u v : List (Fin R.letters)} {k k' : R.Reg → L.K} (hk' : R.IsCentral k') (hk : R.IsCentral k)
    (f : R.OMap u v) : rcut laws k (rcut laws k' f) = rcut laws (R.prod k' k) f := by
  have h1 : otensor laws (ocut R k' (oid laws [])) (ocut R k (oid laws [])) = ocut R (R.prod k' k) (oid laws []) := by
    rw [otensor_ocut_left laws hk', oid_nil_otensor laws _ (obimod_ocut hk (obimod_oid laws [])).1, ocut_ocut laws]
  apply eq_of_heq
  unfold rcut
  refine (heq_ocast _ _ _).trans ?_
  refine (heq_otensor (List.append_nil u).symm (List.append_nil v).symm rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
  refine (heq_otensor_assoc _ _ _).trans ?_
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  exact heq_of_eq (congrArg (otensor laws f) h1)

namespace VerComponents

variable (S : R.VerComponents)

variable (laws) in
/-- **The components act on the right of `e Θ` by zero or one** (Lemma 15.17 at a component `e`): for every
component `k`, `e Θ k` is zero or `e Θ`. -/
def ZeroOrSelf (e : R.Reg → L.K) {c : Fin R.letters} (Θ : R.OMap [c] [c]) : Prop :=
  ∀ u, ocut R e (rcut laws (S.supp u) Θ) = 0 ∨ ocut R e (rcut laws (S.supp u) Θ) = ocut R e Θ

/-- The right cuts by the components sum to the map. -/
theorem sum_ocut_rcut (e : R.Reg → L.K) {c : Fin R.letters} {Θ : R.OMap [c] [c]} (hΘ : R.LeftLinear Θ) :
    ∑ u, ocut R e (rcut laws (S.supp u) Θ) = ocut R e Θ := by
  rw [← ocut_finsum_right, ← rcut_finsum_left, S.sum_eq, rcut_unit_left hΘ]

/-- **Two components cannot both reproduce `e Θ`**: `e Θ k₁ = e Θ = e Θ k₂` with `k₁ k₂ = 0` forces `e Θ = 0`. -/
theorem ocut_eq_zero_of_two {e : R.Reg → L.K} (he : R.IsCentral e) {c : Fin R.letters} {Θ : R.OMap [c] [c]}
    {u₁ u₂ : S.ι} (hne : u₁ ≠ u₂) (h₁ : ocut R e (rcut laws (S.supp u₁) Θ) = ocut R e Θ)
    (h₂ : ocut R e (rcut laws (S.supp u₂) Θ) = ocut R e Θ) : ocut R e Θ = 0 := by
  calc ocut R e Θ = ocut R e (rcut laws (S.supp u₁) Θ) := h₁.symm
    _ = rcut laws (S.supp u₁) (ocut R e Θ) := (rcut_ocut laws he _ _).symm
    _ = rcut laws (S.supp u₁) (ocut R e (rcut laws (S.supp u₂) Θ)) := by rw [h₂]
    _ = ocut R e (rcut laws (S.supp u₁) (rcut laws (S.supp u₂) Θ)) := rcut_ocut laws he _ _
    _ = ocut R e (rcut laws (R.prod (S.supp u₂) (S.supp u₁)) Θ) := by rw [rcut_rcut (S.central u₂) (S.central u₁)]
    _ = 0 := by rw [S.orth u₂ u₁ hne.symm, rcut_zero_left, ocut_zero]

/-- **The move of a component through a reader** (Lemma 15.17): when the components act on `e Θ` by zero or one,
either `e Θ = 0`, or one component `k` reproduces it, `e Θ k = e Θ ≠ 0`. -/
theorem exists_move {e : R.Reg → L.K} {c : Fin R.letters} {Θ : R.OMap [c] [c]} (hΘ : R.LeftLinear Θ)
    (hz : S.ZeroOrSelf laws e Θ) :
    ∃ m : Option S.ι, m.elim (ocut R e Θ = 0)
      (fun w => ocut R e (rcut laws (S.supp w) Θ) = ocut R e Θ ∧ ocut R e Θ ≠ 0) := by
  by_cases h0 : ocut R e Θ = 0
  · exact ⟨none, h0⟩
  · obtain ⟨w, hw⟩ : ∃ w, ocut R e (rcut laws (S.supp w) Θ) = ocut R e Θ := by
      by_contra hne
      apply h0
      rw [← S.sum_ocut_rcut (laws := laws) e hΘ]
      exact Finset.sum_eq_zero fun v _ => (hz v).resolve_right fun h => hne ⟨v, h⟩
    exact ⟨some w, hw, h0⟩

/-- **The move is the transport** (Lemma 15.17, `h Y = Y k`): if `e Θ k = e Θ ≠ 0` for components `e`, `k`, and
the components act by zero or one on the right of `k Θ^∨` (the dual piece at `k`), then `e Θ = Θ k`. The mates
`(e' Θ k)^∨ = k Θ^∨ e'` vanish for `e' ≠ e`, so `Θ k = ∑_{e'} e' Θ k = e Θ k = e Θ`. -/
theorem ocut_eq_rcut_of_dual (snake : R.Snake) {u w : S.ι} {c : Fin R.letters} {Θ : R.OMap [c] [c]}
    (hΘ : R.OBimod laws Θ) (hw : ocut R (S.supp u) (rcut laws (S.supp w) Θ) = ocut R (S.supp u) Θ)
    (h0 : ocut R (S.supp u) Θ ≠ 0) (hdual : S.ZeroOrSelf laws (S.supp w) (mateLetter laws c Θ)) :
    ocut R (S.supp u) Θ = rcut laws (S.supp w) Θ := by
  have hk := S.central w
  have hmate : ∀ v, mateLetter laws c (ocut R (S.supp v) (rcut laws (S.supp w) Θ)) =
      ocut R (S.supp w) (rcut laws (S.supp v) (mateLetter laws c Θ)) := by
    intro v
    rw [mateLetter_ocut (S.central v) (obimod_rcut hk hΘ), mateLetter_rcut hk hΘ, rcut_ocut laws hk]
  have hu_ne : ocut R (S.supp w) (rcut laws (S.supp u) (mateLetter laws c Θ)) ≠ 0 := by
    rw [← hmate u, hw]
    intro h
    exact h0 (eq_zero_of_mateLetter_eq_zero snake (obimod_ocut (S.central u) hΘ) h)
  have hu_self : ocut R (S.supp w) (rcut laws (S.supp u) (mateLetter laws c Θ)) =
      ocut R (S.supp w) (mateLetter laws c Θ) := (hdual u).resolve_left hu_ne
  have hv : ∀ v, v ≠ u → ocut R (S.supp v) (rcut laws (S.supp w) Θ) = 0 := by
    intro v hvu
    have h1 : ocut R (S.supp w) (rcut laws (S.supp v) (mateLetter laws c Θ)) = 0 := by
      rcases hdual v with h | h
      · exact h
      · exfalso
        apply hu_ne
        rw [hu_self, S.ocut_eq_zero_of_two hk hvu h hu_self]
    apply eq_zero_of_mateLetter_eq_zero snake (obimod_ocut (S.central v) (obimod_rcut hk hΘ))
    rw [hmate v]
    exact h1
  calc ocut R (S.supp u) Θ = ocut R (S.supp u) (rcut laws (S.supp w) Θ) := hw.symm
    _ = ∑ v, ocut R (S.supp v) (rcut laws (S.supp w) Θ) :=
        (Finset.sum_eq_single u (fun v _ hvu => hv v hvu) (fun h => absurd (Finset.mem_univ u) h)).symm
    _ = ocut R (∑ v, S.supp v) (rcut laws (S.supp w) Θ) := (ocut_finsum_left _ _ _).symm
    _ = rcut laws (S.supp w) Θ := by rw [S.sum_eq, ocut_unit laws]

/-- The relation depends on the map through its cut by `e` only. -/
theorem zeroOrSelf_of_ocut_eq {e : R.Reg → L.K} (he : R.IsCentral e) {c : Fin R.letters} {Θ Θ' : R.OMap [c] [c]}
    (hz : S.ZeroOrSelf laws e Θ) (h : ocut R e Θ = ocut R e Θ') : S.ZeroOrSelf laws e Θ' := by
  intro u
  rw [← rcut_ocut laws he, ← h, rcut_ocut laws he]
  exact hz u

/-- The zero-or-self condition is invariant under casting along an equality of letters. -/
theorem zeroOrSelf_ocast {e : R.Reg → L.K} {c c' : Fin R.letters} (hb : c = c') {Θ : R.OMap [c] [c]}
    (hz : S.ZeroOrSelf laws e (ocast R (congrArg (fun x => [x]) hb) (congrArg (fun x => [x]) hb) Θ)) :
    S.ZeroOrSelf laws e Θ := by
  subst hb
  exact hz

/-- **At the components the dual pieces carry the relation to the mates** (Section 15): the reader of
the dual piece at `k`, cut by `k`, is the mate cut by `k`. -/
theorem zeroOrSelf_mate {pieces : ℕ} {base : Fin pieces → Fin R.letters} {spin : Fin pieces → ℕ}
    {parity : Fin pieces → ℕ → ZMod 2} {rd : R.PieceReaders base} {C : (R.Reg → L.K) → Prop}
    (D : DualPieceData laws base spin parity rd C) {u : S.ι} (hC : C (S.supp u))
    (hz : ∀ a, S.ZeroOrSelf laws (S.supp u) (rd a)) (a : Fin pieces) :
    S.ZeroOrSelf laws (S.supp u) (mateLetter laws (base a) (rd a)) :=
  S.zeroOrSelf_ocast (D.base_pieceDual (S.supp u) a).symm
    (S.zeroOrSelf_of_ocut_eq (S.central u) (hz (D.pieceDual (S.supp u) a)) (D.reader_pieceDual (S.supp u) hC a))

/-- **The transport of the members through the pieces** (Lemma 15.17, `h Y = Y k`): on a class of components
where the components act by zero or one on the readers and on their mates, closed under the components reached by
a nonzero right cut, the left cut of a reader by a member is its right cut by a member or zero. -/
theorem exists_transport (snake : R.Snake) {pieces : ℕ} {base : Fin pieces → Fin R.letters}
    {rd : R.PieceReaders base} (hrb : ∀ a, R.OBimod laws (rd a)) (Mem : S.ι → Prop)
    (hz : ∀ u, Mem u → ∀ a, S.ZeroOrSelf laws (S.supp u) (rd a))
    (hdual : ∀ u, Mem u → ∀ a, S.ZeroOrSelf laws (S.supp u) (mateLetter laws (base a) (rd a)))
    (hclosed : ∀ u, Mem u → ∀ a w, ocut R (S.supp u) (rcut laws (S.supp w) (rd a)) ≠ 0 → Mem w)
    {u : S.ι} (hu : Mem u) (a : Fin pieces) :
    ∃ m : Option S.ι, ocut R (S.supp u) (rd a) = rcut laws (S.optSupp m) (rd a) ∧ ∀ w, m = some w → Mem w := by
  obtain ⟨m, hm⟩ := S.exists_move (hrb a).1 (hz u hu a)
  cases m with
  | none =>
    refine ⟨none, ?_, fun w h => absurd h (by simp)⟩
    rw [optSupp, rcut_zero_left]
    exact hm
  | some w =>
    obtain ⟨hw, h0⟩ := hm
    have hwm : Mem w := hclosed u hu a w (by rw [hw]; exact h0)
    exact ⟨some w, S.ocut_eq_rcut_of_dual snake (hrb a) hw h0 (hdual w hwm a), fun w' h => by
      cases h; exact hwm⟩

end VerComponents

namespace ComponentMoves

variable {pieces : ℕ} {base : Fin pieces → Fin R.letters}

end ComponentMoves

end Components

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **A central idempotent state of a letter algebra at a component is zero or the unit** (Lemma 15.17): its reading
commutes with every element of `End(S_a)`, so it is a scalar, `0` or `1`, and the fibre is faithful. -/
theorem NMor.eq_zero_or_unit_of_central {a : Fin V.pieces} (hspin : 0 < V.spin a) (y : V.NMor [] [a])
    (hc : (NMor.mul V a).comp (y.tensor (NMor.id V [a])) = (NMor.mul V a).comp ((NMor.id V [a]).tensor y))
    (hi : (NMor.mul V a).comp (y.tensor y) = y) :
    y.1 = 0 ∨ y = NMor.unit V a := by
  by_cases ha : V.Live a
  swap
  · exact Or.inl (y.eq_zero_of_not_liveWord_tgt fun h => ha (h a (List.mem_singleton_self a)))
  have e1 := congrArg NMor.ω hc
  rw [NMor.ω_comp, NMor.ω_comp, NMor.ω_mul a ha] at e1
  have t1 := NMor.ω_tensor y (NMor.id V [a])
  have t2 := NMor.ω_tensor (NMor.id V [a]) y
  rw [NMor.ω_id [a] (liveWord_single ha)] at t1 t2
  obtain ⟨c, hcY⟩ := eq_smul_siteUnit_of_mul_comm y.ω (by rw [← t1, ← t2]; exact e1)
  have e2 := congrArg NMor.ω hi
  rw [NMor.ω_comp, NMor.ω_mul a ha] at e2
  have t3 := NMor.ω_tensor y y
  have h2 : siteMul (𝕜 := ℂ) (S := pieceSites V.spin V.parity) a *
      (show SiteMatrix ℂ (pieceSites V.spin V.parity) [] [a, a] from siteKron y.ω y.ω) = y.ω := by
    rw [← t3]; exact e2
  rw [hcY] at h2
  rw [siteMul_kron_smul_siteUnit] at h2
  have hcc : c * c = c := by
    have := congrFun (congrFun h2 ((⟨0, hspin⟩, ⟨0, hspin⟩), ())) ()
    simpa [siteUnit] using this
  have hc01 : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by rw [mul_sub, hcc, mul_one, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  rcases hc01 with rfl | rfl
  · left
    have hz : y = ⟨0, Submodule.zero_mem _⟩ := by
      apply NMor.ω_injective
      rw [hcY, zero_smul]
      show 0 = V.omega [] [a] (cplx (0 : R.OMap (R.jflat V.base []) (R.jflat V.base [a])))
      have : cplx (0 : R.OMap (R.jflat V.base []) (R.jflat V.base [a])) = 0 := by
        ext i j; simp [cplx]
      rw [this, map_zero]
    rw [hz]
  · right
    apply NMor.ω_injective
    rw [hcY, one_smul, NMor.ω_unit a ha]

/-- The compressed product of a letter algebra is the physical product on the range: `μ (Q ⊗ Q)`. -/
theorem compress_letterMul_eq_phys (a : Fin V.pieces) :
    compress laws V.proj (letterMul laws a) =
      ocomp laws (physMul laws (V.base a)) (otensor laws (V.proj a) (V.proj a)) :=
  compress_letterMul V.proj a (V.obimod_proj a) (physMulMap_of_projMul V.proj a (V.obimod_proj a) (V.proj_mul a))

variable (V) in
/-- **The vector of the right multiplication by `k` on a piece** (Lemma 15.17): `θ_k = (Θ_a k ⊗ 1) η`, a state of the
word `[a]`. -/
def bentRcut (a : Fin V.pieces) (k : R.Reg → L.K) : R.OMap (R.jflat V.base []) (R.jflat V.base [a]) :=
  letterBend laws (V.base a) (rcut laws k (V.reader a))

variable (V) in
/-- **The vector of the right multiplication by `k` on a piece, cut by the component** (Lemma 15.17): the actual
state `e θ_k` of the letter algebra of the piece `a`, when `θ_k` is neutral. -/
def rcutState (a : Fin V.pieces) (k : R.Reg → L.K) (hθk : V.bentRcut a k ∈ V.neutral [] [a]) : V.NMor [] [a] :=
  ⟨ocut R V.comp (V.bentRcut a k), V.cut_neutral_mem _ hθk⟩

/-- The projection of a neutral bent right cut. -/
theorem proj_bent_rcut {a : Fin V.pieces} {k : R.Reg → L.K} (hθk : V.bentRcut a k ∈ V.neutral [] [a]) :
    ocomp laws (V.proj a) (letterBend laws (V.base a) (rcut laws k (V.reader a))) =
      letterBend laws (V.base a) (rcut laws k (V.reader a)) := by
  have h := V.projWord_ocomp_neutral hθk
  rw [V.projWord_single] at h
  exact h

/-- **The state `e θ_k` is central** in the letter algebra of the piece at the component. -/
theorem rcutState_central (snake : R.Snake) {a : Fin V.pieces} (hΘ : R.OBimod laws (V.reader a))
    (hΘi : ocomp laws (V.reader a) (V.reader a) = V.reader a)
    (hQC : ocomp laws (V.proj a) (pieceCorner laws V.reader a) = V.proj a) {k : R.Reg → L.K} (hk : R.IsCentral k)
    (hθk : V.bentRcut a k ∈ V.neutral [] [a]) :
    (NMor.mul V a).comp ((V.rcutState a k hθk).tensor (NMor.id V [a])) =
      (NMor.mul V a).comp ((NMor.id V [a]).tensor (V.rcutState a k hθk)) := by
  apply Subtype.ext
  simp only [NMor.comp, NMor.tensor, NMor.id, NMor.mul, rcutState]
  rw [V.cut_otensor_cast _ _ hθk, V.cut_otensor_cast _ _ (V.neutral_id [a]),
    V.cut_ocomp _ _ (V.obimod_neutral (V.neutral_mul a)), V.cut_ocomp _ _ (V.obimod_neutral (V.neutral_mul a))]
  congr 1
  rw [V.compress_letterMul_eq_phys a, V.projWord_single a]
  exact physMul_proj_bent_rcut_comm snake hk hΘ hΘi (V.obimod_proj a) (V.proj_idem a)
    (physMulMap_of_projMul V.proj a (V.obimod_proj a) (V.proj_mul a)) hQC (V.proj_bent_rcut hθk)

/-- **The state `e θ_k` is idempotent** for an idempotent `k`. -/
theorem rcutState_idem (snake : R.Snake) {a : Fin V.pieces} (hΘ : R.OBimod laws (V.reader a))
    (hΘi : ocomp laws (V.reader a) (V.reader a) = V.reader a) {k : R.Reg → L.K} (hk : R.IsCentral k)
    (hkk : R.prod k k = k) (hθk : V.bentRcut a k ∈ V.neutral [] [a]) :
    (NMor.mul V a).comp ((V.rcutState a k hθk).tensor (V.rcutState a k hθk)) = V.rcutState a k hθk := by
  apply Subtype.ext
  simp only [NMor.comp, NMor.tensor, NMor.mul, rcutState]
  rw [V.cut_otensor_cast _ _ hθk, V.cut_ocomp _ _ (V.obimod_neutral (V.neutral_mul a))]
  congr 1
  rw [V.compress_letterMul_eq_phys a]
  exact physMul_proj_bent_rcut_self snake hk hkk hΘ hΘi (V.obimod_proj a) (V.proj_bent_rcut hθk)

/-- **The unit of the letter algebra of a piece at the component** is the unit of the piece cut by the component:
`e Q η = e θ`. -/
theorem unit_val_eq_pieceCup (snake : R.Snake) {a : Fin V.pieces} (hΘ : R.OBimod laws (V.reader a))
    (hΘi : ocomp laws (V.reader a) (V.reader a) = V.reader a)
    (hQC : ocomp laws (V.proj a) (pieceCorner laws V.reader a) = V.proj a) :
    (NMor.unit V a).1 = ocut R V.comp (pieceCup laws V.reader a) := by
  show ocut R V.comp (compress laws V.proj (U := []) (V := [a]) (letterUnit laws a)) = _
  rw [compress_letterUnit V.proj a (V.obimod_proj a)]
  exact congrArg (ocut R V.comp) (proj_ocup_eq_bent snake hΘ hΘi hQC (V.proj_unit a))

/-- **At a component, a central idempotent cuts the reader of a piece on the right to zero or to the cut reader**
(Lemma 15.17): `e Θ k ∈ {0, e Θ}` when the vector `θ_k = (Θ k ⊗ 1) η` of the right multiplication by `k` is neutral.
The state `e θ_k` is a central idempotent of `End(S_a)`, so it is `0` or the unit `e θ`; the bend is injective. -/
theorem reader_rcut_eq_zero_or (snake : R.Snake) {a : Fin V.pieces} (hΘ : R.OBimod laws (V.reader a))
    (hΘi : ocomp laws (V.reader a) (V.reader a) = V.reader a)
    (hQC : ocomp laws (V.proj a) (pieceCorner laws V.reader a) = V.proj a) {k : R.Reg → L.K} (hk : R.IsCentral k)
    (hkk : R.prod k k = k) (hθk : V.bentRcut a k ∈ V.neutral [] [a]) :
    ocut R V.comp (rcut laws k (V.reader a)) = 0 ∨
      ocut R V.comp (rcut laws k (V.reader a)) = ocut R V.comp (V.reader a) := by
  have hb1 : R.OBimod laws (ocut R V.comp (rcut laws k (V.reader a))) :=
    obimod_ocut V.comp_central (obimod_rcut hk hΘ)
  have hb2 : R.OBimod laws (ocut R V.comp (V.reader a)) := obimod_ocut V.comp_central hΘ
  rcases NMor.eq_zero_or_unit_of_central (V.spin_pos a) (V.rcutState a k hθk)
      (V.rcutState_central snake hΘ hΘi hQC hk hθk) (V.rcutState_idem snake hΘ hΘi hk hkk hθk) with h | h
  · left
    apply eq_zero_of_letterBend_eq_zero snake hb1
    rw [letterBend_ocut V.comp_central]
    exact h
  · right
    apply letterBend_injective snake hb1 hb2
    rw [letterBend_ocut V.comp_central, letterBend_ocut V.comp_central]
    have h1 := congrArg Subtype.val h
    rw [V.unit_val_eq_pieceCup snake hΘ hΘi hQC] at h1
    exact h1

/-- **At a component with verification data the components act by zero or one on the right of the cut readers**
(Lemma 15.17), when the vectors `θ_k` of the right multiplications by the components are neutral. -/
theorem zeroOrSelf_reader (snake : R.Snake) (S : R.VerComponents) {a : Fin V.pieces} (hΘ : R.OBimod laws (V.reader a))
    (hΘi : ocomp laws (V.reader a) (V.reader a) = V.reader a)
    (hQC : ocomp laws (V.proj a) (pieceCorner laws V.reader a) = V.proj a)
    (hθk : ∀ u, V.bentRcut a (S.supp u) ∈ V.neutral [] [a]) : S.ZeroOrSelf laws V.comp (V.reader a) :=
  fun u => V.reader_rcut_eq_zero_or snake hΘ hΘi hQC (S.central u) (S.idem u) (hθk u)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
