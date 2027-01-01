module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeBankL

/-!
# The bank of the probe rows at the lifts at whole finite type

Lemma 14.37 at whole finite type of the typed datum (Lemmas 13.25 and 14.24 for the labelled frame).

* `rays_finite_map`, `RecordDatum.rays_finite_of_diagrams`: linear images of finitely many rays are finitely many rays;
  at whole finite type the matrices on one word realised by diagrams lie on finitely many rays over the record field.
* `RecordDatum.doubled_mem_range`: the doubled test `Y^* Y` of a realised map is a diagram on its input word.
* `MoritaLines.doubledReadML`: the reading of the doubled tests, as a linear map.
* `LiftedLetters.exists_probeRowBankL_one_at`, `LiftedLetters.exists_probeRowBankL`: at whole finite type, when the
  values at the unit are realised in the coordinates of the untyped words at their lifts, the probe rows at the lifts
  at the input words of length at most `N` lie in one finite bank of probe rows.
-/

@[expose] public section

attribute [local simp] Function.swap

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker


/-- **Linear images of finitely many rays are finitely many rays.** -/
theorem rays_finite_map {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    (D : Set V) (hD : (projectiveRay K '' D).Finite) (Ψ : V →ₗ[K] V') : (projectiveRay K '' (Ψ '' D)).Finite := by
  have e : projectiveRay K '' (Ψ '' D) = (Submodule.map Ψ) '' (projectiveRay K '' D) := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
      exact ⟨projectiveRay K W, ⟨W, hW, rfl⟩, by rw [projectiveRay, projectiveRay, Submodule.map_span, Set.image_singleton]⟩
    · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
      exact ⟨Ψ W, ⟨W, hW, rfl⟩, by rw [projectiveRay, projectiveRay, Submodule.map_span, Set.image_singleton]⟩
  rw [e]
  exact hD.image _

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b}

namespace RecordDatum

/-- **The doubled test of a realised map is a diagram on its input word** (Lemma 14.37): `Y^* Y`,
the diagram of `Y` followed by its reflection, read on `F(Y_u) → F(Y_u)`. -/
theorem doubled_mem_range (laws : R.Laws) {u v : List (Fin R.letters)}
    {Y : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hY : R.RealisedAs (R.eF u) (R.eF v) Y) :
    ((R.adj Y * Y).map L.complexEmbedding).submatrix (R.eF u) (R.eF u) ∈
      Set.range (R.alph.read' : Diagram R.alph.Gen (.tensor (.letter none) (listWord u))
        (.tensor (.letter none) (listWord u)) → _) := by
  obtain ⟨D, -, hD⟩ := hY
  refine ⟨.comp D (.adjoint D), ?_⟩
  change (R.alph.read' D)ᴴ * R.alph.read' D = _
  rw [hD]
  have hadj : (R.adj Y).map L.complexEmbedding = (Y.map L.complexEmbedding)ᴴ := by
    ext a b
    simp [RecordDatum.adj, Matrix.conjTranspose_apply, laws.conj_embedding]
  show (((Y.map L.complexEmbedding).submatrix (R.eF v) (R.eF u))ᴴ * (Y.map L.complexEmbedding).submatrix (R.eF v)
      (R.eF u) : Matrix (R.IX (.tensor (.letter none) (listWord u))) (R.IX (.tensor (.letter none) (listWord u))) ℂ) =
    ((R.adj Y * Y).map L.complexEmbedding).submatrix (R.eF u) (R.eF u)
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.map_mul, hadj]



/-- **The matrices on one word realised by diagrams lie on finitely many rays over the record field** when the datum
has whole finite type: two of them on one complex ray lie on one ray over the field, the ratio of two of
their entries being a value of the embedding. -/
theorem rays_finite_of_diagrams (hFT : R.FiniteType) (u : List (Fin R.letters)) :
    (projectiveRay L.K '' {W : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K |
      (W.map L.complexEmbedding).submatrix (R.eF u) (R.eF u) ∈
        Set.range (R.alph.read' : Diagram R.alph.Gen (.tensor (.letter none) (listWord u))
          (.tensor (.letter none) (listWord u)) → _)}).Finite := by
  classical
  have hfin := (hFT : R.tensorsR.FiniteType R.readingR) (.tensor (.letter none) (listWord u)) (.tensor (.letter none) (listWord u))
  let Φ : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K →
      Matrix (R.IX (.tensor (.letter none) (listWord u))) (R.IX (.tensor (.letter none) (listWord u))) ℂ :=
    fun W => (W.map L.complexEmbedding).submatrix (R.eF u) (R.eF u)
  have hinj : ∀ {W W' : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K} (x : ℂ),
      x • Φ W' = Φ W → ∀ a b, x * L.complexEmbedding (W' a b) = L.complexEmbedding (W a b) := by
    intro W W' x hx a b
    have := congrFun (congrFun hx ((R.eF u).symm a)) ((R.eF u).symm b)
    simpa [Φ] using this
  let pick : Submodule ℂ (Matrix (R.IX (.tensor (.letter none) (listWord u)))
      (R.IX (.tensor (.letter none) (listWord u))) ℂ) →
      Submodule L.K (Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) := fun r =>
    if h : ∃ W, Φ W ∈ Set.range (R.alph.read' : Diagram R.alph.Gen (.tensor (.letter none) (listWord u))
        (.tensor (.letter none) (listWord u)) → _) ∧ projectiveRay ℂ (Φ W) = r then
      projectiveRay L.K (Classical.choose h) else ⊥
  apply (hfin.image pick).subset
  rintro _ ⟨W, hW, rfl⟩
  refine ⟨projectiveRay ℂ (Φ W), ⟨Φ W, hW, rfl⟩, ?_⟩
  have h : ∃ W', Φ W' ∈ Set.range (R.alph.read' : Diagram R.alph.Gen (.tensor (.letter none) (listWord u))
      (.tensor (.letter none) (listWord u)) → _) ∧ projectiveRay ℂ (Φ W') = projectiveRay ℂ (Φ W) := ⟨W, hW, rfl⟩
  simp only [pick, h, ↓reduceDIte]
  obtain ⟨-, hW'⟩ := Classical.choose_spec h
  obtain ⟨x, hx⟩ := (projectiveRay_eq_iff ℂ _ _).mp hW'
  have hpt := hinj (x : ℂ) hx
  by_cases h0 : Classical.choose h = 0
  · have hW0 : W = 0 := by
      ext a b
      have := hpt a b
      rw [h0, Matrix.zero_apply, map_zero, mul_zero, eq_comm, map_eq_zero_iff _ L.complexEmbedding.injective] at this
      exact this
    rw [h0, hW0]
  · obtain ⟨a, b, hab⟩ : ∃ a b, Classical.choose h a b ≠ 0 := by
      have hn : ¬ ∀ a b, Classical.choose h a b = 0 := fun hall => h0 (Matrix.ext hall)
      obtain ⟨a, ha⟩ := not_forall.mp hn
      obtain ⟨b, hb⟩ := not_forall.mp ha
      exact ⟨a, b, hb⟩
    set d := W a b / Classical.choose h a b with hd
    have hxd : (x : ℂ) = L.complexEmbedding d := by
      have := hpt a b
      rw [hd, map_div₀, ← this]
      field_simp [(map_ne_zero L.complexEmbedding).mpr hab]
    have hWd : W = d • Classical.choose h := by
      ext a' b'
      apply L.complexEmbedding.injective
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, ← hxd, hpt a' b']
    have hd0 : d ≠ 0 := by
      intro e0
      have := x.ne_zero
      rw [hxd, e0, map_zero] at this
      exact this rfl
    exact ((congrArg (projectiveRay L.K) hWd).trans (projectiveRay_smul_nonzero L.K d hd0 _)).symm


end RecordDatum

/-! ## The readings of the doubled tests -/

namespace MoritaLines

variable (M) (hsize)

theorem doubledReadM_add {u : List (Fin R.letters)} (ψ : Matrix R.Reg R.Reg L.K) (c b' : Fin M.blocks)
    (i j : M.BasisIdx u × M.UnitIdx × M.UnitIdx)
    (W W' : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) :
    M.doubledReadM hsize ψ c b' i j (W + W') =
      M.doubledReadM hsize ψ c b' i j W + M.doubledReadM hsize ψ c b' i j W' := by
  unfold doubledReadM
  split_ifs
  · rw [Matrix.add_mulVec, MoritaRel.inner_add_right]
  · simp
  · simp

theorem doubledReadM_smul {u : List (Fin R.letters)} (ψ : Matrix R.Reg R.Reg L.K) (c b' : Fin M.blocks)
    (i j : M.BasisIdx u × M.UnitIdx × M.UnitIdx) (a : L.K)
    (W : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) :
    M.doubledReadM hsize ψ c b' i j (a • W) = a * M.doubledReadM hsize ψ c b' i j W := by
  unfold doubledReadM
  split_ifs
  · rw [Matrix.smul_mulVec, MultLines.inner_smul_right']
  · simp
  · simp

/-- **The reading of the doubled tests at a twist, a column and a left block**, as a linear map to the functions of
pairs of probe indices. -/
def doubledReadML {u : List (Fin R.letters)} (ψ : Matrix R.Reg R.Reg L.K) (c b' : Fin M.blocks) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K →ₗ[L.K]
      ((M.BasisIdx u × M.UnitIdx × M.UnitIdx) × (M.BasisIdx u × M.UnitIdx × M.UnitIdx) → L.K) where
  toFun W ij := M.doubledReadM hsize ψ c b' ij.1 ij.2 W
  map_add' W W' := funext fun ij => M.doubledReadM_add hsize ψ c b' ij.1 ij.2 W W'
  map_smul' a W := funext fun ij => M.doubledReadM_smul hsize ψ c b' ij.1 ij.2 a W

end MoritaLines

namespace RecordDatum

variable (R) in
/-- **The matrices on a word realised by diagrams of the datum** on `F(Y_U) → F(Y_U)`. -/
def doubledDiagrams (U : List (Fin R.letters)) :
    Set (Matrix (R.Reg × WordIdx R.letterDim U) (R.Reg × WordIdx R.letterDim U) L.K) :=
  {W | (W.map L.complexEmbedding).submatrix (R.eF U) (R.eF U) ∈
    Set.range (R.alph.read' : Diagram R.alph.Gen (.tensor (.letter none) (listWord U))
      (.tensor (.letter none) (listWord U)) → _)}

end RecordDatum

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The value at the lifts in typed coordinates at the label and the twist `1` is realised on the typed words** when
the value at the unit is realised in the coordinates of the untyped words at their lifts. -/
theorem realisedAs_typedVal_one (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e)
    (hreal : R.RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
      (T.unitL laws mat A readers hreaders ρ e ℓ)) :
    R.RealisedAs (R.eF (T.word u (leftLift T.σ u ρ))) (R.eF (T.word v (leftLift T.σ v ρ)))
      (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ 1 1) :=
  T.realisedAs_typedVal_oneIn R.datumFamily hA ρ e ℓ hreal

/-- **The selected value at the lifts at the label and the twist `1` is realised on the typed words**: the readers of
a typed output selected word after the value. -/
theorem realisedAs_selAt_typedVal_one (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e)
    (hreal : R.RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
      (T.unitL laws mat A readers hreaders ρ e ℓ))
    (sv : SelWord R) (ev : sv.letters = T.word v (leftLift T.σ v ρ)) :
    R.RealisedAs (R.eF (T.word u (leftLift T.σ u ρ))) (R.eF (T.word v (leftLift T.σ v ρ)))
      (R.selAt laws (T.word v (leftLift T.σ v ρ)) (R.posOf sv) *
        T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ 1 1) := by
  have hS := RecordDatum.realisedAs_selProj laws sv
  rw [RecordDatum.selProj_eq_selAt, ev] at hS
  exact (T.realisedAs_typedVal_one hA ρ e ℓ hreal).comp hS

variable (ML : MultLines M hsize)

/-- **At one typed input word the probe rows at the lifts at the label and the twist `1` lie in a finite bank** (Lemma
14.37), from their doubled rows, when the typed datum has whole finite type and the
values at the unit are realised in the coordinates of the untyped words at their lifts. -/
theorem exists_probeRowBankL_one_at [Finite H] (hFT : R.FiniteType) (hA : TwistLaws R A act)
    (hreal : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      R.RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
        (T.unitL laws mat A readers hreaders ρ e ℓ))
    (U : List (Fin R.letters)) :
    ∃ (nb : ℕ) (rep : Fin nb → M.BasisIdx U × M.UnitIdx × M.UnitIdx → L.K), (∀ r, rep r ≠ 0) ∧
      ∀ x ∈ T.probeRowsAtL mat A readers hreaders ML U, InRowBank rep x := by
  classical
  refine SymPlGH.Record.Direct.exists_bank_of_doubledRays R.conj _
    (⋃ d : R.Perms × H × Fin M.blocks × Fin M.blocks,
      M.doubledReadML hsize (R.adj (R.slotAction d.1 * A d.2.1)) d.2.2.1 d.2.2.2 '' RecordDatum.doubledDiagrams R U)
    ?_ id ?_
  · rw [Set.image_iUnion]
    exact Set.finite_iUnion fun d => rays_finite_map _ (R.rays_finite_of_diagrams hFT U) _
  · rintro x ⟨ρ, u, v, e, ℓ, hU, sv, ev, hv, c, rfl⟩ hx
    subst hU
    cases hb : M.leftOf sv c with
    | none =>
        exfalso
        apply hx
        funext ⟨p, o, q⟩
        unfold MoritaLines.prowAt
        rw [ML.mrow_mk]
        by_cases hq : q.1 = c
        · simp [hq, hb]
        · simp [hq]
    | some b' =>
        have hV := T.typedVal_twistedRL (laws := laws) (mat := mat) (hreaders := hreaders) hA ρ e ℓ
        refine ⟨M.doubledReadML hsize (R.adj (R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ))) c b'
            (R.dTestM laws (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ 1 1) sv),
          Set.mem_iUnion.mpr ⟨(Expr.top e ℓ, nodeTwist T.σ u v ρ, c, b'), _,
            RecordDatum.doubled_mem_range laws (T.realisedAs_selAt_typedVal_one hA ρ e ℓ (hreal ρ e ℓ) sv ev), rfl⟩,
          (ML.norm sv b' c (M.lineIdx sv b' c hb))⁻¹, fun i j => ?_⟩
        exact ML.mrowAt_doubled _ hV.twisted hV.right hV.inv sv ev hv c b' hb i j

/-- **The probe rows at the lifts at bounded input words lie in one finite bank of probe rows** (Lemmas 13.25,
14.24 and 14.37), when the typed datum has whole finite type and the values at the unit are
realised in the coordinates of the untyped words at their lifts (`exists_probeRowBankL_one_at`). -/
theorem exists_probeRowBankL [Fintype H] (hFT : R.FiniteType) (hA : TwistLaws R A act)
    (hreal : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      R.RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
        (T.unitL laws mat A readers hreaders ρ e ℓ))
    (N : ℕ) : T.ProbeRowBankL mat A readers hreaders ML N :=
  T.exists_probeRowBankL_of_atBanks ML hA (T.exists_probeRowBankL_one_at ML hFT hA hreal) N

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
