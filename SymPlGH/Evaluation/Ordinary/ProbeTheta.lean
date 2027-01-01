module

public import SymPlGH.Evaluation.Ordinary.ProbeTwoControl

@[expose] public section

attribute [local simp] Function.swap

/-!
# The closed two-control operator

Lemma 17.8: closing the two outer controls adjacently gives
the actual positive operator. The operator `B = Σ_(x,y) M_y(x) T M_y(x) T* M_y(x)` of the
two-control test is positive (`TwoControl.B_posSemidef`) and has the cup as an eigenvector of
eigenvalue `q` (`letter_B_cupVec`, from `M_y(x) cup = [x = y] cup`, `probeBlock_cupVec`). A positive
operator with such an eigenvector whose powers lie on finitely many rays satisfies `B² = q B`
((FT1), `sq_eq_smul_of_rays`); so the input of the two-control test is the finite type of `B`
(`letter_hB_of_rays`). In the plane `B` is the pair crossing the three edges of a theta graph of
COPY strands, with `T*` and `T` in its two inner faces; its pieces as diagrams of the code alphabet
with the extra generator `T` are the triple COPY state (`cTriple`, `read_cTriple`) and the crossing of
the first strand after an operator on the pair (`cCrossFirst`, `read_cCrossFirst`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (D : TriangleData n) (T : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

local notation "V" => (Word.letter () : Word Unit)
local notation "A" => (Word.tensor (Word.letter ()) (Word.letter ()) : Word Unit)

/-- The triple COPY state `Σ_x e_x ⊗ (e_x ⊗ e_x)`. -/
def cTriple : Diagram (codeAlphabet D T).Gen .empty (.tensor V (.tensor V V)) :=
  .comp (cCoev D T) (.tensor (.id V) (.gen (Sum.inl StructuralGen.copy)))

/-- The reading of the triple diagram is the indicator of three equal colours. -/
theorem read_cTriple (x₁ x₂ x₃ : Fin n) (u : Unit) :
    (codeAlphabet D T).read' (cTriple D T) (x₁, (x₂, x₃)) u =
      if x₂ = x₁ ∧ x₃ = x₁ then 1 else 0 := by
  have hcc : ∀ x y : Fin n, (SymPlGH.Evaluation.Frames.copyMatrix (Fin n) * unitMatrix (n := n))
      (x, y) u = if x = y then 1 else 0 := fun x y => read_cCoev_fin D T x y u
  change (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ SymPlGH.Evaluation.Frames.copyMatrix (Fin n)) *
    (SymPlGH.Evaluation.Frames.copyMatrix (Fin n) * unitMatrix (n := n))) (x₁, (x₂, x₃)) u = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x₁]
  · rw [Finset.sum_eq_single x₂]
    · rw [Matrix.kroneckerMap_apply, hcc]
      simp only [Matrix.one_apply, SymPlGH.Evaluation.Frames.copyMatrix, ite_true, one_mul]
      by_cases h2 : x₂ = x₁
      · subst h2
        by_cases h3 : x₃ = x₂ <;> simp [h3]
      · simp [h2, Ne.symm h2]
    · intro b _ hb
      rw [Matrix.kroneckerMap_apply]
      simp [SymPlGH.Evaluation.Frames.copyMatrix, Ne.symm hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.kroneckerMap_apply]
    simp [Matrix.one_apply, Ne.symm ha]
  · simp

section Idempotent

open scoped ComplexOrder

/-- **From finite type to `B² = q B`** (FT1): a positive operator `B` with `B cup = q cup`, `q > 0`, whose
powers lie on finitely many rays, satisfies `B² = q B`. -/
theorem sq_eq_smul_of_rays {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hpos : B.PosSemidef) {q : ℝ} (hq : 0 < q) {v : ι → ℂ} (hv : v ≠ 0)
    (hfix : B *ᵥ v = (q : ℂ) • v)
    (rays : (Set.range fun k : ℕ => projectiveRay ℂ (B ^ (k + 1))).Finite) :
    B * B = (q : ℂ) • B := by
  have hq' : ((q : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hq.ne')
  let G : Matrix ι ι ℂ := ((q : ℂ))⁻¹ • B
  have hGpos : G.PosSemidef := by
    refine hpos.smul ?_
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hq.le)
  have hGfix : G *ᵥ v = v := by
    simp only [G, Matrix.smul_mulVec, hfix, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hq.ne' :
      (q : ℂ) ≠ 0), one_smul]
  have hGrays : (Set.range fun k : ℕ => projectiveRay ℂ (G ^ (k + 1))).Finite := by
    have e : (fun k : ℕ => projectiveRay ℂ (G ^ (k + 1))) =
        fun k : ℕ => projectiveRay ℂ (B ^ (k + 1)) := by
      funext k
      simp only [G, smul_pow]
      exact projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ hq') _
    rw [e]
    exact rays
  have hidem := psd_idempotent_of_finite_fixed_powerRays G hGpos v hv hGfix hGrays
  have h := hidem.eq
  simp only [G, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
  have h2 := congrArg (fun Q => (q : ℂ) • (q : ℂ) • Q) h
  simp only [smul_smul] at h2
  have hqq : (q : ℂ) * ((q : ℂ) * ((q : ℂ)⁻¹ * (q : ℂ)⁻¹)) = 1 := by
    field_simp
  have hq1 : (q : ℂ) * ((q : ℂ) * (q : ℂ)⁻¹) = q := by
    field_simp
  rw [hqq, one_smul, hq1] at h2
  exact h2

end Idempotent

section Cup

open scoped ComplexOrder

/-- The two-control operator `B` is positive semidefinite. -/
theorem TwoControl.B_posSemidef {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    (C : TwoControl (ι := ι) (X := X)) : C.B.PosSemidef := by
  unfold TwoControl.B
  refine Matrix.posSemidef_sum _ fun y _ => Matrix.posSemidef_sum _ fun x _ => ?_
  rw [C.term_eq]
  exact Matrix.posSemidef_self_mul_conjTranspose _

variable {D}

/-- The blocks act on the cup by `M_y(x) cup = [x = y] cup` (the cup passes the strand). -/
theorem probeBlock_cupVec (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (y x : Fin n) :
    probeBlock D PK y x *ᵥ cupVec = if x = y then cupVec else 0 := by
  funext a
  have h := congrFun (crossing_cup D PK (Pi.single x 1)) (y, a)
  have key : (pairCross D PK *ᵥ tensorVec cupVec (Pi.single x 1)) (y, a) =
      (probeBlock D PK y x *ᵥ cupVec) a := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single x]
    · simp [tensorVec, probeBlock]
    · intro z _ hz
      simp [tensorVec, Pi.single_apply, hz]
    · simp
  rw [← key, h]
  by_cases hxy : x = y
  · subst hxy; simp [tensorVec]
  · simp [tensorVec, Pi.single_apply, Ne.symm hxy, hxy]

end Cup

section LiftCup

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly ChannelProjection

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The cup vector is the entry vector of the identity. -/
theorem cupVec_eq_entries {m : ℕ} :
    (cupVec : Fin m × Fin m → ℂ) = entries (1 : Matrix (Fin m) (Fin m) ℂ) := by
  funext p
  simp [cupVec, entries, Matrix.one_apply]

/-- **The closed two-control operator has the cup as an eigenvector of eigenvalue `q`.** -/
theorem letter_B_cupVec (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {t : Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .letter ())
        (Matrix.of fun x _ => t x : Matrix (Fin L.order) Unit ℂ)))) :
    (letterTwoControl L hdiag scale frt ht hT).B *ᵥ cupVec =
      (Fintype.card (Fin L.order) : ℂ) • cupVec := by
  have laws := letterState_probeLaws L hdiag scale frt ht hT
  have h1 : probeTransport (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
      (.letter ())) t 1 = 1 := probeTransport_one laws
  have hT1 : (letterTwoControl L hdiag scale frt ht hT).T *ᵥ cupVec = cupVec := by
    change transportMatrix _ t *ᵥ cupVec = cupVec
    rw [cupVec_eq_entries]
    exact (transportMatrix_mulVec _ t 1).trans (congrArg entries h1)
  have hTs1 : (letterTwoControl L hdiag scale frt ht hT).Tᴴ *ᵥ cupVec = cupVec := by
    change (transportMatrix _ t)ᴴ *ᵥ cupVec = cupVec
    rw [cupVec_eq_entries]
    have := probeTransportAdj_transport laws (liftAtoms_transpose L frt) (one_mem_probeComm)
    rw [h1] at this
    exact (transportMatrix_adj_mulVec 1).trans (congrArg entries this)
  have hM : ∀ y x, (letterTwoControl L hdiag scale frt ht hT).M y x *ᵥ cupVec =
      if x = y then cupVec else 0 := fun y x => probeBlock_cupVec _ y x
  unfold TwoControl.B
  rw [Matrix.sum_mulVec]
  have e : ∀ y, (∑ x, (letterTwoControl L hdiag scale frt ht hT).M y x *
      (letterTwoControl L hdiag scale frt ht hT).T * (letterTwoControl L hdiag scale frt ht hT).M y x *
      (letterTwoControl L hdiag scale frt ht hT).Tᴴ * (letterTwoControl L hdiag scale frt ht hT).M y x)
        *ᵥ cupVec = cupVec := by
    intro y
    rw [Matrix.sum_mulVec, Finset.sum_eq_single y]
    · simp only [← Matrix.mulVec_mulVec, hM, ite_true, hTs1, hT1]
    · intro x _ hx
      simp only [← Matrix.mulVec_mulVec, hM, hx, ite_false, Matrix.mulVec_zero]
    · simp
  simp only [e, Finset.sum_const, Finset.card_univ]
  rw [Nat.cast_smul_eq_nsmul]

end LiftCup

section Cross

/-- The pair crosses the first strand on its right, after `Q` acts on it. -/
def cCrossFirst (Y : Word Unit) (Q : Diagram (codeAlphabet D T).Gen A A) :
    Diagram (codeAlphabet D T).Gen (.tensor A (.tensor V Y)) (.tensor V (.tensor A Y)) :=
  .comp (.tensor Q (.id _)) (.comp (.adjoint (.assoc A V Y))
    (.comp (.tensor (cPairCross D T) (.id Y)) (.assoc V A Y)))

/-- Entrywise reading of the diagram crossing the first wire. -/
theorem read_cCrossFirst (Y : Word Unit) (Q : Diagram (codeAlphabet D T).Gen A A)
    (y : cI D T V) (a' : cI D T A) (r' : cI D T Y) (a : cI D T A) (x : cI D T V) (r : cI D T Y) :
    (codeAlphabet D T).read' (cCrossFirst D T Y Q) (y, (a', r')) (a, (x, r)) =
      (∑ b, pairCross D T (y, a') (b, x) * (codeAlphabet D T).read' Q b a) *
        if r' = r then 1 else 0 := by
  simp only [cCrossFirst, Alphabet.read']
  rw [read_cPairCross]
  simp only [Matrix.mul_assoc]
  rw [ofEquiv_mul_apply, kron_one_mul_apply']
  simp only [Equiv.prodAssoc_symm_apply, ofEquiv_adj]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [ofEquiv_mul_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    simp only [Prod.mk.injEq, true_and]
    rw [mul_assoc]
    rfl
  · intro x₀ _ hx₀
    rw [ofEquiv_mul_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    simp [hx₀]
  · simp

end Cross

section LiftB

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly ChannelProjection

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **`B² = q B` from the finite type of the closed two-control operator** (FT1). -/
theorem letter_hB_of_rays (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {t : Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .letter ())
        (Matrix.of fun x _ => t x : Matrix (Fin L.order) Unit ℂ))))
    (rays : (Set.range fun k : ℕ =>
      projectiveRay ℂ ((letterTwoControl L hdiag scale frt ht hT).B ^ (k + 1))).Finite) :
    (letterTwoControl L hdiag scale frt ht hT).B * (letterTwoControl L hdiag scale frt ht hT).B =
      (Fintype.card (Fin L.order) : ℂ) • (letterTwoControl L hdiag scale frt ht hT).B := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  have hq : (0 : ℝ) < (Fintype.card (Fin L.order) : ℝ) := by
    rw [Fintype.card_fin]; exact_mod_cast L.order_pos
  have h := sq_eq_smul_of_rays (TwoControl.B_posSemidef _) hq cupVec_ne_zero
    (by rw [letter_B_cupVec]; push_cast; rfl) rays
  rw [h]
  push_cast
  rfl

end LiftB

end SymPlGH.Evaluation.Ordinary
