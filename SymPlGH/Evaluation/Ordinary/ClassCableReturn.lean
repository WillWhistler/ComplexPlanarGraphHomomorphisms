module

public import SymPlGH.Evaluation.Ordinary.ClassLineChargeDual

@[expose] public section

attribute [local simp] Function.swap

/-!
# Returns and coreturns through the pinching for the passage of a state of any word

See Section 17. The statements of the returns `Φ* E_D Φ` and coreturns
`Φ E_D Φ*` through the pinching, for the passage `W = c (1 ⊗ t)` of a unit state `t` of any word
with cable laws `c`: their identities (`cableReturn_*`, `cableCoreturn_*`), their membership in the
expectation family given a placement of the channel (`cableReturn_mem`, `cableCoreturn_mem`), the
code membership of their Kraus operators, and the atom permutation of the blocks
(`cableCharge_spec`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Generic

variable {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] {c : Y × Fin n → Fin n × Y → ℂ}
  (h : CableLaws c) (C : CodeAtoms (Fin n))

/-- The cable channel of a state is the Kraus channel of its cable blocks. -/
theorem cableChannel_eq_kraus (t : Y → ℂ) : cableChannel c t = krausChannel (cableBlock c t) := rfl

include h in
/-- For a unit state `t`, the cable blocks form an isometric Kraus family. -/
theorem cableBlock_isometry {t : Y → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    ∑ y, (cableBlock c t y)ᴴ * cableBlock c t y = 1 := by
  ext e₁ e₂
  have hw := cableW_isometry h ht e₁ e₂
  simp only [Fintype.sum_prod_type] at hw
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, cableBlock,
    Matrix.of_apply, Matrix.one_apply]
  rw [← hw]

include h in
/-- For a unit state `t`, the cable blocks form a unital Kraus family. -/
theorem cableBlock_unital {t : Y → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    ∑ y, cableBlock c t y * (cableBlock c t y)ᴴ = 1 := by
  ext e₁ e₂
  have hw := cableW_unital h ht e₁ e₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, cableBlock,
    Matrix.of_apply, Matrix.one_apply]
  rw [← hw]

/-- The Kraus family of the return: `W_y* P_a W_z`. -/
def cableReturnKraus (t : Y → ℂ) : Y × (C.A × Y) → Matrix (Fin n) (Fin n) ℂ :=
  fun p => (cableBlock c t p.1)ᴴ * (C.P p.2.1 * cableBlock c t p.2.2)

/-- The Kraus family of the coreturn: `W_y P_a W_z*`. -/
def cableCoreturnKraus (t : Y → ℂ) : Y × (C.A × Y) → Matrix (Fin n) (Fin n) ℂ :=
  fun p => cableBlock c t p.1 * (C.P p.2.1 * (cableBlock c t p.2.2)ᴴ)

/-- The return channel of the cable is the adjoint cable channel after the pinching after the cable
    channel. -/
theorem cableReturn_eq (t : Y → ℂ) :
    krausChannel (cableReturnKraus C (c := c) t) =
      (cableChannel c t)ᴴ * (pinchChannel C * cableChannel c t) := by
  rw [cableChannel_eq_kraus, pinchChannel_eq_kraus, krausChannel_conjTranspose, krausChannel_mul,
    krausChannel_mul]
  rfl

/-- The coreturn channel of the cable is the cable channel after the pinching after the adjoint
    cable channel. -/
theorem cableCoreturn_eq (t : Y → ℂ) :
    krausChannel (cableCoreturnKraus C (c := c) t) =
      cableChannel c t * (pinchChannel C * (cableChannel c t)ᴴ) := by
  rw [cableChannel_eq_kraus, pinchChannel_eq_kraus, krausChannel_conjTranspose, krausChannel_mul,
    krausChannel_mul]
  rfl

end Generic


section Identities

variable {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] {c : Y × Fin n → Fin n × Y → ℂ}
  (h : CableLaws c) (C : CodeAtoms (Fin n)) {t : Y → ℂ} (ht : ∑ x, star (t x) * t x = 1)
include h ht

/-- The identity lies in the span of the Kraus operators of the return channel. -/
theorem cableReturn_identity :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈
      Submodule.span ℂ (Set.range (adjacentKraus (krausMat (cableReturnKraus C (c := c) t)))) := by
  have e : (1 : Matrix (Fin n) (Fin n) ℂ) =
      ∑ y, ∑ a, adjacentKraus (krausMat (cableReturnKraus C (c := c) t)) (y, (a, y)) := by
    simp only [krausMat_adjacent, cableReturnKraus]
    rw [← cableBlock_isometry h ht]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Matrix.mul_sum, ← Finset.sum_mul, C.total, Matrix.one_mul]
  rw [e]
  exact Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun a _ =>
    Submodule.subset_span ⟨_, rfl⟩

/-- The identity lies in the span of the Kraus operators of the coreturn channel. -/
theorem cableCoreturn_identity :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈
      Submodule.span ℂ (Set.range (adjacentKraus (krausMat (cableCoreturnKraus C (c := c) t)))) := by
  have e : (1 : Matrix (Fin n) (Fin n) ℂ) =
      ∑ y, ∑ a, adjacentKraus (krausMat (cableCoreturnKraus C (c := c) t)) (y, (a, y)) := by
    simp only [krausMat_adjacent, cableCoreturnKraus]
    rw [← cableBlock_unital h ht]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Matrix.mul_sum, ← Finset.sum_mul, C.total, Matrix.one_mul]
  rw [e]
  exact Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun a _ =>
    Submodule.subset_span ⟨_, rfl⟩

/-- The return channel of the cable fixes the identity. -/
theorem cableReturn_forward :
    krausChannel (cableReturnKraus C (c := c) t) *ᵥ entries (1 : Matrix (Fin n) (Fin n) ℂ) =
      entries 1 := by
  rw [cableReturn_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cableChannel_forward h ht,
    pinch_forward, cableChannel_backward h ht]

/-- The adjoint of the return channel of the cable fixes the identity. -/
theorem cableReturn_backward :
    (krausChannel (cableReturnKraus C (c := c) t))ᴴ *ᵥ entries (1 : Matrix (Fin n) (Fin n) ℂ) =
      entries 1 := by
  rw [cableReturn_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    cableChannel_forward h ht, pinch_backward, cableChannel_backward h ht]

/-- The return channel fixes the all-ones vector. -/
theorem cableReturn_uniform :
    krausChannel (cableReturnKraus C (c := c) t) *ᵥ (fun _ => 1) = fun _ => 1 := by
  rw [cableReturn_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cableChannel_uniform h ht,
    pinch_uniform, cableChannel_uniform_adj h ht]

/-- The adjoint return channel fixes the all-ones vector. -/
theorem cableReturn_uniform_adj :
    (krausChannel (cableReturnKraus C (c := c) t))ᴴ *ᵥ (fun _ => 1) = fun _ => 1 := by
  rw [cableReturn_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    cableChannel_uniform h ht, pinch_uniform_adj, cableChannel_uniform_adj h ht]

/-- The coreturn channel fixes the identity. -/
theorem cableCoreturn_forward :
    krausChannel (cableCoreturnKraus C (c := c) t) *ᵥ entries (1 : Matrix (Fin n) (Fin n) ℂ) =
      entries 1 := by
  rw [cableCoreturn_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    cableChannel_backward h ht, pinch_forward, cableChannel_forward h ht]

/-- The adjoint coreturn channel fixes the identity. -/
theorem cableCoreturn_backward :
    (krausChannel (cableCoreturnKraus C (c := c) t))ᴴ *ᵥ entries (1 : Matrix (Fin n) (Fin n) ℂ) =
      entries 1 := by
  rw [cableCoreturn_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    cableChannel_backward h ht, pinch_backward, cableChannel_forward h ht]

/-- The coreturn channel fixes the all-ones vector. -/
theorem cableCoreturn_uniform :
    krausChannel (cableCoreturnKraus C (c := c) t) *ᵥ (fun _ => 1) = fun _ => 1 := by
  rw [cableCoreturn_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    cableChannel_uniform_adj h ht, pinch_uniform, cableChannel_uniform h ht]

/-- The adjoint coreturn channel fixes the all-ones vector. -/
theorem cableCoreturn_uniform_adj :
    (krausChannel (cableCoreturnKraus C (c := c) t))ᴴ *ᵥ (fun _ => 1) = fun _ => 1 := by
  rw [cableCoreturn_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    cableChannel_uniform_adj h ht, pinch_uniform_adj, cableChannel_uniform h ht]

end Identities


section Expectation

variable {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] {c : Y × Fin n → Fin n × Y → ℂ}
  (h : CableLaws c) (C : CodeAtoms (Fin n)) {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)

/-- A unital trace-preserving Kraus family whose channel is placed has its Kraus operators in the
    code. -/
theorem kraus_mem_of_placed [NeZero n] {Z : Type} [Fintype Z] (K : Z → Matrix (Fin n) (Fin n) ℂ)
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    (P : PR ((krausChannel K).submatrix (finTwoArrowEquiv (Fin n)) (finTwoArrowEquiv (Fin n))))
    (forward : krausChannel K *ᵥ entries (1 : Matrix (Fin n) (Fin n) ℂ) = entries 1)
    (backward : (krausChannel K)ᴴ *ᵥ entries (1 : Matrix (Fin n) (Fin n) ℂ) = entries 1)
    (anchor : krausChannel K *ᵥ (fun _ => 1) = fun _ => 1)
    (anchorAdj : (krausChannel K)ᴴ *ᵥ (fun _ => 1) = fun _ => 1)
    (identity : (1 : Matrix (Fin n) (Fin n) ℂ) ∈
      Submodule.span ℂ (Set.range (adjacentKraus (krausMat K))))
    (finite : (projectiveRay ℂ '' Lib.values 4).Finite) :
    krausChannel K ∈ PlacedAnchoredChannel.expectationFamily Lib (RingHom.id ℂ) := by
  let e := finTwoArrowEquiv (Fin n)
  let A := krausChannel K
  let adjoint : PR (Aᴴ.submatrix e e) :=
    ((conjPlace hstar P).transpose).congr (by
      rw [← Matrix.conjTranspose_submatrix]
      ext i j
      rfl)
  let returnPlacement := (P.series adjoint).congr (Matrix.submatrix_mul_equiv Aᴴ A e e e)
  have rays := returnPlacement.finite_pairPowerRays (Aᴴ * A) finite
  have live : (fun _ : Fin n × Fin n => (1 : ℂ)) ≠ 0 := by
    intro zero
    exact one_ne_zero (congrFun zero (0, 0))
  have init := (channel_returns_of_finite_fixed_powerRays A _ _ live anchor anchorAdj rays).1
  have same : A = Aᴴ * A :=
    normalizedGramChannel_eq_return_of_identity_in_krausSpan (krausMat K) one_pos forward
      backward init identity
  have hermitian := Matrix.isHermitian_conjTranspose_mul_self A
  rw [← same] at hermitian init
  exact ⟨⟨PlacedRectangular.toPairPlacement_of_uniform A P anchor,
    ⟨Z, inferInstance, krausMat K, 1, one_pos, rfl⟩, forward, backward, anchor⟩, hermitian, init⟩

include h in
/-- **The return and the coreturn through the pinching are placed and anchored expectations**,
given a placement of the channel of the passage and of the code projection. -/
theorem cableReturns_mem [NeZero n]
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    {t : Y → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (P : PR ((cableChannel c t).submatrix (finTwoArrowEquiv (Fin n)) (finTwoArrowEquiv (Fin n))))
    (FK : PR (rectOf n (X := pair) (Y := pair) (codePK C)))
    (finite : (projectiveRay ℂ '' Lib.values 4).Finite) :
    krausChannel (cableReturnKraus C (c := c) t) ∈
        PlacedAnchoredChannel.expectationFamily Lib (RingHom.id ℂ) ∧
      krausChannel (cableCoreturnKraus C (c := c) t) ∈
        PlacedAnchoredChannel.expectationFamily Lib (RingHom.id ℂ) := by
  let e := finTwoArrowEquiv (Fin n)
  let A := cableChannel c t
  let E := pinchPlace C FK
  let adjoint : PR (Aᴴ.submatrix e e) :=
    ((conjPlace hstar P).transpose).congr (by
      rw [← Matrix.conjTranspose_submatrix]
      ext i j
      rfl)
  have PR1 : PR ((krausChannel (cableReturnKraus C (c := c) t)).submatrix e e) := by
    let PE := (P.series E).congr (Matrix.submatrix_mul_equiv (pinchChannel C) A e e e)
    refine (PE.series adjoint).congr ?_
    rw [Matrix.submatrix_mul_equiv, cableReturn_eq]
  have PR2 : PR ((krausChannel (cableCoreturnKraus C (c := c) t)).submatrix e e) := by
    let PE := (adjoint.series E).congr (Matrix.submatrix_mul_equiv (pinchChannel C) Aᴴ e e e)
    refine (PE.series P).congr ?_
    rw [Matrix.submatrix_mul_equiv, cableCoreturn_eq]
  exact ⟨kraus_mem_of_placed _ hstar PR1 (cableReturn_forward h C ht) (cableReturn_backward h C ht)
      (cableReturn_uniform h C ht) (cableReturn_uniform_adj h C ht) (cableReturn_identity h C ht)
      finite,
    kraus_mem_of_placed _ hstar PR2 (cableCoreturn_forward h C ht) (cableCoreturn_backward h C ht)
      (cableCoreturn_uniform h C ht) (cableCoreturn_uniform_adj h C ht)
      (cableCoreturn_identity h C ht) finite⟩

end Expectation

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- A unital and trace-preserving Kraus family whose channel lies in the placed uniform code model
    has its Kraus operators in the code. -/
theorem kraus_mem_code_of_member (S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ))
    {Z : Type} [Fintype Z] (K : Z → Matrix (Fin L.order) (Fin L.order) ℂ)
    (forward : krausChannel K *ᵥ entries (1 : Matrix (Fin L.order) (Fin L.order) ℂ) = entries 1)
    (backward : (krausChannel K)ᴴ *ᵥ entries (1 : Matrix (Fin L.order) (Fin L.order) ℂ) = entries 1)
    (member : krausChannel K ∈ PlacedAnchoredChannel.expectationFamily (classLibrary L) (RingHom.id ℂ))
    (z : Z) : K z ∈ (codeAtomsOf S).code := by
  rw [← krausMat_adjacent K z]
  apply mem_code_of_fixed
  apply S.split.commutantChannel_fixes_of_commutes
  intro Y hY
  have fixF : krausChannel K *ᵥ ChannelProjection.entries Y = ChannelProjection.entries Y := by
    obtain ⟨_, h2⟩ := S.common _ member
    rw [← hY, Matrix.mulVec_mulVec, h2]
  exact ((normalizedGramChannel_fixed_iff_commutes_of_identities (krausMat K) one_pos forward
    backward Y).mp fixF z).1

/-- **The code charge of a placed state of any word** (for Lemma 17.8): the blocks of its passage
permute the code atoms. -/
theorem cableCharge_spec (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {Y : Type} [Fintype Y] [DecidableEq Y] {c : Y × Fin L.order → Fin L.order × Y → ℂ}
    (h : CableLaws c) {t : Y → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (P : PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      ((cableChannel c t).submatrix (finTwoArrowEquiv (Fin L.order)) (finTwoArrowEquiv (Fin L.order)))) :
    ∃ σ : (codeAtomsOf (liftCodeModel L frt)).A ≃ (codeAtomsOf (liftCodeModel L frt)).A,
      ∀ y b, cableBlock c t y * (codeAtomsOf (liftCodeModel L frt)).P b =
        (codeAtomsOf (liftCodeModel L frt)).P (σ b) * cableBlock c t y := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  obtain ⟨FK⟩ := code_pk_place L (liftCodeModel L frt)
  have fin4 := pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
    ((ordinaryFRT_map_iff M ι).mpr frt) 4
  obtain ⟨mR, mC⟩ := cableReturns_mem h (codeAtomsOf (liftCodeModel L frt)) hstar ht P FK fin4
  have kR := kraus_mem_code_of_member L (liftCodeModel L frt) _
    (cableReturn_forward h _ ht) (cableReturn_backward h _ ht) mR
  have kC := kraus_mem_code_of_member L (liftCodeModel L frt) _
    (cableCoreturn_forward h _ ht) (cableCoreturn_backward h _ ht) mC
  refine exists_atom_perm (cableBlock_isometry h ht) (cableBlock_unital h ht) (fun y z => ?_)
    (fun y a z => kC (y, (a, z)))
  have e : (cableBlock c t y)ᴴ * cableBlock c t z =
      ∑ a, cableReturnKraus (codeAtomsOf (liftCodeModel L frt)) (c := c) t (y, (a, z)) := by
    simp only [cableReturnKraus]
    rw [← Matrix.mul_sum, ← Finset.sum_mul, (codeAtomsOf (liftCodeModel L frt)).total,
      Matrix.one_mul]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => kR (y, (a, z))

end Lift

end SymPlGH.Evaluation.Ordinary
