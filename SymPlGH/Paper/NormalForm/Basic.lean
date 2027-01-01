module

public import SymPlGH.Paper.NormalForm.Defs

@[expose] public section

attribute [local simp] Function.swap

/-!
# Normal forms: basic facts

* Every entry of a block in normal form is a product of nonzero numbers, so a block with a normal
  form has no zero entry (`NormalForm.entry_ne_zero`, `BipartiteNormalForm.entry_ne_zero`), and its
  colours, rows and columns are inhabited.
* Renumbering the colours keeps normal forms (`NormalForm.reindex`, `BipartiteNormalForm.reindex`).
* Exchanging the two sides of a bipartite block exchanges the two sides of a normal form and
  transposes the Hadamard factor (`BipartiteNormalForm.transpose`): the transpose of a complex
  Hadamard matrix with root-of-unity entries is one, since `H H* = m I` gives `H* H = m I` for a
  square matrix (`IsRootHadamard.transpose`).
* An isomorphism of fields `τ`, applied to every entry, carries a normal form to a normal form of
  the image, with the same bits, indices and twins and `τ` of every other datum
  (`NormalForm.mapEquiv`, `BipartiteNormalForm.mapEquiv`): roots of unity go to roots of unity, the
  Hadamard identity, the profiles and the two laws are identities of field operations, and a ratio
  of magnitudes is a root of unity exactly when its image is. The Hadamard part of the image is `τ`
  of the Hadamard part.
-/

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.Structure.Grid

section Basic

variable {K : Type} [Field K]

/-! ### Nonzero entries -/

theorem gridFactor_ne_zero {e : ℕ} {κ : Fin e → K} (hκ : ∀ j, κ j ≠ 0) (s u : Fin e → Fin 2) :
    gridFactor κ s u ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => by
    split_ifs
    · exact one_ne_zero
    · exact hκ j

/-- **A block in normal form has no zero entry.** -/
theorem NormalForm.entry_ne_zero {X : Type} {A : X → X → K} (F : NormalForm A) (x y : X) :
    A x y ≠ 0 := by
  obtain ⟨⟨s, a, k⟩, rfl⟩ := F.colour.symm.surjective x
  obtain ⟨⟨s', a', k'⟩, rfl⟩ := F.colour.symm.surjective y
  rw [F.entry]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    F.scale_ne_zero (gridFactor_ne_zero F.coupling_ne_zero _ _))
    ((F.hadamard_isRootHadamard.1 _ _).isUnit.ne_zero)) (F.magnitude_reduced.1 _))
    (F.magnitude_reduced.1 _)) ((F.phase_root _ _ _).isUnit.ne_zero))
    ((F.phase_root _ _ _).isUnit.ne_zero)

/-- **A bipartite block in normal form has no zero entry.** -/
theorem BipartiteNormalForm.entry_ne_zero {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)
    (x : L) (y : R) : B x y ≠ 0 := by
  obtain ⟨⟨s, a, k⟩, rfl⟩ := F.rowColour.symm.surjective x
  obtain ⟨⟨s', a', k'⟩, rfl⟩ := F.colColour.symm.surjective y
  rw [F.entry]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    F.scale_ne_zero (gridFactor_ne_zero F.coupling_ne_zero _ _))
    ((F.hadamard_isRootHadamard.1 _ _).isUnit.ne_zero)) (F.rowMagnitude_reduced.1 _))
    (F.colMagnitude_reduced.1 _)) ((F.rowPhase_root _ _ _).isUnit.ne_zero))
    ((F.colPhase_root _ _ _).isUnit.ne_zero)

theorem NormalForm.nonempty {X : Type} {A : X → X → K} (F : NormalForm A) : Nonempty X :=
  ⟨F.colour.symm (0, ⟨0, F.order_pos⟩, ⟨0, F.twins_pos⟩)⟩

theorem BipartiteNormalForm.nonempty_left
    {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B) :
    Nonempty L :=
  ⟨F.rowColour.symm (0, ⟨0, F.order_pos⟩, ⟨0, F.rowTwins_pos⟩)⟩

theorem BipartiteNormalForm.nonempty_right
    {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B) :
    Nonempty R :=
  ⟨F.colColour.symm (0, ⟨0, F.order_pos⟩, ⟨0, F.colTwins_pos⟩)⟩

/-! ### Renumbering the colours -/

/-- A normal form read through a renumbering of the colours. -/
@[reducible] def NormalForm.reindex {X Y : Type} {A : X → X → K} (F : NormalForm A) (e : Y ≃ X) :
    NormalForm fun y y' => A (e y) (e y') :=
  { F with
    colour := e.trans F.colour
    entry := fun s a k s' a' k' => by
      simp only [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
      exact F.entry s a k s' a' k' }

/-- A bipartite normal form read through renumberings of the two sides. -/
@[reducible] def BipartiteNormalForm.reindex
    {L R L' R' : Type} {B : L → R → K} (F : BipartiteNormalForm B)
    (eL : L' ≃ L) (eR : R' ≃ R) : BipartiteNormalForm fun x y => B (eL x) (eR y) :=
  { F with
    rowColour := eL.trans F.rowColour
    colColour := eR.trans F.colColour
    entry := fun s a k s' a' k' => by
      simp only [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
      exact F.entry s a k s' a' k' }

/-! ### Exchanging the two sides -/

/-- The transpose of a complex Hadamard matrix with root-of-unity entries is one. -/
theorem IsRootHadamard.transpose [CharZero K] {m : ℕ} {H : Matrix (Fin m) (Fin m) K}
    (hH : IsRootHadamard H) : IsRootHadamard H.transpose := by
  refine ⟨fun a b => hH.1 b a, fun a b => ?_⟩
  let G : Matrix (Fin m) (Fin m) K := fun k b => (H b k)⁻¹
  have hm : (m : K) ≠ 0 := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; exact absurd a.isLt (Nat.not_lt_zero _)
    · exact Nat.cast_ne_zero.2 hpos.ne'
  have h1 : H * ((m : K)⁻¹ • G) = 1 := by
    ext a b
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply]
    simp only [G, hH.2 a b, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [hm]
  have h2 : ((m : K)⁻¹ • G) * H = 1 := mul_eq_one_comm.1 h1
  have h3 := congrFun (congrFun h2 b) a
  rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul] at h3
  simp only [Matrix.transpose_apply]
  have h4 : ∑ k, H k a * (H k b)⁻¹ = ∑ k, G b k * H k a :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h4]
  have h5 : ∑ k, G b k * H k a = (m : K) * ((m : K)⁻¹ * ∑ k, G b k * H k a) := by
    rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  rw [h5, h3]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab]

theorem gridFactor_swap {e : ℕ} (κ : Fin e → K) (s u : Fin e → Fin 2) :
    gridFactor κ s u = gridFactor κ u s := by
  unfold gridFactor
  exact Finset.prod_congr rfl fun j _ => by simp only [eq_comm]

/-- A bipartite normal form read with its two sides exchanged. -/
@[reducible] def BipartiteNormalForm.transpose [CharZero K] {L R : Type} {B : L → R → K}
    (F : BipartiteNormalForm B) : BipartiteNormalForm fun y x => B x y where
  bits := F.bits
  order := F.order
  rowTwins := F.colTwins
  colTwins := F.rowTwins
  order_pos := F.order_pos
  rowTwins_pos := F.colTwins_pos
  colTwins_pos := F.rowTwins_pos
  rowColour := F.colColour
  colColour := F.rowColour
  scale := F.scale
  scale_ne_zero := F.scale_ne_zero
  coupling := F.coupling
  coupling_ne_zero := F.coupling_ne_zero
  coupling_pow_four_ne_one := F.coupling_pow_four_ne_one
  hadamard := F.hadamard.transpose
  hadamard_isRootHadamard := IsRootHadamard.transpose F.hadamard_isRootHadamard
  rowMagnitude := F.colMagnitude
  colMagnitude := F.rowMagnitude
  rowMagnitude_reduced := F.colMagnitude_reduced
  colMagnitude_reduced := F.rowMagnitude_reduced
  rowPhase := F.colPhase
  colPhase := F.rowPhase
  rowPhase_root := F.colPhase_root
  colPhase_root := F.rowPhase_root
  entry s a k s' a' k' := by
    show B _ _ = _
    rw [F.entry, gridFactor_swap, Matrix.transpose_apply]
    ring
  rowProfileLaw := F.colProfileLaw
  rowSignLaw := F.colSignLaw
  colProfileLaw := F.rowProfileLaw
  colSignLaw := F.rowSignLaw

theorem BipartiteNormalForm.hadamardPart_transpose [CharZero K] {L R : Type} {B : L → R → K}
    (F : BipartiteNormalForm B) (n : Fin F.rowTwins → ℕ) (n' : Fin F.colTwins → ℕ) :
    F.transpose.hadamardPart n' n = (F.hadamardPart n n').transpose := by
  ext y x
  simp only [BipartiteNormalForm.hadamardPart, BipartiteNormalForm.transpose,
    Matrix.transpose_apply]
  ring

end Basic

section MapEquiv

variable {K K' : Type} [Field K] [Field K'] (τ : K ≃+* K')

theorem isOfFinOrder_ringEquiv_iff (x : K) : IsOfFinOrder (τ x) ↔ IsOfFinOrder x := by
  simp only [isOfFinOrder_iff_pow_eq_one, ← map_pow]
  exact exists_congr fun n => and_congr_right fun _ => by
    rw [show (1 : K') = τ 1 from (map_one τ).symm, τ.injective.eq_iff]

theorem gridFactor_map {e : ℕ} (κ : Fin e → K) (s u : Fin e → Fin 2) :
    τ (gridFactor κ s u) = gridFactor (fun j => τ (κ j)) s u := by
  simp only [gridFactor, map_prod, apply_ite τ, map_one]

theorem signCharacter_map {e : ℕ} (b : Fin e → Bool) (s : Fin e → Fin 2) :
    τ (signCharacter b s) = signCharacter b s := by
  simp only [signCharacter, spin, map_prod, map_pow, apply_ite τ, map_one, map_neg]

theorem isRootHadamard_map {m : ℕ} {H : Matrix (Fin m) (Fin m) K} (hH : IsRootHadamard H) :
    IsRootHadamard (H.map τ) := by
  refine ⟨fun a b => (isOfFinOrder_ringEquiv_iff τ _).2 (hH.1 a b), fun a b => ?_⟩
  have h := congrArg τ (hH.2 a b)
  simp only [map_sum, map_mul, map_inv₀] at h
  simp only [Matrix.map_apply]
  rw [h]
  split_ifs <;> simp

/-- The profiles of the image are the images of the profiles, read at `τ⁻¹` of the magnitude. -/
theorem phaseProfile_map {e m t : ℕ} (phase : (Fin e → Fin 2) → Fin m → Fin t → K)
    (magnitude : Fin t → K) (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) (r : K') :
    phaseProfile (fun s a k => τ (phase s a k)) (fun k => τ (magnitude k)) s a d r =
      τ (phaseProfile phase magnitude s a d (τ.symm r)) := by
  unfold phaseProfile
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : magnitude k = τ.symm r
  · simp [h, map_pow]
  · have h' : τ (magnitude k) ≠ r := fun h' => h (by rw [← h', RingEquiv.symm_apply_apply])
    simp [h, h']

theorem profileLaw_map {e m t : ℕ} {phase : (Fin e → Fin 2) → Fin m → Fin t → K}
    {magnitude : Fin t → K} (h : ProfileLaw phase magnitude) :
    ProfileLaw (fun s a k => τ (phase s a k)) (fun k => τ (magnitude k)) := by
  intro d
  obtain ⟨π, hπ⟩ := h d
  refine ⟨fun r => τ (π (τ.symm r)), fun a => ?_⟩
  obtain ⟨ε, hε, he⟩ := hπ a
  refine ⟨τ ε, ?_, funext fun r => ?_⟩
  · rcases hε with hε | hε
    · exact .inl ((isOfFinOrder_ringEquiv_iff τ ε).2 hε)
    · exact .inr (by rw [hε, map_zero])
  · rw [phaseProfile_map, he]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]

theorem signLaw_map {e m t : ℕ} {phase : (Fin e → Fin 2) → Fin m → Fin t → K}
    {magnitude : Fin t → K} (h : SignLaw phase magnitude) :
    SignLaw (fun s a k => τ (phase s a k)) (fun k => τ (magnitude k)) := by
  intro d
  obtain ⟨b, hb⟩ := h d
  refine ⟨b, fun s a => funext fun r => ?_⟩
  rw [Pi.smul_apply, phaseProfile_map, phaseProfile_map, hb, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, map_mul, signCharacter_map]

theorem magnitudesReduced_map {t : ℕ} {magnitude : Fin t → K} (h : MagnitudesReduced magnitude) :
    MagnitudesReduced fun k => τ (magnitude k) := by
  refine ⟨fun k => (map_ne_zero τ).2 (h.1 k), fun k l hkl => ?_⟩
  rw [← map_div₀, isOfFinOrder_ringEquiv_iff] at hkl
  exact congrArg τ (h.2 k l hkl)

theorem coupling_pow_four_map {c : K} (h : c ^ 4 ≠ 1) : τ c ^ 4 ≠ 1 := by
  rw [← map_pow, Ne, show (1 : K') = τ 1 from (map_one τ).symm, τ.injective.eq_iff]
  exact h

theorem admissibleMultiplicities_map {e m t : ℕ} {phase : (Fin e → Fin 2) → Fin m → Fin t → K}
    {magnitude : Fin t → K} {n : Fin t → ℕ}
    (h : SymPlGH.Paper.AdmissibleMultiplicities phase magnitude n) :
    SymPlGH.Paper.AdmissibleMultiplicities (fun s a k => τ (phase s a k))
      (fun k => τ (magnitude k)) n := by
  unfold SymPlGH.Paper.AdmissibleMultiplicities at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun k l hkl => h2 k l (τ.injective hkl), fun a d hd => ?_⟩
  have hd' : phaseProfile phase magnitude 0 a d ≠ 0 := by
    intro h0
    apply hd
    funext r
    rw [phaseProfile_map, h0, Pi.zero_apply, map_zero, Pi.zero_apply]
  intro h0
  apply h3 a d hd'
  apply τ.injective
  rw [map_sum, map_zero, ← h0]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_natCast, map_pow]

/-! ### Normal forms -/

/-- **A normal form of a block goes to a normal form of its image** under an isomorphism of fields,
with the same bits, indices and twins and `τ` of every other datum. -/
@[reducible] def NormalForm.mapEquiv {X : Type} {A : X → X → K} (F : NormalForm A) :
    NormalForm fun x y => τ (A x y) where
  bits := F.bits
  order := F.order
  twins := F.twins
  order_pos := F.order_pos
  twins_pos := F.twins_pos
  colour := F.colour
  scale := τ F.scale
  scale_ne_zero := (map_ne_zero τ).2 F.scale_ne_zero
  coupling j := τ (F.coupling j)
  coupling_ne_zero j := (map_ne_zero τ).2 (F.coupling_ne_zero j)
  coupling_pow_four_ne_one j := coupling_pow_four_map τ (F.coupling_pow_four_ne_one j)
  hadamard := F.hadamard.map τ
  hadamard_isRootHadamard := isRootHadamard_map τ F.hadamard_isRootHadamard
  hadamard_symm a b := by simp only [Matrix.map_apply, F.hadamard_symm a b]
  magnitude k := τ (F.magnitude k)
  magnitude_reduced := magnitudesReduced_map τ F.magnitude_reduced
  phase s a k := τ (F.phase s a k)
  phase_root s a k := (isOfFinOrder_ringEquiv_iff τ _).2 (F.phase_root s a k)
  entry s a k s' a' k' := by
    rw [F.entry]
    simp only [map_mul, gridFactor_map, Matrix.map_apply]
  profileLaw := profileLaw_map τ F.profileLaw
  signLaw := signLaw_map τ F.signLaw

/-- The Hadamard part of the image is the image of the Hadamard part. -/
theorem NormalForm.hadamardPart_mapEquiv {X : Type} {A : X → X → K} (F : NormalForm A)
    (n : Fin F.twins → ℕ) : (F.mapEquiv τ).hadamardPart n = (F.hadamardPart n).map τ := by
  ext x y
  simp [NormalForm.hadamardPart, NormalForm.mapEquiv, Matrix.map_apply, map_mul]

theorem NormalForm.admissible_mapEquiv {X : Type} {A : X → X → K} (F : NormalForm A)
    {n : Fin F.twins → ℕ} (h : F.Admissible n) : (F.mapEquiv τ).Admissible n :=
  admissibleMultiplicities_map τ h

/-- **A bipartite normal form goes to a bipartite normal form of the image** under an isomorphism of
fields. -/
@[reducible] def BipartiteNormalForm.mapEquiv
    {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B) :
    BipartiteNormalForm fun x y => τ (B x y) where
  bits := F.bits
  order := F.order
  rowTwins := F.rowTwins
  colTwins := F.colTwins
  order_pos := F.order_pos
  rowTwins_pos := F.rowTwins_pos
  colTwins_pos := F.colTwins_pos
  rowColour := F.rowColour
  colColour := F.colColour
  scale := τ F.scale
  scale_ne_zero := (map_ne_zero τ).2 F.scale_ne_zero
  coupling j := τ (F.coupling j)
  coupling_ne_zero j := (map_ne_zero τ).2 (F.coupling_ne_zero j)
  coupling_pow_four_ne_one j := coupling_pow_four_map τ (F.coupling_pow_four_ne_one j)
  hadamard := F.hadamard.map τ
  hadamard_isRootHadamard := isRootHadamard_map τ F.hadamard_isRootHadamard
  rowMagnitude k := τ (F.rowMagnitude k)
  colMagnitude k := τ (F.colMagnitude k)
  rowMagnitude_reduced := magnitudesReduced_map τ F.rowMagnitude_reduced
  colMagnitude_reduced := magnitudesReduced_map τ F.colMagnitude_reduced
  rowPhase s a k := τ (F.rowPhase s a k)
  colPhase s a k := τ (F.colPhase s a k)
  rowPhase_root s a k := (isOfFinOrder_ringEquiv_iff τ _).2 (F.rowPhase_root s a k)
  colPhase_root s a k := (isOfFinOrder_ringEquiv_iff τ _).2 (F.colPhase_root s a k)
  entry s a k s' a' k' := by
    rw [F.entry]
    simp only [map_mul, gridFactor_map, Matrix.map_apply]
  rowProfileLaw := profileLaw_map τ F.rowProfileLaw
  rowSignLaw := signLaw_map τ F.rowSignLaw
  colProfileLaw := profileLaw_map τ F.colProfileLaw
  colSignLaw := signLaw_map τ F.colSignLaw

theorem BipartiteNormalForm.hadamardPart_mapEquiv {L R : Type} {B : L → R → K}
    (F : BipartiteNormalForm B) (n : Fin F.rowTwins → ℕ) (n' : Fin F.colTwins → ℕ) :
    (F.mapEquiv τ).hadamardPart n n' = (F.hadamardPart n n').map τ := by
  ext x y
  simp [BipartiteNormalForm.hadamardPart, BipartiteNormalForm.mapEquiv, Matrix.map_apply, map_mul]

theorem BipartiteNormalForm.rowAdmissible_mapEquiv {L R : Type} {B : L → R → K}
    (F : BipartiteNormalForm B) {n : Fin F.rowTwins → ℕ} (h : F.RowAdmissible n) :
    (F.mapEquiv τ).RowAdmissible n :=
  admissibleMultiplicities_map τ h

theorem BipartiteNormalForm.colAdmissible_mapEquiv {L R : Type} {B : L → R → K}
    (F : BipartiteNormalForm B) {n : Fin F.colTwins → ℕ} (h : F.ColAdmissible n) :
    (F.mapEquiv τ).ColAdmissible n :=
  admissibleMultiplicities_map τ h

end MapEquiv

end SymPlGH.Paper
