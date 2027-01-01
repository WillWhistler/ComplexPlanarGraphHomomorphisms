module

public import SymPlGH.Paper.Classification.BridgesParts
public import SymPlGH.Paper.Classification.Bridges

/-!
# Normal forms, Hadamard parts and the criterion

A normal form here is a normal form of the working definitions with the data
of the profile law and the sign law added (`NormalForm.toPaper`,
`NormalForm.ofPaper`); the same for bipartite normal forms. Two Hadamard parts
of one normal form have power sums proportional degree by degree, so they have
finite type together (`HadamardPart.finiteType_iff`), and so has the Hadamard
part with admissible multiplicities of the working definitions. Hence a block
has a normal form with a Hadamard part of finite type here exactly when it has
one there, and the criterion here is the criterion there
(`criterion_iff_criterionHolds`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Paper SymPlGH.Structure.Grid

variable {bits order : ℕ}

/-! ### Signs and Ising factors -/

theorem sign_eq_signCharacter {e : ℕ} (b : Fin e → Bool) (s : Fin e → Fin 2) :
    sign b s = signCharacter b s := by
  unfold sign signCharacter
  refine Finset.prod_congr rfl fun j _ => ?_
  generalize s j = c
  generalize b j = β
  fin_cases c <;> cases β <;> simp [spin]

theorem isingFactor_eq_gridFactor {e : ℕ} (κ : Fin e → Qbar) (s s' : Fin e → Fin 2) :
    isingFactor κ s s' = gridFactor κ s s' := rfl

/-! ### The laws of the twins -/

namespace Twins

variable (T : Twins bits order)

theorem profileLaw : ProfileLaw T.phase T.magnitude := fun d =>
  ⟨T.profileVector d, fun a => ⟨T.multiplier d a, (T.multiplier_root d a).imp_left
    SymPlGH.Classification.IsRootOfUnity.isOfFinOrder, by rw [← profile_eq_phaseProfile, T.laws, sign_zero, one_mul]⟩⟩

theorem signLaw : SignLaw T.phase T.magnitude := fun d =>
  ⟨T.signVector d, fun s a => by
    rw [← profile_eq_phaseProfile, ← profile_eq_phaseProfile, T.laws, T.laws, sign_zero, one_mul,
      smul_smul, sign_eq_signCharacter]⟩

theorem magnitudes_reduced : MagnitudesReduced T.magnitude :=
  ⟨T.magnitude_ne_zero, fun k l h => T.magnitude_reduced k l (isRootOfUnity_of_isOfFinOrder h)⟩

end Twins

open Classical in
/-- The twins of one side read off phases and magnitudes that obey the two
laws, with the law data chosen and the multipliers set to zero at a degree at
which every class vanishes. -/
def twinsOfLaws {t : ℕ} (ht : 0 < t) (magnitude : Fin t → Qbar)
    (phase : (Fin bits → Fin 2) → Fin order → Fin t → Qbar) (hm : MagnitudesReduced magnitude)
    (hroot : ∀ s a k, IsOfFinOrder (phase s a k)) (hP : ProfileLaw phase magnitude)
    (hS : SignLaw phase magnitude) : Twins bits order where
  count := t
  count_pos := ht
  magnitude := magnitude
  magnitude_ne_zero := hm.1
  magnitude_reduced k l h := hm.2 k l (h.isOfFinOrder)
  phase := phase
  phase_root s a k := isRootOfUnity_of_isOfFinOrder (hroot s a k)
  profileVector := hP.vector
  multiplier d a := if ∀ s a, profile magnitude phase s a d = 0 then 0 else hP.multiplier a d
  signVector d := (hS d).choose
  multiplier_root d a := by
    split_ifs
    · exact Or.inr rfl
    · exact (((hP d).choose_spec a).choose_spec.1).imp_left isRootOfUnity_of_isOfFinOrder
  laws d s a := by
    split_ifs with h
    · rw [h s a, mul_zero, zero_smul]
    · rw [profile_eq_phaseProfile, (hS d).choose_spec s a, hP.profile_eq, smul_smul,
        sign_eq_signCharacter]
  multiplier_vanishing d h a := ite_eq_left h

/-! ### Normal forms -/

/-- A normal form here is a normal form of the working definitions. -/
def NormalForm.toPaper {X : Type} {A : X → X → Qbar} (F : SymPlGH.Classification.NormalForm A) :
    SymPlGH.Paper.NormalForm A where
  bits := F.bits
  order := F.order
  twins := F.twins.count
  order_pos := F.order_pos
  twins_pos := F.twins.count_pos
  colour := F.colour
  scale := F.scale
  scale_ne_zero := F.scale_ne_zero
  coupling := F.coupling
  coupling_ne_zero := F.coupling_ne_zero
  coupling_pow_four_ne_one := F.coupling_pow_four_ne_one
  hadamard := F.hadamard
  hadamard_isRootHadamard := (isRootHadamard_iff_isButsonHadamard _).2 F.hadamard_isHadamard
  hadamard_symm := F.hadamard_symm
  magnitude := F.twins.magnitude
  magnitude_reduced := F.twins.magnitudes_reduced
  phase := F.twins.phase
  phase_root s a k := (F.twins.phase_root s a k).isOfFinOrder
  entry s a k s' a' k' := by
    rw [F.entry, isingFactor_eq_gridFactor]
    ring
  profileLaw := F.twins.profileLaw
  signLaw := F.twins.signLaw

/-- A normal form of the working definitions is a normal form here. -/
def NormalForm.ofPaper {X : Type} {A : X → X → Qbar} (F : SymPlGH.Paper.NormalForm A) :
    SymPlGH.Classification.NormalForm A where
  bits := F.bits
  order := F.order
  order_pos := F.order_pos
  twins := twinsOfLaws F.twins_pos F.magnitude F.phase F.magnitude_reduced F.phase_root
    F.profileLaw F.signLaw
  colour := F.colour
  scale := F.scale
  scale_ne_zero := F.scale_ne_zero
  coupling := F.coupling
  coupling_ne_zero := F.coupling_ne_zero
  coupling_pow_four_ne_one := F.coupling_pow_four_ne_one
  hadamard := F.hadamard
  hadamard_isHadamard := (isRootHadamard_iff_isButsonHadamard _).1 F.hadamard_isRootHadamard
  hadamard_symm := F.hadamard_symm
  entry s a k s' a' k' := by
    show _ = F.scale * gridFactor F.coupling s s' * F.hadamard a a' *
      (F.magnitude k * F.magnitude k') * (F.phase s a k * F.phase s' a' k')
    exact (F.entry s a k s' a' k').trans (by ring)

theorem hasNormalForm_iff {X : Type} (A : X → X → Qbar) :
    SymPlGH.Classification.HasNormalForm A ↔ SymPlGH.Paper.HasNormalForm A :=
  ⟨fun ⟨F⟩ => ⟨F.toPaper⟩, fun ⟨F⟩ => ⟨SymPlGH.Classification.NormalForm.ofPaper F⟩⟩

/-- A bipartite normal form here is one of the working definitions. -/
def BipartiteNormalForm.toPaper {L R : Type} {B : L → R → Qbar} (F : SymPlGH.Classification.BipartiteNormalForm B) :
    SymPlGH.Paper.BipartiteNormalForm B where
  bits := F.bits
  order := F.order
  rowTwins := F.rows.count
  colTwins := F.cols.count
  order_pos := F.order_pos
  rowTwins_pos := F.rows.count_pos
  colTwins_pos := F.cols.count_pos
  rowColour := F.rowColour
  colColour := F.colColour
  scale := F.scale
  scale_ne_zero := F.scale_ne_zero
  coupling := F.coupling
  coupling_ne_zero := F.coupling_ne_zero
  coupling_pow_four_ne_one := F.coupling_pow_four_ne_one
  hadamard := F.hadamard
  hadamard_isRootHadamard := (isRootHadamard_iff_isButsonHadamard _).2 F.hadamard_isHadamard
  rowMagnitude := F.rows.magnitude
  colMagnitude := F.cols.magnitude
  rowMagnitude_reduced := F.rows.magnitudes_reduced
  colMagnitude_reduced := F.cols.magnitudes_reduced
  rowPhase := F.rows.phase
  colPhase := F.cols.phase
  rowPhase_root s a k := (F.rows.phase_root s a k).isOfFinOrder
  colPhase_root s a k := (F.cols.phase_root s a k).isOfFinOrder
  entry s a k s' a' k' := by
    rw [F.entry, isingFactor_eq_gridFactor]
    ring
  rowProfileLaw := F.rows.profileLaw
  rowSignLaw := F.rows.signLaw
  colProfileLaw := F.cols.profileLaw
  colSignLaw := F.cols.signLaw

/-- A bipartite normal form of the working definitions is one here. -/
def BipartiteNormalForm.ofPaper {L R : Type} {B : L → R → Qbar}
    (F : SymPlGH.Paper.BipartiteNormalForm B) : SymPlGH.Classification.BipartiteNormalForm B where
  bits := F.bits
  order := F.order
  order_pos := F.order_pos
  rows := twinsOfLaws F.rowTwins_pos F.rowMagnitude F.rowPhase F.rowMagnitude_reduced
    F.rowPhase_root F.rowProfileLaw F.rowSignLaw
  cols := twinsOfLaws F.colTwins_pos F.colMagnitude F.colPhase F.colMagnitude_reduced
    F.colPhase_root F.colProfileLaw F.colSignLaw
  rowColour := F.rowColour
  colColour := F.colColour
  scale := F.scale
  scale_ne_zero := F.scale_ne_zero
  coupling := F.coupling
  coupling_ne_zero := F.coupling_ne_zero
  coupling_pow_four_ne_one := F.coupling_pow_four_ne_one
  hadamard := F.hadamard
  hadamard_isHadamard := (isRootHadamard_iff_isButsonHadamard _).1 F.hadamard_isRootHadamard
  entry s a k s' a' k' := by
    show _ = F.scale * gridFactor F.coupling s s' * F.hadamard a a' *
      (F.rowMagnitude k * F.colMagnitude k') * (F.rowPhase s a k * F.colPhase s' a' k')
    exact (F.entry s a k s' a' k').trans (by ring)

theorem hasBipartiteNormalForm_iff {L R : Type} (B : L → R → Qbar) :
    SymPlGH.Classification.HasBipartiteNormalForm B ↔ SymPlGH.Paper.HasBipartiteNormalForm B :=
  ⟨fun ⟨F⟩ => ⟨F.toPaper⟩, fun ⟨F⟩ => ⟨SymPlGH.Classification.BipartiteNormalForm.ofPaper F⟩⟩

/-! ### Matrices with twins as twinned expansions -/

/-- A matrix with twins is a twinned expansion of its Hadamard matrix. -/
def Twinned.toExpansion {m : ℕ} {H : Fin m → Fin m → Qbar} {C : Type} [Fintype C]
    {D : C → C → Qbar} (T : Twinned H D) : TwinnedExpansion (K := Qbar) H D where
  index x := (T.colour x).1
  index_surjective a := ⟨T.colour.symm (a, ⟨0, T.twins_pos⟩), by simp⟩
  scale := T.scale
  scale_ne_zero := T.scale_ne_zero
  phase x := T.phase (T.colour x).1 (T.colour x).2
  phase_finOrder x := (T.phase_root _ _).isOfFinOrder
  entry x y := by
    have := T.entry (T.colour x).1 (T.colour x).2 (T.colour y).1 (T.colour y).2
    simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using this

/-- The sum over the pairs `(a', k)` with `a' = a` of a function of the pair. -/
theorem sum_filter_fst {m t : ℕ} {C : Type} [Fintype C] (c : C ≃ Fin m × Fin t)
    (g : Fin m → Fin t → Qbar) (a : Fin m) :
    ∑ x ∈ Finset.univ.filter (fun x => (c x).1 = a), g (c x).1 (c x).2 = ∑ k, g a k := by
  rw [Finset.sum_filter, ← c.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun k _ => ite_eq_right hb
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem Twinned.powerSum_toExpansion {m : ℕ} {H : Fin m → Fin m → Qbar} {C : Type} [Fintype C]
    {D : C → C → Qbar} (T : Twinned H D) (a : Fin m) (d : ℕ) :
    T.toExpansion.powerSum a d = ∑ k, T.phase a k ^ d :=
  sum_filter_fst T.colour (fun a k => T.phase a k ^ d) a

/-- A rectangular matrix with twins is a twinned expansion of its Hadamard
matrix, as a bipartite block. -/
def TwinnedBlock.toExpansion {m : ℕ} {H : Fin m → Fin m → Qbar} {L R : Type} [Fintype L]
    [Fintype R] {D : L → R → Qbar} (T : TwinnedBlock H D) :
    TwinnedBlockExpansion (K := Qbar) H D where
  rowIndex x := (T.rowColour x).1
  colIndex y := (T.colColour y).1
  rowIndex_surjective a := ⟨T.rowColour.symm (a, ⟨0, T.rowTwins_pos⟩), by simp⟩
  colIndex_surjective a := ⟨T.colColour.symm (a, ⟨0, T.colTwins_pos⟩), by simp⟩
  scale := T.scale
  scale_ne_zero := T.scale_ne_zero
  rowPhase x := T.rowPhase (T.rowColour x).1 (T.rowColour x).2
  colPhase y := T.colPhase (T.colColour y).1 (T.colColour y).2
  rowPhase_finOrder x := (T.rowPhase_root _ _).isOfFinOrder
  colPhase_finOrder y := (T.colPhase_root _ _).isOfFinOrder
  entry x y := by
    have := T.entry (T.rowColour x).1 (T.rowColour x).2 (T.colColour y).1 (T.colColour y).2
    simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using this

theorem TwinnedBlock.rowPowerSum_toExpansion {m : ℕ} {H : Fin m → Fin m → Qbar} {L R : Type}
    [Fintype L] [Fintype R] {D : L → R → Qbar} (T : TwinnedBlock H D) (a : Fin m) (d : ℕ) :
    T.toExpansion.rowPowerSum a d = ∑ k, T.rowPhase a k ^ d :=
  sum_filter_fst T.rowColour (fun a k => T.rowPhase a k ^ d) a

theorem TwinnedBlock.colPowerSum_toExpansion {m : ℕ} {H : Fin m → Fin m → Qbar} {L R : Type}
    [Fintype L] [Fintype R] {D : L → R → Qbar} (T : TwinnedBlock H D) (a : Fin m) (d : ℕ) :
    T.toExpansion.colPowerSum a d = ∑ k, T.colPhase a k ^ d :=
  sum_filter_fst T.colColour (fun a k => T.colPhase a k ^ d) a

/-! ### Two Hadamard parts have proportional power sums -/

/-- Two families of phases with the power sums of a Hadamard part have
proportional power sums at every degree, with a nonzero constant. -/
theorem Twins.proportional (T : Twins bits order) {t t' : ℕ} {ψ : Fin order → Fin t → Qbar}
    {ψ' : Fin order → Fin t' → Qbar} {p p' : ℕ → Qbar} (h : T.HasPowerSums ψ p)
    (h' : T.HasPowerSums ψ' p') (d : ℕ) :
    ∃ κ : Qbar, κ ≠ 0 ∧ ∀ a, ∑ k, ψ' a k ^ d = κ * ∑ k, ψ a k ^ d := by
  by_cases hv : T.Vanishes d
  · refine ⟨1, one_ne_zero, fun a => ?_⟩
    rw [h.2 d a, h'.2 d a, T.multiplier_vanishing d hv a, mul_zero, mul_zero, mul_zero]
  · refine ⟨p' d / p d, div_ne_zero (h'.1 d hv) (h.1 d hv), fun a => ?_⟩
    rw [h.2 d a, h'.2 d a, ← mul_assoc, div_mul_cancel₀ _ (h.1 d hv)]

/-- **Two Hadamard parts of one normal form have finite type together.** -/
theorem HadamardPart.finiteType_iff {X : Type} {A : X → X → Qbar} {F : SymPlGH.Classification.NormalForm A}
    {C C' : Type} [Fintype C] [Fintype C'] {D : C → C → Qbar} {D' : C' → C' → Qbar}
    (S : HadamardPart F D) (S' : HadamardPart F D') : SymPlGH.Classification.FiniteType D ↔ SymPlGH.Classification.FiniteType D' := by
  rw [finiteType_iff_paper, finiteType_iff_paper]
  refine finiteType_iff_of_powerSum S.twinned.toExpansion S'.twinned.toExpansion fun d => ?_
  obtain ⟨κ, hκ, h⟩ := F.twins.proportional S.powerSums S'.powerSums d
  exact ⟨κ, hκ, fun a => (S'.twinned.powerSum_toExpansion a d).trans
    ((h a).trans (congrArg (κ * ·) (S.twinned.powerSum_toExpansion a d).symm))⟩

/-- **Two Hadamard parts of one bipartite normal form have finite type
together.** -/
theorem BipartiteHadamardPart.finiteTypeBlock_iff {L R : Type} {B : L → R → Qbar}
    {F : SymPlGH.Classification.BipartiteNormalForm B} {L₁ R₁ L₂ R₂ : Type} [Fintype L₁] [Fintype R₁] [Fintype L₂]
    [Fintype R₂] {D : L₁ → R₁ → Qbar} {D' : L₂ → R₂ → Qbar} (S : BipartiteHadamardPart F D)
    (S' : BipartiteHadamardPart F D') : SymPlGH.Classification.FiniteTypeBlock D ↔ SymPlGH.Classification.FiniteTypeBlock D' := by
  rw [finiteTypeBlock_iff_paper, finiteTypeBlock_iff_paper]
  refine finiteTypeBlock_iff_of_powerSum S.twinned.toExpansion S'.twinned.toExpansion
    (fun d => ?_) (fun d => ?_)
  · obtain ⟨κ, hκ, h⟩ := F.rows.proportional S.rowPowerSums S'.rowPowerSums d
    exact ⟨κ, hκ, fun a => (S'.twinned.rowPowerSum_toExpansion a d).trans
      ((h a).trans (congrArg (κ * ·) (S.twinned.rowPowerSum_toExpansion a d).symm))⟩
  · obtain ⟨κ, hκ, h⟩ := F.cols.proportional S.colPowerSums S'.colPowerSums d
    exact ⟨κ, hκ, fun a => (S'.twinned.colPowerSum_toExpansion a d).trans
      ((h a).trans (congrArg (κ * ·) (S.twinned.colPowerSum_toExpansion a d).symm))⟩

/-! ### The Hadamard part with multiplicities -/

/-- The Hadamard part with multiplicities `n` of a normal form of the working
definitions, renumbered, has its type. -/
theorem paperFiniteType_twinnedMatrix_iff {X : Type} {A : X → X → Qbar}
    (F : SymPlGH.Paper.NormalForm A) {n : Fin F.twins → ℕ} (hn : ∀ k, 0 < n k) :
    SymPlGH.Paper.FiniteType
        (Matrix.of (twinnedMatrix F.hadamard fun a j => F.phase 0 a (copyEquiv n j).1)) ↔
      SymPlGH.Paper.FiniteType (F.hadamardPart n) := by
  let T := twinnedMatrixTwinned (sum_pos_of_pos F.twins_pos hn) F.hadamard
    (fun a j => F.phase 0 a (copyEquiv n j).1)
    (fun a j => isRootOfUnity_of_isOfFinOrder (F.phase_root _ _ _))
  refine finiteType_iff_of_powerSum T.toExpansion (F.cellExpansion 0 n hn) fun d =>
    ⟨1, one_ne_zero, fun a => ?_⟩
  rw [one_mul]
  exact (F.cellExpansion_powerSum 0 n hn a d).trans
    ((sum_copyEquiv_pow n (F.phase 0) a d).symm.trans (T.powerSum_toExpansion a d).symm)

/-- The same for bipartite normal forms. -/
theorem paperFiniteTypeBlock_twinnedBlockMatrix_iff {L R : Type} {B : L → R → Qbar}
    (F : SymPlGH.Paper.BipartiteNormalForm B) {n : Fin F.rowTwins → ℕ} {n' : Fin F.colTwins → ℕ}
    (hn : ∀ k, 0 < n k) (hn' : ∀ k, 0 < n' k) :
    SymPlGH.Paper.FiniteTypeBlock (Matrix.of (twinnedBlockMatrix F.hadamard
        (fun a j => F.rowPhase 0 a (copyEquiv n j).1)
        (fun a j => F.colPhase 0 a (copyEquiv n' j).1))) ↔
      SymPlGH.Paper.FiniteTypeBlock (F.hadamardPart n n') := by
  let T := twinnedBlockMatrixTwinned (sum_pos_of_pos F.rowTwins_pos hn)
    (sum_pos_of_pos F.colTwins_pos hn') F.hadamard
    (fun a j => F.rowPhase 0 a (copyEquiv n j).1) (fun a j => F.colPhase 0 a (copyEquiv n' j).1)
    (fun a j => isRootOfUnity_of_isOfFinOrder (F.rowPhase_root _ _ _))
    (fun a j => isRootOfUnity_of_isOfFinOrder (F.colPhase_root _ _ _))
  refine finiteTypeBlock_iff_of_powerSum T.toExpansion (F.cellExpansion 0 0 n n' hn hn')
    (fun d => ⟨1, one_ne_zero, fun a => ?_⟩) (fun d => ⟨1, one_ne_zero, fun a => ?_⟩)
  · rw [one_mul]
    exact (F.cellExpansion_rowPowerSum 0 0 n n' hn hn' a d).trans
      ((sum_copyEquiv_pow n (F.rowPhase 0) a d).symm.trans (T.rowPowerSum_toExpansion a d).symm)
  · rw [one_mul]
    exact (F.cellExpansion_colPowerSum 0 0 n n' hn hn' a d).trans
      ((sum_copyEquiv_pow n' (F.colPhase 0) a d).symm.trans (T.colPowerSum_toExpansion a d).symm)

/-- **A Hadamard part of finite type, here and in the working definitions.** -/
theorem hasFiniteTypeForm_iff {X : Type} (A : X → X → Qbar) :
    HasFiniteTypeForm A ↔ HasFiniteTypeNormalForm A := by
  constructor
  · rintro ⟨F, r, D, ⟨S⟩, ft⟩
    obtain ⟨n, hn⟩ := F.twins.exists_admissible
    refine ⟨F.toPaper, n, hn, (paperFiniteType_twinnedMatrix_iff F.toPaper hn.1).1 ?_⟩
    exact (finiteType_iff_paper _).1 ((S.finiteType_iff (F.partOf hn)).1 ft)
  · rintro ⟨F, n, hn, ft⟩
    let G := SymPlGH.Classification.NormalForm.ofPaper F
    refine ⟨G, _, _, ⟨G.partOf (n := n) hn⟩, ?_⟩
    exact (finiteType_iff_paper _).2 ((paperFiniteType_twinnedMatrix_iff F hn.1).2 ft)

/-- **A bipartite Hadamard part of finite type, here and in the working
definitions.** -/
theorem hasFiniteTypeBipartiteForm_iff {L R : Type} (B : L → R → Qbar) :
    HasFiniteTypeBipartiteForm B ↔ HasFiniteTypeBipartiteNormalForm B := by
  constructor
  · rintro ⟨F, l, r, D, ⟨S⟩, ft⟩
    obtain ⟨n, hn⟩ := F.rows.exists_admissible
    obtain ⟨n', hn'⟩ := F.cols.exists_admissible
    refine ⟨F.toPaper, n, n', hn, hn',
      (paperFiniteTypeBlock_twinnedBlockMatrix_iff F.toPaper hn.1 hn'.1).1 ?_⟩
    exact (finiteTypeBlock_iff_paper _).1 ((S.finiteTypeBlock_iff (F.partOf hn hn')).1 ft)
  · rintro ⟨F, n, n', hn, hn', ft⟩
    let G := SymPlGH.Classification.BipartiteNormalForm.ofPaper F
    refine ⟨G, _, _, _, ⟨G.partOf (n := n) (n' := n') hn hn'⟩, ?_⟩
    exact (finiteTypeBlock_iff_paper _).2
      ((paperFiniteTypeBlock_twinnedBlockMatrix_iff F hn.1 hn'.1).2 ft)

/-! ### The criterion -/

theorem blockCriterion_iff {X : Type} (M : X → X → Qbar) (C : Set X) :
    SymPlGH.Classification.BlockCriterion M C ↔ SymPlGH.Paper.BlockCriterion M C :=
  or_congr Iff.rfl (or_congr (hasFiniteTypeForm_iff _)
    (exists_congr fun _ => and_congr Iff.rfl (hasFiniteTypeBipartiteForm_iff _)))

/-- **The criterion here is the criterion of the working definitions.** -/
theorem criterion_iff_criterionHolds {q : ℕ} (P : Presentation q) :
    Criterion P ↔ CriterionHolds P := by
  refine forall_congr' fun x => ?_
  rw [blockOf_eq_supportBlock _ P.denotation.symmetric]
  exact blockCriterion_iff _ _

end SymPlGH.Classification
