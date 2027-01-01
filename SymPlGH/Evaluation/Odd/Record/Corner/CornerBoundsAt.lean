module

public import SymPlGH.Evaluation.Odd.Record.CombCornerBounds
public import SymPlGH.Evaluation.Odd.Record.HeightLevelsAt

/-!
# The coordinate bounds of the corner projections at a member

Theorem 15.20, Lemma 15.24.

* `VerShared.exists_readerWord_geom`: **the readers of a word have a coordinate bound geometric in its length**, the
  readers of a word being the tensor product of the readers of its pieces.
* `PhaseComp.stateMat_unitWord`: at a member `C` of the phase calculation over an abstract action, **the unit word
  acts as the readers of the word cut by the member** (`unitState` acts as the readers, Lemma 15.17); hence its action
  has a coordinate bound of size `O((|U| + 1)²)` (`PhaseComp.exists_unitWord_bound`).
* `PhaseComp.corner_bound_of_cycle`, `PhaseComp.exists_corner_bound`: **the corner projection of a word of read
  pieces has a coordinate bound of size `O((|U| + 1)²)`** when the actions of its class three-cycles are keys of the
  level `|U| + 1`: with class three-cycles it is the average of the products of their actions
  (`PhaseComp.matBound_corner_mul_level`), without them it is the unit word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement
open RecordDatum
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

open _root_.SymPlGH.Evaluation.Odd.Record.Height (MatBound keyDen keyNum KeyBounded sDen sNum sDen_pos heightBase
  two_le_heightBase card_classPerms_le card_reg_wordIdx_le keyDen_le_heightBase keyNum_le_heightBase dim_le_heightBase
  sNum_le_heightBase sDen_le_heightBase den_join_le num_join_le matBound_otensor exists_matBound_one matBound_kron_one
  geom_le_two_pow_sq pow_mul_le_two_pow_sq exists_matBound_sigma exists_bound_of_fintype card_wordIdx_le)

/-! ## The readers of a word -/

/-- **The readers of a word have a coordinate bound geometric in its length**: the readers of `a U` are the tensor
product of the reader of `a` with the readers of `U`. -/
theorem VerShared.exists_readerWord_geom (S : VerShared R laws) :
    ∃ D₀ B₀ α β : ℕ, 0 < D₀ ∧ 0 < α ∧ ∀ U : List (Fin S.pieces),
      MatBound (recPres L) (D₀ * α ^ U.length) (B₀ * β ^ U.length)
        (atUnit (R.regAlgebra laws) (readerWord laws S.reader U)) := by
  obtain ⟨D₀, B₀, hD₀, h₀⟩ := exists_matBound_one (L := L)
  obtain ⟨D₁, B₁, hD₁, h₁⟩ := exists_matBound_sigma (L := L) fun a : Fin S.pieces =>
    atUnit (R.regAlgebra laws) (S.reader a) * (wordPassage (R.refPassage laws) [S.base a]).cinv
  obtain ⟨Dc, Bc, hDc, hc⟩ := exists_matBound_sigma (L := L) fun a : Fin S.pieces =>
    (wordPassage (R.refPassage laws) [S.base a]).c
  obtain ⟨Y₀, hY₀⟩ := exists_bound_of_fintype fun a : Fin S.pieces =>
    Fintype.card (WordIdx R.letterDim [S.base a])
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = Y₀ * (Fintype.card R.Reg * (Fintype.card R.Reg * ((recPres L).dimension *
      (recPres L).dimension * ((recPres L).dimension * (recPres L).dimension * B₁ * sNum (recPres L)) * Bc *
        sNum (recPres L)))) := ⟨_, rfl⟩
  refine ⟨D₀, B₀, D₁ * sDen (recPres L) * Dc * sDen (recPres L), β, hD₀,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hD₁ (sDen_pos _)) hDc) (sDen_pos _), fun U => ?_⟩
  induction U with
  | nil =>
    have h := h₀ (R.Reg × WordIdx R.letterDim [])
    simpa only [List.length_nil, pow_zero, mul_one, readerWord, atUnit_oid_one laws] using h
  | cons a U ih =>
    have hprod := matBound_otensor (laws := laws) (S.reader a) (readerWord laws S.reader U) (h₁ a) ih (hc a)
    change MatBound (recPres L) _ _ (atUnit (R.regAlgebra laws) (otensor laws (S.reader a)
      (readerWord laws S.reader U)))
    refine hprod.of_eq_le (by rw [List.length_cons]; ring) ?_
    calc _ ≤ Y₀ * (Fintype.card R.Reg * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
          ((recPres L).dimension * (recPres L).dimension * B₁ * (B₀ * β ^ U.length) * sNum (recPres L)) * Bc *
            sNum (recPres L)))) := Nat.mul_le_mul_right _ (hY₀ a)
      _ = B₀ * β ^ (a :: U).length := by rw [List.length_cons, hβ]; ring

namespace PhaseComp

open VerificationData (classThreeCycles)
open VerShared (classAverageOp_eq_one)
open VerShared (opCoords classAverageOp permOp classPerms)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## The unit word -/

/-- **The unit word acts as the readers of the word cut by the member** (Lemma 15.17: the unit state acts as the
readers). -/
theorem stateMat_unitWord (hA : A.Laws) (U : List (Fin V.pieces)) :
    stateMat U (NMor.unitWord C U) = (R.leftMul C.comp ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K)) *
        atUnit (R.regAlgebra laws) (readerWord laws V.reader U) := by
  show atUnit (R.regAlgebra laws) (A.act U (NMor.unitWord C U).1) = _
  have h : ocut R C.comp (A.act U (A.unitState U)) = ocut R C.comp (readerWord laws V.reader U) := by
    rw [← C.comp_corner, ← ocut_ocut laws, hA.act_unitState U, ocut_ocut laws]
  rw [unitWord_val hA C U, hA.act_ocut U C.comp_central, h, atUnit_ocut]

/-- **The action of the unit word has a coordinate bound of size `O((|U| + 1)²)`.** -/
theorem exists_unitWord_bound (hA : A.Laws) {dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax) :
    ∃ K : ℕ, ∀ U : List (Fin V.pieces), ∃ D B : ℕ, MatBound (recPres L) D B (stateMat U (NMor.unitWord C U)) ∧
      D ≤ 2 ^ (K * (U.length + 1) ^ 2) ∧ B ≤ 2 ^ (K * (U.length + 1) ^ 2) := by
  obtain ⟨D₀, B₀, α, β, -, -, h⟩ := V.exists_readerWord_geom
  obtain ⟨De, Be, -, he⟩ := exists_matBound_sigma (L := L) fun _ : Unit => R.leftMul C.comp
  refine ⟨Nat.size (De * D₀ * sDen (recPres L)) + Nat.size α + (Nat.size (Fintype.card R.Reg *
    ((recPres L).dimension * (recPres L).dimension * Be * B₀ * sNum (recPres L))) + Nat.size (dmax * β)),
    fun U => ?_⟩
  have hk := (matBound_kron_one (Y := WordIdx R.letterDim (U.map V.base)) (he ())).mul (h U)
  have hcard : Fintype.card (R.Reg × WordIdx R.letterDim (U.map V.base)) ≤
      Fintype.card R.Reg * dmax ^ U.length := by
    rw [Fintype.card_prod]
    have h1 := card_wordIdx_le R.letterDim hdmax (U.map V.base)
    rw [List.length_map] at h1
    exact Nat.mul_le_mul_left _ h1
  rw [stateMat_unitWord hA U]
  refine ⟨_, _, hk, ?_, ?_⟩
  · calc De * (D₀ * α ^ U.length) * sDen (recPres L) = De * D₀ * sDen (recPres L) * α ^ U.length := by ring
      _ ≤ 2 ^ ((Nat.size (De * D₀ * sDen (recPres L)) + Nat.size α) * (U.length + 1) ^ 2) :=
          geom_le_two_pow_sq _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  · calc Fintype.card (R.Reg × WordIdx R.letterDim (U.map V.base)) * ((recPres L).dimension *
          (recPres L).dimension * Be * (B₀ * β ^ U.length) * sNum (recPres L))
        ≤ Fintype.card R.Reg * dmax ^ U.length * ((recPres L).dimension * (recPres L).dimension *
          Be * (B₀ * β ^ U.length) * sNum (recPres L)) := Nat.mul_le_mul_right _ hcard
      _ = Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * Be * B₀ * sNum (recPres L)) *
          (dmax * β) ^ U.length := by
          rw [mul_pow]
          ring
      _ ≤ 2 ^ ((Nat.size (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * Be * B₀ *
          sNum (recPres L))) + Nat.size (dmax * β)) * (U.length + 1) ^ 2) := geom_le_two_pow_sq _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))

/-! ## The corner projections -/

/-- **The corner projection of a word of read pieces with class three-cycles** (Theorem 15.20): with the actions of the
class three-cycles keys of the level `|U| + 1`, `𝔇 = 𝔇 · 1` has denominator and numerator bounds `M^(30 (|U| + 1)²)`
times those of the identity (`PhaseComp.matBound_corner_mul_level`). -/
theorem corner_bound_of_cycle (hAL : C.ActionLaws) (U : List (Fin V.pieces)) (hU : C.LiveWord U) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (D : C.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) {c₀ : Perm (Fin U.length)}
    (hc₀ : c₀ ∈ classThreeCycles cls) {D₀ B₀ T dmax vD vB : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax)
    (htest : ∀ g ∈ classThreeCycles cls,
      KeyBounded D₀ B₀ T (U.length + 1) (stateMat U (classCycleState C U cls hcls g)))
    (hv : MatBound (recPres L) vD vB (1 : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base))
      (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K)) :
    ∃ D' B' : ℕ, MatBound (recPres L) D' B' (stateMat U D) ∧
      D' ≤ heightBase L R D₀ B₀ T dmax ^ (30 * (U.length + 1) ^ 2) * vD ∧
      B' ≤ heightBase L R D₀ B₀ T dmax ^ (30 * (U.length + 1) ^ 2) * vB := by
  classical
  set M := heightBase L R D₀ B₀ T dmax with hMdef
  have hM2 : 2 ≤ M := two_le_heightBase
  have h3 : 3 ≤ U.length := by
    have hle := Finset.card_le_univ c₀.supportFinset
    rw [hc₀.1.card_supportFinset, Fintype.card_fin] at hle
    exact hle
  have hb := matBound_corner_mul_level hAL U hU cls hcls D hD hc₀ (Nat.le_succ U.length) htest hv
  rw [Matrix.mul_one] at hb
  have hpow : ∀ {x y : ℕ}, x ≤ y → M ^ x ≤ M ^ y := fun h => Nat.pow_le_pow_right (by omega) h
  have hG : (V.classPerms U cls).card ≤ M ^ ((U.length + 1) * (U.length + 1)) :=
    (card_classPerms_le U cls hM2).trans (hpow (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))
  have hX : Fintype.card (R.Reg × WordIdx R.letterDim (U.map V.base)) *
      ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T (U.length + 1) * sNum (recPres L)) ≤
      M ^ (6 * (U.length + 1) + 4) := by
    have hcard := card_reg_wordIdx_le (L := L) (R := R) (D₀ := D₀) (B₀ := B₀) (T := T) hdmax (U.map V.base)
    rw [List.length_map] at hcard
    have hkB : keyNum L B₀ T (U.length + 1) ≤ M ^ (5 * (U.length + 1)) := keyNum_le_heightBase _
    calc Fintype.card (R.Reg × WordIdx R.letterDim (U.map V.base)) *
          ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T (U.length + 1) * sNum (recPres L))
        ≤ M ^ (U.length + 1) * (M * M * M ^ (5 * (U.length + 1)) * M) :=
          Nat.mul_le_mul hcard (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul dim_le_heightBase
            dim_le_heightBase) hkB) sNum_le_heightBase)
      _ = M ^ (6 * (U.length + 1) + 3) := by ring
      _ ≤ M ^ (6 * (U.length + 1) + 4) := hpow (by omega)
  refine ⟨_, _, hb, ?_, ?_⟩
  · exact den_join_le hM2 (keyDen_le_heightBase _) sDen_le_heightBase (Nat.le_mul_of_pos_left _ (by omega)) hG
      (by omega)
  · exact num_join_le hM2 hX (keyDen_le_heightBase _) sDen_le_heightBase
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))) hG (by omega)

/-- **The corner projection of every word of read pieces has a coordinate bound of size
`O((|U| + 1)²)`** (Section 15), when the actions of its class three-cycles are keys of the level
`|U| + 1`: with class three-cycles
by `PhaseComp.corner_bound_of_cycle`, without them the corner is the unit word (`PhaseComp.exists_unitWord_bound`). -/
theorem exists_corner_bound (hA : A.Laws) (hAL : C.ActionLaws) (Cl : Type) [Fintype Cl] [DecidableEq Cl]
    {D₀ B₀ T dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax) :
    ∃ Kq : ℕ, ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
      (D : C.NMor [] U), C.LiveWord U → D.ω = opCoords U (V.classAverageOp U cls) →
      (∀ g ∈ classThreeCycles cls,
        KeyBounded D₀ B₀ T (U.length + 1) (stateMat U (classCycleState C U cls hcls g))) →
      ∃ D' B' : ℕ, MatBound (recPres L) D' B' (stateMat U D) ∧ D' ≤ 2 ^ (Kq * (U.length + 1) ^ 2) ∧
        B' ≤ 2 ^ (Kq * (U.length + 1) ^ 2) := by
  obtain ⟨vD, vB, -, hv⟩ := exists_matBound_one (L := L)
  obtain ⟨Ku, hKu⟩ := exists_unitWord_bound (C := C) hA hdmax
  refine ⟨Ku + (30 * Nat.size (heightBase L R D₀ B₀ T dmax) + Nat.size vD + Nat.size vB),
    fun U cls hcls D hU hD htest => ?_⟩
  have hσ : 1 ≤ U.length + 1 := Nat.succ_pos _
  by_cases h3 : ∃ c₀, c₀ ∈ classThreeCycles cls
  · obtain ⟨c₀, hc₀⟩ := h3
    obtain ⟨D', B', hb, hD', hB'⟩ := corner_bound_of_cycle hAL U hU cls hcls D hD hc₀ hdmax htest (hv _)
    exact ⟨D', B', hb, hD'.trans (pow_mul_le_two_pow_sq hσ (by omega)),
      hB'.trans (pow_mul_le_two_pow_sq hσ (by omega))⟩
  · push Not at h3
    have hDu : D = NMor.unitWord C U := NMor.ω_injective (by
      rw [hD, classAverageOp_eq_one (V := V) U cls h3, NMor.ω_unitWord_eq U hU])
    subst hDu
    obtain ⟨D', B', hb, hD', hB'⟩ := hKu U
    have hle : 2 ^ (Ku * (U.length + 1) ^ 2) ≤ 2 ^ ((Ku + (30 * Nat.size (heightBase L R D₀ B₀ T dmax) +
        Nat.size vD + Nat.size vB)) * (U.length + 1) ^ 2) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    exact ⟨D', B', hb, hD'.trans hle, hB'.trans hle⟩

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
