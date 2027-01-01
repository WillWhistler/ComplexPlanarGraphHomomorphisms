module

public import SymPlGH.Evaluation.Odd.Record.CombCap
public import SymPlGH.Evaluation.Odd.Record.FamLevels

/-!
# The corners and the families of the comb at the levels of its prefixes

Theorem 15.20 and Lemma 15.24 with its proof (all resulting bit lengths are polynomial).

The corner projection of a word `U` acts with a coordinate bound of size `O((|U| + 1)²)` (`exists_corner_bound`). With
class three-cycles it is the average of the products of their actions, padded to `|U| + 4` factors of keys of the level
`|U| + 1` (`matBound_corner_mul_level`). Without them it is the unit state of the word, the cut tensor product of the
compressed letter units, whose action is the cut tensor product of the actions of the letter units
(`act_tensor_core`), with a coordinate bound geometric in `|U|` (`exists_act_unitState_geom`).

Along the comb, the family of the prefix of length `k + 1` is bounded at the level `k + 2` (`famBounded_combTreeK`): the
family of a join is a family of projected candidates of the prefix and the letter (`NodeFacts`), bounded at the sum of
the levels of the halves (`famBounded_join_level`), the prefix at its level and the letter at the level `1`, when the
actions of the class three-cycles of the prefixes of length `k + 2` are keys of the level `k + 3`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum JoinCore JoinProg
open scoped BigOperators Kronecker
open CombExt (pfx clsPfx length_pfx clsPfx_refines)

namespace Height

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The tensor product of two opened maps**: bounded by the first after the inverse passage of its source, the second
and the passage, as the entries of `tensorConj`. -/
theorem matBound_otensor {laws : R.Laws} {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (f' : R.OMap u' v')
    {D₁ B₁ D₂ B₂ D₃ B₃ : ℕ}
    (h₁ : MatBound (recPres L) D₁ B₁ (atUnit (R.regAlgebra laws) f * (wordPassage (R.refPassage laws) u).cinv))
    (h₂ : MatBound (recPres L) D₂ B₂ (atUnit (R.regAlgebra laws) f'))
    (h₃ : MatBound (recPres L) D₃ B₃ (wordPassage (R.refPassage laws) u).c) :
    MatBound (recPres L) (D₁ * D₂ * sDen (recPres L) * D₃ * sDen (recPres L))
      (Fintype.card (WordIdx R.letterDim u) * (Fintype.card R.Reg * (Fintype.card R.Reg *
        ((recPres L).dimension * (recPres L).dimension *
          ((recPres L).dimension * (recPres L).dimension * B₁ * B₂ * sNum (recPres L)) * B₃ * sNum (recPres L)))))
      (atUnit (R.regAlgebra laws) (otensor laws f f')) := by
  rw [atUnit_otensor]
  exact MatBound.submatrix (matBound_tensorConj _ _ _ _ h₁ h₂ h₃) _ _

/-- **The identity matrices have one coordinate bound.** -/
theorem exists_matBound_one : ∃ D B : ℕ, 0 < D ∧ ∀ (m : Type) [DecidableEq m],
    MatBound (recPres L) D B (1 : Matrix m m L.K) := by
  obtain ⟨D, B, hD, h⟩ := exists_coordinateBound_fintype (P := recPres L) fun _ : Unit => (1 : L.K)
  refine ⟨D, B, hD, fun m _ => ⟨hD, fun i j => ?_⟩⟩
  rw [Matrix.one_apply]
  split_ifs
  · exact h ()
  · exact (recPres L).coordinateBound_zero D B hD

/-- A bounded matrix tensored with an identity keeps its bound. -/
theorem matBound_kron_one {Y Λ : Type} [DecidableEq Y] {D B : ℕ} {M : Matrix Λ Λ L.K}
    (h : MatBound (recPres L) D B M) : MatBound (recPres L) D B (M ⊗ₖ (1 : Matrix Y Y L.K)) := by
  refine ⟨h.1, fun p q => ?_⟩
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs
  · rw [mul_one]
    exact h.2 _ _
  · rw [mul_zero]
    exact (recPres L).coordinateBound_zero D B h.1

/-- **A geometric bound is within the quadratic budget**: `x yⁿ ≤ 2^((size x + size y)(n + 1)²)`. -/
theorem geom_le_two_pow_sq (x y n : ℕ) : x * y ^ n ≤ 2 ^ ((Nat.size x + Nat.size y) * (n + 1) ^ 2) := by
  have hx : x ≤ 2 ^ Nat.size x := (Nat.lt_size_self x).le
  have hy : y ^ n ≤ 2 ^ (Nat.size y * n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self y).le n
  have hn : n ≤ (n + 1) ^ 2 := (Nat.le_succ n).trans (Nat.le_self_pow (by norm_num) _)
  have h1 : 0 < (n + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos n)
  have he : Nat.size x + Nat.size y * n ≤ (Nat.size x + Nat.size y) * (n + 1) ^ 2 := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ h1) (Nat.mul_le_mul_left _ hn)
  calc x * y ^ n ≤ 2 ^ Nat.size x * 2 ^ (Nat.size y * n) := Nat.mul_le_mul hx hy
    _ = 2 ^ (Nat.size x + Nat.size y * n) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) he

/-- **The quadratic cost of a corner is within the quadratic budget**: `M^(30 σ²) v ≤ 2^(K σ²)` for `σ ≥ 1` and
`30 size M + size v ≤ K`. -/
theorem pow_mul_le_two_pow_sq {M v σ K : ℕ} (hσ : 1 ≤ σ) (hK : 30 * Nat.size M + Nat.size v ≤ K) :
    M ^ (30 * σ ^ 2) * v ≤ 2 ^ (K * σ ^ 2) := by
  have hM : M ^ (30 * σ ^ 2) ≤ 2 ^ (Nat.size M * (30 * σ ^ 2)) :=
    calc M ^ (30 * σ ^ 2) ≤ (2 ^ Nat.size M) ^ (30 * σ ^ 2) := Nat.pow_le_pow_left (Nat.lt_size_self M).le _
      _ = 2 ^ (Nat.size M * (30 * σ ^ 2)) := (pow_mul _ _ _).symm
  have h1 : 1 ≤ σ ^ 2 := Nat.one_le_pow _ _ hσ
  have hv : v ≤ 2 ^ (Nat.size v * σ ^ 2) :=
    (Nat.lt_size_self v).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ h1))
  calc M ^ (30 * σ ^ 2) * v ≤ 2 ^ (Nat.size M * (30 * σ ^ 2)) * 2 ^ (Nat.size v * σ ^ 2) := Nat.mul_le_mul hM hv
    _ = 2 ^ ((30 * Nat.size M + Nat.size v) * σ ^ 2) := by
        rw [← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ (K * σ ^ 2) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hK)

/-- A family bounded at a level is bounded at every higher level. -/
theorem FamBounded.level_mono {Kf ℓ ℓ' : ℕ} {m k : Type} {n : ℕ} {f : Fin n → Matrix m k L.K}
    (h : FamBounded Kf ℓ f) (hl : ℓ ≤ ℓ') : FamBounded Kf ℓ' f := by
  obtain ⟨D, B, hm, hD0, hD, hB⟩ := h
  have hle : 2 ^ (Kf * ℓ ^ 3) ≤ 2 ^ (Kf * ℓ' ^ 3) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 3))
  exact ⟨D, B, hm, hD0, hD.trans hle, hB.trans hle⟩

/-- **A family bounded at the level `ℓ + 1` is bounded at the level `ℓ ≥ 1` for eight times the budget.** -/
theorem FamBounded.of_succ {Kf ℓ : ℕ} {m k : Type} {n : ℕ} {f : Fin n → Matrix m k L.K}
    (h : FamBounded Kf (ℓ + 1) f) (hℓ : 1 ≤ ℓ) : FamBounded (8 * Kf) ℓ f := by
  obtain ⟨D, B, hm, hD0, hD, hB⟩ := h
  have h3 : (ℓ + 1) ^ 3 ≤ 8 * ℓ ^ 3 :=
    calc (ℓ + 1) ^ 3 ≤ (2 * ℓ) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * ℓ ^ 3 := by ring
  have hle : 2 ^ (Kf * (ℓ + 1) ^ 3) ≤ 2 ^ (8 * Kf * ℓ ^ 3) := by
    refine Nat.pow_le_pow_right (by norm_num) ?_
    calc Kf * (ℓ + 1) ^ 3 ≤ Kf * (8 * ℓ ^ 3) := Nat.mul_le_mul_left _ h3
      _ = 8 * Kf * ℓ ^ 3 := by ring
  exact ⟨D, B, hm, hD0, hD.trans hle, hB.trans hle⟩

end Height

namespace VerificationData
open VerShared (classAverageOp_eq_one letterCls_clsR_clsPfx)
open VerShared (classAverageOp classPerms clsR opCoords permOp)

open SymPlGH.Evaluation.Odd.Record.Height

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The unit state -/

section Unit

variable (V : VerificationData R laws)

/-- **The action of the uncut unit state of a word has a coordinate bound geometric in its length** (Section 15):
the unit state of `a U` is the tensor product of the compressed unit of `a` with the unit state of `U`, whose action is
the tensor product of the actions (`act_tensor_core`). -/
theorem exists_act_unitState_geom : ∃ D₀ B₀ α β : ℕ, 0 < D₀ ∧ 0 < α ∧ ∀ U : List (Fin V.pieces),
    MatBound (recPres L) (D₀ * α ^ U.length) (B₀ * β ^ U.length)
      (atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass U (RecordDatum.unitState laws V.proj U))) := by
  obtain ⟨D₀, B₀, hD₀, h₀⟩ := exists_matBound_sigma (L := L) fun _ : Unit =>
    atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass [] (RecordDatum.unitState laws V.proj []))
  obtain ⟨D₁, B₁, hD₁, h₁⟩ := exists_matBound_sigma (L := L) fun a : Fin V.pieces =>
    atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass [a]
      (compress laws V.proj (U := []) (V := [a]) (letterUnit laws a))) *
        (wordPassage (R.refPassage laws) ([a].map V.base)).cinv
  obtain ⟨Dc, Bc, hDc, hc⟩ := exists_matBound_sigma (L := L) fun a : Fin V.pieces =>
    (wordPassage (R.refPassage laws) ([a].map V.base)).c
  obtain ⟨Y₀, hY₀⟩ := exists_bound_of_fintype fun a : Fin V.pieces =>
    Fintype.card (WordIdx R.letterDim ([a].map V.base))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = Y₀ * (Fintype.card R.Reg * (Fintype.card R.Reg * ((recPres L).dimension *
      (recPres L).dimension * ((recPres L).dimension * (recPres L).dimension * B₁ * sNum (recPres L)) * Bc *
        sNum (recPres L)))) := ⟨_, rfl⟩
  refine ⟨D₀, B₀, D₁ * sDen (recPres L) * Dc * sDen (recPres L), β, hD₀,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hD₁ (sDen_pos _)) hDc) (sDen_pos _), fun U => ?_⟩
  induction U with
  | nil => simpa only [List.length_nil, pow_zero, mul_one] using h₀ ()
  | cons a U ih =>
    have hu : R.OBimod laws (compress laws V.proj (U := []) (V := [a]) (letterUnit laws a)) :=
      V.obimod_neutral (V.neutral_unit a)
    have hs : RecordDatum.unitState laws V.proj (a :: U) =
        ocast R rfl (jflat_append V.base [a] U).symm
          (otensor laws (compress laws V.proj (U := []) (V := [a]) (letterUnit laws a))
            (RecordDatum.unitState laws V.proj U)) := by
      apply eq_of_heq
      exact (heq_ocast _ _ _).trans (heq_ocast _ _ _).symm
    have ht := V.act_tensor_core _ hu _ (V.unitState_neutral U)
    have hprod := matBound_otensor (laws := laws) _ _ (h₁ a) ih (hc a)
    have hb := matBound_atUnit_heq (laws := laws) (by simp) (by simp)
      (f := RecordDatum.act laws V.pass (a :: U) (RecordDatum.unitState laws V.proj (a :: U)))
      (by rw [hs]; exact ht) hprod
    refine hb.of_eq_le (by rw [List.length_cons]; ring) ?_
    calc _ ≤ Y₀ * (Fintype.card R.Reg * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension *
          ((recPres L).dimension * (recPres L).dimension * B₁ * (B₀ * β ^ U.length) * sNum (recPres L)) * Bc *
            sNum (recPres L)))) := Nat.mul_le_mul_right _ (hY₀ a)
      _ = B₀ * β ^ (a :: U).length := by rw [List.length_cons, hβ]; ring

/-- **The corner of a word without class three-cycles, its unit state, has a coordinate bound of size
`O((|U| + 1)²)`** (Section 15): its action is the action of the uncut unit state cut by `e` (`act_unitState`). -/
theorem exists_unitState_bound {dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax) : ∃ K : ℕ, ∀ U : List (Fin V.pieces),
    ∃ D B : ℕ, MatBound (recPres L) D B (V.stateMat U (V.unitState U)) ∧ D ≤ 2 ^ (K * (U.length + 1) ^ 2) ∧
      B ≤ 2 ^ (K * (U.length + 1) ^ 2) := by
  obtain ⟨D₀, B₀, α, β, -, -, h⟩ := V.exists_act_unitState_geom
  obtain ⟨De, Be, -, he⟩ := exists_matBound_sigma (L := L) fun _ : Unit => R.leftMul V.comp
  refine ⟨Nat.size (De * D₀ * sDen (recPres L)) + Nat.size α + (Nat.size (Fintype.card R.Reg *
    ((recPres L).dimension * (recPres L).dimension * Be * B₀ * sNum (recPres L))) + Nat.size (dmax * β)),
    fun U => ?_⟩
  have hk := (matBound_kron_one (Y := WordIdx R.letterDim (U.map V.base)) (he ())).mul (h U)
  have hS : V.stateMat U (V.unitState U) = (R.leftMul V.comp ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K)) *
        atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass U (RecordDatum.unitState laws V.proj U)) := by
    show atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass U (V.unitState U).1) = _
    rw [V.act_unitState U, atUnit_ocut]
  have hcard : Fintype.card (R.Reg × WordIdx R.letterDim (U.map V.base)) ≤
      Fintype.card R.Reg * dmax ^ U.length := by
    rw [Fintype.card_prod]
    have h1 := card_wordIdx_le R.letterDim hdmax (U.map V.base)
    rw [List.length_map] at h1
    exact Nat.mul_le_mul_left _ h1
  rw [hS]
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

end Unit

/-! ## The corner projections -/

section Corner

variable {V : VerificationData R laws}

/-- **The corner projection of a word with class three-cycles** (Theorem 15.20): with the actions of
the class three-cycles
keys of the level `|U| + 1`, `𝔇 = 𝔇 · 1` has denominator and numerator bounds `M^(30 (|U| + 1)²)` times those of the
identity (`matBound_corner_mul_level`). -/
theorem corner_bound_of_cycle (hM : V.ActMul) (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : V.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) {c₀ : Equiv.Perm (Fin U.length)}
    (hc₀ : c₀ ∈ classThreeCycles cls) {D₀ B₀ T dmax vD vB : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax)
    (htest : ∀ g ∈ classThreeCycles cls,
      KeyBounded D₀ B₀ T (U.length + 1) (V.stateMat U (classCycleState V U cls hcls g)))
    (hv : MatBound (recPres L) vD vB (1 : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base))
      (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K)) :
    ∃ D' B' : ℕ, MatBound (recPres L) D' B' (V.stateMat U D) ∧
      D' ≤ heightBase L R D₀ B₀ T dmax ^ (30 * (U.length + 1) ^ 2) * vD ∧
      B' ≤ heightBase L R D₀ B₀ T dmax ^ (30 * (U.length + 1) ^ 2) * vB := by
  classical
  set M := heightBase L R D₀ B₀ T dmax with hMdef
  have hM2 : 2 ≤ M := two_le_heightBase
  have h3 : 3 ≤ U.length := by
    have hle := Finset.card_le_univ c₀.supportFinset
    rw [hc₀.1.card_supportFinset, Fintype.card_fin] at hle
    exact hle
  have hb := matBound_corner_mul_level hM U cls hcls D hD hc₀ (Nat.le_succ U.length) htest hv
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

/-- **The corner projection of every word has a coordinate bound of size `O((|U| + 1)²)`** (Section 15),
when the actions of its class three-cycles are keys of the level `|U| + 1`: with class three-cycles by
`corner_bound_of_cycle`, without them the corner is the unit state (`exists_unitState_bound`). -/
theorem exists_corner_bound (hM : V.ActMul) (C : Type) [Fintype C] [DecidableEq C] {D₀ B₀ T dmax : ℕ}
    (hdmax : ∀ x, R.letterDim x ≤ dmax) :
    ∃ Kq : ℕ, ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
      (D : V.NMor [] U), D.ω = opCoords U (V.classAverageOp U cls) →
      (∀ g ∈ classThreeCycles cls,
        KeyBounded D₀ B₀ T (U.length + 1) (V.stateMat U (classCycleState V U cls hcls g))) →
      ∃ D' B' : ℕ, MatBound (recPres L) D' B' (V.stateMat U D) ∧ D' ≤ 2 ^ (Kq * (U.length + 1) ^ 2) ∧
        B' ≤ 2 ^ (Kq * (U.length + 1) ^ 2) := by
  obtain ⟨vD, vB, -, hv⟩ := exists_matBound_one (L := L)
  obtain ⟨Ku, hKu⟩ := V.exists_unitState_bound hdmax
  refine ⟨Ku + (30 * Nat.size (heightBase L R D₀ B₀ T dmax) + Nat.size vD + Nat.size vB),
    fun U cls hcls D hD htest => ?_⟩
  have hσ : 1 ≤ U.length + 1 := Nat.succ_pos _
  by_cases h3 : ∃ c₀, c₀ ∈ classThreeCycles cls
  · obtain ⟨c₀, hc₀⟩ := h3
    obtain ⟨D', B', hb, hD', hB'⟩ := corner_bound_of_cycle hM U cls hcls D hD hc₀ hdmax htest (hv _)
    exact ⟨D', B', hb, hD'.trans (pow_mul_le_two_pow_sq hσ (by omega)),
      hB'.trans (pow_mul_le_two_pow_sq hσ (by omega))⟩
  · push Not at h3
    have hDu : D = V.unitState U := NMor.ω_injective (by
      rw [hD, classAverageOp_eq_one (V := V.toShared) U cls h3, V.opCoords_one,
        V.ω_unitState U (liveWord_of_corner hcls hD)])
    subst hDu
    obtain ⟨D', B', hb, hD', hB'⟩ := hKu U
    have hle : 2 ^ (Ku * (U.length + 1) ^ 2) ≤ 2 ^ ((Ku + (30 * Nat.size (heightBase L R D₀ B₀ T dmax) +
        Nat.size vD + Nat.size vB)) * (U.length + 1) ^ 2) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    exact ⟨D', B', hb, hD'.trans hle, hB'.trans hle⟩

end Corner

/-! ## The families of the comb -/

section Comb

variable {V : VerificationData R laws} {Fam : VerFamily V.toLetters} {i₀ : Fam.ι} {C : Type} [Fintype C]
  [DecidableEq C] {d : ℕ}

/-- **The family of the prefix of length `k + 1` of the comb is bounded at the level `k + 2`**
(Section 15): the family of a join is a family of projected candidates of the prefix and the letter
(`NodeFacts`), bounded
at the sum of the levels of its halves (`famBounded_join_level`), when the first letter is bounded at the level `2`,
every right letter at the level `1`, and the actions of the class three-cycles of the prefix of length `k + 2` are keys
of the level `k + 3`. -/
theorem famBounded_combTreeK {xs : (b : Fin V.pieces) → ℕ → (V.memberOf Fam i₀).St laws [b]}
    {St : V.ElemStatic Fam i₀ C d} {a : ℕ → Fin V.pieces} {cl : ℕ → C}
    {Dn : ∀ k, (V.memberOf Fam i₀).NMor [] (pfx a k)} (Λ : ElemLaws St a cl Dn xs) (hd : 0 < d)
    (hcp : Fam.ClassParity) {Kf D₀ B₀ T dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax)
    (hKf : famConst L R D₀ B₀ T dmax ≤ Kf) (htest : ∀ k, ∀ g ∈ classThreeCycles (clsPfx cl a (k + 2)),
      ∀ S : (V.memberOf Fam i₀).NMor [] (pfx a (k + 2)),
        S.ω = opCoords (V := (V.memberOf Fam i₀).toShared) (pfx a (k + 2)) ((V.memberOf Fam i₀).permOp (pfx a (k +
            2)) g) →
          KeyBounded D₀ B₀ T (k + 3) ((V.memberOf Fam i₀).stateMat (pfx a (k + 2)) S))
    (hfirst : FamBounded Kf 2 ((V.memberOf Fam i₀).labelFamily (pfx a 1) (Dn 1) (St.fval (a 0) (cl 0)).1.2.2))
    (hright : ∀ k (D₂ : (V.memberOf Fam (St.jOf (pfx a (k + 1)))).NMor [] [a (k + 1)]),
      D₂.ω = opCoords (V := (V.memberOf Fam (St.jOf (pfx a (k + 1)))).toShared) [a (k + 1)]
        ((V.memberOf Fam (St.jOf (pfx a (k + 1)))).classAverageOp [a (k + 1)] fun _ => cl (k + 1)) →
      FamBounded Kf 1 ((V.memberOf Fam (St.jOf (pfx a (k + 1)))).labelFamily [a (k + 1)] D₂
        (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).1.2.2)) :
    ∀ k, FamBounded Kf (k + 2) ((V.memberOf Fam i₀).labelFamily (pfx a (k + 1)) (Dn (k + 1))
      ((combTreeK St a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
        (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).1.2.2)
  | 0 => hfirst
  | k + 1 => by
    have ih := famBounded_combTreeK Λ hd hcp hdmax hKf htest hfirst hright k
    obtain ⟨-, -, -, labs₁, Cs₁, n₁, -, -, hf₁, hv₁, -⟩ := elemInv_combTreeK (hcp := hcp) Λ hd k
    obtain ⟨-, hfacts⟩ := elemInv_step (hcp := hcp) Λ hd k _ (elemInv_combTreeK (hcp := hcp) Λ hd k)
    obtain ⟨D₂, ℓ₂, hD₂, -, hf₂, hl₂, -, hrep, -⟩ := hfacts
    have hlabs := congrArg (fun x => x.2.2) hv₁
    simp only at hlabs
    rw [← hlabs] at hf₁
    have hcR : clsR (V := V.toShared) (pfx a (k + 1)) [a (k + 1)] (clsPfx cl a (k + 2)) = fun _ => cl (k + 1) := by
      funext x
      have hx : x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
        have h1 := x.isLt
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at h1
        exact h1)
      rw [hx]
      exact letterCls_clsR_clsPfx cl a (k + 1)
    have hD₂' : D₂.ω = opCoords (V := (V.memberOf Fam (St.jOf (pfx a (k + 1)))).toShared) [a (k + 1)]
        ((V.memberOf Fam (St.jOf (pfx a (k + 1)))).classAverageOp [a (k + 1)]
          (clsR (V := V.toShared) (pfx a (k + 1)) [a (k + 1)] (clsPfx cl a (k + 2)))) := by
      rw [hcR]
      exact hD₂
    have hlive : (V.memberOf Fam i₀).LiveWord (pfx a (k + 1) ++ [a (k + 1)]) :=
      liveWord_of_corner (clsPfx_refines cl a Λ.hcl (k + 2)) (Λ.hD (k + 2))
    obtain ⟨y, hy, hjoin⟩ := juxt_corner_join Fam hcp i₀ (St.jOf (pfx a (k + 1))) (pfx a (k + 1)) [a (k + 1)]
      (Λ.trm k) (clsPfx cl a (k + 2)) (clsPfx_refines cl a Λ.hcl (k + 2)) (Dn (k + 1)) (Λ.hD (k + 1))
      (Λ.hJ (k + 1)) D₂ hD₂' (VerComp.LiveWord.right hlive)
    have hb₂ := hright k D₂ hD₂
    rw [hl₂] at hb₂
    have hσ : (pfx a (k + 1) ++ [a (k + 1)]).length ≤ k + 2 + 1 := by
      rw [List.length_append, length_pfx]
      simp
    exact famBounded_join_level (V := V.memberOf Fam i₀) Λ.hM (pfx a (k + 1)) [a (k + 1)] (by omega) le_rfl hσ
      (clsPfx cl a (k + 2)) (clsPfx_refines cl a Λ.hcl (k + 2)) (Dn (k + 2)) (Λ.hD (k + 2)) y hy _ _ hjoin _ _
      hf₁.nodeFamily hf₂.nodeFamily hdmax hKf ih hb₂ (fun g hg S hS => htest k g hg S hS) _ hrep

end Comb

end VerificationData

end SymPlGH.Evaluation.Odd.Record
