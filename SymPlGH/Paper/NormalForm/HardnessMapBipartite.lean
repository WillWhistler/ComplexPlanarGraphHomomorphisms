module

public import SymPlGH.Paper.NormalForm.HardnessMap

/-!
# Bipartite normal forms along an embedding of fields

The bipartite counterpart of `NormalForm.pull`: if the image of a rectangular
block under an embedding `f` that reaches every root of unity has a bipartite
normal form, so has the block. Each side is normalized by its own first
magnitude, and the scalar takes the product of the two. The two laws pass
along `f` side by side (`profileLaw_pull`, `signLaw_pull`).
-/

@[expose] public section

namespace SymPlGH.Paper

open SymPlGH.Structure.Grid
open scoped BigOperators

section Laws

variable {K L : Type} [Field K] [Field L] {f : K →+* L} (hf : Function.Injective f)
  (hroots : ∀ z : L, IsOfFinOrder z → ∃ w, f w = z)
  {e m t : ℕ} {phase : (Fin e → Fin 2) → Fin m → Fin t → L} {magnitude : Fin t → L}
  {phase' : (Fin e → Fin 2) → Fin m → Fin t → K} {magnitude' : Fin t → K} {c : L}

include hf in
theorem map_phaseProfile_pull (hc : c ≠ 0) (hp : ∀ s a k, f (phase' s a k) = phase s a k)
    (hm : ∀ k, f (magnitude' k) = magnitude k / c) (s a d) (r : K) :
    f (phaseProfile phase' magnitude' s a d r) = phaseProfile phase magnitude s a d (f r * c) := by
  rw [map_phaseProfile f hf]
  simp only [hp, hm]
  exact phaseProfile_div phase magnitude hc s a d (f r)

include hf hroots in
theorem profileLaw_pull (hc : c ≠ 0) (hp : ∀ s a k, f (phase' s a k) = phase s a k)
    (hm : ∀ k, f (magnitude' k) = magnitude k / c) (law : ProfileLaw phase magnitude) :
    ProfileLaw phase' magnitude' := by
  intro d
  by_cases hz : ∀ a, phaseProfile phase' magnitude' 0 a d = 0
  · exact ⟨0, fun a => ⟨0, Or.inr rfl, by rw [hz a, zero_smul]⟩⟩
  simp only [not_forall] at hz
  obtain ⟨a₀, ha₀⟩ := hz
  obtain ⟨π, hπ⟩ := law d
  obtain ⟨ε₀, hε₀, h₀⟩ := hπ a₀
  have hne : ε₀ ≠ 0 := by
    rintro rfl
    apply ha₀
    funext r
    apply hf
    rw [map_phaseProfile_pull hf hc hp hm, h₀, zero_smul]
    simp
  have mem : ∀ ε : L, (IsOfFinOrder ε ∨ ε = 0) → ε ∈ f.fieldRange := by
    rintro ε (hε | rfl)
    · exact NormalForm.mem_range_of_isOfFinOrder hroots hε
    · exact zero_mem _
  refine ⟨phaseProfile phase' magnitude' 0 a₀ d, fun a => ?_⟩
  obtain ⟨ε, hε, h⟩ := hπ a
  have hmem : ε / ε₀ ∈ f.fieldRange := div_mem (mem ε hε) (mem ε₀ hε₀)
  refine ⟨pre f (ε / ε₀), ?_, ?_⟩
  · rcases hε with hε | rfl
    · left
      rw [← isOfFinOrder_map_iff f hf, map_pre hmem]
      obtain ⟨n, hn, hpw⟩ := isOfFinOrder_iff_pow_eq_one.mp hε
      obtain ⟨n₀, hn₀, hp₀⟩ := isOfFinOrder_iff_pow_eq_one.mp (hε₀.resolve_right hne)
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n * n₀, Nat.mul_pos hn hn₀, ?_⟩
      rw [div_pow, pow_mul, hpw, one_pow, mul_comm, pow_mul, hp₀, one_pow, div_one]
    · right
      apply hf
      rw [map_pre hmem, zero_div, map_zero]
  · funext r
    apply hf
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_pre hmem, map_phaseProfile_pull hf hc hp hm,
      map_phaseProfile_pull hf hc hp hm, h, h₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    field_simp

include hf in
theorem signLaw_pull (hc : c ≠ 0) (hp : ∀ s a k, f (phase' s a k) = phase s a k)
    (hm : ∀ k, f (magnitude' k) = magnitude k / c) (law : SignLaw phase magnitude) :
    SignLaw phase' magnitude' := by
  intro d
  obtain ⟨b, hb⟩ := law d
  refine ⟨b, fun s a => funext fun r => hf ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_signCharacter, map_phaseProfile_pull hf hc hp hm,
    map_phaseProfile_pull hf hc hp hm, congrFun (hb s a), Pi.smul_apply, smul_eq_mul]

include hf in
theorem magnitudesReduced_pull (hc : c ≠ 0) (hm : ∀ k, f (magnitude' k) = magnitude k / c)
    (red : MagnitudesReduced magnitude) : MagnitudesReduced magnitude' := by
  refine ⟨fun k h => ?_, fun k l h => hf ?_⟩
  · have h' := congrArg f h
    rw [hm, map_zero] at h'
    exact div_ne_zero (red.1 k) hc h'
  · rw [← isOfFinOrder_map_iff f hf, map_div₀, hm, hm, div_div_div_cancel_right₀ hc] at h
    rw [hm, hm, red.2 k l h]

end Laws

section Pull

variable {K L : Type} [Field K] [Field L] {f : K →+* L}

namespace BipartiteNormalForm

variable {X Y : Type} {A : X → Y → K} (F : BipartiteNormalForm (fun x y => f (A x y)))
  (hroots : ∀ z : L, IsOfFinOrder z → ∃ w, f w = z)

/-- The first row twin. -/
def firstRowTwin {M X' Y' : Type} [Field M] {B : X' → Y' → M} (F : BipartiteNormalForm B) :
    Fin F.rowTwins := ⟨0, F.rowTwins_pos⟩

/-- The first column twin. -/
def firstColTwin {M X' Y' : Type} [Field M] {B : X' → Y' → M} (F : BipartiteNormalForm B) :
    Fin F.colTwins := ⟨0, F.colTwins_pos⟩

/-- The first index. -/
def firstIndex {M X' Y' : Type} [Field M] {B : X' → Y' → M} (F : BipartiteNormalForm B) :
    Fin F.order := ⟨0, F.order_pos⟩

theorem entry_map (s a k s' a' k') :
    f (A (F.rowColour.symm (s, a, k)) (F.colColour.symm (s', a', k'))) =
      F.scale * gridFactor F.coupling s s' * F.hadamard a a' * F.rowMagnitude k *
        F.colMagnitude k' * F.rowPhase s a k * F.colPhase s' a' k' :=
  F.entry s a k s' a' k'

theorem rowPhase_ne_zero {M X' Y' : Type} [Field M] {B : X' → Y' → M} (F : BipartiteNormalForm B)
    (s a k) : F.rowPhase s a k ≠ 0 := (F.rowPhase_root s a k).isUnit.ne_zero

theorem colPhase_ne_zero {M X' Y' : Type} [Field M] {B : X' → Y' → M} (F : BipartiteNormalForm B)
    (s a k) : F.colPhase s a k ≠ 0 := (F.colPhase_root s a k).isUnit.ne_zero

theorem hadamard_ne_zero {M X' Y' : Type} [Field M] {B : X' → Y' → M} (F : BipartiteNormalForm B)
    (a b) : F.hadamard a b ≠ 0 :=
  (F.hadamard_isRootHadamard.1 a b).isUnit.ne_zero

include hroots

theorem mem_range_rowMagnitude (k : Fin F.rowTwins) :
    F.rowMagnitude k / F.rowMagnitude F.firstRowTwin ∈ f.fieldRange := by
  set a := F.firstIndex
  set k₀ := F.firstRowTwin
  set k₀' := F.firstColTwin
  have e1 := F.entry_map 0 a k 0 a k₀'
  have e0 := F.entry_map 0 a k₀ 0 a k₀'
  have hρ := F.rowMagnitude_reduced.1 k₀
  have hρ' := F.colMagnitude_reduced.1 k₀'
  have hθ := F.rowPhase_ne_zero 0 a k
  have hθ₀ := F.rowPhase_ne_zero 0 a k₀
  have hθ' := F.colPhase_ne_zero 0 a k₀'
  have hH := F.hadamard_ne_zero a a
  have hsc := F.scale_ne_zero
  have key : F.rowMagnitude k / F.rowMagnitude k₀ =
      f (A (F.rowColour.symm (0, a, k)) (F.colColour.symm (0, a, k₀'))) /
        f (A (F.rowColour.symm (0, a, k₀)) (F.colColour.symm (0, a, k₀'))) * F.rowPhase 0 a k₀ /
          F.rowPhase 0 a k := by
    rw [e1, e0, gridFactor_self]
    field_simp
  rw [key]
  have r : ∀ {z : L}, IsOfFinOrder z → z ∈ f.fieldRange := fun h =>
    NormalForm.mem_range_of_isOfFinOrder hroots h
  exact div_mem (mul_mem (div_mem (RingHom.mem_fieldRange_self f _)
    (RingHom.mem_fieldRange_self f _)) (r (F.rowPhase_root _ _ _))) (r (F.rowPhase_root _ _ _))

theorem mem_range_colMagnitude (k : Fin F.colTwins) :
    F.colMagnitude k / F.colMagnitude F.firstColTwin ∈ f.fieldRange := by
  set a := F.firstIndex
  set k₀ := F.firstRowTwin
  set k₀' := F.firstColTwin
  have e1 := F.entry_map 0 a k₀ 0 a k
  have e0 := F.entry_map 0 a k₀ 0 a k₀'
  have hρ := F.rowMagnitude_reduced.1 k₀
  have hρ' := F.colMagnitude_reduced.1 k₀'
  have hθ := F.colPhase_ne_zero 0 a k
  have hθ₀ := F.rowPhase_ne_zero 0 a k₀
  have hθ' := F.colPhase_ne_zero 0 a k₀'
  have hH := F.hadamard_ne_zero a a
  have hsc := F.scale_ne_zero
  have key : F.colMagnitude k / F.colMagnitude k₀' =
      f (A (F.rowColour.symm (0, a, k₀)) (F.colColour.symm (0, a, k))) /
        f (A (F.rowColour.symm (0, a, k₀)) (F.colColour.symm (0, a, k₀'))) * F.colPhase 0 a k₀' /
          F.colPhase 0 a k := by
    rw [e1, e0, gridFactor_self]
    field_simp
  rw [key]
  have r : ∀ {z : L}, IsOfFinOrder z → z ∈ f.fieldRange := fun h =>
    NormalForm.mem_range_of_isOfFinOrder hroots h
  exact div_mem (mul_mem (div_mem (RingHom.mem_fieldRange_self f _)
    (RingHom.mem_fieldRange_self f _)) (r (F.colPhase_root _ _ _))) (r (F.colPhase_root _ _ _))

theorem mem_range_scale :
    F.scale * F.rowMagnitude F.firstRowTwin * F.colMagnitude F.firstColTwin ∈ f.fieldRange := by
  set a := F.firstIndex
  set k₀ := F.firstRowTwin
  set k₀' := F.firstColTwin
  have e0 := F.entry_map 0 a k₀ 0 a k₀'
  have hθ₀ := F.rowPhase_ne_zero 0 a k₀
  have hθ' := F.colPhase_ne_zero 0 a k₀'
  have hH := F.hadamard_ne_zero a a
  have key : F.scale * F.rowMagnitude k₀ * F.colMagnitude k₀' =
      f (A (F.rowColour.symm (0, a, k₀)) (F.colColour.symm (0, a, k₀'))) /
        (F.hadamard a a * F.rowPhase 0 a k₀ * F.colPhase 0 a k₀') := by
    rw [e0, gridFactor_self]
    field_simp
  rw [key]
  have r : ∀ {z : L}, IsOfFinOrder z → z ∈ f.fieldRange := fun h =>
    NormalForm.mem_range_of_isOfFinOrder hroots h
  exact div_mem (RingHom.mem_fieldRange_self f _)
    (mul_mem (mul_mem (r (F.hadamard_isRootHadamard.1 a a)) (r (F.rowPhase_root _ _ _)))
      (r (F.colPhase_root _ _ _)))

theorem mem_range_coupling (j : Fin F.bits) : F.coupling j ∈ f.fieldRange := by
  set a := F.firstIndex
  set k₀ := F.firstRowTwin
  set k₀' := F.firstColTwin
  have e1 := F.entry_map (Pi.single j 1) a k₀ 0 a k₀'
  have e0 := F.entry_map 0 a k₀ 0 a k₀'
  have hρ := F.rowMagnitude_reduced.1 k₀
  have hρ' := F.colMagnitude_reduced.1 k₀'
  have hθ := F.rowPhase_ne_zero (Pi.single j 1) a k₀
  have hθ₀ := F.rowPhase_ne_zero 0 a k₀
  have hθ' := F.colPhase_ne_zero 0 a k₀'
  have hH := F.hadamard_ne_zero a a
  have hsc := F.scale_ne_zero
  have key : F.coupling j =
      f (A (F.rowColour.symm (Pi.single j 1, a, k₀)) (F.colColour.symm (0, a, k₀'))) /
        f (A (F.rowColour.symm (0, a, k₀)) (F.colColour.symm (0, a, k₀'))) * F.rowPhase 0 a k₀ /
          F.rowPhase (Pi.single j 1) a k₀ := by
    rw [e1, e0, gridFactor_self, gridFactor_single_zero]
    field_simp
  rw [key]
  have r : ∀ {z : L}, IsOfFinOrder z → z ∈ f.fieldRange := fun h =>
    NormalForm.mem_range_of_isOfFinOrder hroots h
  exact div_mem (mul_mem (div_mem (RingHom.mem_fieldRange_self f _)
    (RingHom.mem_fieldRange_self f _)) (r (F.rowPhase_root _ _ _))) (r (F.rowPhase_root _ _ _))

/-- **A bipartite normal form pulled back along `f`.** -/
noncomputable def pull (hf : Function.Injective f) : BipartiteNormalForm A where
  bits := F.bits
  order := F.order
  rowTwins := F.rowTwins
  colTwins := F.colTwins
  order_pos := F.order_pos
  rowTwins_pos := F.rowTwins_pos
  colTwins_pos := F.colTwins_pos
  rowColour := F.rowColour
  colColour := F.colColour
  scale := pre f (F.scale * F.rowMagnitude F.firstRowTwin * F.colMagnitude F.firstColTwin)
  scale_ne_zero := by
    intro h
    have h' := congrArg f h
    rw [map_pre (F.mem_range_scale hroots), map_zero] at h'
    exact mul_ne_zero (mul_ne_zero F.scale_ne_zero (F.rowMagnitude_reduced.1 _))
      (F.colMagnitude_reduced.1 _) h'
  coupling j := pre f (F.coupling j)
  coupling_ne_zero := by
    intro j h
    have h' := congrArg f h
    rw [map_pre (F.mem_range_coupling hroots j), map_zero] at h'
    exact F.coupling_ne_zero j h'
  coupling_pow_four_ne_one := by
    intro j h
    have h' := congrArg f h
    rw [map_pow, map_pre (F.mem_range_coupling hroots j), map_one] at h'
    exact F.coupling_pow_four_ne_one j h'
  hadamard a b := pre f (F.hadamard a b)
  hadamard_isRootHadamard := by
    have hH : ∀ a b, f (pre f (F.hadamard a b)) = F.hadamard a b := fun a b =>
      map_pre (NormalForm.mem_range_of_isOfFinOrder hroots (F.hadamard_isRootHadamard.1 a b))
    refine ⟨fun a b => ?_, fun a b => hf ?_⟩
    · rw [← isOfFinOrder_map_iff f hf, hH]
      exact F.hadamard_isRootHadamard.1 a b
    · rw [map_sum]
      simp only [map_mul, map_inv₀, hH]
      rw [F.hadamard_isRootHadamard.2 a b]
      split_ifs <;> simp
  rowMagnitude k := pre f (F.rowMagnitude k / F.rowMagnitude F.firstRowTwin)
  colMagnitude k := pre f (F.colMagnitude k / F.colMagnitude F.firstColTwin)
  rowMagnitude_reduced := magnitudesReduced_pull hf (F.rowMagnitude_reduced.1 _)
    (fun k => map_pre (F.mem_range_rowMagnitude hroots k)) F.rowMagnitude_reduced
  colMagnitude_reduced := magnitudesReduced_pull hf (F.colMagnitude_reduced.1 _)
    (fun k => map_pre (F.mem_range_colMagnitude hroots k)) F.colMagnitude_reduced
  rowPhase s a k := pre f (F.rowPhase s a k)
  colPhase s a k := pre f (F.colPhase s a k)
  rowPhase_root s a k := by
    rw [← isOfFinOrder_map_iff f hf,
      map_pre (NormalForm.mem_range_of_isOfFinOrder hroots (F.rowPhase_root s a k))]
    exact F.rowPhase_root s a k
  colPhase_root s a k := by
    rw [← isOfFinOrder_map_iff f hf,
      map_pre (NormalForm.mem_range_of_isOfFinOrder hroots (F.colPhase_root s a k))]
    exact F.colPhase_root s a k
  entry := by
    intro s a k s' a' k'
    apply hf
    rw [F.entry_map]
    simp only [map_mul, map_gridFactor]
    rw [map_pre (F.mem_range_scale hroots), map_pre (F.mem_range_rowMagnitude hroots k),
      map_pre (F.mem_range_colMagnitude hroots k'),
      map_pre (NormalForm.mem_range_of_isOfFinOrder hroots (F.rowPhase_root s a k)),
      map_pre (NormalForm.mem_range_of_isOfFinOrder hroots (F.colPhase_root s' a' k')),
      map_pre (NormalForm.mem_range_of_isOfFinOrder hroots (F.hadamard_isRootHadamard.1 a a'))]
    have hc : (fun j => f (pre f (F.coupling j))) = F.coupling :=
      funext fun j => map_pre (F.mem_range_coupling hroots j)
    rw [hc]
    have h1 := F.rowMagnitude_reduced.1 F.firstRowTwin
    have h2 := F.colMagnitude_reduced.1 F.firstColTwin
    field_simp
  rowProfileLaw := profileLaw_pull hf hroots (F.rowMagnitude_reduced.1 _)
    (fun s a k => map_pre (NormalForm.mem_range_of_isOfFinOrder hroots (F.rowPhase_root s a k)))
    (fun k => map_pre (F.mem_range_rowMagnitude hroots k)) F.rowProfileLaw
  rowSignLaw := signLaw_pull hf (F.rowMagnitude_reduced.1 _)
    (fun s a k => map_pre (NormalForm.mem_range_of_isOfFinOrder hroots (F.rowPhase_root s a k)))
    (fun k => map_pre (F.mem_range_rowMagnitude hroots k)) F.rowSignLaw
  colProfileLaw := profileLaw_pull hf hroots (F.colMagnitude_reduced.1 _)
    (fun s a k => map_pre (NormalForm.mem_range_of_isOfFinOrder hroots (F.colPhase_root s a k)))
    (fun k => map_pre (F.mem_range_colMagnitude hroots k)) F.colProfileLaw
  colSignLaw := signLaw_pull hf (F.colMagnitude_reduced.1 _)
    (fun s a k => map_pre (NormalForm.mem_range_of_isOfFinOrder hroots (F.colPhase_root s a k)))
    (fun k => map_pre (F.mem_range_colMagnitude hroots k)) F.colSignLaw

end BipartiteNormalForm

end Pull

end SymPlGH.Paper
