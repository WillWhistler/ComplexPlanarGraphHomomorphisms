module

public import SymPlGH.Hardness.Sorted.PumpDrawnAtoms
public import SymPlGH.Hardness.Sorted.PumpOneTies

/-!
# (Section 28): the physical labels of the drawn palette

See Section 28. The labels on all native colours read by the
drawn atoms of the palette `{D, T}`, `eq3` and the compiler of Theorem 28.6, all
from one paid native language `Q` (`PumpOne.exists_pumpLanguage`):

0. the core edge, the native table on (row, column);
1. the conjugate core edge, its Hadamard power `N' − 1` on (row, column);
2. the column tie on (column, column), reading `w₀² a q [c ∼ d]`;
3. the block tie `E` on (row, row);
4. the fixed pump `R = δ (I_k ⊗ ⊗ W(ρ_t) ⊗ J_a)` on (row, row);
5. the label tie `P₀ = I_k ⊗ I ⊗ J_a` on (row, row);
6. the identity;
7. the block tie of the free root: `E` on the rows, the identity on the
   columns.

Each reads, through the complex embedding, as its read constant times the
mask of its shores times the charged class table (`physLabels_read_*`), and
each is piecewise a label of `Q`, a power of one, the identity or zero
(`physLabels_pieces`), supported on the graph of a permutation of the
shores (`physLabels_shores`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.PumpCtor

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel Pump
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical ComplexConjugate

variable {e : ℕ} {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

/-- The mask of a pair of shores. -/
def shoreMask (s t : Fin 2) (x y : Fin (l + r)) : F.K :=
  if nativeColourTag x = s ∧ nativeColourTag y = t then 1 else 0

/-- The block of a native colour: the block of its label on the row
shore, the colour itself on the column shore. -/
def nativeBlockOf {k a : ℕ} (lab : Fin q ≃ Lab k e × Fin a) (x : Fin (l + r)) : Fin k ⊕ Fin (l + r) :=
  if nativeColourTag x = 0 then .inl (lab (D.quotientClass x)).1.1 else .inr x

/-- **The eight physical labels.** -/
def physLabels {A : Matrix (Fin (l + r)) (Fin (l + r)) F.K} {s₁ s₂ : Fin 2}
    (Q : D.PaidNativeSchurBinary s₁ s₂ A) (pump blockTie labelTie colTie : Fin Q.count) {k a : ℕ}
    (lab : Fin q ≃ Lab k e × Fin a) : Fin 8 → Matrix (Fin (l + r)) (Fin (l + r)) F.K :=
  ![fun x y => shoreMask 0 1 x y * D.nativeTable x y,
    fun x y => shoreMask 0 1 x y * D.nativeTable x y ^ (D.period - 1),
    fun x y => shoreMask 1 1 x y * Q.tables colTie x y,
    fun x y => shoreMask 0 0 x y * Q.tables blockTie x y,
    fun x y => shoreMask 0 0 x y * Q.tables pump x y,
    fun x y => shoreMask 0 0 x y * Q.tables labelTie x y,
    fun x y => if x = y then 1 else 0,
    fun x y => if nativeBlockOf D lab x = nativeBlockOf D lab y then 1 else 0]

/-- The label tie on the classes. -/
def labelTieTable {k a : ℕ} (lab : Fin q ≃ Lab k e × Fin a) : Matrix (Fin q) (Fin q) ℂ :=
  fun c c' => if (lab c).1 = (lab c').1 then 1 else 0

/-- **The class tables of the eight labels.** -/
def physTables {k a : ℕ} (lab : Fin q ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (δ : ℝ)
    (Rc : RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j))) :
    Fin 8 → Matrix (Fin q) (Fin q) ℂ :=
  ![Matrix.of fun i j => F.complexEmbedding (D.core i j),
    fun i j => conj (F.complexEmbedding (D.core i j)),
    fun i j => if Rc.cls i = Rc.cls j then 1 else 0,
    Pump.blockTie lab,
    (δ : ℂ) • cubeR lab ρ,
    labelTieTable lab,
    0, 0]

/-- The charges of the eight labels. -/
def physCharge : Fin 8 → ℤ := ![1, -1, 0, 0, 0, 0, 0, 0]

/-- The read constants of the eight labels. -/
def physReadScale (F : ExactFieldPresentation) (width a q : ℕ) : Fin 8 → F.K :=
  ![1, 1, ((width ^ 2 * a * q : ℕ) : F.K), 1, 1, 1, 1, 1]

/-- The shore mask embeds as the indicator of the two shores. -/
theorem complexEmbedding_shoreMask (s t : Fin 2) (x y : Fin (l + r)) :
    F.complexEmbedding (shoreMask (F := F) s t x y) =
      if nativeColourTag x = s ∧ nativeColourTag y = t then 1 else 0 := by
  unfold shoreMask; split_ifs <;> simp

/-! ### The readings -/

/-- The amplitude ratio across a core edge is the product of the phases. -/
theorem amplitude_ratio_cross (x y : Fin (l + r)) (hx : nativeColourTag x = 0)
    (hy : nativeColourTag y = 1) :
    (((nativeAmplitude D x / nativeAmplitude D y) : ℂˣ) : ℂ) =
      F.complexEmbedding (D.phaseAt x) * F.complexEmbedding (D.phaseAt y) := by
  have ax : nativeAmplitude D x = Units.mk0 (F.complexEmbedding (D.phaseAt x))
      (nativePhase_complex_ne_zero D x) := by
    simp only [nativeAmplitude, hx, ↓reduceIte, zpow_one]
  have ay : nativeAmplitude D y = (Units.mk0 (F.complexEmbedding (D.phaseAt y))
      (nativePhase_complex_ne_zero D y))⁻¹ := by
    have h1 : ¬ nativeColourTag y = 0 := by rw [hy]; decide
    simp only [nativeAmplitude, h1, ↓reduceIte, zpow_neg, zpow_one]
  rw [ax, ay, div_inv_eq_mul, Units.val_mul, Units.val_mk0, Units.val_mk0]

/-- The core physical label reads as its scale times the shore indicator, the amplitude ratio and
    the core table. -/
theorem physLabels_read_core {A : Matrix (Fin (l + r)) (Fin (l + r)) F.K} {s₁ s₂ : Fin 2}
    (Q : D.PaidNativeSchurBinary s₁ s₂ A) (pump blockTie labelTie colTie : Fin Q.count) {k a : ℕ}
    (lab : Fin q ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (δ : ℝ)
    (Rc : RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j))) (width : ℕ)
    (x y : Fin (l + r)) :
    F.complexEmbedding (physLabels D Q pump blockTie labelTie colTie lab 0 x y) =
      F.complexEmbedding (physReadScale F width a q 0) *
        (if nativeColourTag x = 0 ∧ nativeColourTag y = 1 then 1 else 0) *
          (((nativeAmplitude D x / nativeAmplitude D y) ^ physCharge 0 : ℂˣ) : ℂ) *
            physTables D lab ρ δ Rc 0 (D.quotientClass x) (D.quotientClass y) := by
  change F.complexEmbedding (shoreMask 0 1 x y * D.nativeTable x y) =
    F.complexEmbedding 1 * (if nativeColourTag x = 0 ∧ nativeColourTag y = 1 then 1 else 0) *
      (((nativeAmplitude D x / nativeAmplitude D y) ^ (1 : ℤ) : ℂˣ) : ℂ) *
        F.complexEmbedding (D.core (D.quotientClass x) (D.quotientClass y))
  rw [map_mul, complexEmbedding_shoreMask, map_one, one_mul, zpow_one]
  by_cases h : nativeColourTag x = 0 ∧ nativeColourTag y = 1
  · rw [ite_eq_left h, one_mul, one_mul, amplitude_ratio_cross D x y h.1 h.2]
    have hx : x ∈ crossDomains l r 0 := (nativeColourTag_eq_iff x 0).mp h.1
    have hy : y ∈ crossDomains l r (1 - 0) := (nativeColourTag_eq_iff y 1).mp h.2
    rw [D.nativeTable_eq_class_mul_phases 0 ⟨x, hx⟩ ⟨y, hy⟩]
    simp only [orientedCore, ↓reduceIte, map_mul]
    ring
  · rw [ite_eq_right h]; ring

/-- A root of unity of order dividing `n` has `z ^ (n - 1) = z⁻¹`. -/
theorem pow_pred_eq_inv_of_torsion {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    z ^ (n - 1) = z⁻¹ := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact zero_ne_one hz
  exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hn, hz])

/-- The conjugate physical label reads as its scale times the shore indicator, the amplitude ratio
    and the conjugate table. -/
theorem physLabels_read_conj {A : Matrix (Fin (l + r)) (Fin (l + r)) F.K} {s₁ s₂ : Fin 2}
    (Q : D.PaidNativeSchurBinary s₁ s₂ A) (pump blockTie labelTie colTie : Fin Q.count) {k a : ℕ}
    (lab : Fin q ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (δ : ℝ)
    (Rc : RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j))) (width : ℕ)
    (tors : ∀ i j, D.core i j ^ D.period = 1) (x y : Fin (l + r)) :
    F.complexEmbedding (physLabels D Q pump blockTie labelTie colTie lab 1 x y) =
      F.complexEmbedding (physReadScale F width a q 1) *
        (if nativeColourTag x = 0 ∧ nativeColourTag y = 1 then 1 else 0) *
          (((nativeAmplitude D x / nativeAmplitude D y) ^ physCharge 1 : ℂˣ) : ℂ) *
            physTables D lab ρ δ Rc 1 (D.quotientClass x) (D.quotientClass y) := by
  change F.complexEmbedding (shoreMask 0 1 x y * D.nativeTable x y ^ (D.period - 1)) =
    F.complexEmbedding 1 * (if nativeColourTag x = 0 ∧ nativeColourTag y = 1 then 1 else 0) *
      (((nativeAmplitude D x / nativeAmplitude D y) ^ (-1 : ℤ) : ℂˣ) : ℂ) *
        conj (F.complexEmbedding (D.core (D.quotientClass x) (D.quotientClass y)))
  rw [map_mul, complexEmbedding_shoreMask, map_one, one_mul, zpow_neg_one]
  by_cases h : nativeColourTag x = 0 ∧ nativeColourTag y = 1
  · rw [ite_eq_left h, one_mul, one_mul, Units.val_inv_eq_inv_val,
      amplitude_ratio_cross D x y h.1 h.2]
    have hx : x ∈ crossDomains l r 0 := (nativeColourTag_eq_iff x 0).mp h.1
    have hy : y ∈ crossDomains l r (1 - 0) := (nativeColourTag_eq_iff y 1).mp h.2
    rw [D.nativeTable_eq_class_mul_phases 0 ⟨x, hx⟩ ⟨y, hy⟩]
    simp only [orientedCore, ↓reduceIte, map_pow, map_mul, mul_pow]
    have hp := D.period_pos
    have px : F.complexEmbedding (D.phaseAt x) ^ D.period = 1 := by
      rw [← map_pow, D.phaseAt_pow, map_one]
    have py : F.complexEmbedding (D.phaseAt y) ^ D.period = 1 := by
      rw [← map_pow, D.phaseAt_pow, map_one]
    have pc : F.complexEmbedding (D.core (D.quotientClass x) (D.quotientClass y)) ^ D.period = 1 := by
      rw [← map_pow, tors, map_one]
    rw [pow_pred_eq_inv_of_torsion hp px, pow_pred_eq_inv_of_torsion hp py,
      ← SymPlGH.Assembly.star_eq_pow_pred_of_torsion hp pc, RCLike.star_def, mul_inv]
    ring
  · rw [ite_eq_right h]; ring

/-- A label of `Q` masked to a pair of shores, where it reads a constant
times a class table, reads with charge zero. -/
theorem read_masked (s t : Fin 2) (T : Matrix (Fin (l + r)) (Fin (l + r)) F.K) (c : F.K)
    (G : Matrix (Fin q) (Fin q) ℂ)
    (hT : ∀ x y, nativeColourTag x = s → nativeColourTag y = t →
      F.complexEmbedding (T x y) = F.complexEmbedding c * G (D.quotientClass x) (D.quotientClass y))
    (x y : Fin (l + r)) :
    F.complexEmbedding (shoreMask s t x y * T x y) =
      F.complexEmbedding c * (if nativeColourTag x = s ∧ nativeColourTag y = t then 1 else 0) *
        (((nativeAmplitude D x / nativeAmplitude D y) ^ (0 : ℤ) : ℂˣ) : ℂ) *
          G (D.quotientClass x) (D.quotientClass y) := by
  rw [map_mul, complexEmbedding_shoreMask, zpow_zero, Units.val_one, mul_one]
  by_cases h : nativeColourTag x = s ∧ nativeColourTag y = t
  · rw [ite_eq_left h, hT x y h.1 h.2]; ring
  · rw [ite_eq_right h]; ring

/-! ### The pieces -/

section Pieces

variable {D} {A : Matrix (Fin (l + r)) (Fin (l + r)) F.K} {s₁ s₂ : Fin 2}
  (Q : D.PaidNativeSchurBinary s₁ s₂ A) {b : ℕ} (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) F.K)

/-- A label of `Q` masked to its pair of shores is a piece on every pair. -/
theorem paidPiece_masked (j : Fin b) (s₀ t₀ : Fin 2) (i : Fin Q.count) (pol : Q.policy i s₀ t₀)
    (p : ℕ) (hM : ∀ x y, M j x y = shoreMask s₀ t₀ x y * Q.tables i x y ^ p) (s t : Fin 2) :
    PaidPiece Q M j s t := by
  by_cases h : s = s₀ ∧ t = t₀
  · obtain ⟨rfl, rfl⟩ := h
    refine PaidPiece.power i p pol fun x y hx hy => ?_
    rw [hM, shoreMask, ite_eq_left ⟨hx, hy⟩, one_mul]
  · refine PaidPiece.zero fun x y hx hy => ?_
    rw [hM, shoreMask, ite_eq_right (by rintro ⟨h1, h2⟩; exact h ⟨hx ▸ h1, hy ▸ h2⟩), zero_mul]

/-- The identity is a piece on every pair. -/
theorem paidPiece_identity (j : Fin b) (hM : ∀ x y, M j x y = if x = y then 1 else 0) (s t : Fin 2) :
    PaidPiece Q M j s t :=
  PaidPiece.identity fun x y _ _ => hM x y

/-- A masked label is supported on the graph of a permutation. -/
theorem shores_masked (j : Fin b) (s₀ t₀ : Fin 2) (T : Matrix (Fin (l + r)) (Fin (l + r)) F.K)
    (hM : ∀ x y, M j x y = shoreMask s₀ t₀ x y * T x y) :
    ∃ π : Equiv.Perm (Fin 2), ∀ x y, M j x y ≠ 0 → nativeColourTag y = π (nativeColourTag x) := by
  refine ⟨if s₀ = t₀ then Equiv.refl _ else Equiv.swap s₀ t₀, fun x y hne => ?_⟩
  rw [hM, shoreMask] at hne
  by_cases h : nativeColourTag x = s₀ ∧ nativeColourTag y = t₀
  · rw [h.1, h.2]
    split_ifs with hst
    · exact hst ▸ rfl
    · exact (Equiv.swap_apply_left s₀ t₀).symm
  · rw [ite_eq_right h, zero_mul] at hne
    exact absurd rfl hne

end Pieces

/-! ### The paid language of the palette -/

/-- **The paid language of the palette** (for Theorem 28.1): one paid native
language with the fixed pump, the block tie and the label tie on the row
shore, and the column tie on the column shore reading the class tie. -/
structure PumpLanguage {k a : ℕ} (lab : Fin q ≃ Lab k e × Fin a) (ρ : Fin e → ℝ)
    (Rc : RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j)))
    (S : D.PaidQuotientPump 0) (width : ℕ) where
  A : Matrix (Fin (l + r)) (Fin (l + r)) F.K
  Q : D.PaidNativeSchurBinary 1 1 A
  pump : Fin Q.count
  blockTie : Fin Q.count
  labelTie : Fin Q.count
  colTie : Fin Q.count
  hpump : Q.tables pump = S.ambientTable
  ppump : Q.policy pump 0 0
  pblock : Q.policy blockTie 0 0
  plabel : Q.policy labelTie 0 0
  rblock : ∀ x y : crossDomains l r 0, Q.tables blockTie x.val y.val =
    if (lab (D.quotientClass x.val)).1.1 = (lab (D.quotientClass y.val)).1.1 then 1 else 0
  rlabel : ∀ x y : crossDomains l r 0, Q.tables labelTie x.val y.val =
    if (lab (D.quotientClass x.val)).1 = (lab (D.quotientClass y.val)).1 then 1 else 0
  pcol : Q.policy colTie 1 1
  rcol : ∀ x y : crossDomains l r 1, F.complexEmbedding (Q.tables colTie x.val y.val) =
    ((width : ℂ) ^ 2 * a * q) *
      (if Rc.cls (D.quotientClass x.val) = Rc.cls (D.quotientClass y.val) then 1 else 0)

/-- The paid language exists (`PumpOne.exists_pumpLanguage`). -/
theorem exists_pumpLanguageData {k a : ℕ} (lab : Fin q ≃ Lab k e × Fin a) (ρ : Fin e → ℝ)
    (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    (hK : (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard)
    (hfix : RatioDiagonal (cubeR lab ρ) (Matrix.of fun i j => F.complexEmbedding (D.core i j)))
    (Rc : RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j)))
    (tors : ∀ i j, D.core i j ^ D.period = 1) (S : D.PaidQuotientPump 0) (i₀ : Fin q)
    (hpos : 0 < S.real_table i₀ i₀)
    (hcube : S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ)
    (width : ℕ) (fibres : ∀ c, Nat.card {i : crossDomains l r 0 // D.quotientClass i.val = c} = width) :
    Nonempty (PumpLanguage D lab ρ Rc S width) := by
  obtain ⟨A, Q, pump, blockTie, labelTie, colTie, -, hpump, ppump, pblock, plabel, rblock, rlabel,
    pcol, rcol⟩ := PumpOne.exists_pumpLanguage S lab ρ hρ i₀ hpos hcube hK hfix Rc tors width fibres
  exact ⟨⟨A, Q, pump, blockTie, labelTie, colTie, hpump, ppump, pblock, plabel, rblock, rlabel, pcol,
    rcol⟩⟩

variable {D}

/-- The eight labels of a paid language. -/
abbrev PumpLanguage.labels {k a : ℕ} {lab : Fin q ≃ Lab k e × Fin a} {ρ : Fin e → ℝ}
    {Rc : RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j))}
    {S : D.PaidQuotientPump 0} {width : ℕ} (L : PumpLanguage D lab ρ Rc S width) :
    Fin 8 → Matrix (Fin (l + r)) (Fin (l + r)) F.K :=
  physLabels D L.Q L.pump L.blockTie L.labelTie L.colTie lab

section Reads

variable {k a : ℕ} {lab : Fin q ≃ Lab k e × Fin a} {ρ : Fin e → ℝ}
  {Rc : RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j))}
  {S : D.PaidQuotientPump 0} {width : ℕ} (L : PumpLanguage D lab ρ Rc S width)

/-- The column tie reads as its scale times the right-shore indicator, the amplitude ratio and its
    table. -/
theorem PumpLanguage.read_colTie (δ : ℝ) (x y : Fin (l + r)) :
    F.complexEmbedding (L.labels 2 x y) =
      F.complexEmbedding (physReadScale F width a q 2) *
        (if nativeColourTag x = 1 ∧ nativeColourTag y = 1 then 1 else 0) *
          (((nativeAmplitude D x / nativeAmplitude D y) ^ physCharge 2 : ℂˣ) : ℂ) *
            physTables D lab ρ δ Rc 2 (D.quotientClass x) (D.quotientClass y) :=
  read_masked D 1 1 (L.Q.tables L.colTie) ((width ^ 2 * a * q : ℕ) : F.K) _
    (fun x y hx hy => by
      rw [L.rcol ⟨x, (nativeColourTag_eq_iff x 1).mp hx⟩ ⟨y, (nativeColourTag_eq_iff y 1).mp hy⟩,
        map_natCast]
      push_cast
      rfl) x y

/-- The block tie reads as its scale times the left-shore indicator, the amplitude ratio and its
    table. -/
theorem PumpLanguage.read_blockTie (δ : ℝ) (x y : Fin (l + r)) :
    F.complexEmbedding (L.labels 3 x y) =
      F.complexEmbedding (physReadScale F width a q 3) *
        (if nativeColourTag x = 0 ∧ nativeColourTag y = 0 then 1 else 0) *
          (((nativeAmplitude D x / nativeAmplitude D y) ^ physCharge 3 : ℂˣ) : ℂ) *
            physTables D lab ρ δ Rc 3 (D.quotientClass x) (D.quotientClass y) :=
  read_masked D 0 0 (L.Q.tables L.blockTie) 1 _
    (fun x y hx hy => by
      rw [L.rblock ⟨x, (nativeColourTag_eq_iff x 0).mp hx⟩ ⟨y, (nativeColourTag_eq_iff y 0).mp hy⟩,
        map_one, one_mul]
      change _ = Pump.blockTie lab _ _
      simp only [Pump.blockTie]
      split_ifs <;> simp) x y

/-- The label tie reads as its scale times the left-shore indicator, the amplitude ratio and its
    table. -/
theorem PumpLanguage.read_labelTie (δ : ℝ) (x y : Fin (l + r)) :
    F.complexEmbedding (L.labels 5 x y) =
      F.complexEmbedding (physReadScale F width a q 5) *
        (if nativeColourTag x = 0 ∧ nativeColourTag y = 0 then 1 else 0) *
          (((nativeAmplitude D x / nativeAmplitude D y) ^ physCharge 5 : ℂˣ) : ℂ) *
            physTables D lab ρ δ Rc 5 (D.quotientClass x) (D.quotientClass y) :=
  read_masked D 0 0 (L.Q.tables L.labelTie) 1 _
    (fun x y hx hy => by
      rw [L.rlabel ⟨x, (nativeColourTag_eq_iff x 0).mp hx⟩ ⟨y, (nativeColourTag_eq_iff y 0).mp hy⟩,
        map_one, one_mul]
      change _ = labelTieTable lab _ _
      simp only [labelTieTable]
      split_ifs <;> simp) x y

/-- For a weighted-cube pump, the pump label reads as its scale times the left-shore indicator, the
    amplitude ratio and its table. -/
theorem PumpLanguage.read_pump (i₀ : Fin q)
    (hcube : S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ)
    (x y : Fin (l + r)) :
    F.complexEmbedding (L.labels 4 x y) =
      F.complexEmbedding (physReadScale F width a q 4) *
        (if nativeColourTag x = 0 ∧ nativeColourTag y = 0 then 1 else 0) *
          (((nativeAmplitude D x / nativeAmplitude D y) ^ physCharge 4 : ℂˣ) : ℂ) *
            physTables D lab ρ (S.real_table i₀ i₀) Rc 4 (D.quotientClass x) (D.quotientClass y) :=
  read_masked D 0 0 (L.Q.tables L.pump) 1 _
    (fun x y hx hy => by
      rw [L.hpump, S.pullback ⟨x, (nativeColourTag_eq_iff x 0).mp hx⟩
        ⟨y, (nativeColourTag_eq_iff y 0).mp hy⟩, S.read, map_one, one_mul]
      have := congrFun (congrFun hcube (D.quotientClass x)) (D.quotientClass y)
      simp only [Matrix.map_apply] at this
      exact this) x y

end Reads

section LanguagePieces

variable {k a : ℕ} {lab : Fin q ≃ Lab k e × Fin a} {ρ : Fin e → ℝ}
  {Rc : RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j))}
  {S : D.PaidQuotientPump 0} {width : ℕ} (L : PumpLanguage D lab ρ Rc S width)

/-- The original label has the shore policy `(0, 1)`. -/
theorem PumpLanguage.original_policy : L.Q.policy L.Q.original 0 1 := by
  rw [L.Q.originalPolicy]
  exact (by decide : (0 : Fin 2) ≠ 1)

/-- Two left-shore colours have the same native block exactly when their labels have the same
    block. -/
theorem nativeBlockOf_eq_iff_row (x y : Fin (l + r)) (hx : nativeColourTag x = 0)
    (hy : nativeColourTag y = 0) :
    nativeBlockOf D lab x = nativeBlockOf D lab y ↔
      (lab (D.quotientClass x)).1.1 = (lab (D.quotientClass y)).1.1 := by
  simp [nativeBlockOf, hx, hy]

/-- A right-shore colour has the same native block as another colour exactly when they are equal. -/
theorem nativeBlockOf_eq_iff_col (x y : Fin (l + r)) (hx : nativeColourTag x ≠ 0) :
    nativeBlockOf D lab x = nativeBlockOf D lab y ↔ x = y := by
  unfold nativeBlockOf
  by_cases hy : nativeColourTag y = 0
  · simp only [hx, hy, ↓reduceIte, reduceCtorEq, false_iff]
    rintro rfl
    exact hx hy
  · simp [hx, hy]

/-- **The eight labels are pieces of the paid language.** -/
theorem PumpLanguage.pieces : ∀ j s t, PaidPiece L.Q L.labels j s t := by
  intro j s t
  fin_cases j
  · exact paidPiece_masked L.Q L.labels 0 0 1 L.Q.original L.original_policy 1
      (fun x y => by rw [pow_one, L.Q.originalTable]; rfl) s t
  · exact paidPiece_masked L.Q L.labels 1 0 1 L.Q.original L.original_policy (D.period - 1)
      (fun x y => by rw [L.Q.originalTable]; rfl) s t
  · exact paidPiece_masked L.Q L.labels 2 1 1 L.colTie L.pcol 1
      (fun x y => by rw [pow_one]; rfl) s t
  · exact paidPiece_masked L.Q L.labels 3 0 0 L.blockTie L.pblock 1
      (fun x y => by rw [pow_one]; rfl) s t
  · exact paidPiece_masked L.Q L.labels 4 0 0 L.pump L.ppump 1
      (fun x y => by rw [pow_one]; rfl) s t
  · exact paidPiece_masked L.Q L.labels 5 0 0 L.labelTie L.plabel 1
      (fun x y => by rw [pow_one]; rfl) s t
  · exact paidPiece_identity L.Q L.labels 6 (fun x y => rfl) s t
  · by_cases h00 : s = 0 ∧ t = 0
    · obtain ⟨rfl, rfl⟩ := h00
      refine PaidPiece.placed L.blockTie L.pblock fun x y hx hy => ?_
      change (if nativeBlockOf D lab x = nativeBlockOf D lab y then (1 : F.K) else 0) = _
      rw [L.rblock ⟨x, (nativeColourTag_eq_iff x 0).mp hx⟩ ⟨y, (nativeColourTag_eq_iff y 0).mp hy⟩]
      simp only [nativeBlockOf_eq_iff_row x y hx hy]
    · by_cases hs : s = 0
      · subst hs
        have ht : t ≠ 0 := fun ht => h00 ⟨rfl, ht⟩
        refine PaidPiece.zero fun x y hx hy => ?_
        change (if nativeBlockOf D lab x = nativeBlockOf D lab y then (1 : F.K) else 0) = 0
        rw [ite_eq_right_iff]
        intro hb
        have := (nativeBlockOf_eq_iff_col y x (by rw [hy]; exact ht)).mp hb.symm
        rw [this, hx] at hy
        exact absurd hy.symm ht
      · refine PaidPiece.identity fun x y hx hy => ?_
        change (if nativeBlockOf D lab x = nativeBlockOf D lab y then (1 : F.K) else 0) = _
        simp only [nativeBlockOf_eq_iff_col x y (by rw [hx]; exact hs)]

/-- **The eight labels follow permutations of the shores.** -/
theorem PumpLanguage.shores : ∀ j, ∃ π : Equiv.Perm (Fin 2), ∀ x y, L.labels j x y ≠ 0 →
    nativeColourTag y = π (nativeColourTag x) := by
  intro j
  fin_cases j
  · exact shores_masked L.labels 0 0 1 _ (fun x y => rfl)
  · exact shores_masked L.labels 1 0 1 _ (fun x y => rfl)
  · exact shores_masked L.labels 2 1 1 _ (fun x y => rfl)
  · exact shores_masked L.labels 3 0 0 _ (fun x y => rfl)
  · exact shores_masked L.labels 4 0 0 _ (fun x y => rfl)
  · exact shores_masked L.labels 5 0 0 _ (fun x y => rfl)
  · refine ⟨Equiv.refl _, fun x y h => ?_⟩
    change (if x = y then (1 : F.K) else 0) ≠ 0 at h
    rw [ne_eq, ite_eq_right_iff, not_forall] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  · refine ⟨Equiv.refl _, fun x y h => ?_⟩
    change (if nativeBlockOf D lab x = nativeBlockOf D lab y then (1 : F.K) else 0) ≠ 0 at h
    rw [ne_eq, ite_eq_right_iff, not_forall] at h
    obtain ⟨hb, -⟩ := h
    by_cases hx : nativeColourTag x = 0
    · by_cases hy : nativeColourTag y = 0
      · rw [hx, hy]; rfl
      · rw [← (nativeBlockOf_eq_iff_col y x hy).mp hb.symm]; rfl
    · rw [(nativeBlockOf_eq_iff_col x y hx).mp hb]; rfl

end LanguagePieces

end SymPlGH.Hardness.Sorted.PumpCtor
