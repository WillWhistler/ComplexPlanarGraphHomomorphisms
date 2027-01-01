module

public import SymPlGH.Paper.Section15StepsLiftsBentWire

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.31, the step "a letter shifts the index", before the numbering is adjoined

Let `T` be a wire that the fine classes pass (`FinePassedWire`) and `R` the passage of the fine classes of a side
through the matrices `End(T) = T ⊗ T̄` (`FinePassedWire.matPass`). By (15.reader) there are matrices `Z_γ` with
`Z_0 = E_v` and `R (x ⊗ E_v) = Σ_γ Z_γ ⊗ P_γ x`. This file proves that every letter carries the span of the `Z_γ`
into itself, with the labels read on the letter by explicit maps of the label wire.

* `PassShifts R Z S`: `R (x ⊗ Z_c) = Σ_e Z_e ⊗ S_{c,e} x` for every label `c` and every vector `x`.
* `passShifts_of_reader`: **one letter**. For a passage that respects the product `μ` (the entrywise product of the
  label wire) and has the reader (15.reader) at `Z_0`, with minimal projections `P_γ` of `𝒜` whose diagonals are
  `1/s` (the first identity of (15.unopened)),
  `R (x ⊗ Z_c) = Σ_e Z_e ⊗ s (P_e ⊙ P_cᵀ) x`, `⊙` the entrywise product of matrices.
* `passShifts_cable`, `passShifts_nil`: the shifts of a string passed letter by letter compose,
  `S^{l X}_{c,e} = Σ_{c'} S^l_{c',e} ⊗ S^X_{c,c'}`, the letter nearest the matrices passing first.
* `labelShift`, `letterShift`, `stringShift`: the shift `s (P_e ⊙ P_cᵀ)` of a letter of the side, the same on a
  dual letter (the passage of a dual letter through `T ⊗ T̄` is that of the letter, by the mate,
  `FinePassedWire.letterPass_pass`), and the shift of a string.
* `FinePassedWire.matPass_shifts`, `FinePassedWire.letter_shifts`, `FinePassedWire.string_shifts`: one letter, one
  letter or dual letter, and every string of fine classes of one side and their duals, through `T ⊗ T̄`.
* `FinePassedWire.string_reader`: for a realisable nonzero vector `v`, there are `Z_γ` with `Z_0 = E_v` such that
  for every string `X` of one side and their duals `R_X (x ⊗ E_v) = Σ_e Z_e ⊗ S^X_{0,e} x`, with
  `R_X = (1 ⊗ c̄_X)(c_X ⊗ 1)` the passage of the string through `T ⊗ T̄`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section General

variable {M D : Type} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D]

/-- **The labels shift along a passage**: `R (x ⊗ Z_c) = Σ_e Z_e ⊗ S_{c,e} x` for every label `c` and every `x`. -/
def PassShifts {ι : Type} [Fintype ι] (R : Matrix (M × D) (D × M) ℂ) (Z : ι → M → ℂ)
    (S : ι → ι → Matrix D D ℂ) : Prop :=
  ∀ (c : ι) (x : D → ℂ), R *ᵥ (fun r => x r.1 * Z c r.2) = fun p => ∑ e, Z e p.1 * (S c e *ᵥ x) p.2

/-- A cable of two objects passes a product vector: the right object first, then the left. -/
theorem cable_mulVec_tensor {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (A : Matrix (M × U) (U × M) ℂ) (B : Matrix (M × V) (V × M) ℂ) (x : U × V → ℂ) (w : M → ℂ) :
    successiveCablePassage A B *ᵥ (fun r => x r.1 * w r.2) = fun p =>
      (A *ᵥ fun r : U × M => (B *ᵥ fun r' : V × M => x (r.1, r'.1) * w r'.2) (r.2, p.2.2)) (p.1, p.2.1) := by
  funext ⟨m₀, u, s⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, successiveCablePassage, passageBlock,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  simp only [mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The passage of the unit wire carries every vector across with the labels unchanged. -/
theorem passShifts_nil {ι : Type} [Fintype ι] [DecidableEq ι] (Z : ι → M → ℂ) :
    PassShifts (Matrix.of fun (p : M × Unit) (r : Unit × M) => if p.1 = r.2 then (1 : ℂ) else 0) Z
      (fun c e => if c = e then 1 else 0) := by
  intro c x
  funext ⟨m, u⟩
  dsimp only
  rw [Finset.sum_eq_single c (fun e _ he => by simp [Ne.symm he]) (by simp)]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_comm]

/-- **The shifts of a cable compose**: if `A` and `B` shift the labels by `S^A` and `S^B`, the cable of the two
objects, `B` passing first, shifts them by `Σ_{c'} S^A_{c',e} ⊗ S^B_{c,c'}`. -/
theorem passShifts_cable {U V ι : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype ι]
    {A : Matrix (M × U) (U × M) ℂ} {B : Matrix (M × V) (V × M) ℂ} {Z : ι → M → ℂ}
    {SA : ι → ι → Matrix U U ℂ} {SB : ι → ι → Matrix V V ℂ} (hA : PassShifts A Z SA) (hB : PassShifts B Z SB) :
    PassShifts (successiveCablePassage A B) Z (fun c e => ∑ c', SA c' e ⊗ₖ SB c c') := by
  intro c x
  rw [cable_mulVec_tensor]
  funext ⟨m₀, u, s⟩
  have inner : ∀ u' : U, (B *ᵥ fun r' : V × M => x (u', r'.1) * Z c r'.2) =
      fun p => ∑ c', Z c' p.1 * (SB c c' *ᵥ fun v => x (u', v)) p.2 := fun u' => hB c (fun v => x (u', v))
  have outer : (fun r : U × M => (B *ᵥ fun r' : V × M => x (r.1, r'.1) * Z c r'.2) (r.2, s)) =
      ∑ c', fun r : U × M => (fun u' => (SB c c' *ᵥ fun v => x (u', v)) s) r.1 * Z c' r.2 := by
    funext r
    rw [inner, Finset.sum_apply]
    exact Finset.sum_congr rfl fun c' _ => mul_comm _ _
  show (A *ᵥ fun r : U × M => (B *ᵥ fun r' : V × M => x (r.1, r'.1) * Z c r'.2) (r.2, s)) (m₀, u) = _
  rw [outer, Matrix.mulVec_sum, Finset.sum_apply]
  refine (Finset.sum_congr rfl fun c' _ =>
    congrFun (hA c' (fun u' => (SB c c' *ᵥ fun v => x (u', v)) s)) (m₀, u)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c' _ => ?_
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- The adjoint of the copy is the entrywise product: `μ (f) (a) = f (a, a)`. -/
theorem copyAdj_mulVec (f : D × D → ℂ) : (coordinateCopy (C := D))ᴴ *ᵥ f = fun a => f (a, a) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, coordinateCopy]
  rw [Finset.sum_eq_single (a, a) (fun p _ hp => by simp [hp]) (by simp)]
  simp

theorem one_kron_copyAdj_mulVec (F : M × (D × D) → ℂ) :
    ((1 : Matrix M M ℂ) ⊗ₖ (coordinateCopy (C := D))ᴴ) *ᵥ F = fun p => F (p.1, (p.2, p.2)) := by
  funext ⟨m, a⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, coordinateCopy, Matrix.one_apply]
  rw [Finset.sum_eq_single m (fun m' _ hm => by simp [Ne.symm hm]) (by simp)]
  rw [Finset.sum_eq_single a (fun a' _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single a (fun a' _ ha => by simp [ha]) (by simp)]
  simp

/-- **One letter shifts the labels** (the step "a letter shifts the index" of the proof of Lemma 15.31, before the
numbering is adjoined): let `R` be a passage of a label wire through a wire `M` that respects the product `μ`,
let `P_γ` be pairwise orthogonal Hermitian projections whose diagonals are `1/s`, and let
`R (x ⊗ Z_{γ₀}) = Σ_γ Z_γ ⊗ P_γ x` for every `x` (15.reader). Then
`R (x ⊗ Z_c) = Σ_e Z_e ⊗ s (P_e ⊙ P_cᵀ) x` for every label `c`. -/
theorem passShifts_of_reader {s : ℕ} {R : Matrix (M × D) (D × M) ℂ} {P : Fin s → Matrix D D ℂ}
    {Z : Fin s → M → ℂ} {z₀ : Fin s}
    (hR : MatrixPassNatural (successiveCablePassage R R) R (coordinateCopy (C := D))ᴴ)
    (hread : ∀ x : D → ℂ, R *ᵥ (fun r => x r.1 * Z z₀ r.2) = fun p => ∑ γ, Z γ p.1 * (P γ *ᵥ x) p.2)
    (hmul : ∀ c c', P c * P c' = if c = c' then P c else 0) (herm : ∀ c, (P c)ᴴ = P c)
    (diag : ∀ c u, P c u u = (s : ℂ)⁻¹) :
    PassShifts R Z (fun c e => (s : ℂ) • (P e ⊙ (P c)ᵀ)) := by
  have K : ∀ (x y : D → ℂ) (m₀ : M) (u : D),
      ∑ c, (R *ᵥ fun r => x r.1 * Z c r.2) (m₀, u) * (P c *ᵥ y) u =
        ∑ e, Z e m₀ * (P e *ᵥ fun j => x j * y j) u := by
    intro x y m₀ u
    have hR' : R * ((coordinateCopy (C := D))ᴴ ⊗ₖ (1 : Matrix M M ℂ)) =
        ((1 : Matrix M M ℂ) ⊗ₖ (coordinateCopy (C := D))ᴴ) * successiveCablePassage R R := hR
    have inner : ∀ a : D, (R *ᵥ fun r' : D × M => x a * y r'.1 * Z z₀ r'.2) =
        x a • (R *ᵥ fun r' : D × M => y r'.1 * Z z₀ r'.2) := by
      intro a
      rw [← Matrix.mulVec_smul]
      congr 1
      funext r'
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have e : (R * ((coordinateCopy (C := D))ᴴ ⊗ₖ (1 : Matrix M M ℂ))) *ᵥ
        (fun q : (D × D) × M => (fun p : D × D => x p.1 * y p.2) q.1 * Z z₀ q.2) =
        (((1 : Matrix M M ℂ) ⊗ₖ (coordinateCopy (C := D))ᴴ) * successiveCablePassage R R) *ᵥ
        (fun q : (D × D) × M => (fun p : D × D => x p.1 * y p.2) q.1 * Z z₀ q.2) := by rw [hR']
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      kron_mulVec_prod _ _ (fun p : D × D => x p.1 * y p.2) (Z z₀), copyAdj_mulVec, Matrix.one_mulVec,
      cable_mulVec_tensor R R (fun p : D × D => x p.1 * y p.2) (Z z₀), one_kron_copyAdj_mulVec,
      hread (fun j => x j * y j)] at e
    have e' := congrFun e (m₀, u)
    simp only [inner, hread y, Pi.smul_apply, smul_eq_mul] at e'
    have outer : (fun r : D × M => x r.1 * ∑ γ, Z γ r.2 * (P γ *ᵥ y) u) =
        ∑ γ, (P γ *ᵥ y) u • fun r : D × M => x r.1 * Z γ r.2 := by
      funext r
      rw [Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [outer, Matrix.mulVec_sum, Finset.sum_apply] at e'
    rw [e']
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  intro c x
  funext ⟨m₀, u⟩
  have hs : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos c).ne'
  have PP : ∀ i j, ∑ k, P c i k * P c k j = P c i j := by
    intro i j
    have h := congrFun (congrFun (hmul c c) i) j
    simp only [↓reduceIte, Matrix.mul_apply] at h
    exact h
  have st : ∀ k, star (P c u k) = P c k u := by
    intro k
    have h := congrFun (congrFun (herm c) k) u
    rwa [Matrix.conjTranspose_apply] at h
  set Rc := (R *ᵥ fun r => x r.1 * Z c r.2) (m₀, u) with hRc
  have hk : ∀ k, Rc * P c u k = ∑ e, Z e m₀ * (P e *ᵥ fun j => x j * P c j k) u := by
    intro k
    rw [← K x (fun j => P c j k) m₀ u]
    rw [Finset.sum_eq_single c]
    · congr 1
      simp only [Matrix.mulVec, dotProduct]
      exact (PP u k).symm
    · intro c' _ hc'
      have h0 : (P c' *ᵥ fun j => P c j k) u = 0 := by
        have h := congrFun (congrFun (hmul c' c) u) k
        simp only [hc', ↓reduceIte, Matrix.mul_apply] at h
        simpa [Matrix.mulVec, dotProduct] using h
      rw [h0, mul_zero]
    · simp
  have hsum : Rc * (s : ℂ)⁻¹ = ∑ e, Z e m₀ * ∑ j, P e u j * P c j u * x j := by
    calc Rc * (s : ℂ)⁻¹ = Rc * ∑ k, P c u k * P c k u := by rw [PP, diag]
      _ = ∑ k, (Rc * P c u k) * P c k u := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k, (∑ e, Z e m₀ * (P e *ᵥ fun j => x j * P c j k) u) * P c k u :=
          Finset.sum_congr rfl fun k _ => by rw [hk]
      _ = ∑ e, Z e m₀ * ∑ j, P e u j * P c j u * x j := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← PP j u]
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
  have hR : Rc = (s : ℂ) * ∑ e, Z e m₀ * ∑ j, P e u j * P c j u * x j := by
    rw [← hsum, mul_comm Rc, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  show Rc = _
  rw [hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.hadamard_apply, Matrix.transpose_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end General

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

/-- **The shift of a letter of the side `b`**: `S_{c,e} = s (P_e ⊙ P_cᵀ)`, the entrywise product of `P_e` with the
transpose of `P_c`, times the number `s` of labels. -/
def labelShift (b : Bool) (c e : Fin (fineCount d b)) : Matrix (fineWire d b) (fineWire d b) ℂ :=
  ((fineCount d b : ℕ) : ℂ) • (fineLabel d b e ⊙ (fineLabel d b c)ᵀ)

/-- **The shift of a string of fine classes of the side `b` and their duals**, given by its list of dual flags:
`S^{l X}_{c,e} = Σ_{c'} S^l_{c',e} ⊗ S^X_{c,c'}`, the letter nearest the matrices passing first, and the empty
string keeping the label. A dual letter shifts by the shift of the letter. -/
def stringShift (b : Bool) : (δ : List Bool) → Fin (fineCount d b) → Fin (fineCount d b) →
    Matrix (stringWire d (δ.map fun du => (b, du))) (stringWire d (δ.map fun du => (b, du))) ℂ
  | [], c, e => if c = e then 1 else 0
  | _ :: δ, c, e => ∑ c', labelShift d b c' e ⊗ₖ stringShift b δ c c'

/-- A string of letters of one side is that side with its list of dual flags. -/
theorem exists_duals_of_side (b : Bool) :
    ∀ L : List FineLetter, (∀ l ∈ L, l.1 = b) → ∃ δ : List Bool, L = δ.map fun du => (b, du)
  | [], _ => ⟨[], rfl⟩
  | l :: L, h => by
      obtain ⟨δ, hδ⟩ := exists_duals_of_side b L fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
      refine ⟨l.2 :: δ, ?_⟩
      rw [List.map_cons, ← hδ, ← h l List.mem_cons_self]

namespace FinePassedWire

variable {d} (W : FinePassedWire d) (b : Bool)

/-- The minimal projections of `𝒜` have the diagonal `1/s` (the first identity of (15.unopened)). -/
theorem fineLabel_diag (γ : Fin (fineCount d b)) (u : fineWire d b) :
    fineLabel d b γ u u = ((fineCount d b : ℕ) : ℂ)⁻¹ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, unop, -, -, -⟩ := fine_projection d b
  have h := congrFun (congrFun (unop γ) u) u
  simp only [fineMul, Matrix.conjTranspose_conjTranspose, copy_sandwich_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, mul_one, smul_eq_mul] at h
  exact h

end FinePassedWire

namespace FineSidesWire

variable {d} {B : Bool → Prop} (W : FineSidesWire d B) {b : Bool} {Z : Fin (fineCount d b) → (W.Tw × W.Tw → ℂ)}
  (hread : ∀ x : fineWire d b → ℂ, W.matPass b *ᵥ (fun r => x r.1 * Z (fineZero d b) r.2) =
    fun p => ∑ γ, Z γ p.1 * (fineLabel d b γ *ᵥ x) p.2)

include hread

/-- **A letter shifts the labels** (Lemma 15.31, the step "a letter shifts the index", before the numbering is
adjoined): if `R (x ⊗ Z_0) = Σ_γ Z_γ ⊗ P_γ x` for every `x` (15.reader), then
`R (x ⊗ Z_c) = Σ_e Z_e ⊗ s (P_e ⊙ P_cᵀ) x` for every label `c`, `R` the passage of the fine classes of the side
through `T ⊗ T̄`. -/
theorem matPass_shifts (hb : B b) : PassShifts (W.matPass b) Z (labelShift d b) := by
  obtain ⟨-, -, -, -, herm, mul, -⟩ := fine_projection d b
  exact passShifts_of_reader (W.matPass_isPassage b hb).2.2.1 hread mul (fun γ => herm γ)
    (FinePassedWire.fineLabel_diag b)

/-- **A letter or a dual letter shifts the labels**: the passage of a dual letter through `T ⊗ T̄` is that of the
letter (it is made of the inverse passage and the cups, and the basis of a fine wire is real), so a dual letter
shifts by `s (P_e ⊙ P_cᵀ)` as well. -/
theorem letter_shifts (hb : B b) (du : Bool) : PassShifts (letterPass d W.bent.pass (b, du)) Z (labelShift d b) := by
  rw [W.bent.letterPass_pass (b, du) hb]
  exact W.matPass_shifts hread hb

theorem bent_string_shifts (hb : B b) :
    ∀ δ : List Bool, PassShifts (stringPass d W.bent.pass (δ.map fun du => (b, du))) Z (stringShift d b δ)
  | [] => passShifts_nil Z
  | du :: δ => passShifts_cable (W.letter_shifts hread hb du) (bent_string_shifts hb δ)

/-- **A string shifts the labels**: for every string `X` of fine classes of the side and their duals,
`R_X (x ⊗ Z_c) = Σ_e Z_e ⊗ S^X_{c,e} x`, `R_X = (1 ⊗ c̄_X)(c_X ⊗ 1)` the passage of `X` through `T ⊗ T̄`. -/
theorem string_shifts (hb : B b) (δ : List Bool) :
    PassShifts (objectPassPair (stringPass d W.pass (δ.map fun du => (b, du)))
      (stringPass d W.mate (δ.map fun du => (b, du)))) Z (stringShift d b δ) := by
  rw [objectPassPair_eq, ← W.bent_stringPass _ fun l hl => by
    obtain ⟨du, -, rfl⟩ := List.mem_map.mp hl; exact hb]
  exact W.bent_string_shifts hread hb δ

omit hread

/-- **The label-level shift of a string at the projection `E_v`** (Lemma 15.31): for a realisable nonzero vector `v`
of `T` there are `Z_γ` with `Z_0 = E_v` such that every letter shifts the labels by `s (P_e ⊙ P_cᵀ)` and, for every
string `X` of fine classes of the side `b` and their duals, `R_X (x ⊗ Z_c) = Σ_e Z_e ⊗ S^X_{c,e} x`; in particular
`R_X (x ⊗ E_v) = Σ_e Z_e ⊗ S^X_{0,e} x`. -/
theorem string_reader (b : Bool) (hb : B b) {v : W.Tw → ℂ} (hv : v ≠ 0)
    (real : W.vcol v ∈ X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart) :
    ∃ Z : Fin (fineCount d b) → (W.Tw × W.Tw → ℂ), Z (fineZero d b) = (fun p => W.lineProj v p.1 p.2) ∧
      PassShifts (W.matPass b) Z (labelShift d b) ∧
      (∀ δ : List Bool, PassShifts (objectPassPair (stringPass d W.pass (δ.map fun du => (b, du)))
        (stringPass d W.mate (δ.map fun du => (b, du)))) Z (stringShift d b δ)) ∧
      ∀ (δ : List Bool) (x : stringWire d (δ.map fun du => (b, du)) → ℂ),
        objectPassPair (stringPass d W.pass (δ.map fun du => (b, du)))
            (stringPass d W.mate (δ.map fun du => (b, du))) *ᵥ (fun r => x r.1 * W.lineProj v r.2.1 r.2.2) =
          fun p => ∑ e, Z e p.1 * (stringShift d b δ (fineZero d b) e *ᵥ x) p.2 := by
  obtain ⟨Z, hZ0, hZ⟩ := W.fine_reader b hb hv real
  have hread : ∀ x : fineWire d b → ℂ, W.matPass b *ᵥ (fun r => x r.1 * Z (fineZero d b) r.2) =
      fun p => ∑ γ, Z γ p.1 * (fineLabel d b γ *ᵥ x) p.2 := by
    intro x
    rw [hZ0]
    exact hZ x
  refine ⟨Z, hZ0, W.matPass_shifts hread hb, W.string_shifts hread hb, fun δ x => ?_⟩
  have h := W.string_shifts hread hb δ (fineZero d b) x
  rw [hZ0] at h
  exact h

end FineSidesWire

namespace FinePassedWire

variable {d} (W : FinePassedWire d)

variable {b} {Z : Fin (fineCount d b) → (W.Tw × W.Tw → ℂ)}
  (hread : ∀ x : fineWire d b → ℂ, W.matPass b *ᵥ (fun r => x r.1 * Z (fineZero d b) r.2) =
    fun p => ∑ γ, Z γ p.1 * (fineLabel d b γ *ᵥ x) p.2)

include hread

/-- **A letter shifts the labels**: `R (x ⊗ Z_c) = Σ_e Z_e ⊗ s (P_e ⊙ P_cᵀ) x` (`FineSidesWire.matPass_shifts`). -/
theorem matPass_shifts : PassShifts (W.matPass b) Z (labelShift d b) :=
  FineSidesWire.matPass_shifts W.toSides hread trivial

/-- **A letter or a dual letter shifts the labels.** -/
theorem letter_shifts (du : Bool) : PassShifts (letterPass d W.bent.pass (b, du)) Z (labelShift d b) :=
  FineSidesWire.letter_shifts W.toSides hread trivial du

theorem bent_string_shifts (δ : List Bool) :
    PassShifts (stringPass d W.bent.pass (δ.map fun du => (b, du))) Z (stringShift d b δ) :=
  FineSidesWire.bent_string_shifts W.toSides hread trivial δ

/-- **A string shifts the labels**: `R_X (x ⊗ Z_c) = Σ_e Z_e ⊗ S^X_{c,e} x`. -/
theorem string_shifts (δ : List Bool) :
    PassShifts (objectPassPair (stringPass d W.pass (δ.map fun du => (b, du)))
      (stringPass d W.mate (δ.map fun du => (b, du)))) Z (stringShift d b δ) :=
  FineSidesWire.string_shifts W.toSides hread trivial δ

omit hread

/-- **The label-level shift of a string at the projection `E_v`** (`FineSidesWire.string_reader`). -/
theorem string_reader (b : Bool) {v : W.Tw → ℂ} (hv : v ≠ 0)
    (real : W.vcol v ∈ X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart) :
    ∃ Z : Fin (fineCount d b) → (W.Tw × W.Tw → ℂ), Z (fineZero d b) = (fun p => W.lineProj v p.1 p.2) ∧
      PassShifts (W.matPass b) Z (labelShift d b) ∧
      (∀ δ : List Bool, PassShifts (objectPassPair (stringPass d W.pass (δ.map fun du => (b, du)))
        (stringPass d W.mate (δ.map fun du => (b, du)))) Z (stringShift d b δ)) ∧
      ∀ (δ : List Bool) (x : stringWire d (δ.map fun du => (b, du)) → ℂ),
        objectPassPair (stringPass d W.pass (δ.map fun du => (b, du)))
            (stringPass d W.mate (δ.map fun du => (b, du))) *ᵥ (fun r => x r.1 * W.lineProj v r.2.1 r.2.2) =
          fun p => ∑ e, Z e p.1 * (stringShift d b δ (fineZero d b) e *ᵥ x) p.2 :=
  FineSidesWire.string_reader W.toSides b trivial hv real

end FinePassedWire

end SymPlGH.Paper.Section15Steps
