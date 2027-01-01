module

public import SymPlGH.Evaluation.Ordinary.ProbePassage
public import SymPlGH.Evaluation.Ordinary.ClassPinch

@[expose] public section

attribute [local simp] Function.swap

/-!
# Natural blocks and the vanishing of charged inputs

See Lemma 17.9. A projection `E` on the pair with columns
in the aggregate probe passes a map `g` when `c_(E, Y) (E ⊗ 1) (1 ⊗ g) = (g ⊗ 1) c_(E, X) (E ⊗ 1)`
(`ProjPasses`; for `E = P_K` it is `CodePasses`). The pair passing a state `σ` of a word moves the
probe by a map `T` (`ProbeMoves`): `c (vec X ⊗ σ) = σ ⊗ vec (T X)` for `X` in `D'`. A unit state with
the transport laws moves the probe by its transport (`probeMoves_of_laws`), and moves compose along
the tensor product of words (`ProbeMoves.tensor`), the pair passing the first word first.

So a block of states whose composite transport is the identity on `D'` is passed by every projection
with columns in `D'` (`projPasses_of_moves_id`): by the aggregate probe (`pinchChannel`) and by the
code (`codePasses_of_moves_id`, the code lying in `D'`); it is a natural map (Lemma 17.9). Conversely a
core passed by the aggregate probe kills a block whose transport moves a column of the probe
(`core_state_eq_zero`): `Z · X = Z · T X`, Lemma 17.9 for the transports.
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- **A projection `E` on the pair passes `g`**: `c_(E, Y) (E ⊗ 1) (1 ⊗ g) = (g ⊗ 1) c_(E, X) (E ⊗ 1)`,
in coordinates. -/
def ProjPasses (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) {X Y : Word Unit}
    (g : Matrix (cI D PK Y) (cI D PK X) ℂ) : Prop :=
  ∀ (y : cI D PK Y) (x' q : Fin n × Fin n) (x₀ : cI D PK X),
    ∑ k : Fin n × Fin n, ∑ y₀ : cI D PK Y, cpair D PK Y (y, x') (k, y₀) * E k q * g y₀ x₀ =
      ∑ x₁ : cI D PK X, g y x₁ * ∑ k : Fin n × Fin n, cpair D PK X (x₁, x') (k, x₀) * E k q

variable {D PK}

/-- **Every projection passes the maps for which the crossing of the pair is natural.** -/
theorem projPasses_of_natural (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) {X Y : Word Unit}
    {g : Matrix (cI D PK Y) (cI D PK X) ℂ}
    (hg : NaturalRight (codeAlphabet D PK) (codeCross D PK) pair g) : ProjPasses D PK E g := by
  intro y x' q x₀
  have e : ∀ k : (Fin n × Fin n), ∑ x₁ : cI D PK X, g y x₁ * cpair D PK X (x₁, x') (k, x₀) =
      ∑ z' : cI D PK Y, cpair D PK Y (y, x') (k, z') * g z' x₀ := fun k => hg y x' k x₀
  calc ∑ k : (Fin n × Fin n), ∑ y₀ : (cI D PK Y), cpair D PK Y (y, x') (k, y₀) * E k q * g y₀ x₀
      = ∑ k : (Fin n × Fin n), (∑ y₀ : (cI D PK Y), cpair D PK Y (y, x') (k, y₀) * g y₀ x₀) * E k q := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y₀ _ => by ring
    _ = ∑ k : (Fin n × Fin n), (∑ x₁ : (cI D PK X), g y x₁ * cpair D PK X (x₁, x') (k, x₀)) * E k q := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [e k]
    _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun k _ => by ring

/-- Reordering a fourfold sum. -/
theorem probe_sum4_perm {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℂ) :
    ∑ k, ∑ y, ∑ w, ∑ x, F k y w x = ∑ x, ∑ w, ∑ k, ∑ y, F k y w x := by
  calc _ = ∑ k, ∑ y, ∑ x, ∑ w, F k y w x :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ k, ∑ x, ∑ y, ∑ w, F k y w x := Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ x, ∑ w, ∑ y, F k y w x :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ k, ∑ w, ∑ y, F k y w x := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- The column `q` of a matrix on the pair, read as a matrix. -/
def pairColumn (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (q : Fin n × Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => E (i, j) q

/-- **The pair passing a state `σ` of `Z` moves the aggregate probe by `T`**:
`c (vec X ⊗ σ) = σ ⊗ vec (T X)` for every `X` in `D'`. -/
def ProbeMoves (C : CodeAtoms (Fin n)) (Z : Word Unit) (σ : cI D PK Z → ℂ)
    (T : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ X ∈ probeComm C, ∀ (y : cI D PK Z) (x' : Fin n × Fin n),
    ∑ k : Fin n × Fin n, ∑ y₀ : cI D PK Z, cpair D PK Z (y, x') (k, y₀) * X k.1 k.2 * σ y₀ =
      σ y * T X x'.1 x'.2

variable {C : CodeAtoms (Fin n)}

/-- **A unit state with the transport laws moves the probe by its transport** (Lemma 17.8). -/
theorem probeMoves_of_laws (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) (Z : Word Unit)
    {σ : cI D PK Z → ℂ} (hσ : ∑ x, star (σ x) * σ x = 1)
    (hK : KrausProbeLaws C (cableBlock (wordCable D PK Z) σ)) :
    ProbeMoves (D := D) (PK := PK) C Z σ (probeTransport (wordCable D PK Z) σ) := by
  intro X hX y x'
  have hp := probe_passage (wordCable_laws D PK Z) hσ hK transpose hX y x'.1 x'.2
  rw [← hp]
  simp only [passVec, Fintype.sum_prod_type]
  rfl

/-- **Moves compose along the tensor product of words**: the pair passes `Z₁` first. -/
theorem ProbeMoves.tensor {Z₁ Z₂ : Word Unit} {σ₁ : cI D PK Z₁ → ℂ} {σ₂ : cI D PK Z₂ → ℂ}
    {T₁ T₂ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (h₁ : ProbeMoves (D := D) (PK := PK) C Z₁ σ₁ T₁)
    (mem₁ : ∀ X ∈ probeComm C, T₁ X ∈ probeComm C)
    (h₂ : ProbeMoves (D := D) (PK := PK) C Z₂ σ₂ T₂) :
    ProbeMoves (D := D) (PK := PK) C (.tensor Z₁ Z₂) (fun y => σ₁ y.1 * σ₂ y.2) (T₂ ∘ T₁) := by
  intro X hX y x'
  obtain ⟨y₁, y₂⟩ := y
  have inner : ∀ x'' : Fin n × Fin n,
      ∑ k : Fin n × Fin n, ∑ y₀ : cI D PK Z₁, cpair D PK Z₁ (y₁, x'') (k, y₀) * X k.1 k.2 * σ₁ y₀ =
        σ₁ y₁ * T₁ X x''.1 x''.2 := fun x'' => h₁ X hX y₁ x''
  calc ∑ k : Fin n × Fin n, ∑ y₀ : cI D PK (.tensor Z₁ Z₂),
        cpair D PK (.tensor Z₁ Z₂) ((y₁, y₂), x') (k, y₀) * X k.1 k.2 * (σ₁ y₀.1 * σ₂ y₀.2)
      = ∑ x'' : Fin n × Fin n, (∑ k : Fin n × Fin n, ∑ y₀ : cI D PK Z₁,
          cpair D PK Z₁ (y₁, x'') (k, y₀) * X k.1 k.2 * σ₁ y₀) *
          ∑ w₀ : cI D PK Z₂, cpair D PK Z₂ (y₂, x') (x'', w₀) * σ₂ w₀ := by
        rw [show (∑ k : Fin n × Fin n, ∑ y₀ : cI D PK (.tensor Z₁ Z₂),
            cpair D PK (.tensor Z₁ Z₂) ((y₁, y₂), x') (k, y₀) * X k.1 k.2 * (σ₁ y₀.1 * σ₂ y₀.2)) =
            ∑ k : Fin n × Fin n, ∑ y₀ : cI D PK Z₁, ∑ w₀ : cI D PK Z₂,
              cpair D PK (.tensor Z₁ Z₂) ((y₁, y₂), x') (k, (y₀, w₀)) * X k.1 k.2 *
                (σ₁ y₀ * σ₂ w₀) from
          Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _]
        have e : ∀ k (y₀ : cI D PK Z₁) (w₀ : cI D PK Z₂),
            cpair D PK (.tensor Z₁ Z₂) ((y₁, y₂), x') (k, (y₀, w₀)) * X k.1 k.2 * (σ₁ y₀ * σ₂ w₀) =
              ∑ x'' : Fin n × Fin n, cpair D PK Z₁ (y₁, x'') (k, y₀) * X k.1 k.2 * σ₁ y₀ *
                (cpair D PK Z₂ (y₂, x') (x'', w₀) * σ₂ w₀) := by
          intro k y₀ w₀
          rw [cpair_tensor, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x'' _ => by ring
        simp only [e, Finset.sum_mul, Finset.mul_sum]
        exact probe_sum4_perm _
    _ = σ₁ y₁ * ∑ k : Fin n × Fin n, ∑ w₀ : cI D PK Z₂,
          cpair D PK Z₂ (y₂, x') (k, w₀) * T₁ X k.1 k.2 * σ₂ w₀ := by
        simp only [inner, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w₀ _ => ?_
        ring
    _ = σ₁ y₁ * σ₂ y₂ * (T₂ ∘ T₁) X x'.1 x'.2 := by
        rw [h₂ (T₁ X) (mem₁ X hX) y₂ x', Function.comp_apply]
        ring

/-- **A block whose transport is the identity on the aggregate probe is passed by every projection
with columns in the probe** (Lemma 17.9). -/
theorem projPasses_of_moves_id {E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hE : ∀ q, pairColumn E q ∈ probeComm C) {Z : Word Unit} {σ : cI D PK Z → ℂ}
    {T : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hm : ProbeMoves (D := D) (PK := PK) C Z σ T) (hT : ∀ X ∈ probeComm C, T X = X) :
    ProjPasses D PK E (X := .empty) (Y := Z) (Matrix.of fun z (_ : cI D PK .empty) => σ z) := by
  intro y x' q x₀
  have hl := hm (pairColumn E q) (hE q) y x'
  rw [hT _ (hE q)] at hl
  have e0 : ∀ (x₁ : cI D PK .empty) (k : Fin n × Fin n),
      cpair D PK .empty (x₁, x') (k, x₀) = if x' = k then 1 else 0 :=
    fun x₁ k => crossing_right_empty_apply _ _ pair x₁ x' k x₀
  simp only [e0, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Fintype.sum_unique]
  simp only [pairColumn, Matrix.of_apply, Prod.mk.eta] at hl
  rw [← hl]

/-- **A core passed by a projection kills a state whose transport moves a column of the
projection** (Lemma 17.9): `(Z σ) · X = (Z σ) · T X`. -/
theorem core_state_eq_zero {E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ} {Z : Word Unit}
    {g : Matrix (cI D PK .empty) (cI D PK Z) ℂ} (hg : ProjPasses D PK E g)
    {σ : cI D PK Z → ℂ} {T : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hm : ProbeMoves (D := D) (PK := PK) C Z σ T) {q : Fin n × Fin n}
    (hq : pairColumn E q ∈ probeComm C) (hmove : T (pairColumn E q) ≠ pairColumn E q)
    (u : cI D PK .empty) :
    ∑ z, g u z * σ z = 0 := by
  have key : ∀ x' : Fin n × Fin n,
      (∑ z, g u z * σ z) * E x' q = (∑ z, g u z * σ z) * T (pairColumn E q) x'.1 x'.2 := by
    intro x'
    have h := fun z₀ => hg u x' q z₀
    have e0 : ∀ (y₀ : cI D PK .empty) (k : Fin n × Fin n),
        cpair D PK .empty (u, x') (k, y₀) = if x' = k then 1 else 0 :=
      fun y₀ k => crossing_right_empty_apply _ _ pair u x' k y₀
    simp only [e0, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Fintype.sum_unique] at h
    have hm' := fun x₁ => hm (pairColumn E q) hq x₁ x'
    simp only [pairColumn, Matrix.of_apply, Prod.mk.eta] at hm'
    calc (∑ z, g u z * σ z) * E x' q = ∑ z₀, σ z₀ * (E x' q * g default z₀) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z₀ _ => ?_
          rw [Subsingleton.elim u default]
          ring
      _ = ∑ z₀, σ z₀ * ∑ x₁, g default x₁ * ∑ k, cpair D PK Z (x₁, x') (k, z₀) * E k q := by
          refine Finset.sum_congr rfl fun z₀ _ => ?_
          rw [h z₀]
      _ = ∑ x₁, g default x₁ * ∑ k, ∑ z₀, cpair D PK Z (x₁, x') (k, z₀) * E k q * σ z₀ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z₀ _ => ?_
          ring
      _ = ∑ x₁, g default x₁ * (σ x₁ * T (pairColumn E q) x'.1 x'.2) := by
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [hm' x₁]
          rfl
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Subsingleton.elim u default]
          ring
  by_contra hne
  apply hmove
  ext i j
  have := key (i, j)
  exact (mul_left_cancel₀ hne this).symm




/-- The columns of the pinching are pinched matrix units. -/
theorem pinchColumn_eq (C : CodeAtoms (Fin n)) (q : Fin n × Fin n) :
    pairColumn (pinchChannel C) q =
      ∑ a, C.P a * Matrix.of (fun k l => if k = q.1 ∧ l = q.2 then (1 : ℂ) else 0) * C.P a := by
  ext i j
  simp only [pairColumn, pinchChannel, normalizedGramChannel, adjacentChoiOperator,
    Matrix.smul_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, pinchKraus,
    Nat.cast_one, inv_one, one_smul, smul_eq_mul, Matrix.sum_apply, one_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ite_mul, zero_mul, Finset.sum_ite_eq]
  rw [atom_conj]

/-- **The columns of the aggregate probe lie in it.** -/
theorem pinchColumn_mem (C : CodeAtoms (Fin n)) (q : Fin n × Fin n) : pairColumn (pinchChannel C) q ∈ probeComm C := by
  rw [pinchColumn_eq]
  exact pinch_mem_probeComm _

/-- **The columns of the code projection lie in the aggregate probe.** -/
theorem codeColumn_mem (C : CodeAtoms (Fin n)) (q : Fin n × Fin n) : pairColumn (codePK C) q ∈ probeComm C :=
  code_le_probeComm (codePK_column_mem C q)



/-- **An element of the aggregate probe is a combination of the columns of the pinching.** -/
theorem probeComm_eq_sum_columns {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ probeComm C) :
    X = ∑ q : Fin n × Fin n, X q.1 q.2 • ∑ a, C.P a *
      Matrix.of (fun k l => if k = q.1 ∧ l = q.2 then (1 : ℂ) else 0) * C.P a := by
  have hX' : X = ∑ q : Fin n × Fin n, X q.1 q.2 •
      Matrix.of (fun k l => if k = q.1 ∧ l = q.2 then (1 : ℂ) else 0) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Fintype.sum_prod_type, ite_and]
    simp [eq_comm]
  conv_lhs => rw [← pinch_fix hX]
  conv_lhs => rw [hX']
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  exact Finset.sum_comm

/-- A letter of a block: a state of a word moving the aggregate probe by a linear map that preserves
it. -/
structure ProbeLetter (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (C : CodeAtoms (Fin n)) where
  word : Word Unit
  state : cI D PK word → ℂ
  transport : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ
  moves : ProbeMoves (D := D) (PK := PK) C word state transport
  mem : ∀ X ∈ probeComm C, transport X ∈ probeComm C

/-- The word of a block of letters. -/
def probeBlockWord : List (ProbeLetter D PK C) → Word Unit
  | [] => .empty
  | l :: ls => .tensor l.word (probeBlockWord ls)

/-- The state of a block: the tensor product of the states of its letters. -/
def probeBlockState : (ls : List (ProbeLetter D PK C)) → cI D PK (probeBlockWord ls) → ℂ
  | [] => fun _ => 1
  | l :: ls => fun y => l.state y.1 * probeBlockState ls y.2

/-- The transport of a block: the pair passes the first letter first. -/
def probeBlockTransport : List (ProbeLetter D PK C) → Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ
  | [] => LinearMap.id
  | l :: ls => probeBlockTransport ls ∘ₗ l.transport

/-- **A block moves the aggregate probe by its transport.** -/
theorem probe_block_moves : ∀ ls : List (ProbeLetter D PK C),
    ProbeMoves (D := D) (PK := PK) C (probeBlockWord ls) (probeBlockState ls) (probeBlockTransport ls)
  | [] => by
    intro X _ y x'
    have e0 : ∀ (k : Fin n × Fin n) (y₀ : cI D PK .empty),
        cpair D PK .empty (y, x') (k, y₀) = if x' = k then 1 else 0 :=
      fun k y₀ => crossing_right_empty_apply _ _ pair y x' k y₀
    simp only [probeBlockWord, probeBlockState, probeBlockTransport, e0, ite_mul, one_mul, zero_mul, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fintype.sum_unique, LinearMap.id_apply]
    rw [Finset.sum_eq_single x']
    · have hc : (Finset.univ : Finset (cI D PK .empty)).card = 1 := rfl
      simp only [ite_true, Finset.sum_const, nsmul_eq_mul]
      convert one_mul (X x'.1 x'.2)
      exact_mod_cast hc
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  | l :: ls => by
    have h := ProbeMoves.tensor l.moves l.mem (probe_block_moves ls)
    exact h

/-- **(Lemma 17.9): a block of trivial total transport is natural** for the aggregate probe and for
the code. -/
theorem probeBlock_natural (ls : List (ProbeLetter D PK C))
    (htriv : ∀ X ∈ probeComm C, probeBlockTransport ls X = X) :
    ProjPasses D PK (pinchChannel C) (X := .empty) (Y := probeBlockWord ls)
        (Matrix.of fun z (_ : cI D PK .empty) => probeBlockState ls z) ∧
      ProjPasses D PK (codePK C) (X := .empty) (Y := probeBlockWord ls)
        (Matrix.of fun z (_ : cI D PK .empty) => probeBlockState ls z) :=
  ⟨projPasses_of_moves_id (fun q => pinchColumn_mem C q) (probe_block_moves ls) htriv,
    projPasses_of_moves_id (fun q => codeColumn_mem C q) (probe_block_moves ls) htriv⟩

end SymPlGH.Evaluation.Ordinary
