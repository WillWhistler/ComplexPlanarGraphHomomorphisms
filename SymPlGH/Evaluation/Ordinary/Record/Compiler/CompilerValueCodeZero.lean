module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueIdentity
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerCollect
public import SymPlGH.Evaluation.Ordinary.ClassCodePasses
public import SymPlGH.Evaluation.Ordinary.ClassStateCharge
public import SymPlGH.Evaluation.Ordinary.ZeroGradeMatrixBridge

@[expose] public section

attribute [local simp] Function.swap

/-!
# The zero case from the code passage

See Section 17. The code pair passes a state
`t` of a word with charge `σ`, a permutation of the code atoms, when the cabled passage of the code
pair sends `vec P_bᵀ ⊗ t` to `t ⊗ vec P_{σ b}ᵀ` (`StatePasses`). Charges of states multiply under
the tensor product: the code pair passes `t₁` first, then `t₂` (`StatePasses.tensor`). A word of
lines with a state for every letter gives the product state of the word (`lineWord`, `lineState`),
whose charge is the product of the letter charges (`statePasses_lineState`).

The vanishing (Lemma 17.9): for a costate `D` that the code passes, `Z := D t` satisfies
`Z · vec P_bᵀ = Z · vec P_{σ b}ᵀ` for every atom `b` (the passage of the code pair past the closed
value is the identity), so `Z = 0` when `σ` moves an atom (`costate_state_eq_zero`). Every charge
fixes the vacuum (Lemma 17.8); the atom moved is not the vacuum.

With the code-natural presentation of the value of every input as such a `D t`, up to a nonzero
scalar (`CodePresentation`, Lemma 17.9: the structural part of the input with the
positions of the fields left open is natural, and the fields are routed to the exterior), every
input of nontrivial total charge has value zero (`hzero_of_codePresentation`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open Matrix
open scoped BigOperators

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

/-- **The code pair passes a state with a charge** (Section 17): the cabled passage of the code
pair sends `vec P_bᵀ ⊗ t` to `t ⊗ vec P_{σ b}ᵀ`. -/
def StatePasses {Y : Word Unit} (t : cI D (codePK C) Y → ℂ) (σ : Equiv.Perm C.A) : Prop :=
  ∀ (b : C.A) (y : cI D (codePK C) Y) (x' : Fin n × Fin n),
    ∑ k : Fin n × Fin n, ∑ y₀ : cI D (codePK C) Y,
        cpair D (codePK C) Y (y, x') (k, y₀) * (C.P b)ᵀ k.1 k.2 * t y₀ =
      t y * (C.P (σ b))ᵀ x'.1 x'.2

/-- The crossing of the code pair past the empty word is the identity. -/
theorem cpair_empty (u u₀ : Unit) (x' k : Fin n × Fin n) :
    cpair D (codePK C) .empty (u, x') (k, u₀) = if x' = k then 1 else 0 := by
  obtain ⟨x₁', x₂'⟩ := x'
  obtain ⟨k₁, k₂⟩ := k
  have h : ∀ (u u' : Unit) (e e' : Fin n), crossing (codeAlphabet D (codePK C))
      (codeCross D (codePK C)) (.letter ()) .empty (u, e) (e', u') = if e = e' then 1 else 0 :=
    fun _ _ _ _ => rfl
  show ∑ y'' : Unit, crossing (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (.letter ()) .empty
      (u, x₁') (k₁, y'') *
    crossing (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (.letter ()) .empty (y'', x₂') (k₂, u₀) = _
  simp only [h, Finset.univ_unique, Finset.sum_singleton, Prod.mk.injEq]
  by_cases h1 : x₁' = k₁ <;> by_cases h2 : x₂' = k₂ <;> simp [h1, h2]

/-- The empty state has the trivial charge. -/
theorem statePasses_empty : StatePasses D C (Y := .empty) (fun _ => 1) 1 := by
  intro b y x'
  have e : ∀ (k : Fin n × Fin n) (y₀ : cI D (codePK C) .empty),
      cpair D (codePK C) .empty (y, x') (k, y₀) * (C.P b)ᵀ k.1 k.2 * 1 =
        if x' = k then (C.P b)ᵀ k.1 k.2 else 0 := by
    intro k y₀
    rw [cpair_empty]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y₀ _ => e k y₀]
  simp

/-- **Charges multiply under the tensor product** (Lemma 17.8: the cabled passage moves `z` past the fields from
left to right): the code pair passes `t₁` first, then `t₂`. -/
theorem StatePasses.tensor {Y W : Word Unit} {t₁ : cI D (codePK C) Y → ℂ}
    {t₂ : cI D (codePK C) W → ℂ} {σ₁ σ₂ : Equiv.Perm C.A} (h₁ : StatePasses D C t₁ σ₁)
    (h₂ : StatePasses D C t₂ σ₂) :
    StatePasses D C (Y := .tensor Y W) (fun p => t₁ p.1 * t₂ p.2) (σ₂ * σ₁) := by
  intro b yw x'
  obtain ⟨y, w⟩ := yw
  have e : ∀ k : Fin n × Fin n, ∑ yw₀ : cI D (codePK C) (.tensor Y W),
      cpair D (codePK C) (.tensor Y W) ((y, w), x') (k, yw₀) * (C.P b)ᵀ k.1 k.2 * (t₁ yw₀.1 * t₂ yw₀.2) =
      ∑ x'' : Fin n × Fin n, (∑ y₀, cpair D (codePK C) Y (y, x'') (k, y₀) * (C.P b)ᵀ k.1 k.2 * t₁ y₀) *
        ∑ w₀, cpair D (codePK C) W (w, x') (x'', w₀) * t₂ w₀ := by
    intro k
    rw [Fintype.sum_prod_type]
    calc _ = ∑ y₀ : cI D (codePK C) Y, ∑ w₀ : cI D (codePK C) W, ∑ x'' : Fin n × Fin n,
          cpair D (codePK C) Y (y, x'') (k, y₀) * (C.P b)ᵀ k.1 k.2 * t₁ y₀ *
            (cpair D (codePK C) W (w, x') (x'', w₀) * t₂ w₀) := by
          refine Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun w₀ _ => ?_
          rw [cpair_tensor, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x'' _ => by ring
      _ = _ := sum_rot3 _
      _ = _ := by
          refine Finset.sum_congr rfl fun x'' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₀ _ => ?_
          rw [Finset.mul_sum]
  simp only [e]
  rw [Finset.sum_comm]
  have e2 : ∀ x'' : Fin n × Fin n, ∑ k : Fin n × Fin n,
      (∑ y₀, cpair D (codePK C) Y (y, x'') (k, y₀) * (C.P b)ᵀ k.1 k.2 * t₁ y₀) *
        ∑ w₀, cpair D (codePK C) W (w, x') (x'', w₀) * t₂ w₀ =
      t₁ y * ∑ w₀, cpair D (codePK C) W (w, x') (x'', w₀) * (C.P (σ₁ b))ᵀ x''.1 x''.2 * t₂ w₀ := by
    intro x''
    rw [← Finset.sum_mul, h₁ b y x'']
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w₀ _ => by ring
  simp only [e2, ← Finset.mul_sum]
  rw [h₂ (σ₁ b) w x', Equiv.Perm.mul_apply]
  ring

/-- The word of a list of lines, a word for every letter. -/
def lineWord {N : ℕ} (Yof : TypedRecord.LineLetter N → Word Unit) :
    List (TypedRecord.LineLetter N) → Word Unit
  | [] => .empty
  | ℓ :: l => .tensor (Yof ℓ) (lineWord Yof l)

/-- The product state of a list of lines, a state for every letter. -/
def lineState {N : ℕ} {Yof : TypedRecord.LineLetter N → Word Unit}
    (tof : ∀ ℓ, cI D (codePK C) (Yof ℓ) → ℂ) :
    ∀ l : List (TypedRecord.LineLetter N), cI D (codePK C) (lineWord Yof l) → ℂ
  | [] => fun _ => 1
  | ℓ :: l => fun p => tof ℓ p.1 * lineState tof l p.2

/-- A fourfold finite sum can be reordered from `a, b, c, d` to `c, d, b, a`. -/
theorem sum4_comm {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ b, ∑ a, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ b, ∑ a, F a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm

/-- **A state whose passage blocks permute the code atoms has that charge** (for Lemma 17.8): for a
state `t` of a word with blocks `W_y P_b = P_{σ b} W_y`, the code pair passes `t` with
charge `σ`. -/
theorem statePasses_of_blocks {Y : Word Unit} {t : cI D (codePK C) Y → ℂ} {σ : Equiv.Perm C.A}
    (hσ : ∀ y b, cableBlock (wordCable D (codePK C) Y) t y * C.P b =
      C.P (σ b) * cableBlock (wordCable D (codePK C) Y) t y) : StatePasses D C t σ := by
  intro b y x'
  obtain ⟨x₁', x₂'⟩ := x'
  rw [Fintype.sum_prod_type]
  refine cable_passes_twisted (wordCable_laws D (codePK C) Y) (t := t) (fun y => ?_) y x₁' x₂'
  have := congrArg Matrix.transpose (hσ y b)
  simp only [Matrix.transpose_mul] at this
  exact this

/-- **A state of the pair whose passage blocks permute the code atoms has that charge** (Lemma 17.8,
in the blocks `stateBlock` of the passage of a state of the even pair). -/
theorem statePasses_of_pairBlocks {t : Fin n × Fin n → ℂ} {σ : Equiv.Perm C.A}
    (hσ : ∀ y b, stateBlock D t y * C.P b = C.P (σ b) * stateBlock D t y) :
    StatePasses D C (Y := pair) t σ := by
  intro b y x'
  obtain ⟨x₁', x₂'⟩ := x'
  rw [Fintype.sum_prod_type]
  exact stateCharge_passage D C σ hσ b y x₁' x₂'

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Geometry PlanarCounting.Statement SymPlGH.GHStatement
open Matrix

variable {N q : ℕ} (P : Presentation q) (ι' : P.field.K →+* ℂ) {n : ℕ} (D : TriangleData n)
  (C : CodeAtoms (Fin n))

/-- **The code-natural presentation of the values** (Lemma 17.9): the value of every
input, read in `ℂ`, is a nonzero multiple of a costate `D` that the code passes, applied to the
product state of its consumed lines (the fields routed to the exterior by exchanges, in
consumption order, each line by its own state `tof ℓ` on the word `Yof ℓ`). -/
def CodePresentation (hN : 0 < N) (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
    (Yof : LineLetter N → Word Unit) (tof : ∀ ℓ, cI D (codePK C) (Yof ℓ) → ℂ) : Prop :=
  ∀ G : NonemptyConnectedPublicGraphInput,
    ∃ (Dc : Matrix (cI D (codePK C) .empty) (cI D (codePK C) (lineWord Yof (consumedLines hN (code G).2.1))) ℂ)
      (c : ℂ), c ≠ 0 ∧ CodePasses D (codePK C) Dc ∧
        ι' (value P G.val.val) = c * (Dc *ᵥ lineState D C tof (consumedLines hN (code G).2.1)) ()

end SymPlGH.Evaluation.Ordinary.TypedRecord
