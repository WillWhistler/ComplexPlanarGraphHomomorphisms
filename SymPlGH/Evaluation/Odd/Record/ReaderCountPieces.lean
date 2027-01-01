module

public import SymPlGH.Evaluation.Odd.Record.BalancedReaderCounts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The counts of an action reader from its selected pieces (Lemma 15.17)

Lemma 15.17 (in the opening, `F(V^v ⊗ V)` is the sum over the middle positions `c` of the
`Y_(ij) = S_i^v ⊗_(R_c) S_j`, and the point of the opened `J` acts on `Y_(ij)` as the projection onto
`S_i^v ⊗_(L_i) φ S_j`), Lemma 15.17 (the multiplicities of the selected pieces).

An opened action reader `Θ = ∑_x R(h_x) ⊗ ρ_x` on `K ⊗ Y` has the left cut traces
`tr ((e_α ⊗ 1) Θ) = ∑_x tr (e_α R(h_x)) tr ρ_x`. Suppose an isometry `W` carries `K ⊗ Y` into a sum of blocks `Z_c`,
intertwining the left cut `e_α ⊗ 1` with a block-diagonal cut `ec_α`, and carries `Θ` to a block-diagonal `Θc`. Then
the cut traces of `Θ` are the sums over the blocks of the cut traces of the `Θc_c` (`sum_trace_actionReader_of_blocks`).
When every block is the balancing projection of a selected piece with the multiplicities of Lemma 15.17, its cut traces
are `d_B p_(c, α) d_α²` (`trace_piece_left`, `trace_piece_right`), so the counts of `Θ` are `d_B p_α d_α²` with
`p_α = ∑_c p_(c, α)` (`count_left_of_pieces`, `count_right_of_pieces`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section Transfer

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {o : Type} [Fintype o] [DecidableEq o] {Z : o → Type} [∀ c, Fintype (Z c)] [∀ c, DecidableEq (Z c)]

end Transfer

section Piece

variable {𝕜 : Type} [Field 𝕜] {α ℓ ℓ' κ X Y : Type} [Fintype α] [Fintype ℓ] [DecidableEq ℓ] [Fintype ℓ']
  [Fintype κ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The left cut trace of a selected piece** (Lemma 15.17): the balancing projection over the
coefficient algebra, `S_i^v` of multiplicity matrix `M_i` and `φ S_j` of multiplicity matrix `U M_j`, with the
multiplicities of the two rows, has `tr ((e_α ⊗ 1) Θ) = d_B p_α d_α²`. -/
theorem trace_piece_left (RX : κ → Matrix X X 𝕜) (LY : κ → Matrix Y Y 𝕜) (e : α → Matrix X X 𝕜) (d : α → 𝕜)
    (t t' : κ → ℓ → 𝕜) (hsep : ∀ β β', ∑ k, t k β * t' k β' = if β = β' then 1 else 0)
    (Mi : Matrix ℓ α 𝕜) (Mj : Matrix ℓ' α 𝕜) (U : Matrix ℓ ℓ' 𝕜) (di : ℓ → 𝕜) (dj : ℓ' → 𝕜) (p : α → 𝕜)
    {b ρ : 𝕜} (hρ : ρ ≠ 0) (hj : Mj *ᵥ d = (b / ρ) • dj) (hU : U *ᵥ dj = di) (hi : Miᵀ *ᵥ di = ρ • (p * d))
    (hX : ∀ a k, (e a * RX k).trace = d a * ∑ β, Mi β a * t k β)
    (hY : ∀ k, (LY k).trace = ∑ β, ((U * Mj) *ᵥ d) β * t' k β) (a : α) :
    ((e a ⊗ₖ (1 : Matrix Y Y 𝕜)) * ∑ k, RX k ⊗ₖ LY k).trace = b * p a * d a * d a := by
  rw [trace_balanced_left RX LY e t t' hsep Mi (U * Mj) d hX hY a, ← Matrix.mul_assoc,
    multiplicity_reader Mi Mj U d di dj p hρ hj hU hi, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- **The right cut trace of a selected piece** (Lemma 15.17): the mirror of `trace_piece_left`,
`tr (Θ (1 ⊗ e_α)) = d_B q_α d_α²`. -/
theorem trace_piece_right (RX : κ → Matrix X X 𝕜) (LY : κ → Matrix Y Y 𝕜) (e : α → Matrix Y Y 𝕜) (d : α → 𝕜)
    (t t' : κ → ℓ → 𝕜) (hsep : ∀ β β', ∑ k, t k β * t' k β' = if β = β' then 1 else 0)
    (Mi : Matrix ℓ α 𝕜) (Mj : Matrix ℓ' α 𝕜) (U : Matrix ℓ ℓ' 𝕜) (di : ℓ → 𝕜) (dj : ℓ' → 𝕜) (q : α → 𝕜)
    {b ρ : 𝕜} (hρ : ρ ≠ 0) (hi : Mi *ᵥ d = (b / ρ) • di) (hU : Uᵀ *ᵥ di = dj) (hj : Mjᵀ *ᵥ dj = ρ • (q * d))
    (hX : ∀ k, (RX k).trace = ∑ β, (Mi *ᵥ d) β * t k β)
    (hY : ∀ a k, (LY k * e a).trace = d a * ∑ β, (U * Mj) β a * t' k β) (a : α) :
    ((∑ k, RX k ⊗ₖ LY k) * ((1 : Matrix X X 𝕜) ⊗ₖ e a)).trace = b * q a * d a * d a := by
  rw [trace_balanced_right RX LY e t t' hsep Mi (U * Mj) d hX hY a, ← Matrix.mul_assoc,
    multiplicity_reader_transpose Mi Mj U d di dj q hρ hi hU hj, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

end Piece

section PieceData

variable {α : Type} [Fintype α]

/-- **A selected piece read on a block** (Lemma 15.17): coordinates `Z ≃ X × Y` of the block in which the
cuts are `e_α ⊗ 1` and the reader is the balancing projection `∑_k r(x_k) ⊗ l(y_k)` over the coefficient algebra, with
the multiplicities of the two rows of the piece and the left support `p`. -/
structure PieceLeftData (Z : Type) [Fintype Z] [DecidableEq Z] (b : ℂ) (d : α → ℂ) (ec : α → Matrix Z Z ℂ)
    (Θc : Matrix Z Z ℂ) (p : α → ℂ) where
  X : Type
  Y : Type
  ℓ : Type
  ℓ' : Type
  κ : Type
  [fX : Fintype X] [dX : DecidableEq X] [fY : Fintype Y] [dY : DecidableEq Y] [fℓ : Fintype ℓ]
  [dℓ : DecidableEq ℓ] [fℓ' : Fintype ℓ'] [fκ : Fintype κ]
  σ : Z ≃ X × Y
  RX : κ → Matrix X X ℂ
  LY : κ → Matrix Y Y ℂ
  e : α → Matrix X X ℂ
  he : ∀ a, ec a = (e a ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix σ σ
  hΘ : Θc = (∑ k, RX k ⊗ₖ LY k).submatrix σ σ
  t : κ → ℓ → ℂ
  t' : κ → ℓ → ℂ
  hsep : ∀ β β', ∑ k, t k β * t' k β' = if β = β' then 1 else 0
  Mi : Matrix ℓ α ℂ
  Mj : Matrix ℓ' α ℂ
  U : Matrix ℓ ℓ' ℂ
  di : ℓ → ℂ
  dj : ℓ' → ℂ
  ρ : ℂ
  hρ : ρ ≠ 0
  hj : Mj *ᵥ d = (b / ρ) • dj
  hU : U *ᵥ dj = di
  hi : Miᵀ *ᵥ di = ρ • (p * d)
  hX : ∀ a k, (e a * RX k).trace = d a * ∑ β, Mi β a * t k β
  hY : ∀ k, (LY k).trace = ∑ β, ((U * Mj) *ᵥ d) β * t' k β

attribute [instance] PieceLeftData.fX PieceLeftData.dX PieceLeftData.fY PieceLeftData.dY PieceLeftData.fℓ
  PieceLeftData.dℓ PieceLeftData.fℓ' PieceLeftData.fκ

/-- **The left cut traces of a selected piece read on a block**: `tr (ec_α Θc) = d_B p_α d_α²`. -/
theorem PieceLeftData.trace {Z : Type} [Fintype Z] [DecidableEq Z] {b : ℂ} {d : α → ℂ} {ec : α → Matrix Z Z ℂ}
    {Θc : Matrix Z Z ℂ} {p : α → ℂ} (P : PieceLeftData Z b d ec Θc p) (a : α) :
    (ec a * Θc).trace = b * p a * d a * d a := by
  rw [congrArg₂ (· * ·) (P.he a) P.hΘ, Matrix.submatrix_mul_equiv,
    show ∀ M : Matrix (P.X × P.Y) (P.X × P.Y) ℂ, (M.submatrix P.σ P.σ).trace = M.trace from
      fun M => Equiv.sum_comp P.σ (fun z => M z z)]
  exact trace_piece_left P.RX P.LY P.e d P.t P.t' P.hsep P.Mi P.Mj P.U P.di P.dj p P.hρ P.hj P.hU P.hi P.hX P.hY a

/-- **A selected piece read on a block, right cut** (Lemma 15.17): the mirror of `PieceLeftData`, the cuts
`1 ⊗ e_α` and the right support `q`. -/
structure PieceRightData (Z : Type) [Fintype Z] [DecidableEq Z] (b : ℂ) (d : α → ℂ) (ec : α → Matrix Z Z ℂ)
    (Θc : Matrix Z Z ℂ) (q : α → ℂ) where
  X : Type
  Y : Type
  ℓ : Type
  ℓ' : Type
  κ : Type
  [fX : Fintype X] [dX : DecidableEq X] [fY : Fintype Y] [dY : DecidableEq Y] [fℓ : Fintype ℓ]
  [dℓ : DecidableEq ℓ] [fℓ' : Fintype ℓ'] [fκ : Fintype κ]
  σ : Z ≃ X × Y
  RX : κ → Matrix X X ℂ
  LY : κ → Matrix Y Y ℂ
  e : α → Matrix Y Y ℂ
  he : ∀ a, ec a = ((1 : Matrix X X ℂ) ⊗ₖ e a).submatrix σ σ
  hΘ : Θc = (∑ k, RX k ⊗ₖ LY k).submatrix σ σ
  t : κ → ℓ → ℂ
  t' : κ → ℓ → ℂ
  hsep : ∀ β β', ∑ k, t k β * t' k β' = if β = β' then 1 else 0
  Mi : Matrix ℓ α ℂ
  Mj : Matrix ℓ' α ℂ
  U : Matrix ℓ ℓ' ℂ
  di : ℓ → ℂ
  dj : ℓ' → ℂ
  ρ : ℂ
  hρ : ρ ≠ 0
  hi : Mi *ᵥ d = (b / ρ) • di
  hU : Uᵀ *ᵥ di = dj
  hj : Mjᵀ *ᵥ dj = ρ • (q * d)
  hX : ∀ k, (RX k).trace = ∑ β, (Mi *ᵥ d) β * t k β
  hY : ∀ a k, (LY k * e a).trace = d a * ∑ β, (U * Mj) β a * t' k β

attribute [instance] PieceRightData.fX PieceRightData.dX PieceRightData.fY PieceRightData.dY PieceRightData.fℓ
  PieceRightData.dℓ PieceRightData.fℓ' PieceRightData.fκ

/-- **The right cut traces of a selected piece read on a block**: `tr (Θc ec_α) = d_B q_α d_α²`. -/
theorem PieceRightData.trace {Z : Type} [Fintype Z] [DecidableEq Z] {b : ℂ} {d : α → ℂ} {ec : α → Matrix Z Z ℂ}
    {Θc : Matrix Z Z ℂ} {q : α → ℂ} (P : PieceRightData Z b d ec Θc q) (a : α) :
    (Θc * ec a).trace = b * q a * d a * d a := by
  rw [congrArg₂ (· * ·) P.hΘ (P.he a), Matrix.submatrix_mul_equiv,
    show ∀ M : Matrix (P.X × P.Y) (P.X × P.Y) ℂ, (M.submatrix P.σ P.σ).trace = M.trace from
      fun M => Equiv.sum_comp P.σ (fun z => M z z)]
  exact trace_piece_right P.RX P.LY P.e d P.t P.t' P.hsep P.Mi P.Mj P.U P.di P.dj q P.hρ P.hi P.hU P.hj P.hX P.hY a

end PieceData

section Counts

variable {α X Y κ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype κ]
  {o : Type} [Fintype o] [DecidableEq o] {Z : o → Type} [∀ c, Fintype (Z c)] [∀ c, DecidableEq (Z c)]

end Counts

end SymPlGH.Evaluation.Odd.Record
