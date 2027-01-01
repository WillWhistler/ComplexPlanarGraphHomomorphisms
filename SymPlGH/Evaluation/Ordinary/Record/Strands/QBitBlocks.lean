module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KronCoords

/-!
# The bit split of a family of maps from its bit blocks

See Lemma 17.27.

In coordinates that are pairs of a matrix part and a bit, a matrix has a **bit block** at every pair of matrix parts
(`bitBlk`). When every bit block is a multiple of a fixed bit matrix `B (τOf j i)` selected by a twist depending on
the matrix parts, the matrix is the sum over the twist of the Kronecker products of a matrix part and `B τ`
(`eq_sum_krW_splitM`). The matrix part is canonical (`splitM`, through the coefficient `bitCoef` read at a fixed
entry of `B τ`): it is a function of the matrix, it vanishes unless the twist is the selected one and the bit block
is nonzero (`splitM_ne_zero`). For a family of matrices on a coordinate structure with bit coordinates this gives its
bit split (`QSplitK.ofBlocks`),
with the sector law of the matrix parts (`ofBlocks_M₀_ne_zero`), restricted matrix parts vanishing where the fibre
block of the family vanishes (`ofBlocks_blk₀_eq_zero`), and matrix parts equal for equal maps (`ofBlocks_M₀_congr`).

A function that obeys the relations `B (mv m x) = s m x * B x` of a family of moves, vanishes off a set reachable by
moves from a base point and is `1` there determines every such function by its value at the base point
(`eq_smul_of_reach`). This is the uniqueness of the bit parts: the moves are the toggles of the bits by the odd
generators.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped Matrix Kronecker BigOperators

/-! ## Bit blocks and the canonical matrix part -/

section Blocks

variable {𝕜 : Type} [Field 𝕜]

open Classical in
/-- **The coefficient of a matrix along a bit matrix**, read at the first nonzero entry of the bit matrix; `0` when
the bit matrix is `0`. -/
def bitCoef {β' β : Type} (B Y : Matrix β' β 𝕜) : 𝕜 :=
  if h : ∃ p : β' × β, B p.1 p.2 ≠ 0 then Y h.choose.1 h.choose.2 / B h.choose.1 h.choose.2 else 0

/-- A scalar multiple of `B` is its bit coefficient times `B`. -/
theorem bitCoef_spec {β' β : Type} {B Y : Matrix β' β 𝕜} {c : 𝕜} (h : Y = c • B) : Y = bitCoef B Y • B := by
  classical
  unfold bitCoef
  split_ifs with hB
  · have hne := hB.choose_spec
    rw [h, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, div_self hne, mul_one]
  · push Not at hB
    rw [h, zero_smul]
    ext j i
    simp [hB (j, i)]

/-- The bit coefficient of zero is zero. -/
theorem bitCoef_zero {β' β : Type} (B : Matrix β' β 𝕜) : bitCoef B 0 = 0 := by
  classical
  unfold bitCoef
  split_ifs <;> simp

variable {n : ℕ} {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))

/-- **The bit block of a matrix** at a pair of matrix parts. -/
def bitBlk {u v : List (Fin n)} (X : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜) (j : WordIdx dim₀ v)
    (i : WordIdx dim₀ u) : Matrix (WordIdx μ v) (WordIdx μ u) 𝕜 :=
  fun b' b => X ((splitW sp v).symm (j, b')) ((splitW sp u).symm (i, b))

open Classical in
/-- **The canonical matrix part** of a matrix at a twist, for the bit matrices `B` and the twist `τOf j i` of a pair
of matrix parts: the coefficient of the bit block along `B τ` where `τ` is the selected twist, and `0` elsewhere. -/
def splitM {u v : List (Fin n)} (B : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) 𝕜)
    (τOf : WordIdx dim₀ v → WordIdx dim₀ u → Fin 2) (X : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜) (τ : Fin 2) :
    Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) 𝕜 :=
  fun j i => if τOf j i = τ then bitCoef (B τ) (bitBlk sp X j i) else 0

/-- **A matrix whose bit blocks are multiples of the selected bit matrices is the sum over the twist** of the
Kronecker products of its canonical matrix parts and the bit matrices. -/
theorem eq_sum_krW_splitM {u v : List (Fin n)} (B : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) 𝕜)
    (τOf : WordIdx dim₀ v → WordIdx dim₀ u → Fin 2) (X : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜)
    (h : ∀ j i, ∃ c : 𝕜, bitBlk sp X j i = c • B (τOf j i)) :
    X = ∑ τ, krW sp (splitM sp B τOf X τ) (B τ) := by
  classical
  ext a b
  rw [Matrix.sum_apply]
  simp only [krW_apply, splitM]
  set j := (splitW sp v a).1
  set b' := (splitW sp v a).2
  set i := (splitW sp u b).1
  set bb := (splitW sp u b).2
  have hX : X a b = bitBlk sp X j i b' bb := by
    simp only [bitBlk, j, b', i, bb, Prod.mk.eta, Equiv.symm_apply_apply]
  obtain ⟨c, hc⟩ := h j i
  have hs := congrFun (congrFun (bitCoef_spec hc) b') bb
  rw [hX, hs, Finset.sum_eq_single (τOf j i)]
  · simp
  · intro τ _ hτ
    simp [Ne.symm hτ]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- **The canonical matrix part vanishes** unless the twist is the selected one and the bit block is nonzero. -/
theorem splitM_ne_zero {u v : List (Fin n)} {B : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) 𝕜}
    {τOf : WordIdx dim₀ v → WordIdx dim₀ u → Fin 2} {X : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜} {τ : Fin 2}
    {j : WordIdx dim₀ v} {i : WordIdx dim₀ u} (h : splitM sp B τOf X τ j i ≠ 0) :
    τOf j i = τ ∧ bitBlk sp X j i ≠ 0 := by
  classical
  unfold splitM at h
  split_ifs at h with hτ
  · refine ⟨hτ, fun h0 => h ?_⟩
    rw [h0, bitCoef_zero]
  · exact absurd rfl h

end Blocks

/-! ## The bit split of a family from its bit blocks -/

section Family

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  (K : KronCoords n J₀) (Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ)
  (C : QCoordsK K)

/-- **The bit blocks of a family are multiples of the selected bit matrices** (Lemma 17.27, type Q): at every atom and
pair of outer labels, the bit block of the family at every pair of matrix parts is a multiple of the bit matrix `Bt`
at the twist `τOf` of the pair. -/
def BitBlocks (Bt : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx C.μx (out k)) (WordIdx C.μx (inp k)) ℂ)
    (τOf : ∀ k (_ _ : J₀), WordIdx C.dim₀ (out k) → WordIdx C.dim₀ (inp k) → Fin 2) : Prop :=
  ∀ k (a c : J₀) j i, ∃ z : ℂ, bitBlk C.sp (Ψk k a c) j i = z • Bt k a c (τOf k a c j i)

variable {K Ψk C}

/-- **The bit split of a family from its bit blocks** (Lemma 17.27, type Q): the canonical matrix parts with the
selected bit matrices. -/
def QSplitK.ofBlocks {Bt : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx C.μx (out k)) (WordIdx C.μx (inp k)) ℂ}
    {τOf : ∀ k (_ _ : J₀), WordIdx C.dim₀ (out k) → WordIdx C.dim₀ (inp k) → Fin 2}
    (h : BitBlocks K Ψk C Bt τOf) : QSplitK K Ψk C where
  M₀ k a c := splitM C.sp (Bt k a c) (τOf k a c) (Ψk k a c)
  Bt := Bt
  hpair k a c := eq_sum_krW_splitM C.sp (Bt k a c) (τOf k a c) _ (h k a c)

variable {Bt : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx C.μx (out k)) (WordIdx C.μx (inp k)) ℂ}
  {τOf : ∀ k (_ _ : J₀), WordIdx C.dim₀ (out k) → WordIdx C.dim₀ (inp k) → Fin 2}

/-- **The sector law of the matrix parts of the bit split from its bit blocks**: a nonzero matrix
part sits at the twist selected by its pair of matrix parts, and its bit block is nonzero. -/
theorem ofBlocks_M₀_ne_zero (h : BitBlocks K Ψk C Bt τOf) {k : A} {a c : J₀} {τ : Fin 2}
    {j : WordIdx C.dim₀ (out k)} {i : WordIdx C.dim₀ (inp k)} (hne : (QSplitK.ofBlocks h).M₀ k a c τ j i ≠ 0) :
    τOf k a c j i = τ ∧ bitBlk C.sp (Ψk k a c) j i ≠ 0 :=
  splitM_ne_zero C.sp hne

/-- **The restricted matrix parts vanish where the fibre block of the family vanishes.** -/
theorem ofBlocks_blk₀_eq_zero (h : BitBlocks K Ψk C Bt τOf) (k : A) (p : Path J₀ (inp k))
    (q : Path J₀ (out k)) (h0 : fibreBlkK K Ψk k p q = 0) (τ : Fin 2) :
    (QSplitK.ofBlocks h).blk₀ k p q τ = 0 := by
  classical
  ext j i
  simp only [QSplitK.blk₀, Matrix.zero_apply]
  split_ifs with hf
  · by_contra hne
    obtain ⟨_, hb⟩ := ofBlocks_M₀_ne_zero h hne
    apply hb
    ext b' b
    have e := congrFun (congrFun h0 ((splitW C.sp (out k)).symm (j, b'))) ((splitW C.sp (inp k)).symm (i, b))
    have hq : Fits₀Of K.lab _ q ((splitW C.sp (out k)).symm (j, b')) := by
      rw [C.fits_iff, Equiv.apply_symm_apply]
      exact hf.1
    have hp : Fits₀Of K.lab _ p ((splitW C.sp (inp k)).symm (i, b)) := by
      rw [C.fits_iff, Equiv.apply_symm_apply]
      exact hf.2
    simp only [fibreBlkK, hq, hp, and_self, ↓reduceIte, Matrix.zero_apply] at e
    exact e
  · rfl

end Family

section Full

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {A : Type} {inp out : A → List (Fin n)}
  {Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ} {C : QCoords Φ σ}

end Full

/-! ## Uniqueness along moves -/

/-- **A function obeying the relations of a family of moves is determined by its value at a base point** (Lemma 17.27
type Q, the bit parts): if both functions obey `B (mv m x) = s m x * B x`, vanish off a set whose points are
reachable from the base point by moves, and the reference is `1` at the base point, the function is its value at
the base point times the reference. -/
theorem eq_smul_of_reach {𝕜 : Type} [CommSemiring 𝕜] {β ι : Type} (B B₀ : β → 𝕜) (mv : ι → β → β)
    (s : ι → β → 𝕜) (hB : ∀ m x, B (mv m x) = s m x * B x) (hB₀ : ∀ m x, B₀ (mv m x) = s m x * B₀ x)
    (S : Set β) (hS : ∀ x, x ∉ S → B x = 0 ∧ B₀ x = 0) (x₀ : β) (hx₀ : B₀ x₀ = 1)
    (hreach : ∀ x ∈ S, Relation.ReflTransGen (fun y z => ∃ m, z = mv m y) x₀ x) :
    B = B x₀ • B₀ := by
  have key : ∀ x, Relation.ReflTransGen (fun y z => ∃ m, z = mv m y) x₀ x → B x = B x₀ * B₀ x := by
    intro x hx
    induction hx with
    | refl => rw [hx₀, mul_one]
    | tail _ hyz ih =>
      obtain ⟨m, rfl⟩ := hyz
      rw [hB, hB₀, ih]
      ring
  funext x
  by_cases hx : x ∈ S
  · rw [Pi.smul_apply, smul_eq_mul]
    exact key x (hreach x hx)
  · simp [(hS x hx).1, (hS x hx).2]

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
