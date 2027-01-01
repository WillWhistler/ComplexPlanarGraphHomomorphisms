module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QFrameSplit
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPadding
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledFrames

@[expose] public section

attribute [local simp] Function.swap

/-!
# Labelled frames of the atoms of a type Q record on padded strands

See Lemma 17.27.

A coordinate of a letter of a type Q record is a pair of a strand coordinate of its matrix part (`s x` strands in
`Fin sd`) and a bit. The labelled frames below are stated for any injective embedding `emb` of these coordinates into
strand coordinates. One embedding writes the bit on every strand, `Fin (sd * 2)` per strand (`qBitEmb`, injective by
`qBitEmb_injective` when the letter has a strand); the reversal of the strands of a cup keeps the bit.

* `wordFrame_mulL`: the word frame of a product of letter frames is the product of the word frames.
* `krW_conjTranspose`, `QSplitΨ.adjoint`: the bit split of the adjoint family, with the conjugate transposed parts.
* `qAtomFramesL`: labelled frames with reflections of the padded atoms of type Q (the blocks extended by zero off the
  embedded coordinates, `padBlk`), with the frames of the embedding times the frames of type Q. Its relations (E) are
  the relations of the matrix parts (`hM₀`, `hM₀R`) with the bit parts of the fibre (`hB`), through `qAtom_frame` and
  `padBlk_frame`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand
open Matrix
open scoped Matrix Kronecker BigOperators

/-! ## Products of frames -/

section FrameMul

variable {n : ℕ} {Λ : Type} {K : Type} [CommRing K] {d₁ d₂ d₃ : Fin n → ℕ}

/-- **The word frame of a product of letter frames** is the product of the word frames. -/
theorem wordFrame_mulL (E : ∀ x (_ _ : Λ), Matrix (Fin (d₁ x)) (Fin (d₂ x)) K)
    (F : ∀ x (_ _ : Λ), Matrix (Fin (d₂ x)) (Fin (d₃ x)) K) :
    ∀ (w : List (Fin n)) (p : Path Λ w),
      wordFrame (fun x l m => E x l m * F x l m) w p = wordFrame E w p * wordFrame F w p
  | [], _ => by simp [wordFrame]
  | x :: w, p => by
    ext ⟨j, j'⟩ ⟨i, i'⟩
    have ih := congrFun (congrFun (wordFrame_mulL E F w (fun t => p t.succ)) j') i'
    rw [Matrix.mul_apply] at ih
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    show (E x (p 0) (p (Fin.succ 0)) * F x (p 0) (p (Fin.succ 0))) j i *
        wordFrame (fun x l m => E x l m * F x l m) w (fun t => p t.succ) j' i' =
      ∑ k, ∑ k', E x (p 0) (p (Fin.succ 0)) j k * wordFrame E w (fun t => p t.succ) j' k' *
        (F x (p 0) (p (Fin.succ 0)) k i * wordFrame F w (fun t => p t.succ) k' i')
    rw [ih, Matrix.mul_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    ring

end FrameMul

/-! ## Conjugate transposes of Kronecker products -/

section Adjoint

variable {n : ℕ} {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))

/-- The adjoint of a split Kronecker product is the split product of the adjoints. -/
theorem krW_conjTranspose {u v : List (Fin n)} (A : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) ℂ)
    (B : Matrix (WordIdx μ v) (WordIdx μ u) ℂ) : (krW sp A B)ᴴ = krW sp Aᴴ Bᴴ := by
  ext i j
  simp only [conjTranspose_apply, krW_apply, star_mul']

end Adjoint

namespace LabelProp

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {A : Type} {inp out : A → List (Fin n)}
  {Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ}
  {C : QCoords Φ σ}

/-- **The bit split of the adjoint family**, with the conjugate transposed matrix and bit parts. -/
def QSplitΨ.adjoint (S : QSplitΨ Φ σ Ψ C) :
    QSplitΨ Φ σ (inp := out) (out := inp) (fun k a c => (Ψ k a c)ᴴ) C where
  M₀ k a c τ := (S.M₀ k a c τ)ᴴ
  Bt k a c τ := (S.Bt k a c τ)ᴴ
  hpair k a c := by
    have h := congrArg Matrix.conjTranspose (S.hpair k a c)
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sum, krW_conjTranspose] at h
    rw [← h, Matrix.mul_assoc]

/-- The restricted matrix part of the adjoint family at the interchanged paths is the conjugate transpose. -/
theorem QSplitΨ.adjoint_blk₀ (S : QSplitΨ Φ σ Ψ C) (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k))
    (h : EndsAgree p q) (τ : Fin 2) : S.adjoint.blk₀ k q p τ = (S.blk₀ k p q τ)ᴴ := by
  classical
  ext j i
  simp only [QSplitΨ.blk₀, QSplitΨ.adjoint, conjTranspose_apply, h.1, h.2]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · simp

end LabelProp

/-! ## The bit on every strand -/

section BitStrands

variable {sd : ℕ} {s μ : ℕ}

/-- **The strands of a coordinate of type Q**: every strand of the matrix part paired with the bit, in `Fin (sd * 2)`.
-/
def qBitEmb (hμ : μ ≤ 2) (vb : Fin (sd ^ s) × Fin μ) : Fin ((sd * 2) ^ s) :=
  finFunctionFinEquiv fun j => finProdFinEquiv (finFunctionFinEquiv.symm vb.1 j,
    (⟨vb.2.val, by have := vb.2.isLt; omega⟩ : Fin 2))

/-- The bit embedding is injective. -/
theorem qBitEmb_injective (hs : 0 < s) (hμ : μ ≤ 2) : Function.Injective (qBitEmb (sd := sd) (s := s) hμ) := by
  intro ⟨v, b⟩ ⟨v', b'⟩ h
  have h' := finFunctionFinEquiv.injective h
  refine Prod.ext ?_ ?_
  · apply finFunctionFinEquiv.symm.injective
    funext j
    have hj := finProdFinEquiv.injective (congrFun h' j)
    simp only [Prod.mk.injEq] at hj
    exact hj.1
  · have hj := finProdFinEquiv.injective (congrFun h' ⟨0, hs⟩)
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hj
    exact Fin.ext hj.2

end BitStrands

/-! ## Labelled frames of the padded atoms of type Q -/

section Frames

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} (C : CodeFibre Φ Dp)
  {n : ℕ} {σ' : Fin n → ι}
  {d : ℕ} [NeZero d] (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  (σ : P.K →+* P.K) (hκσ : ∀ x, κ (σ x) = star (κ x))
  {sd : ℕ} {s : Fin n → ℕ} (Cq : QCoords Φ (someL σ'))
  {dQ : Fin n → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (Cq.μx x))
  {sd' : ℕ} {s' : Fin n → ℕ} (emb : ∀ x, Fin (dQ x) → Fin (strandDim (d := sd') s' x))
  (hemb : ∀ x, Function.Injective (emb x))

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- Padding blocks commutes with mapping entries. -/
theorem padBlk_map {A : Type} {inp out : A → List (Fin n)} {dA dB : Fin n → ℕ} (emb : ∀ x, Fin (dA x) → Fin (dB x))
    {K K' : Type} [CommRing K] [CommRing K'] (φ : K →+* K')
    (blk : ∀ a, Path J₀ (inp a) → Path J₀ (out a) → Matrix (WordIdx dA (out a)) (WordIdx dA (inp a)) K)
    (a : A) (p : Path J₀ (inp a)) (q : Path J₀ (out a)) :
    (padBlk emb blk a p q).map φ = padBlk emb (fun a p q => (blk a p q).map φ) a p q := by
  ext j i
  simp only [padBlk, Matrix.map_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j₀ _ => Finset.sum_congr rfl fun i₀ _ => ?_
  split_ifs <;> simp

/-- Padding blocks commutes with adjoints. -/
theorem padBlk_conjTranspose {A : Type} {inp out : A → List (Fin n)} {dA dB : Fin n → ℕ}
    (emb : ∀ x, Fin (dA x) → Fin (dB x))
    (blk : ∀ a, Path J₀ (inp a) → Path J₀ (out a) → Matrix (WordIdx dA (out a)) (WordIdx dA (inp a)) ℂ)
    (a : A) (p : Path J₀ (inp a)) (q : Path J₀ (out a)) :
    (padBlk emb blk a p q)ᴴ = padBlk (inp := out) (out := inp) emb (fun a q p => (blk a p q)ᴴ) a q p := by
  ext j i
  simp only [padBlk, conjTranspose_apply, star_sum, star_mul', Finset.sum_comm (γ := WordIdx dA (inp a))]
  refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun j₀ _ => ?_
  split_ifs <;> simp

/-- The split Kronecker product commutes with mapping entries. -/
theorem krW_map {u v : List (Fin n)} {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))
    {K K' : Type} [CommRing K] [CommRing K'] (φ : K →+* K') (A : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) K)
    (B : Matrix (WordIdx μ v) (WordIdx μ u) K) : (krW sp A B).map φ = krW sp (A.map φ) (B.map φ) := by
  ext i j
  simp [krW_apply]

/-- Mapping entries commutes with a sum over `Fin 2`. -/
theorem map_sum_fin2 {ι₁ ι₂ : Type} {K K' : Type} [CommRing K] [CommRing K'] (φ : K →+* K')
    (M : Fin 2 → Matrix ι₁ ι₂ K) : (∑ τ, M τ).map φ = ∑ τ, (M τ).map φ := by
  ext i j
  simp [Matrix.sum_apply]

end Frames

end SymPlGH.Evaluation.Ordinary.TypedRecord
