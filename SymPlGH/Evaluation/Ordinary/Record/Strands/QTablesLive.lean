module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTupleFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KronCoords
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QAtomFrames

/-!
# Tables of the matrix and bit parts of type Q on a coordinate structure

See Lemma 17.27.

The tables of the matrix parts of the atoms (`qM₀TableK`, the restricted matrix parts read in the frames of the matrix
parts) and of their bit parts (`qBitTableK`) for a bit split on any coordinate structure (`QSplitK`), in particular on
the live coordinates; with their relations to the frames (`qM₀TableK_rel`, `qM₀TableK_relR`, `qBitTableK_map`). On the
coordinate structure of a labelled fibre they are the tables of its bit split (`qM₀TableK_toK`, `qBitTableK_toK`).
The coordinates of type Q with the bit on every strand, for any numbers of bits (`qBitEmbK`), embed injectively
(`qBitEmbK_injective`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand
open Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Matrix Kronecker BigOperators

section QTablesK

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {Kc : KronCoords n J₀}
  {A : Type} {inp out : A → List (Fin n)}
  {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx Kc.dim (out k)) (WordIdx Kc.dim (inp k)) ℂ}
  {C : QCoordsK Kc} {sd : ℕ} {s : Fin n → ℕ}

/-- **The restricted matrix part of an atom read in the frames of the matrix parts.** -/
def qConjBlkK (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ s x)) (Fin (C.dim₀ x)) ℂ) (S : QSplitK Kc Ψk C) (k : A)
    (p : Path J₀ (inp k)) (q : Path J₀ (out k)) (τ : Fin 2) :
    Matrix (WordIdx (fun x => sd ^ s x) (out k)) (WordIdx (fun x => sd ^ s x) (inp k)) ℂ :=
  wordFrame W₀ (out k) q * S.blk₀ k p q τ * (wordFrame W₀ (inp k) p)ᴴ

/-- A nonzero matrix part comes from a nonzero bit pattern. -/
theorem blk₀_ne_zeroK (S : QSplitK Kc Ψk C) {k : A} {p : Path J₀ (inp k)} {q : Path J₀ (out k)} {τ : Fin 2}
    {j : WordIdx C.dim₀ (out k)} {i : WordIdx C.dim₀ (inp k)} (h : S.blk₀ k p q τ j i ≠ 0) :
    Fits₀Of C.lab₀ (out k) q j ∧ Fits₀Of C.lab₀ (inp k) p i := by
  classical
  unfold QSplitK.blk₀ at h
  split_ifs at h with hf
  · exact hf
  · exact absurd rfl h

variable (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ s x)) (Fin (C.dim₀ x)) ℂ)
  (hW : ∀ x (l l' : J₀), (W₀ x l l')ᴴ * W₀ x l l' =
    Matrix.diagonal fun i => if C.lab₀ x i = (l, l') then 1 else 0)

include hW in
/-- **The relation of the matrix parts** (the hypothesis `hM₀` of `qAtomFramesL`) for the tables read in isometric
frames. -/
theorem qConjBlkK_rel (S : QSplitK Kc Ψk C) (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) (τ : Fin 2) :
    qConjBlkK W₀ S k p q τ * wordFrame W₀ (inp k) p = wordFrame W₀ (out k) q * S.blk₀ k p q τ :=
  conjBlk_mul_frame _ _ _ _ (wordFrame_conj_mul_fits C.lab₀ W₀ hW (inp k) p)
    fun _ _ h => (blk₀_ne_zeroK S h).2

include hW in
/-- **The relation of the conjugate transposes of the matrix parts** (the hypothesis `hM₀R` of `qAtomFramesL`) for
the tables read in isometric frames. -/
theorem qConjBlkK_relR (S : QSplitK Kc Ψk C) (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) (τ : Fin 2) :
    (qConjBlkK W₀ S k p q τ)ᴴ * wordFrame W₀ (out k) q = wordFrame W₀ (inp k) p * (S.blk₀ k p q τ)ᴴ :=
  conjBlk_conj_mul_frame _ _ _ _ (wordFrame_conj_mul_fits C.lab₀ W₀ hW (out k) q)
    fun _ _ h => (blk₀_ne_zeroK S h).1

/-- **The entries of the tables of the matrix parts lie in the field** when the frames have the entries `0` and `1`
and the matrix parts of the fibre have their entries in the field. -/
theorem qConjBlkK_mem_range {K : Type} [CommRing K] {κ : K →+* ℂ}
    (h01 : ∀ x l l' c i, W₀ x l l' c i = 0 ∨ W₀ x l l' c i = 1) (S : QSplitK Kc Ψk C)
    (hcov : ∀ k (a c : J₀) τ j i, S.M₀ k a c τ j i ∈ κ.range) (k : A) (p : Path J₀ (inp k))
    (q : Path J₀ (out k)) (τ : Fin 2) (j) (i) : qConjBlkK W₀ S k p q τ j i ∈ κ.range := by
  classical
  have hw := wordFrame_zeroOne W₀ h01
  refine mul_mem_subring _ _ _ (fun j i => mul_mem_subring _ _ _ (fun j i => zeroOne_mem_range (hw _ _ j i))
    (fun j i => ?_) j i) (fun j i => ?_) j i
  · unfold QSplitK.blk₀
    split_ifs
    · exact hcov _ _ _ _ _ _
    · exact κ.range.zero_mem
  · rw [conjTranspose_apply, star_of_zeroOne (hw _ _ i j)]
    exact zeroOne_mem_range (hw _ _ i j)

variable {K : Type} [CommRing K] (κ : K →+* ℂ)

/-- **The table of the matrix part of an atom**: the restricted matrix part read in the frames of the matrix parts,
with its coefficients in the field. -/
def qM₀TableK (S : QSplitK Kc Ψk C) (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) (τ : Fin 2) :
    Matrix (WordIdx (fun x => sd ^ s x) (out k)) (WordIdx (fun x => sd ^ s x) (inp k)) K :=
  (qConjBlkK W₀ S k p q τ).map (liftK κ)

/-- **The table of the bit part of an atom**: the bit part of the fibre at the outer labels, with its coefficients in
the field. -/
def qBitTableK (S : QSplitK Kc Ψk C) (k : A) (p : Path J₀ (inp k)) (_ : Path J₀ (out k)) (τ : Fin 2) :
    Matrix (WordIdx C.μx (out k)) (WordIdx C.μx (inp k)) K :=
  (S.Bt k (p 0) (p (Fin.last _)) τ).map (liftK κ)

variable {κ}

/-- The matrix part table maps to the matrix parts. -/
theorem qM₀TableK_map (h01 : ∀ x l l' c i, W₀ x l l' c i = 0 ∨ W₀ x l l' c i = 1) (S : QSplitK Kc Ψk C)
    (hcov : ∀ k (a c : J₀) τ j i, S.M₀ k a c τ j i ∈ κ.range) (k : A) (p : Path J₀ (inp k))
    (q : Path J₀ (out k)) (τ : Fin 2) : (qM₀TableK W₀ κ S k p q τ).map κ = qConjBlkK W₀ S k p q τ :=
  map_liftK _ (qConjBlkK_mem_range W₀ h01 S hcov k p q τ)

/-- **The tables of the bit parts return the bit parts of the fibre** (the hypothesis `hB` of `qAtomFramesL`). -/
theorem qBitTableK_map (S : QSplitK Kc Ψk C) (hcovB : ∀ k (a c : J₀) τ j i, S.Bt k a c τ j i ∈ κ.range) (k : A)
    (p : Path J₀ (inp k)) (q : Path J₀ (out k)) (τ : Fin 2) :
    (qBitTableK κ S k p q τ).map κ = S.Bt k (p 0) (p (Fin.last _)) τ :=
  map_liftK _ fun j i => hcovB k _ _ τ j i

include hW in
/-- **The relation of the tables of the matrix parts** with the frames (the hypothesis `hM₀` of `qAtomFramesL`). -/
theorem qM₀TableK_rel (h01 : ∀ x l l' c i, W₀ x l l' c i = 0 ∨ W₀ x l l' c i = 1) (S : QSplitK Kc Ψk C)
    (hcov : ∀ k (a c : J₀) τ j i, S.M₀ k a c τ j i ∈ κ.range) (k : A) (p : Path J₀ (inp k))
    (q : Path J₀ (out k)) (τ : Fin 2) :
    (qM₀TableK W₀ κ S k p q τ).map κ * wordFrame W₀ (inp k) p = wordFrame W₀ (out k) q * S.blk₀ k p q τ := by
  rw [qM₀TableK_map W₀ h01 S hcov]
  exact qConjBlkK_rel W₀ hW S k p q τ

include hW in
/-- **The relation of the conjugate transposes of the tables of the matrix parts** with the frames (the hypothesis
`hM₀R` of `qAtomFramesL`). -/
theorem qM₀TableK_relR (h01 : ∀ x l l' c i, W₀ x l l' c i = 0 ∨ W₀ x l l' c i = 1) (S : QSplitK Kc Ψk C)
    (hcov : ∀ k (a c : J₀) τ j i, S.M₀ k a c τ j i ∈ κ.range) (k : A) (p : Path J₀ (inp k))
    (q : Path J₀ (out k)) (τ : Fin 2) :
    ((qM₀TableK W₀ κ S k p q τ).map κ)ᴴ * wordFrame W₀ (out k) q = wordFrame W₀ (inp k) p * (S.blk₀ k p q τ)ᴴ := by
  rw [qM₀TableK_map W₀ h01 S hcov]
  exact qConjBlkK_relR W₀ hW S k p q τ

end QTablesK

section BitEmb

variable {n : ℕ} {sd : ℕ} {s : Fin n → ℕ} {μ : Fin n → ℕ} (hμ : ∀ x, μ x ≤ 2) {dQ : Fin n → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (μ x))

/-- **The embedding of the coordinates of type Q with the bit on every strand**, for any numbers of bits. -/
def qBitEmbK (x : Fin n) (i : Fin (dQ x)) : Fin (strandDim (d := sd * 2) s x) := qBitEmb (hμ x) (spS x i)

/-- The bit embedding is injective. -/
theorem qBitEmbK_injective (hs : ∀ x, 0 < s x) (x : Fin n) : Function.Injective (qBitEmbK hμ spS x) :=
  (qBitEmb_injective (sd := sd) (s := s x) (hs x) (hμ x)).comp (spS x).injective

end BitEmb

section ToK

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {A : Type} {inp out : A → List (Fin n)}
  {Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ}
  {C : QCoords Φ σ} {sd : ℕ} {s : Fin n → ℕ} (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ s x)) (Fin (C.dim₀ x)) ℂ)
  {K : Type} [CommRing K] (κ : K →+* ℂ)

end ToK

end SymPlGH.Evaluation.Ordinary.TypedRecord
