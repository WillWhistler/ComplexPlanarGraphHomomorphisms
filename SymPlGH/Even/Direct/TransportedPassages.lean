module

public import SymPlGH.Even.Direct.WordPassages
public import SymPlGH.Even.Direct.PacketBlocks
public import SymPlGH.Core.DoubleHadamardNeutralPassage

/-!
# Passages transported by isometric charts

See Theorem 14.1. The letters of the table carry the
passages of their packets transported by an isometric chart and renumbered. A passage `Q`
is the transport of a passage `P` by an isometry `T` when every block of `Q` is `T h_P Tᴴ`.
Transports pass to successive passages through the tensor product of the charts, and maps and
vectors natural for the packet passages are carried by the charts to maps and vectors natural for
the transported passages. With the passage of a word of letters this reads packet naturality in
the coordinates of the table.

* `IsBlockTransport`, `.successive`, `.successive_empty`, `isBlockTransport_reindex_transport`.
* `IsBlockTransport.natural_map`, `IsBlockTransport.natural_vec`.
* `isNaturalMap_of_transport`, `isNaturalState_of_transport`, `isBlockTransport_single`,
  `isBlockTransport_pair`: packet naturality read in the coordinates of the table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition
open scoped BigOperators Matrix Kronecker

variable {D X Y X' Y' : Type} [Fintype D] [DecidableEq D]
  [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [DecidableEq X] [DecidableEq X'] [DecidableEq Y']

/-- **A transported passage** (Theorem 14.1): every block of `Q` is the block of `P` conjugated by the
isometry `T`. -/
structure IsBlockTransport (Q : Matrix (Y × D) (D × Y) ℂ) (P : Matrix (X × D) (D × X) ℂ)
    (T : Matrix Y X ℂ) : Prop where
  iso : Tᴴ * T = 1
  block : ∀ j i, passageBlock Q j i = T * passageBlock P j i * Tᴴ

namespace IsBlockTransport

omit [DecidableEq D] [DecidableEq Y'] in
/-- **Transports of successive passages** (Theorem 14.1): through the tensor product of the charts. -/
theorem successive {Q₁ : Matrix (Y × D) (D × Y) ℂ} {P₁ : Matrix (X × D) (D × X) ℂ} {T₁ : Matrix Y X ℂ}
    {Q₂ : Matrix (Y' × D) (D × Y') ℂ} {P₂ : Matrix (X' × D) (D × X') ℂ} {T₂ : Matrix Y' X' ℂ}
    (t₁ : IsBlockTransport Q₁ P₁ T₁) (t₂ : IsBlockTransport Q₂ P₂ T₂) :
    IsBlockTransport (successiveCarrierPassage Q₁ Q₂) (successiveCarrierPassage P₁ P₂) (T₁ ⊗ₖ T₂) where
  iso := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, t₁.iso, t₂.iso,
      Matrix.one_kronecker_one]
  block j i := by
    simp only [passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.mul_sum, t₁.block, t₂.block,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

/-- A passage followed by the identity passage of the empty word is transported by the same chart. -/
theorem successive_empty {q : ℕ} {Q : Matrix (Y × Fin q) (Fin q × Y) ℂ} {P : Matrix (X × Fin q) (Fin q × X) ℂ}
    {T : Matrix Y X ℂ} (t : IsBlockTransport Q P T) :
    IsBlockTransport (successiveCarrierPassage Q (emptyLetterPassage q)) P
      (Matrix.of fun (y : Y × Unit) x => T y.1 x) where
  iso := by
    ext a b
    have e := congrFun (congrFun t.iso a) b
    simpa [Matrix.mul_apply, Fintype.sum_prod_type] using e
  block j i := by
    rw [passageBlock_successiveCarrierPassage]
    ext ⟨y, u⟩ ⟨z, v⟩
    have e := congrFun (congrFun (t.block j i) y) z
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    rw [Finset.sum_eq_single j]
    · simp only [passageBlock, emptyLetterPassage, ↓reduceIte, mul_one]
      refine e.trans ?_
      simp [Matrix.mul_apply]
    · intro h _ hne
      simp [passageBlock, emptyLetterPassage, Ne.symm hne]
    · simp

/-- **Isometric transport of the blocks.** A transported then renumbered passage is a transport. -/
theorem _root_.SymPlGH.Record.Direct.isBlockTransport_reindex_transport {S : Type} [Fintype S] {d : ℕ}
    (B : Matrix S X ℂ) (iso : Bᴴ * B = 1) (eX : S ≃ Fin d) (P : Matrix (X × D) (D × X) ℂ) :
    IsBlockTransport (reindexPassage eX (Equiv.refl D) (transportCodePassage B P)) P
      (B.submatrix eX.symm id) where
  iso := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, iso, Matrix.submatrix_id_id]
  block j i := by
    rw [passageBlock_reindexPassage, transportCodePassage_block, Matrix.conjTranspose_submatrix]
    ext a b
    simp only [Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.mul_apply, id]

omit [Fintype D] [DecidableEq D] [DecidableEq X] in
/-- **Natural maps are carried by the charts** (Theorem 14.1): a map commuting with the blocks of
the packet passages gives, conjugated by the charts, a map commuting with the blocks of the
transported passages. -/
theorem natural_map {QY : Matrix (Y × D) (D × Y) ℂ} {PY : Matrix (Y' × D) (D × Y') ℂ} {TY : Matrix Y Y' ℂ}
    {QX : Matrix (X × D) (D × X) ℂ} {PX : Matrix (X' × D) (D × X') ℂ} {TX : Matrix X X' ℂ}
    (tY : IsBlockTransport QY PY TY) (tX : IsBlockTransport QX PX TX) (M : Matrix Y' X' ℂ) (j i : D)
    (comm : passageBlock PY j i * M = M * passageBlock PX j i) :
    passageBlock QY j i * (TY * M * TXᴴ) = (TY * M * TXᴴ) * passageBlock QX j i := by
  rw [tY.block, tX.block]
  calc TY * passageBlock PY j i * TYᴴ * (TY * M * TXᴴ)
      = TY * (passageBlock PY j i * (TYᴴ * TY)) * M * TXᴴ := by simp only [Matrix.mul_assoc]
    _ = TY * M * passageBlock PX j i * TXᴴ := by
        rw [tY.iso, Matrix.mul_one, Matrix.mul_assoc TY, comm, ← Matrix.mul_assoc]
    _ = TY * M * TXᴴ * (TX * passageBlock PX j i * TXᴴ) := by
        rw [show TY * M * TXᴴ * (TX * passageBlock PX j i * TXᴴ) =
            TY * M * (TXᴴ * TX) * passageBlock PX j i * TXᴴ by simp only [Matrix.mul_assoc],
          tX.iso, Matrix.mul_one]

omit [Fintype D] in
/-- **Natural vectors are carried by the charts.** -/
theorem natural_vec {Q : Matrix (Y × D) (D × Y) ℂ} {P : Matrix (X' × D) (D × X') ℂ} {T : Matrix Y X' ℂ}
    (t : IsBlockTransport Q P T) (v : X' → ℂ) (j i : D)
    (comm : passageBlock P j i *ᵥ v = if j = i then v else 0) :
    passageBlock Q j i *ᵥ (T *ᵥ v) = if j = i then T *ᵥ v else 0 := by
  rw [t.block, Matrix.mulVec_mulVec, Matrix.mul_assoc (T * passageBlock P j i), t.iso, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, comm]
  split_ifs <;> simp

end IsBlockTransport

section Words

variable {dim : ℕ → ℕ} {q : ℕ}
  (Q : (x : Letter) → Matrix (Fin (dim x.1) × Fin q) (Fin q × Fin (dim x.1)) ℂ)

/-- **Packet naturality read in the table: maps.** If the passages of the words `Y` and `X` of
table letters are transports of packet passages `PY`, `PX`, a map `M` intertwining the packet
blocks gives, conjugated by the charts and read on index lists, a natural open map. -/
theorem isNaturalMap_of_transport (X₀ Y₀ : Word) {PY : Matrix (Y' × Fin q) (Fin q × Y') ℂ}
    {PX : Matrix (X' × Fin q) (Fin q × X') ℂ}
    {TY : Matrix (WordAssign dim Y₀) Y' ℂ} {TX : Matrix (WordAssign dim X₀) X' ℂ}
    (tY : IsBlockTransport (letterWordPassage Q Y₀) PY TY)
    (tX : IsBlockTransport (letterWordPassage Q X₀) PX TX) (M : Matrix Y' X' ℂ)
    (comm : ∀ j i, passageBlock PY j i * M = M * passageBlock PX j i)
    (f : List ℕ → List ℕ → ℂ)
    (read : ∀ y x, f (WordAssign.toList Y₀ y) (WordAssign.toList X₀ x) = (TY * M * TXᴴ) y x) :
    IsNaturalMap dim q (fun x => natBlock (Q x)) X₀ Y₀ f :=
  isNaturalMap_of_blocks Q X₀ Y₀ _ f read fun j i => tY.natural_map tX M j i (comm j i)

/-- **Packet naturality read in the table: states.** -/
theorem isNaturalState_of_transport (W : Word) {P : Matrix (X' × Fin q) (Fin q × X') ℂ}
    {T : Matrix (WordAssign dim W) X' ℂ} (t : IsBlockTransport (letterWordPassage Q W) P T) (v : X' → ℂ)
    (comm : ∀ j i, passageBlock P j i *ᵥ v = if j = i then v else 0)
    (s : List ℕ → ℂ) (read : ∀ y, s (WordAssign.toList W y) = (T *ᵥ v) y) :
    IsNaturalState dim q (fun x => natBlock (Q x)) W s :=
  isNaturalState_of_blocks Q W _ s read fun j i => t.natural_vec v j i (comm j i)

/-- The passage of a one-letter word is a transport of the packet passage of its letter. -/
theorem isBlockTransport_single {x : Letter} {P : Matrix (X × Fin q) (Fin q × X) ℂ}
    {T : Matrix (Fin (dim x.1)) X ℂ} (t : IsBlockTransport (Q x) P T) :
    IsBlockTransport (letterWordPassage Q [x]) P (Matrix.of fun (y : WordAssign dim [x]) z => T y.1 z) :=
  t.successive_empty

/-- The passage of a two-letter word is a transport of the successive packet passage. -/
theorem isBlockTransport_pair {x y : Letter} {P₁ : Matrix (X × Fin q) (Fin q × X) ℂ}
    {P₂ : Matrix (X' × Fin q) (Fin q × X') ℂ} {T₁ : Matrix (Fin (dim x.1)) X ℂ}
    {T₂ : Matrix (Fin (dim y.1)) X' ℂ} (t₁ : IsBlockTransport (Q x) P₁ T₁)
    (t₂ : IsBlockTransport (Q y) P₂ T₂) :
    IsBlockTransport (letterWordPassage Q [x, y]) (successiveCarrierPassage P₁ P₂)
      (T₁ ⊗ₖ Matrix.of fun (u : WordAssign dim [y]) z => T₂ u.1 z) :=
  t₁.successive t₂.successive_empty

end Words

end SymPlGH.Record.Direct
