module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaders
public import SymPlGH.Evaluation.Odd.Record.ReaderPiecesNative

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reader pieces of the fused letters from the head cuts (Lemmas 15.17 and 13.19)

See Section 15.

At the fused datum of charged data with readers `Θ_i = ∑_λ R(img i λ) ⊗ act λ` of the fused letters
(`ResolvedChargedData.ExtendedReaders`), a family of **head cuts** of each pair word (`ExtendedReaders.HeadCuts`) is an
orthogonal resolution of the identity of the opened pair word by self-adjoint idempotents `E_c` commuting with the left
multiplications, with the readers `Θ_i` and with
the right action of the reference through the inverse passage of the pair word, moved by the slot action along an
action of the slot permutations on the cuts, its entries in the record field. In the paper's construction
`E_c = D^L_(i_L) D^R_(i_R)` with `D^s_i = ∑_p Z_s(p,i) ⊗ B_pᴴ ⊗ I_V` the head cuts of the old places, which commute
with the opened reader by the mixed cancellation, are right linear by the centrality of the copy images and are moved
as the places, `α Z_s(p,i) α⁻¹ = Z_s(p, g i)`.

The pieces of a fused letter are then the pairs `(i, c)` of a slot and a cut, with matrices `E_c Θ_i`
(`ExtendedReaders.headPieces`): they commute with the left multiplications (both factors do), are right linear (both
factors are), self-adjoint and idempotent since `E_c` and `Θ_i` commute, orthogonal since the cuts and the readers
are, and the pieces over a slot sum to its reader since the cuts sum to one. These are reader pieces of the record
datum of the fused inputs (`RecordDatum.ReaderPieces`). The slot permutations act on the pieces by the product action
`(i, c) ↦ (g i, g c)` (`HeadCuts.pieceAct`), and the slot action moves the pieces along it
(`HeadCuts.pieceF_slotAction`, `ExtendedReaders.headPieces_M_slotAction`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A matrix satisfying the left law of the readers commutes with the left multiplications.** -/
theorem twisted_one_of_left (laws : R.Laws) (N : Matrix (R.Reg × Y) (R.Reg × Y) L.K)
    (hl : ∀ p a₀ b₀ y, ∑ t, N p (t, y) * R.mul t (a₀, b₀) =
      ∑ s, ∑ y₁, R.mul p.1 (a₀, s) * (if y₁ = p.2 then 1 else 0) * N (s, y₁) (b₀, y)) :
    R.Twisted laws 1 N := by
  refine twisted_one fun x => ?_
  ext ⟨p, y'⟩ ⟨b, y⟩
  rw [mul_kron_one_apply', kron_one_mul_apply'']
  have hl := fun a₀ => hl (p, y') a₀ b y
  simp only [leftMulR, regAlgebra, Matrix.of_apply]
  calc ∑ t, N (p, y') (t, y) * ∑ c, R.mul t (c, b) * x c
        = ∑ c, x c * ∑ t, N (p, y') (t, y) * R.mul t (c, b) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ c, x c * ∑ s, ∑ y₁, R.mul p (c, s) * (if y₁ = y' then 1 else 0) * N (s, y₁) (b, y) := by
          simp only [hl]
    _ = _ := by
          simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A map twisted by the identity commutes with the left multiplications. -/
theorem leftComm_of_twisted {laws : R.Laws} {W : Matrix (R.Reg × Y) (R.Reg × Y) L.K} (h : R.Twisted laws 1 W)
    (x : R.Reg → L.K) :
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) * W =
      W * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) := by
  have e := h x
  rw [laws.slotAction_one, Matrix.one_mulVec] at e
  exact e.symm

end RecordDatum

section Products

variable {K : Type} [CommRing K] {m G : Type} [Fintype m] [DecidableEq m] [Fintype G] [DecidableEq G]

/-- A product of two maps commuting with a right action commutes with it. -/
theorem mul_rightAct_of_rightAct (A B : Matrix m m K) (rA : Matrix m (m × G) K)
    (hA : A * rA = rA * (A ⊗ₖ (1 : Matrix G G K))) (hB : B * rA = rA * (B ⊗ₖ (1 : Matrix G G K))) :
    A * B * rA = rA * ((A * B) ⊗ₖ (1 : Matrix G G K)) := by
  rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- A product of two maps commuting with a matrix commutes with it. -/
theorem mul_comm_of_comm (S A B : Matrix m m K) (hA : S * A = A * S) (hB : S * B = B * S) :
    S * (A * B) = A * B * S := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc]

end Products


variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

namespace ResolvedChargedData

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

/-- **A matrix of a fused letter is right linear when its values are**: if the values in `ℂ` of a matrix on the
opened coordinates of a fused letter, read on the opened pair word, commute with the right action of the reference
through the inverse passage of the pair word, the matrix commutes with the right action of the fused letter. -/
theorem fusedMatrix_right (srt : Fin 2 → σ) (rs : (j : Fin 2) → ReaderSystem X.base.slots (srt j))
    (reader : ∀ j, Fin (rs j).n →
      Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
        (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K) (a : Fin 2)
    (NL : Matrix ((X.fusedSys srt rs reader).Reg × Fin ((X.fusedSys srt rs reader).letterDim a))
      ((X.fusedSys srt rs reader).Reg × Fin ((X.fusedSys srt rs reader).letterDim a)) X.L.K)
    (N : Matrix (Fin k × WordIdx X.base.letterDim (X.pairOf a)) (Fin k × WordIdx X.base.letterDim (X.pairOf a)) ℂ)
    (hNL : ∀ p q, X.L.complexEmbedding (NL p q) =
      N (p.1, (X.pairGroupingSys srt rs reader).fuseData.coord a p.2)
        (q.1, (X.pairGroupingSys srt rs reader).fuseData.coord a q.2))
    (hN : N * rightActThrough Fr.mul (X.pairPass a)ᴴ =
      rightActThrough Fr.mul (X.pairPass a)ᴴ * (N ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))) :
    NL * (X.fusedSys srt rs reader).rightAct a = (X.fusedSys srt rs reader).rightAct a * (NL ⊗ₖ 1) := by
  set e := (X.pairGroupingSys srt rs reader).fuseData.coord a
  set σ1 : Fin k × Fin ((X.fusedSys srt rs reader).letterDim a) ≃ Fin k × WordIdx X.base.letterDim (X.pairOf a) :=
    (Equiv.refl (Fin k)).prodCongr e
  have hR : NL.map X.L.complexEmbedding = N.submatrix σ1 σ1 := by
    ext p q
    exact hNL p q
  have hA : ((X.fusedSys srt rs reader).rightAct a).map X.L.complexEmbedding =
      (rightActThrough Fr.mul (X.pairPass a)ᴴ).submatrix σ1 (σ1.prodCongr (Equiv.refl (Fin k))) := by
    ext p q
    show X.L.complexEmbedding (∑ s, X.base.mul p.1 (q.1.1, s) *
        X.conj ((X.fusedSys srt rs reader).passage a (q.1.2, q.2) (s, p.2))) =
      ∑ s, Fr.mul p.1 (q.1.1, s) * starRingEnd ℂ (X.pairPass a (e q.1.2, q.2) (s, e p.2))
    exact (map_sum X.L.complexEmbedding _ _).trans (Finset.sum_congr rfl fun s _ =>
      (map_mul X.L.complexEmbedding _ _).trans (congrArg₂ (· * ·) (X.emb_mul_eq p.1 q.1.1 s)
        ((X.hconj _).trans (congrArg (starRingEnd ℂ)
          (X.fused_passage_emb srt (fun _ _ => 0) a q.1.2 q.2 s p.2)))))
  have hK := map_kronecker_one X.L.complexEmbedding NL (G := (X.fusedSys srt rs reader).Reg)
  have hK2 : (N.submatrix σ1 σ1 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      (N ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)).submatrix
        (σ1.prodCongr (Equiv.refl (Fin k))) (σ1.prodCongr (Equiv.refl (Fin k))) := by
    ext ⟨p, g⟩ ⟨q, g'⟩
    rfl
  apply Matrix.map_injective X.L.complexEmbedding.injective
  beta_reduce
  rw [Matrix.map_mul]
  erw [Matrix.map_mul]
  rw [hK, hR, hA]
  exact (Matrix.submatrix_mul_equiv N
      (rightActThrough Fr.mul (X.pairPass a)ᴴ) σ1 σ1 (σ1.prodCongr (Equiv.refl (Fin k)))).trans
    ((congrArg (fun M => M.submatrix σ1 (σ1.prodCongr (Equiv.refl (Fin k)))) hN).trans
      ((Matrix.submatrix_mul_equiv (rightActThrough Fr.mul (X.pairPass a)ᴴ)
        (N ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) σ1
        (σ1.prodCongr (Equiv.refl (Fin k))) (σ1.prodCongr (Equiv.refl (Fin k)))).symm.trans
        (congrArg (fun M => (rightActThrough Fr.mul (X.pairPass a)ᴴ).submatrix σ1
          (σ1.prodCongr (Equiv.refl (Fin k))) * M) hK2.symm)))

namespace ExtendedReaders

variable {X} (E : ExtendedReaders X)

/-- **Head cuts of the fused pairs** (for Lemma 15.17): for each fused letter, finitely many
cuts `E_c` of the opened pair word, commuting with the left multiplications; the cuts self-adjoint, orthogonal and
summing to one, commuting with the opened readers `Θ_i` of the letter and with the right action of the reference
through the inverse passage of the pair word; an action of the slot permutations on the cuts along which the slot
action moves the cuts; the cuts lifted to the record field entrywise. -/
structure HeadCuts where
  /-- The cuts of a fused letter. -/
  Cut : Fin 2 → Type
  [fintypeCut : ∀ j, Fintype (Cut j)]
  [decEqCut : ∀ j, DecidableEq (Cut j)]
  /-- The matrix of a cut on the opened pair word. -/
  cut : ∀ j, Cut j → Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
    (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) ℂ
  /-- The cuts commute with the left multiplications. -/
  left : ∀ j c (x : Fin X.base.rdim → ℂ),
    (leftMulM X.mB x ⊗ₖ
        (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) * cut j c =
      cut j c * (leftMulM X.mB x ⊗ₖ
        (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ))
  herm : ∀ j c, (cut j c)ᴴ = cut j c
  orth : ∀ j c c', cut j c * cut j c' = if c = c' then cut j c else 0
  sum : ∀ j, ∑ c, cut j c = 1
  /-- The cuts commute with the opened readers of the letter. -/
  comm : ∀ j c i, cut j c * X.legPairReader E.srt E.rs E.img E.act j i =
    X.legPairReader E.srt E.rs E.img E.act j i * cut j c
  /-- The cuts commute with the right action of the reference through the inverse passage of the pair word. -/
  right : ∀ j c, (show Matrix (Fin k × WordIdx X.base.letterDim (X.pairOf j))
      (Fin k × WordIdx X.base.letterDim (X.pairOf j)) ℂ from cut j c) * rightActThrough Fr.mul (X.pairPass j)ᴴ =
    rightActThrough Fr.mul (X.pairPass j)ᴴ * ((show Matrix (Fin k × WordIdx X.base.letterDim (X.pairOf j))
      (Fin k × WordIdx X.base.letterDim (X.pairOf j)) ℂ from cut j c) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
  /-- The action of the slot permutations on the cuts. -/
  cutAct : X.base.Perms → ∀ j, Cut j → Cut j
  cutAct_one : ∀ j c, cutAct 1 j c = c
  cutAct_mul : ∀ g h j c, cutAct (g * h) j c = cutAct g j (cutAct h j c)
  /-- The slot action moves the cuts along the action on the cuts. -/
  moves : ∀ (g : X.base.Perms) j c,
    (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) *
        cut j c =
      cut j (cutAct g j c) *
        (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ))
  /-- The cuts in the record field. -/
  cutL : ∀ j, Cut j →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K
  cutL_emb : ∀ j c p q, X.L.complexEmbedding (cutL j c p q) = cut j c p q

attribute [instance] HeadCuts.fintypeCut HeadCuts.decEqCut

namespace HeadCuts

variable {E} (H : E.HeadCuts)

/-- **The head cut of a fused letter in the record field.** -/
abbrev cutE (j : Fin 2) (c : H.Cut j) :
    Matrix (Fin X.base.rdim × Fin (dimP (X := X) j)) (Fin X.base.rdim × Fin (dimP (X := X) j)) X.L.K :=
  Matrix.of fun p q => H.cutL j c (p.1, cd (X := X) j p.2) (q.1, cd (X := X) j q.2)

/-- The complex image of a head cut over the field is the head cut, reindexed. -/
theorem map_cutE (j : Fin 2) (c : H.Cut j) :
    (H.cutE j c).map X.L.complexEmbedding =
      (H.cut j c).submatrix (cd2 (X := X) j) (cd2 (X := X) j) := by
  ext p q
  exact H.cutL_emb j c (cd2 (X := X) j p) (cd2 (X := X) j q)

/-- The head cuts over the field commute with the left multiplication of the regular algebra. -/
theorem cutE_left (j : Fin 2) (c : H.Cut j) (p : Fin X.base.rdim × Fin (dimP (X := X) j))
    (a₀ b₀ : Fin X.base.rdim) (y : Fin (dimP (X := X) j)) :
    ∑ t, H.cutE j c p (t, y) * X.base.mul t (a₀, b₀) =
      ∑ s, ∑ y₁, X.base.mul p.1 (a₀, s) * (if y₁ = p.2 then 1 else 0) * H.cutE j c (s, y₁) (b₀, y) := by
  apply emb_injective
  simp only [map_sum, map_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, cutE, Matrix.of_apply, H.cutL_emb]
  simp only [emb_mulMap]
  have h := left_of_leftComm X.mB (H.cut j c) (H.left j c) (p.1, cd (X := X) j p.2) a₀ b₀ (cd (X := X) j y)
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  exact h

/-- The head cuts over the field are self-adjoint. -/
theorem cutE_herm (j : Fin 2) (c : H.Cut j) : X.base.adj (H.cutE j c) = H.cutE j c := by
  apply Matrix.map_injective emb_injective
  beta_reduce
  have ha : (X.base.adj (H.cutE j c)).map X.L.complexEmbedding = ((H.cutE j c).map X.L.complexEmbedding)ᴴ := by
    ext p q
    simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
    exact X.hconj _
  rw [ha, H.map_cutE, conjTranspose_submatrix, H.herm j c]

/-- The head cuts over the field are orthogonal idempotents. -/
theorem cutE_orth (j : Fin 2) (c c' : H.Cut j) :
    H.cutE j c * H.cutE j c' = if c = c' then H.cutE j c else 0 := by
  apply Matrix.map_injective emb_injective
  beta_reduce
  rw [Matrix.map_mul, H.map_cutE, H.map_cutE, Matrix.submatrix_mul_equiv, H.orth j c c']
  split_ifs
  · exact (H.map_cutE j c).symm
  · ext p q; simp

/-- The head cuts over the field sum to the identity. -/
theorem cutE_sum (j : Fin 2) : ∑ c, H.cutE j c = 1 := by
  apply Matrix.map_injective emb_injective
  beta_reduce
  have hs : (∑ c, H.cutE j c).map X.L.complexEmbedding = ∑ c, (H.cutE j c).map X.L.complexEmbedding := by
    ext p q; simp [Matrix.sum_apply, map_sum]
  rw [hs, Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [H.map_cutE]
  have hsub : ∑ c, (H.cut j c).submatrix (cd2 (X := X) j) (cd2 (X := X) j) =
      (∑ c, H.cut j c).submatrix (cd2 (X := X) j) (cd2 (X := X) j) := by
    ext p q; simp [Matrix.sum_apply]
  rw [hsub, H.sum j, Matrix.submatrix_one_equiv]

/-- **The head cuts commute with the readers of the fused letter.** -/
theorem cutE_comm (j : Fin 2) (c : H.Cut j) (i : Fin (E.rs j).n) :
    H.cutE j c * E.rL j i = E.rL j i * H.cutE j c := by
  apply Matrix.map_injective emb_injective
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, H.map_cutE, E.map_rL, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, H.comm j c i]

/-- **The slot action moves the head cuts** along the action on the cuts. -/
theorem cutE_slotAction (j : Fin 2) (c : H.Cut j) (g : X.base.Perms) :
    (X.base.slotAction g ⊗ₖ (1 : Matrix (Fin (dimP (X := X) j)) (Fin (dimP (X := X) j)) X.L.K)) * H.cutE j c =
      H.cutE j (H.cutAct g j c) *
        (X.base.slotAction g ⊗ₖ (1 : Matrix (Fin (dimP (X := X) j)) (Fin (dimP (X := X) j)) X.L.K)) := by
  apply Matrix.map_injective emb_injective
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, H.map_cutE, H.map_cutE, map_slotAction_kron,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, H.moves g j c]

/-- **The head cut of a fused letter on the coordinates of the fused letter.** -/
abbrev cutF (j : Fin 2) (c : H.Cut j) :
    Matrix ((X.fusedSys E.srt E.rs E.readerL).Reg × Fin ((X.fusedSys E.srt E.rs E.readerL).letterDim j))
      ((X.fusedSys E.srt E.rs E.readerL).Reg × Fin ((X.fusedSys E.srt E.rs E.readerL).letterDim j)) X.L.K :=
  H.cutE j c

/-- **The head cuts commute with the right action of the fused letter.** -/
theorem cutF_right (j : Fin 2) (c : H.Cut j) :
    H.cutF j c * (X.fusedSys E.srt E.rs E.readerL).rightAct j =
      (X.fusedSys E.srt E.rs E.readerL).rightAct j * (H.cutF j c ⊗ₖ 1) :=
  X.fusedMatrix_right E.srt E.rs E.readerL j (H.cutF j c) (H.cut j c)
    (fun _ _ => H.cutL_emb j c _ _) (H.right j c)

/-- The matrix of the piece `(i, c)`: the head cut `E_c` times the reader `Θ_i`. -/
abbrev pieceE (j : Fin 2) (p : Fin (E.rs j).n × H.Cut j) :
    Matrix (Fin X.base.rdim × Fin (dimP (X := X) j)) (Fin X.base.rdim × Fin (dimP (X := X) j)) X.L.K :=
  H.cutE j p.2 * E.rL j p.1

/-- **The pieces commute with the right action of the fused letter.** -/
theorem pieceE_right (j : Fin 2) (p : Fin (E.rs j).n × H.Cut j) :
    (show Matrix ((X.fusedSys E.srt E.rs E.readerL).Reg × Fin ((X.fusedSys E.srt E.rs E.readerL).letterDim j))
      ((X.fusedSys E.srt E.rs E.readerL).Reg × Fin ((X.fusedSys E.srt E.rs E.readerL).letterDim j)) X.L.K
        from H.pieceE j p) *
        (X.fusedSys E.srt E.rs E.readerL).rightAct j =
      (X.fusedSys E.srt E.rs E.readerL).rightAct j *
        ((show Matrix ((X.fusedSys E.srt E.rs E.readerL).Reg × Fin ((X.fusedSys E.srt E.rs E.readerL).letterDim j))
          ((X.fusedSys E.srt E.rs E.readerL).Reg × Fin ((X.fusedSys E.srt E.rs E.readerL).letterDim j)) X.L.K
            from H.pieceE j p) ⊗ₖ
            (1 : Matrix (X.fusedSys E.srt E.rs E.readerL).Reg (X.fusedSys E.srt E.rs E.readerL).Reg X.L.K)) :=
  mul_rightAct_of_rightAct (H.cutF j p.2) ((X.fusedSys E.srt E.rs E.readerL).reader j p.1)
    ((X.fusedSys E.srt E.rs E.readerL).rightAct j) (H.cutF_right j p.2) (E.right j p.1)

/-- The reader pieces over the field are self-adjoint. -/
theorem pieceE_herm (j : Fin 2) (p : Fin (E.rs j).n × H.Cut j) :
    X.base.adj (H.pieceE j p) = H.pieceE j p := by
  unfold pieceE
  rw [RecordDatum.adj_mul, E.rL_herm, H.cutE_herm, H.cutE_comm]

/-- The reader pieces over the field are orthogonal idempotents. -/
theorem pieceE_orth (j : Fin 2) (p p' : Fin (E.rs j).n × H.Cut j) :
    H.pieceE j p * H.pieceE j p' = if p = p' then H.pieceE j p else 0 := by
  unfold pieceE
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E.rL j p.1), ← H.cutE_comm j p'.2 p.1,
    Matrix.mul_assoc, ← Matrix.mul_assoc (H.cutE j p.2), H.cutE_orth, E.rL_orth]
  obtain ⟨i, c⟩ := p
  obtain ⟨i', c'⟩ := p'
  by_cases hc : c = c' <;> by_cases hi : i = i' <;> simp [hc, hi]

/-- The reader pieces over one slot sum to the reader of that slot. -/
theorem pieceE_fibre (j : Fin 2) (i : Fin (E.rs j).n) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin (E.rs j).n × H.Cut j => p.1 = i), H.pieceE j p =
      E.rL j i := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [ite_true]
    show ∑ x, H.cutE j x * E.rL j i = E.rL j i
    rw [← Finset.sum_mul, H.cutE_sum, Matrix.one_mul]
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **The product action of the slot permutations on the pieces**: `(i, c) ↦ (g i, g c)`. -/
def pieceAct (g : X.base.Perms) (j : Fin 2) (p : Fin (E.rs j).n × H.Cut j) :
    Fin (E.rs j).n × H.Cut j :=
  ((E.rs j).act g p.1, H.cutAct g j p.2)

/-- The label `1` fixes every reader piece. -/
theorem pieceAct_one (j : Fin 2) (p : Fin (E.rs j).n × H.Cut j) : H.pieceAct 1 j p = p := by
  obtain ⟨i, c⟩ := p
  simp only [pieceAct, H.cutAct_one, map_one, Equiv.Perm.coe_one, id]

/-- The action on the reader pieces is compatible with the product of labels. -/
theorem pieceAct_mul (g h : X.base.Perms) (j : Fin 2) (p : Fin (E.rs j).n × H.Cut j) :
    H.pieceAct (g * h) j p = H.pieceAct g j (H.pieceAct h j p) := by
  simp only [pieceAct, H.cutAct_mul, map_mul, Equiv.Perm.coe_mul, Function.comp_apply]

/-- **The slot action moves the pieces along the product action** (Lemma 13.27, the covariance of the readers). -/
theorem pieceE_slotAction (g : X.base.Perms) (j : Fin 2) (p : Fin (E.rs j).n × H.Cut j) :
    (X.base.slotAction g ⊗ₖ (1 : Matrix (Fin (dimP (X := X) j)) (Fin (dimP (X := X) j)) X.L.K)) * H.pieceE j p =
      H.pieceE j (H.pieceAct g j p) *
        (X.base.slotAction g ⊗ₖ (1 : Matrix (Fin (dimP (X := X) j)) (Fin (dimP (X := X) j)) X.L.K)) := by
  unfold pieceE pieceAct
  rw [← Matrix.mul_assoc, H.cutE_slotAction, Matrix.mul_assoc, E.rL_slotAction, ← Matrix.mul_assoc]

end HeadCuts

/-- **The reader pieces of the fused letters from head cuts** (Lemmas 15.17 and 13.19): the pieces of a fused letter
are the pairs `(i, c)` of a slot and a cut, over the slot `i`, with matrices `E_c Θ_i`. -/
def headPieces (H : E.HeadCuts) :
    (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.ReaderPieces
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws :=
  @RecordDatum.ReaderPieces.ofLetterMatrices _ _ (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws
    (fun j => Fin (E.rs j).n × H.Cut j) (fun j => @instFintypeProd _ _ _ (H.fintypeCut j))
    (fun j => @instDecidableEqProd _ _ _ (H.decEqCut j)) (fun _ p => p.1) (fun j p => H.pieceE j p)
    (fun j p => H.pieceE_right j p)
    (fun j p x => by
      have hc : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.Twisted
          (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws 1
          ((X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.letterWord j (H.cutE j p.2)) :=
        (RecordDatum.twisted_one_of_left (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws (H.cutE j p.2)
          (fun q a₀ b₀ y => H.cutE_left j p.2 q a₀ b₀ y)).submatrix _ _
      have hr : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.Twisted
          (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws 1
          ((X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.letterWord j (E.rL j p.1)) :=
        RecordDatum.wordReader_twisted (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws j p.1
      have e := (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.letterWord_mul j (H.cutE j p.2) (E.rL j p.1)
      have key := mul_comm_of_comm _ _ _ (RecordDatum.leftComm_of_twisted hc x)
        (RecordDatum.leftComm_of_twisted hr x)
      rw [e] at key
      exact key)
    (fun j p => H.pieceE_herm j p) (fun j p p' => H.pieceE_orth j p p') (fun j i => H.pieceE_fibre j i)

end ExtendedReaders

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
