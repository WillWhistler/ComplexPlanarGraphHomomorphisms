module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireFusedUnitVal
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceStrandChart

/-!
# The range data of the fused letters read on the wire word (Lemma 15.17)

Lemma 15.17 (the bundles pass `V` and `Vᵛ` with the source identification), Lemma 15.17 (the opened reader of a slot
is carried to the pair word by the identification of its fused letter);
Lemma 15.17.

Both fused letters are read on the wire word `[wireDual, wire]`. Their readings at the unit are `1 ⊗ U` with `U`
explicit (`wirePieceU`): the permutation matrix of the matching of coordinates on the fused letter of the left
shore, the source matrix `U̅ ⊗ U` (reindexed) on the fused letter of the right shore. With the coordinates `g` of the
fused letter split along the wire word (`wirePieceG`), `U E_g = (A ⊗ B)` reindexed along the split of the wire word
(`wirePiece_hV`): `A = B = 1` on the left shore, `A = U̅`, `B = U` on the right one (`wirePieceA`, `wirePieceB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- **The matrix of a matching acts on columns as the reindexing.** -/
theorem mul_coordMatchMat {α β γ : Type} [Fintype β] [DecidableEq γ] (M : Matrix α β ℂ) (h : β ≃ γ) :
    M * coordMatchMat h = M.submatrix id h.symm := by
  ext x b
  rw [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_eq_single (h.symm b)]
  · simp [coordMatchMat]
  · intro y _ hy
    have hne : h y ≠ b := fun e => hy ((Equiv.eq_symm_apply h).mpr e)
    simp [coordMatchMat, hne]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **Both fused letters are read on the wire word** `[wireDual, wire]`. -/
theorem wireFl_wemb (c : Fin 2) :
    X.wireFl R E (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) c) =
      [RecordDatum.wireDual, RecordDatum.wire] := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) c
  · rfl
  · rfl

/-- **The reading of a fused letter on the wire word** (`wireφ` on the fused letter `c`, its target recast to the wire
word). -/
def wirePieceφ (laws : (X.adjoinWireDatum E false).Laws) (UL : Matrix (Fin qP) (Fin qP) X.L.K) (c : Fin 2) :
    (X.adjoinWireDatum E false).OMap [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) c]
      [RecordDatum.wireDual, RecordDatum.wire] :=
  RecordDatum.ocast _ rfl (X.wireFl_wemb R E c) (X.wireφ R E laws UL (RecordDatum.wemb c))

/-- **The coordinate matrix of the reading of a fused letter on the wire word**: the permutation matrix of the
matching of coordinates on the fused letter of the left shore, the source matrix on the fused letter of the right
shore. -/
def wirePieceU (UL : Matrix (Fin qP) (Fin qP) X.L.K) (c : Fin 2) :
    Matrix (WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual, RecordDatum.wire])
      (WordIdx (X.adjoinWireDatum E false).letterDim
        [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) c]) ℂ :=
  Fin.cases (motive := fun c : Fin 2 =>
      Matrix (WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual, RecordDatum.wire])
        (WordIdx (X.adjoinWireDatum E false).letterDim
          [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) c]) ℂ)
    ((Matrix.of fun x y => if x = X.fusedWireEquiv E y then (1 : X.L.K) else 0).map X.L.complexEmbedding)
    (fun j => Fin.cases (motive := fun j : Fin 1 =>
        Matrix (WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual, RecordDatum.wire])
          (WordIdx (X.adjoinWireDatum E false).letterDim
            [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) j.succ]) ℂ)
      ((X.fusedSourceMat R E UL).map X.L.complexEmbedding) (fun l => l.elim0) j) c

/-- **The reading of a fused letter on the wire word is `1 ⊗ U` at the unit** (Lemma 15.17), `U` the
explicit coordinate matrix `wirePieceU`. -/
theorem unitValC_wirePieceφ (laws : (X.adjoinWireDatum E false).Laws) (hper : 1 < period)
    {U : Matrix (Fin qP) (Fin qP) ℂ} (h₁ : FrobCodeFamily.Carrier.Hom (V 1) (W 1) U)
    (h₂ : FrobCodeFamily.Carrier.Hom (V (period - 1)) (W (period - 1)) (U.map star))
    {UL : Matrix (Fin qP) (Fin qP) X.L.K} (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j) (c : Fin 2) :
    (X.adjoinWireDatum E false).unitValC laws (X.wirePieceφ R E laws UL c) =
      (1 : Matrix (X.adjoinWireDatum E false).Reg (X.adjoinWireDatum E false).Reg ℂ) ⊗ₖ X.wirePieceU R E UL c := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) c
  · exact X.unitValC_fusedWireIso E laws
  · exact X.unitValC_fusedSourceIso R E laws hper h₁ h₂ hUL

/-- **The coordinates of a fused letter split along the wire word** `[wireDual] ++ [wire]`. -/
def wirePieceG (c : Fin 2) :
    WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) c] ≃
      WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual] ×
        WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wire] :=
  ((Equiv.prodPUnit _).trans (X.fusedCoord E c)).trans
    (appendEquiv (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual] [RecordDatum.wire])

/-- **The factor of the reading of a fused letter on the dual wire letter**: `1` on the fused letter of the left
shore, the conjugate source `U̅` on the fused letter of the right shore. -/
def wirePieceA (UL : Matrix (Fin qP) (Fin qP) X.L.K) (c : Fin 2) :
    Matrix (WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual])
      (WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual]) ℂ :=
  Fin.cases 1 (fun _ => Matrix.of fun a b =>
    X.L.complexEmbedding ((UL.map (X.adjoinWireDatum E false).conj) a.1 b.1)) c

/-- **The factor of the reading of a fused letter on the wire letter**: `1` on the fused letter of the left shore, the
source `U` on the fused letter of the right shore. -/
def wirePieceB (UL : Matrix (Fin qP) (Fin qP) X.L.K) (c : Fin 2) :
    Matrix (WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wire])
      (WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wire]) ℂ :=
  Fin.cases 1 (fun _ => Matrix.of fun a b => X.L.complexEmbedding (UL a.1 b.1)) c

/-- **The reading of a fused letter on the wire word is a product on the range** (Lemma 15.17):
`U E_g = (A ⊗ B)` reindexed along `[wireDual] ++ [wire]`. -/
theorem wirePiece_hV (UL : Matrix (Fin qP) (Fin qP) X.L.K) (c : Fin 2) :
    X.wirePieceU R E UL c * coordMatchMat (X.wirePieceG R E c) =
      (X.wirePieceA R E UL c ⊗ₖ X.wirePieceB R E UL c).submatrix
        (appendEquiv (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual] [RecordDatum.wire])
        id := by
  rw [mul_coordMatchMat]
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) c
  · ext x b
    obtain ⟨⟨b₀, ⟨⟩⟩, ⟨b₁, ⟨⟩⟩⟩ := b
    obtain ⟨x₀, x₁, ⟨⟩⟩ := x
    change X.L.complexEmbedding (if (x₀, (x₁, ())) = X.fusedWireEquiv E ((X.wirePieceG R E 0).symm
        ((b₀, ()), (b₁, ()))) then (1 : X.L.K) else 0) =
      (1 : Matrix _ _ ℂ) (x₀, ()) (b₀, ()) * (1 : Matrix _ _ ℂ) (x₁, ()) (b₁, ())
    have hs : X.fusedWireEquiv E ((X.wirePieceG R E 0).symm ((b₀, ()), (b₁, ()))) = (b₀, (b₁, ())) :=
      (X.fusedCoord E 0).apply_symm_apply _
    rw [hs]
    by_cases h₀ : x₀ = b₀ <;> by_cases h₁ : x₁ = b₁ <;> simp [h₀, h₁, Matrix.one_apply]
  · ext x b
    obtain ⟨⟨b₀, ⟨⟩⟩, ⟨b₁, ⟨⟩⟩⟩ := b
    obtain ⟨x₀, x₁, ⟨⟩⟩ := x
    have hs : X.fusedCoord E 1 ((X.wirePieceG R E 1).symm ((b₀, ()), (b₁, ()))).1 = (b₀, (b₁, ())) :=
      (X.fusedCoord E 1).apply_symm_apply _
    change X.L.complexEmbedding ((UL.map (X.adjoinWireDatum E false).conj) x₀
        (X.fusedCoord E 1 ((X.wirePieceG R E 1).symm ((b₀, ()), (b₁, ()))).1).1 *
        UL x₁ (X.fusedCoord E 1 ((X.wirePieceG R E 1).symm ((b₀, ()), (b₁, ()))).1).2.1) =
      X.L.complexEmbedding ((UL.map (X.adjoinWireDatum E false).conj) x₀ b₀) * X.L.complexEmbedding (UL x₁ b₁)
    rw [hs, map_mul]

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
