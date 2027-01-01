module

public import SymPlGH.Even.Direct.Table.TableKeyCodes
public import SymPlGH.Even.Direct.Table.TableLetterData
public import SymPlGH.Even.Direct.LetterCubes
public import SymPlGH.Even.Direct.HostChain

/-!
# The source cubes of the letters of the replay table

Lemma 14.13.
The source units of an even datum are the exponents `u` prime to the phase period; the source crossing
at `u` is the mixed four-cycle `s_u` of the entrywise power `H^u` of the block of the datum. The packet
of every key (carry, bank current, pad) has the source cube `(Q) s_a → s_b` of its source path `a → b`
(`NativeMarkedSourcePacket.cube`); read in the coordinates of the letter it is a cube of the table
(`letterCube_of_sourceCube`), and the dual letter has the cube of the reversed path (`LetterCube.dual`).

* `powerBlock`, `unitCrossing`: the power `H^u` in the table field and its four-cycle `s_u`.
* `keyPath`: the source path of a numbered letter, the source `1` being the number `1`.
* `keyCube_false`, `keyCube`: the cube of a numbered letter in both orientations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

section Crossings

variable {K' : Type} [Field K'] [StarRing K'] (ι : D.presentation.field.K →+* K')

/-- The entrywise power `H^u` of the block of the datum, in the table field. -/
def powerBlock (u : ℕ) : Matrix (Fin q) (Fin q) K' := Matrix.of fun i j => ι (D.presentation.block i j) ^ u

/-- The source crossing `s_u` (Theorem 14.1): the four-cycle of `H^u`. -/
def unitCrossing (u : ℕ) : ℕ → ℕ → ℕ → ℕ → K' := crossingEntry (powerBlock D ι u)

omit [Nonempty (Fin q)] in
/-- The unit crossing is symmetric. -/
theorem unitCrossing_symm (u f c y x : ℕ) : unitCrossing D ι u f c y x = unitCrossing D ι u x y c f :=
  crossingEntry_symm _ f c y x

omit [Nonempty (Fin q)] in
/-- The unit crossing read through the embedding is the checkerboard crossing entry. -/
theorem unitCrossing_map {φ : K' →+* ℂ} (starMap : ∀ z, φ (star z) = star (φ z))
    (hι : ∀ z, φ (ι z) = D.presentation.field.complexEmbedding z) (a : NativeSourceUnit period phasePeriod)
    (f c y x : Fin q) :
    φ (unitCrossing D ι a.val.val f.val c.val y.val x.val) =
      checkerboardSourceCrossing (C.source DL.control a).matrix (f, c) (y, x) :=
  crossingEntry_map starMap _ _ (fun i j => by
    change φ (ι (D.presentation.block i j) ^ a.val.val) = _
    rw [← map_pow, hι]
    rfl) f c y x

end Crossings

variable {K : ExactFieldPresentation} [StarRing K.K] {ι : D.presentation.field.K →+* K.K}
  (letter : EntranceTableKey D period phasePeriod DL DR → EntranceLetter D.residuePalette ι)
  (S : EntranceTableKey D period phasePeriod DL DR → Type) [∀ k, Fintype (S k)]
  (eX : ∀ k, S k ≃ Fin (letter k).dim)
  (J : ∀ k, Matrix (Fin (entranceTableSegment D DL DR C k).arity → Fin q ⊕ Fin q) (S k) ℂ)
  (range : ∀ k, J k * (J k)ᴴ = (entranceTableSegment D DL DR C k).packet.cut.chart *
    (entranceTableSegment D DL DR C k).packet.cut.chartᴴ)
  (passRead : ∀ k s j i a b, K.complexEmbedding ((letter k).pass s j i a b) =
    natBlock (reindexPassage (eX k) (Equiv.refl (Fin q))
      (transportCodePassage ((J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)
        (packetPassage (entranceTableSegment D DL DR C k).packet s).operator)) j i a b)
  (k₀ : EntranceTableKey D period phasePeriod DL DR)

/-- **The source path of a numbered letter** (for Lemma 14.20): the exponents of the first and the last
source of the packet of its key. -/
def keyPath (x : ℕ) : ℕ × ℕ :=
  ((entranceTableSegment D DL DR C (keyAt (tableLetterIndex D DL DR) k₀ x)).first.val.val,
    (entranceTableSegment D DL DR C (keyAt (tableLetterIndex D DL DR) k₀ x)).last.val.val)

include range in
/-- The coordinate change of a key is an isometry: `(Jᴴ A)ᴴ (Jᴴ A) = 1` for the chart `A` of the packet. -/
theorem keyTransport_iso (k : EntranceTableKey D period phasePeriod DL DR) :
    ((J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)ᴴ *
      ((J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (J k), range k, Matrix.mul_assoc, (entranceTableSegment D DL DR C k).packet.cut.isometry,
    Matrix.mul_one, (entranceTableSegment D DL DR C k).packet.cut.isometry]

include range passRead in
/-- **The cube of a numbered letter** (Lemma 14.13): the blocks of the passages of the two strands
through the letter of the key `k` have the source cube of the path of its packet. -/
theorem keyCube_false (starMap : ∀ z, K.complexEmbedding (star z) = star (K.complexEmbedding z))
    (hι : ∀ z, K.complexEmbedding (ι z) = D.presentation.field.complexEmbedding z)
    (dim : ℕ → ℕ) (hdim : ∀ k, dim (tableLetterIndex D DL DR k) = (letter k).dim)
    (k : EntranceTableKey D period phasePeriod DL DR) :
    LetterCube dim q (keyedPass (tableLetterIndex D DL DR) letter false)
      (keyedPass (tableLetterIndex D DL DR) letter true) (tableLetterIndex D DL DR k, false)
      (unitCrossing D ι (entranceTableSegment D DL DR C k).first.val.val)
      (unitCrossing D ι (entranceTableSegment D DL DR C k).last.val.val) := by
  refine letterCube_of_sourceCube K.complexEmbedding_injective (entranceTableSegment D DL DR C k).packet.cube
    ((J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart) (keyTransport_iso D DL DR C S J range k) (eX k)
    _ (hdim k) ?_ ?_ _ _ (unitCrossing_map D DL DR C ι starMap hι _) (unitCrossing_map D DL DR C ι starMap hι _)
  · intro j i u v
    rw [keyedPass_index _ letter (tableLetterIndex_injective D DL DR) false k false]
    exact passRead k false j i u v
  · intro j i u v
    rw [keyedPass_index _ letter (tableLetterIndex_injective D DL DR) true k false]
    exact passRead k true j i u v

include range passRead in
/-- **The cube of a numbered letter in both orientations** (Theorem 14.1): the letter has the cube of its
path, the dual letter, with the mate blocks, the cube of the reversed path. -/
theorem keyCube (starMap : ∀ z, K.complexEmbedding (star z) = star (K.complexEmbedding z))
    (hι : ∀ z, K.complexEmbedding (ι z) = D.presentation.field.complexEmbedding z)
    (dim : ℕ → ℕ) (hdim : ∀ k, dim (tableLetterIndex D DL DR k) = (letter k).dim)
    (a : Letter) (ha : ∃ k, tableLetterIndex D DL DR (period := period) (phasePeriod := phasePeriod) k = a.1) :
    LetterCube dim q (keyedPass (tableLetterIndex D DL DR) letter false)
      (keyedPass (tableLetterIndex D DL DR) letter true) a
      (unitCrossing D ι (letterPathOf (keyPath D DL DR C k₀) a).1)
      (unitCrossing D ι (letterPathOf (keyPath D DL DR C k₀) a).2) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨x, o⟩ := a
  simp only at hk
  subst hk
  have path : keyPath D DL DR C k₀ (tableLetterIndex D DL DR k) =
      ((entranceTableSegment D DL DR C k).first.val.val, (entranceTableSegment D DL DR C k).last.val.val) := by
    simp only [keyPath, keyAt_index _ k₀ (tableLetterIndex_injective D DL DR) k]
  have base := keyCube_false D DL DR C letter S eX J range passRead starMap hι dim hdim k
  cases o
  · simpa [letterPathOf, path] using base
  · have mate := fun s => keyedPass_mate (tableLetterIndex D DL DR) letter (tableLetterIndex_injective D DL DR) s
      (tableLetterIndex D DL DR k, false) ⟨k, rfl⟩
    have d := LetterCube.dual base (fun j i a b => mate false j i a b) (fun j i a b => mate true j i a b)
      (unitCrossing_symm D ι _) (unitCrossing_symm D ι _)
    simpa [letterPathOf, path] using d

end SymPlGH.Record.Direct
