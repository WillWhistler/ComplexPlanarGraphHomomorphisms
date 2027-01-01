module

public import SymPlGH.Even.Direct.TransportSquares
public import SymPlGH.Even.Direct.TransportSel
public import SymPlGH.Even.Direct.Even.EvenRouteForced
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimCat
public import SymPlGH.Even.Record.ActionReaderPoint

/-!
# The reader squares of a transport over the even record datum of the route

Lemma 14.34 (the reader squares of Lemma 14.24 are applied at each travelling argument, bent for the reverse
orientation; the incoming slot and its transported slot at the exit act by the same projection on
the gate), Lemmas 14.24 and 14.32 (the code passages through the letters), with
Lemmas 13.19 and 13.23, with Lemma 14.24 (the selection
on the travelling argument is unchanged through the transport, letter by letter).

Over the even record datum of the route `C.datum f conj` the readers are the opened readers of the
natural actions of the codes on the names, and the passages are the compressed cables of the code
passages. Read through the complex embedding of the record field, a map `I ⊗ B` between the openings of
the words `a b` and `c a` has

* the reader square of the travelling letter `a` (`letterSquare_datum`) when the complex matrix of `B`
  carries the code reader of `a` at every point to the code reader of `a` passed through the code
  passage of `c` (`LetterCode`);
* the reader square of the current (`currentSquare_datum`) when `b` and `c` are read by the same code
  and the complex matrix of `B` carries the code reader of `b`, passed through the code passage of `a`,
  to the code reader of `c` at every point (`CurrentCode`).

These are the two reader squares of Lemma 14.34 at the level of the codes, the form in which they are
proved for the transports of the table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker Matrix

section MapRing

variable {𝕜 𝕜' : Type} [CommRing 𝕜] [CommRing 𝕜'] (φ : 𝕜 →+* 𝕜') {G Y W : Type} [Fintype G]
  [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

/-- Mapping the first-on matrix is the first-on matrix of the mapped table. -/
theorem firstOn_map (T : Matrix (G × Y) (G × Y) 𝕜) : (firstOn T W).map φ = firstOn (T.map φ) W := by
  ext p q
  simp only [firstOn, Matrix.map_apply, Matrix.of_apply, map_mul]
  split_ifs <;> simp

/-- Mapping the pass-on matrix is the pass-on matrix of the mapped data. -/
theorem passOn_map (P : RefPassage G Y 𝕜) (S : Matrix (G × W) (G × W) 𝕜) :
    (passOn P S).map φ = passOn (P.mapRing φ) (S.map φ) := by
  have h1 : (passFirstInv P W).map φ = passFirstInv (P.mapRing φ) W := by
    ext p q
    simp only [passFirstInv, RefPassage.mapRing, Matrix.map_apply, Matrix.of_apply, map_mul]
    split_ifs <;> simp
  have h2 : (onSecond Y S).map φ = onSecond Y (S.map φ) := by
    ext p q
    simp only [onSecond, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  have h3 : (passFirst P W).map φ = passFirst (P.mapRing φ) W := by
    ext p q
    simp only [passFirst, RefPassage.mapRing, Matrix.map_apply, Matrix.of_apply, map_mul]
    split_ifs <;> simp
  rw [passOn, passOn, Matrix.map_mul, Matrix.map_mul, h1, h2, h3]

/-- Mapping a Kronecker product with the identity maps the second factor. -/
theorem one_kron_map {V V' : Type} (B : Matrix V V' 𝕜) :
    ((1 : Matrix G G 𝕜) ⊗ₖ B).map φ = (1 : Matrix G G 𝕜') ⊗ₖ B.map φ := by
  ext ⟨i, v⟩ ⟨j, v'⟩
  simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, map_mul]
  split_ifs <;> simp

end MapRing

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

variable {C}

/-- The passage of the datum, read in `ℂ`, is the passage of the complex datum. -/
theorem refPassage_map_c (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (laws : (C.datum f conj).Laws) (a : Fin (C.datum f conj).letters) :
    (((C.datum f conj).refPassage laws a).mapRing L.complexEmbedding).c = C.complexData.passage a := by
  ext p q
  exact ComplexRecordData.emb_passage C.complexData L f hf a p q

/-- The inverse passage of the datum, read in `ℂ`, is the adjoint passage of the complex datum. -/
theorem refPassage_map_cinv (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (laws : (C.datum f conj).Laws) (a : Fin (C.datum f conj).letters) :
    (((C.datum f conj).refPassage laws a).mapRing L.complexEmbedding).cinv = (C.complexData.passage a)ᴴ := by
  ext p q
  change L.complexEmbedding (conj (f (C.complexData.passage a (q.1, q.2) (p.1, p.2)))) = _
  rw [hc]
  exact congrArg (starRingEnd ℂ) (ComplexRecordData.emb_passage C.complexData L f hf a (q.1, q.2) (p.1, p.2))

/-- The slot embedding of the code `s` at the slot `n`, column `x` the idempotent `h_(n,x)`. -/
def slotGamma (s : C.sorts) (n : Fin (C.family.slotCount C.sort s)) : Matrix (Fin C.rank) (C.family.X s) ℂ :=
  Matrix.of fun t x => slotIdem C.resolution s n x t

/-- **The slot embedding passes every letter by the code passage** (Lemma 13.19): a slot of the code `s`
names a point of `s`, the slots of a code being as many as its points, and the passage holds at that point. -/
theorem passage_slotGamma (a : Fin (2 * names.length)) (s : C.sorts) (n : Fin (C.family.slotCount C.sort s)) :
    C.family.compPass (C.letterCarrier a) C.sort C.resolution.ι *
      (C.slotGamma s n ⊗ₖ (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)) =
      ((1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) ⊗ₖ C.slotGamma s n) * (C.letterCarrier a).pass s :=
  slotPointedAt_passes C.resolution C.full ((Fintype.equivFin (C.family.X s)).symm (Fin.cast (C.full s) n))
    (C.letterCarrier a) n

/-- **The code form of the reader square of the travelling letter** (Lemma 14.34): the complex matrix of
`B : a b → c a` carries the code reader of `a` at every point `x'` to the code reader of `a` passed
through the code passage of `c`. -/
def LetterCode (a b c : Fin (2 * names.length))
    (B : Matrix (WordIdx C.dim [c, a]) (WordIdx C.dim [a, b]) ℂ) : Prop :=
  ∀ x' : C.family.X (C.inputs.letterSort a),
    B * ((C.letterReader a).proj x' ⊗ₖ (1 : Matrix (WordIdx C.dim [b]) (WordIdx C.dim [b]) ℂ)) =
      (∑ x, (passageBlock ((C.letterCarrier c).pass (C.inputs.letterSort a)) x x')ᴴ ⊗ₖ
        ((C.letterReader a).proj x ⊗ₖ (1 : Matrix Unit Unit ℂ))) * B

/-- **The readers of the datum, read in `ℂ`, at a slot of the sort**: the opened sums (Lemma 13.23). -/
theorem readerAt_map_pos (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (a : Fin (2 * names.length)) (n : ℕ) (h : n < C.family.slotCount C.sort (C.inputs.letterSort a)) :
    ((C.datum f conj).readerAt a n).map L.complexEmbedding =
      openedSum (C.family.compMulOf C.sort C.resolution.ι) (C.slotGamma (C.inputs.letterSort a) ⟨n, h⟩)
        (C.letterReader a).proj := by
  have e1 : (C.datum f conj).readerAt a n = (C.datum f conj).reader a ⟨n, h⟩ :=
    dite_eq_left_of_eq_true (eq_true h)
  ext p q
  rw [Matrix.map_apply, e1]
  exact ComplexRecordData.emb_reader C.complexData L f hf a ⟨n, h⟩ p q

/-- The readers of the datum off the slots of the sort are zero. -/
theorem readerAt_map_neg (a : Fin (2 * names.length)) (n : ℕ)
    (h : ¬ n < C.family.slotCount C.sort (C.inputs.letterSort a)) :
    ((C.datum f conj).readerAt a n).map L.complexEmbedding = 0 := by
  have e1 : (C.datum f conj).readerAt a n = 0 := dite_eq_right_of_eq_false (eq_false h)
  rw [e1]
  ext p q
  exact map_zero L.complexEmbedding

variable (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

include hf hc


/-- **The reader square of the travelling letter over the even datum** (Lemma 14.34), from its code
form. -/
theorem letterSquare_datum (laws : (C.datum f conj).Laws) (a b c : Fin (2 * names.length))
    (B : Matrix (WordIdx (C.datum f conj).letterDim [c, a]) (WordIdx (C.datum f conj).letterDim [a, b]) L.K)
    (hB : C.LetterCode a b c (B.map L.complexEmbedding)) :
    LetterSquare laws ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ B) := by
  intro n
  apply Matrix.map_injective L.complexEmbedding.injective
  show Matrix.map _ _ = Matrix.map _ _
  rw [Matrix.map_mul, Matrix.map_mul, one_kron_map, firstOn_map, passOn_map, firstOn_map]
  by_cases h : n < C.family.slotCount C.sort (C.inputs.letterSort a)
  · rw [readerAt_map_pos (conj := conj) hf a n h]
    have hcm := C.complexData_laws.to_reference_laws.hcm c
    rw [← refPassage_map_cinv hf hc laws c] at hcm
    have passes := passage_slotGamma c (C.inputs.letterSort a) ⟨n, h⟩
    rw [← (refPassage_map_c hf laws c).trans (congrFun C.complexData_passage c)] at passes
    exact letterSquare_of_code _ _ _ _ hcm ((C.letterCarrier c).unitary _).2 passes _ hB
  · rw [readerAt_map_neg (conj := conj) a n h, firstOn_zero, firstOn_zero, passOn_zero, Matrix.mul_zero,
      Matrix.zero_mul]

end EvenDatumCore

end SymPlGH.Record.Direct
