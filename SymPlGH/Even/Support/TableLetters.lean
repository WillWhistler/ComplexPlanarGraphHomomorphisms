module

public import SymPlGH.Even.Support.OldWordForm
public import SymPlGH.Even.Direct.Table.TableWordStates
public import SymPlGH.Problem.Marked.MarkedCofacialCoefficientCut

/-!
# The old letters of the replay table as native objects

Theorem 42.2
and, Section 14. Every number `n` names the key `E.keyOf n` of the table of an
even datum (the default key off the old letters), and its letter is the range of the packet of that key read in the
orthonormal coordinates `J` of the table. The oriented letter `(n, o)` is a native object (`OldTable.letterObj`):
for `o = false` the cut of the packet with the chart `J`, for `o = true` the genuine dual cut (reversed word,
reversed negated currents) with the reversed conjugate chart. Its chart is the coordinate isometry of the oriented
letter in the table (`letterObj_chart`), its cut is the physical word and the current word of the oriented letter
(`ofFn_letterObj_word`, `ofFn_letterObj_cur`).

* `NativeObject.rechart_dominated`, `NativeObject.dominated_rechart`: an object and another chart of its range
  dominate each other.
* `OldTable.letterObj_false`, `OldTable.letterObj_true`: the letter as a chart of the range of the packet of its key
  and of its genuine dual.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.CopyPartition Matrix NativeObject
  MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope
open scoped Matrix Kronecker

section Rechart

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace NativeObject

variable (Y : NativeObject R) {Z : Type} [Fintype Z] [DecidableEq Z] (J : Matrix (Fin Y.n → Fin l ⊕ Fin r) Z ℂ)
  (iso : Jᴴ * J = 1) (range : J * Jᴴ = Y.chart * Y.chartᴴ)

/-- **Another chart of the range is dominated by the object**: the comparison `Y.chartᴴ J` is a native isometry. -/
theorem rechart_dominated : Dominated (Y.rechart J iso range) (fun _ : Unit => Y) := by
  refine Dominated.of_isometry () (Y.chartᴴ * J) ?_ ?_
  · refine mem_hom_iff.2 ?_
    change Y.chart * (Y.chartᴴ * J) * Jᴴ ∈ nativeSpan R Y.word Y.word Y.cur Y.cur
    have e : Y.chart * (Y.chartᴴ * J) * Jᴴ = Y.chart * Y.chartᴴ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, range, ← Matrix.mul_assoc Y.chartᴴ, Y.iso, Matrix.one_mul]
    rw [e]
    exact Y.proj
  · have h : (Y.chartᴴ * J)ᴴ * (Y.chartᴴ * J) = (1 : Matrix Z Z ℂ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Jᴴ * Y.chart * (Y.chartᴴ * J) = Jᴴ * (Y.chart * Y.chartᴴ) * J := by simp only [Matrix.mul_assoc]
        _ = (Jᴴ * J) * (Jᴴ * J) := by rw [← range]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [iso, Matrix.one_mul]
    exact h

end NativeObject

/-- The physical word of an oriented letter: the reversed word for the dual. -/
def orWord {m : ℕ} (o : Bool) (w : Fin m → Bool) : Fin m → Bool := if o then w ∘ Fin.rev else w

/-- The currents of an oriented letter: the reversed negated currents for the dual. -/
def orCur {m : ℕ} (o : Bool) (p : Fin m → R.PortCurrent) : Fin m → R.PortCurrent :=
  if o then (fun i => -p i.rev) else p

/-- The chart of an oriented letter: the reversed conjugate chart for the dual. -/
def orChart {m : ℕ} {X : Type} (o : Bool) (J : Matrix (Fin m → Fin l ⊕ Fin r) X ℂ) :
    Matrix (Fin m → Fin l ⊕ Fin r) X ℂ :=
  if o then reverseDualProbeChart J else J

/-- The range projection of the reversed conjugate chart is determined by the range projection. -/
theorem reverseDualProbeChart_range {m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (J : Matrix (Fin m → Fin l ⊕ Fin r) X ℂ) (A : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ) (range : J * Jᴴ = A * Aᴴ) :
    reverseDualProbeChart J * (reverseDualProbeChart J)ᴴ = reverseDualProbeChart A * (reverseDualProbeChart A)ᴴ := by
  ext y z
  have e := congrArg star (congrFun (congrFun range (y ∘ Fin.rev)) (z ∘ Fin.rev))
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, reverseDualProbeChart, Matrix.of_apply, star_star,
    star_sum, star_mul'] at e ⊢
  exact e

/-- The chart of an orientation is an isometry. -/
theorem orChart_iso {m : ℕ} {X : Type} [Fintype X] [DecidableEq X] (o : Bool)
    (J : Matrix (Fin m → Fin l ⊕ Fin r) X ℂ) (iso : Jᴴ * J = 1) : (orChart o J)ᴴ * orChart o J = 1 := by
  cases o
  · exact iso
  · exact reverseDualProbeChart_isometry J iso

/-- The range projection of an oriented chart of the range of a packet cut is native on the oriented cut. -/
theorem orChart_proj {m : ℕ} {u : Fin m → Bool} {p : Fin m → R.PortCurrent} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (o : Bool) (A : NativePacketCut R P.field.complexEmbedding u p Y)
    (J : Matrix (Fin m → Fin l ⊕ Fin r) X ℂ) (range : J * Jᴴ = A.chart * A.chartᴴ) :
    orChart o J * (orChart o J)ᴴ ∈ nativeSpan R (orWord o u) (orWord o u) (orCur o p) (orCur o p) := by
  cases o
  · change J * Jᴴ ∈ nativeSpan R u u p p
    rw [range]
    exact (ofCut A).proj
  · change reverseDualProbeChart J * (reverseDualProbeChart J)ᴴ ∈
      nativeSpan R (u ∘ Fin.rev) (u ∘ Fin.rev) (fun i => -p i.rev) (fun i => -p i.rev)
    rw [reverseDualProbeChart_range J A.chart range]
    exact (ofCut A.dual).proj

end Rechart

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace OldTable

variable (E : EvenTableLetters D DL DR C)

/-- **The coordinates of the letter of a key on the cut of its packet** (Theorem 14.1): the chart `J` of the table,
numbered by the indices of the letter. -/
def keyChart (k : EntranceTableKey D period phasePeriod DL DR) :
    Matrix (Fin (entranceTableSegment D DL DR C k).arity → Fin q ⊕ Fin q) (Fin (E.letter k).dim) ℂ :=
  (E.J k).submatrix id (E.eX k).symm

/-- The chart of a key is an isometry. -/
theorem keyChart_iso (k : EntranceTableKey D period phasePeriod DL DR) : (keyChart E k)ᴴ * keyChart E k = 1 := by
  unfold keyChart
  rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, E.iso k,
    Matrix.submatrix_one_equiv]

/-- The range of the chart of a key is the range of the cut chart of its segment. -/
theorem keyChart_range (k : EntranceTableKey D period phasePeriod DL DR) :
    keyChart E k * (keyChart E k)ᴴ = (entranceTableSegment D DL DR C k).packet.cut.chart *
      (entranceTableSegment D DL DR C k).packet.cut.chartᴴ := by
  unfold keyChart
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ (E.eX k).symm, Matrix.submatrix_id_id,
    E.range k]

/-- The coordinates of a numbered letter are those of its key. -/
theorem embed_keyOf (n : ℕ) (a : Fin (E.letter (E.keyOf n)).dim)
    (y : Fin (entranceTableSegment D DL DR C (E.keyOf n)).arity → Fin q ⊕ Fin q) :
    E.K.complexEmbedding (E.embed n a (List.ofFn y)) = keyChart E (E.keyOf n) y a := by
  have h1 := listChart_ofFn (E.Ls.eY (E.keyOf n)) (E.Ls.E (E.keyOf n))
    (show (a : ℕ) < E.Ls.dim (E.keyOf n) from a.isLt) y
  have h2 : E.Ls.E (E.keyOf n) ((E.Ls.eY (E.keyOf n)).symm ⟨a, a.isLt⟩) y =
      (E.letter (E.keyOf n)).embed a (List.ofFn y) := by
    change (E.letter (E.keyOf n)).embed ((E.eX (E.keyOf n)) ((E.eX (E.keyOf n)).symm a)) (List.ofFn y) = _
    rw [Equiv.apply_symm_apply]
  exact (congrArg E.K.complexEmbedding (h1.trans h2)).trans (E.read _ a y)

/-- **The native object of an oriented old letter** (Theorem 14.1): the cut of the packet of its key with the
coordinates of the table, the genuine dual cut with the reversed conjugate coordinates for the flag `true`. -/
def letterObj (x : Letter) : NativeObject D.residuePalette where
  n := (entranceTableSegment D DL DR C (E.keyOf x.1)).arity
  word := orWord x.2 (entranceTableSegment D DL DR C (E.keyOf x.1)).word
  cur := orCur x.2 (entranceTableSegment D DL DR C (E.keyOf x.1)).currents
  X := Fin (E.dim x.1)
  chart := orChart x.2 (keyChart E (E.keyOf x.1))
  iso := orChart_iso x.2 _ (keyChart_iso E (E.keyOf x.1))
  proj := orChart_proj x.2 (entranceTableSegment D DL DR C (E.keyOf x.1)).packet.cut _ (keyChart_range E (E.keyOf x.1))

/-- The letter is the cut of the packet of its key in the coordinates of the table. -/
theorem letterObj_false (n : ℕ) :
    letterObj E (n, false) = (ofCut (entranceTableSegment D DL DR C (E.keyOf n)).packet.cut).rechart
      (keyChart E (E.keyOf n)) (keyChart_iso E _) (keyChart_range E _) := rfl

/-- The dual letter is the genuine dual cut of the packet of its key in the reversed conjugate coordinates. -/
theorem letterObj_true (n : ℕ) :
    letterObj E (n, true) = (ofCut (entranceTableSegment D DL DR C (E.keyOf n)).packet.cut.dual).rechart
      (reverseDualProbeChart (keyChart E (E.keyOf n))) (reverseDualProbeChart_isometry _ (keyChart_iso E _))
      (reverseDualProbeChart_range _ _ (keyChart_range E _)) := rfl

/-- **The chart of an oriented letter is its coordinate isometry in the table** (Theorem 14.1). -/
theorem letterObj_chart (x : Letter) (y : Fin (letterObj E x).n → Fin q ⊕ Fin q) (a : (letterObj E x).X) :
    (letterObj E x).chart y a = E.K.complexEmbedding (orEmbed E.embed x a.val (List.ofFn y)) := by
  obtain ⟨n, o⟩ := x
  cases o
  · change keyChart E (E.keyOf n) y a = _
    simp only [orEmbed, Bool.false_eq_true, ite_false]
    exact (embed_keyOf E n a y).symm
  · change star (keyChart E (E.keyOf n) (y ∘ Fin.rev) a) = _
    simp only [orEmbed, ite_true, E.star_emb]
    rw [← ofFn_comp_rev y]
    exact congrArg star (embed_keyOf E n a (y ∘ Fin.rev)).symm

/-- The physical word of an oriented letter. -/
theorem ofFn_letterObj_word (x : Letter) : List.ofFn (letterObj E x).word = orFine E.fine x := by
  obtain ⟨n, o⟩ := x
  cases o
  · rfl
  · change List.ofFn ((entranceTableSegment D DL DR C (E.keyOf n)).word ∘ Fin.rev) = _
    rw [ofFn_comp_rev]
    rfl

/-- The current word of an oriented letter. -/
theorem ofFn_letterObj_cur (x : Letter) :
    List.ofFn (letterObj E x).cur = orCurrent D.residuePalette E.current x := by
  obtain ⟨n, o⟩ := x
  cases o
  · rfl
  · change List.ofFn ((Neg.neg ∘ (entranceTableSegment D DL DR C (E.keyOf n)).currents) ∘ Fin.rev) = _
    rw [ofFn_comp_rev, ← List.map_ofFn]
    rfl

end OldTable

end SymPlGH.Even.Support
