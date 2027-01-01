module

public import SymPlGH.Even.Direct.CarryRangeMatrix
public import SymPlGH.Even.Direct.Table.TableBankDecoders
public import SymPlGH.Problem.Native.NativeChargedBankTransport

/-!
# The range of the cable of a letter of the replay table

See Section 14. For every
letter of the replay table of an even datum (a carry, a bank current or a pad) and each of its two
orientations, and every current `M` of the bank of the shore `s`, there is a current `N` of the same
bank such that the cable of the strand `A_s` through the letter maps `y ⊗ M` into `N ⊗ y`, and its
adjoint maps `N ⊗ y` into `y ⊗ M`, both in the table coordinates of the two currents
(`EvenTableLetters.letterRange`). The letters of a carry carry port currents; the proof is the
native transport of a bank current through an old word with port currents
(`NativeBankShoreData.exists_chargedBankTransport`), read in the coordinates of the table.

* `rangeFacts_of_cable`: the two range facts in any field with an injective star-embedding into `ℂ`,
  from the native restriction of the cable and its inverse.
* `tableBankCoord`: the coordinates of a bank current at the matrix entry `(u, v)` of `End(A_s)`.
* `EvenTableLetters.letterRange`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

section Bridge

variable {K : Type} [Field K] [StarRing K] (φ : K →+* ℂ) (inj : Function.Injective φ)
  (starφ : ∀ z, φ (star z) = star (φ z))
  {q d m m' : ℕ} {AM AN : Type} [Fintype AM] [DecidableEq AM] [Fintype AN] [DecidableEq AN]

include inj starφ in
/-- **The two range facts of a letter in a field** (Section 14): if the blocks `h` of a letter and the
coordinates `Mc`, `Nc` of two currents are read in `ℂ` from a passage `p` with Hermitian blocks and
from orthonormal coordinates `TM`, `TN` with the ranges of two isometric charts `JM`, `JN`, and the
cable of the inverse of `p` and its adjoint restrict to a unitary `β` between `X ⊗ M` and `N ⊗ X`,
then the cable maps `y ⊗ M` into `N ⊗ y` and its adjoint maps `N ⊗ y` into `y ⊗ M`. -/
theorem rangeFacts_of_cable (h : ℕ → ℕ → ℕ → ℕ → K) (Mc Nc : ℕ → ℕ → ℕ → K)
    (p : Matrix (Fin d × Fin q) (Fin q × Fin d) ℂ) (herm : ∀ j i, (passageBlock p j i).IsHermitian)
    (hread : ∀ (j i : Fin q) (a b : Fin d), φ (h j.val i.val a.val b.val) = passageBlock p j i a b)
    (TM : Matrix (Fin q × Fin q) (Fin m) ℂ) (TN : Matrix (Fin q × Fin q) (Fin m') ℂ)
    (Mread : ∀ (a : Fin m) (u v : Fin q), φ (Mc a.val u.val v.val) = TM (u, v) a)
    (Nread : ∀ (n : Fin m') (u v : Fin q), φ (Nc n.val u.val v.val) = TN (u, v) n)
    (JM : Matrix (Fin q × Fin q) AM ℂ) (JN : Matrix (Fin q × Fin q) AN ℂ)
    (β : Matrix (AN × Fin d) (Fin d × AM) ℂ)
    (jmIso : JMᴴ * JM = 1) (jnIso : JNᴴ * JN = 1) (tmIso : TMᴴ * TM = 1) (tnIso : TNᴴ * TN = 1)
    (tmRange : TM * TMᴴ = JM * JMᴴ) (tnRange : TN * TNᴴ = JN * JNᴴ)
    (slide : mixedProbePassage pᴴ (oppositeProbePassage pᴴ) * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ JM) =
      (JN ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * β)
    (inverse : (mixedProbePassage pᴴ (oppositeProbePassage pᴴ))ᴴ * (JN ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ JM) * βᴴ) :
    (∀ b a u v j, b < d → a < m → u < q → v < q → j < d →
      ∑ n : Fin m', Nc n.val u v * (∑ u' : Fin q, ∑ v' : Fin q, star (Nc n.val u'.val v'.val) *
        ∑ a' : Fin q, ∑ b'' : Fin q, (∑ c : Fin d, h b''.val v'.val j c.val * h a'.val u'.val c.val b) *
          Mc a a'.val b''.val) =
        ∑ a' : Fin q, ∑ b'' : Fin q, (∑ c : Fin d, h b''.val v j c.val * h a'.val u c.val b) * Mc a a'.val b''.val) ∧
    (∀ n' b'' b₀ k j, n' < m' → b'' < d → b₀ < d → k < q → j < q →
      ∑ a₀ : Fin m, (∑ u : Fin q, ∑ v : Fin q, star (Nc n' u.val v.val) *
        ∑ a' : Fin q, ∑ e : Fin q, (∑ c : Fin d, h e.val v.val b'' c.val * h a'.val u.val c.val b₀) *
          Mc a₀.val a'.val e.val) * star (Mc a₀.val k j) =
        ∑ u : Fin q, ∑ v : Fin q, star (Nc n' u.val v.val) *
          ∑ c : Fin d, h j v.val b'' c.val * h k u.val c.val b₀) := by
  constructor
  · intro b a u v j hb ha hu hv hj
    apply inj
    have key := cableRange_forward p JM JN β TM TN herm jnIso tmIso tmRange tnRange slide
      ⟨b, hb⟩ ⟨a, ha⟩ ⟨u, hu⟩ ⟨v, hv⟩ ⟨j, hj⟩
    have hN (n : Fin m') : φ (Nc n.val u v) = TN (⟨u, hu⟩, ⟨v, hv⟩) n := Nread n ⟨u, hu⟩ ⟨v, hv⟩
    have hM (x y : Fin q) : φ (Mc a x.val y.val) = TM (x, y) ⟨a, ha⟩ := Mread ⟨a, ha⟩ x y
    have hH1 (x : Fin q) (y : Fin q) (c : Fin d) : φ (h x.val y.val j c.val) = passageBlock p x y ⟨j, hj⟩ c :=
      hread x y ⟨j, hj⟩ c
    have hH2 (x : Fin q) (c : Fin d) : φ (h x.val u c.val b) = passageBlock p x ⟨u, hu⟩ c ⟨b, hb⟩ :=
      hread x ⟨u, hu⟩ c ⟨b, hb⟩
    have hH3 (x : Fin q) (c : Fin d) : φ (h x.val v j c.val) = passageBlock p x ⟨v, hv⟩ ⟨j, hj⟩ c :=
      hread x ⟨v, hv⟩ ⟨j, hj⟩ c
    have hH4 (x y : Fin q) (c : Fin d) : φ (h x.val y.val c.val b) = passageBlock p x y c ⟨b, hb⟩ :=
      hread x y c ⟨b, hb⟩
    simp only [map_sum, map_mul, starφ, hN, hM, hH1, hH2, hH3, hH4, Nread]
    simpa only [cableCoefficient] using key
  · intro n' b'' b₀ k j hn hb'' hb₀ hk hj
    apply inj
    have key := cableRange_backward p JM JN β TM TN herm jmIso tnIso tmRange tnRange inverse
      ⟨n', hn⟩ ⟨b'', hb''⟩ ⟨b₀, hb₀⟩ ⟨k, hk⟩ ⟨j, hj⟩
    have hN (x y : Fin q) : φ (Nc n' x.val y.val) = TN (x, y) ⟨n', hn⟩ := Nread ⟨n', hn⟩ x y
    have hMk (a : Fin m) : φ (Mc a.val k j) = TM (⟨k, hk⟩, ⟨j, hj⟩) a := Mread a ⟨k, hk⟩ ⟨j, hj⟩
    have hH1 (x y : Fin q) (c : Fin d) : φ (h x.val y.val b'' c.val) = passageBlock p x y ⟨b'', hb''⟩ c :=
      hread x y ⟨b'', hb''⟩ c
    have hH2 (x y : Fin q) (c : Fin d) : φ (h x.val y.val c.val b₀) = passageBlock p x y c ⟨b₀, hb₀⟩ :=
      hread x y c ⟨b₀, hb₀⟩
    have hH3 (y : Fin q) (c : Fin d) : φ (h j y.val b'' c.val) = passageBlock p ⟨j, hj⟩ y ⟨b'', hb''⟩ c :=
      hread ⟨j, hj⟩ y ⟨b'', hb''⟩ c
    have hH4 (y : Fin q) (c : Fin d) : φ (h k y.val c.val b₀) = passageBlock p ⟨k, hk⟩ y c ⟨b₀, hb₀⟩ :=
      hread ⟨k, hk⟩ y c ⟨b₀, hb₀⟩
    simp only [map_sum, map_mul, starφ, hN, hMk, hH1, hH2, hH3, hH4, Mread]
    simpa only [cableCoefficient] using key

end Bridge

section Charts

variable {B S A : Type} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S] [Fintype A] {I : Type} [Fintype I] [DecidableEq I]

/-- Coordinates of a current on a physical cut, read at the numbered pins: an orthonormal chart with
the range of the physical chart `K * JM` reads, at the pins, an orthonormal chart with the range of `JM`. -/
theorem pinned_chart (pins : I ↪ B) (J : Matrix B S ℂ) (JM : Matrix I A ℂ)
    (jIso : Jᴴ * J = 1) (range : J * Jᴴ = (physicalPinChart pins * JM) * (physicalPinChart pins * JM)ᴴ) :
    (J.submatrix pins id)ᴴ * J.submatrix pins id = 1 ∧
      J.submatrix pins id * (J.submatrix pins id)ᴴ = JM * JMᴴ := by
  let Kp := physicalPinChart pins
  have kIso : Kpᴴ * Kp = 1 := physicalPinChart_isometry pins
  have back : Kp * (Kpᴴ * J) = J := by
    calc
      Kp * (Kpᴴ * J) = Kp * (Kpᴴ * ((J * Jᴴ) * J)) := by rw [Matrix.mul_assoc J, jIso, Matrix.mul_one]
      _ = (Kp * JM) * (Kp * JM)ᴴ * J := by
        rw [range, Matrix.conjTranspose_mul]
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc Kp Kpᴴ Kp]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Kpᴴ Kp, kIso, Matrix.one_mul]
      _ = J := by rw [← range, Matrix.mul_assoc, jIso, Matrix.mul_one]
  have pinned : J.submatrix pins id = Kpᴴ * J := by
    calc
      J.submatrix pins id = (Kp * (Kpᴴ * J)).submatrix pins id := by rw [back]
      _ = Kp.submatrix pins id * (Kpᴴ * J) := by
        ext x y
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]
      _ = Kpᴴ * J := by rw [physicalPinChart_read pins, Matrix.one_mul]
  rw [pinned]
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, back, jIso]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc J,
      range, Matrix.conjTranspose_mul]
    simp only [← Matrix.mul_assoc]
    rw [kIso, Matrix.one_mul, Matrix.mul_assoc, kIso, Matrix.mul_one]

end Charts

section Passage

variable {K : Type} [Field K] [StarRing K] (φ : K →+* ℂ) (inj : Function.Injective φ)
  (starφ : ∀ z, φ (star z) = star (φ z))
  {l n q d : ℕ} {P : Presentation l l} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {u : Fin n → Bool} {cur : Fin n → R.PortCurrent} {side : Bool} {colour : Fin q ↪ Fin l ⊕ Fin l}
  [Nonempty (Fin q)] {Cm : NativeUniformCodeModel R side colour emb}

include inj starφ in
/-- **The range facts of a packet passage in a field** (Section 14): the blocks `h` of a letter read
from a physical packet passage of the shore of a bank, whose word may carry port currents, and the
coordinates of the bank currents read from orthonormal coordinates with the ranges of their selected
charts: for every current `M` there is a current `N` with the two range facts. -/
theorem rangeFacts_of_packetPassage (h : ℕ → ℕ → ℕ → ℕ → K)
    {A : NativePacketCut R emb u cur (Fin d)} (W : NativePacketPassage A side colour)
    (hread : ∀ (j i : Fin q) (a b : Fin d), φ (h j.val i.val a.val b.val) = passageBlock W.operator j i a b)
    (Dm : NativeBankShoreData Cm) (dimOf : Dm.Label → ℕ) (coord : Dm.Label → ℕ → ℕ → ℕ → K)
    (chart : ∀ x, Matrix (Fin q × Fin q) (Fin (dimOf x)) ℂ)
    (read : ∀ x (a : Fin (dimOf x)) (u v : Fin q), φ (coord x a.val u.val v.val) = chart x (u, v) a)
    (chartIso : ∀ x, (chart x)ᴴ * chart x = 1)
    (chartRange : ∀ x, chart x * (chart x)ᴴ =
      Cm.carriedAtomProbeChart (ActualCurrentBank.selected x).representative Dm.root *
        (Cm.carriedAtomProbeChart (ActualCurrentBank.selected x).representative Dm.root)ᴴ)
    (M : Dm.Label) :
    ∃ N : Dm.Label,
      (∀ b a u v j, b < d → a < dimOf M → u < q → v < q → j < d →
        ∑ n : Fin (dimOf N), coord N n.val u v * (∑ u' : Fin q, ∑ v' : Fin q, star (coord N n.val u'.val v'.val) *
          ∑ a' : Fin q, ∑ b'' : Fin q, (∑ c : Fin d, h b''.val v'.val j c.val * h a'.val u'.val c.val b) *
            coord M a a'.val b''.val) =
          ∑ a' : Fin q, ∑ b'' : Fin q, (∑ c : Fin d, h b''.val v j c.val * h a'.val u c.val b) *
            coord M a a'.val b''.val) ∧
      (∀ n' b'' b₀ k j, n' < dimOf N → b'' < d → b₀ < d → k < q → j < q →
        ∑ a₀ : Fin (dimOf M), (∑ u : Fin q, ∑ v : Fin q, star (coord N n' u.val v.val) *
          ∑ a' : Fin q, ∑ e : Fin q, (∑ c : Fin d, h e.val v.val b'' c.val * h a'.val u.val c.val b₀) *
            coord M a₀.val a'.val e.val) * star (coord M a₀.val k j) =
          ∑ u : Fin q, ∑ v : Fin q, star (coord N n' u.val v.val) *
            ∑ c : Fin d, h j v.val b'' c.val * h k u.val c.val b₀) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨M, fun b _ _ _ _ hb => absurd hb (Nat.not_lt_zero _),
      fun _ b'' _ _ _ _ hb'' => absurd hb'' (Nat.not_lt_zero _)⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let old := W.chargedOldWord Dm.control
  obtain ⟨N, β, slide, inverse, -, -, -, -⟩ := Dm.exists_chargedBankTransport cur old M
  refine ⟨N, rangeFacts_of_cable φ inj starφ h (coord M) (coord N) W.operator W.blocks.hermitian hread
    (chart M) (chart N) (read M) (read N) _ _ β
    (Cm.carriedAtomProbeChart_isometry _ (ActualCurrentBank.selected M).iso (ActualCurrentBank.selected M).coiso _)
    (Cm.carriedAtomProbeChart_isometry _ (ActualCurrentBank.selected N).iso (ActualCurrentBank.selected N).coiso _)
    (chartIso M) (chartIso N) (chartRange M) (chartRange N) slide inverse⟩

end Passage

section Table

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The coordinates of a bank current** at the matrix entry `(u, v)` of `End(A_s)` (Lemma 14.20): the
coordinate `a` of the letter of the current at the physical colouring `(u, v)` of its word, zero
outside the colours. -/
def tableBankCoord (s : Bool) (M : TableBank DL DR s) (a u v : ℕ) : E.K.K :=
  if h : u < q ∧ v < q then
    E.embed (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) a
      (List.ofFn (physicalChannelNumbering (bankShoreColour q s) (⟨u, h.1⟩, ⟨v, h.2⟩)))
  else 0

/-- The coordinates of a letter in the numbering of its dimension. -/
def numberedChart (k : EntranceTableKey D period phasePeriod DL DR) :
    Matrix (Fin (entranceTableSegment D DL DR C k).arity → Fin q ⊕ Fin q) (Fin (E.letter k).dim) ℂ :=
  (E.J k).submatrix id (E.eX k).symm

/-- The numbered chart is an isometry. -/
theorem numberedChart_iso (k : EntranceTableKey D period phasePeriod DL DR) :
    (E.numberedChart k)ᴴ * E.numberedChart k = 1 := by
  unfold numberedChart
  rw [Matrix.conjTranspose_submatrix]
  exact (Matrix.submatrix_mul_equiv (E.J k)ᴴ (E.J k) (E.eX k).symm (Equiv.refl _) (E.eX k).symm).trans
    (by rw [E.iso k, Matrix.submatrix_one_equiv])

/-- The range projection of the numbered chart is that of the segment chart. -/
theorem numberedChart_range (k : EntranceTableKey D period phasePeriod DL DR) :
    E.numberedChart k * (E.numberedChart k)ᴴ = (entranceTableSegment D DL DR C k).packet.cut.chart *
      (entranceTableSegment D DL DR C k).packet.cut.chartᴴ := by
  unfold numberedChart
  rw [Matrix.conjTranspose_submatrix]
  exact (Matrix.submatrix_mul_equiv (E.J k) (E.J k)ᴴ (Equiv.refl _) (E.eX k).symm (Equiv.refl _)).trans
    (by rw [E.range k]; rfl)

/-- The passage of the strand `s` through the letter of a key, in the numbered coordinates of the
table. -/
def numberedPassage (s : Bool) (k : EntranceTableKey D period phasePeriod DL DR) :=
  (packetPassage (entranceTableSegment D DL DR C k).packet s).rechart (E.numberedChart k)
    (E.numberedChart_iso k) (E.numberedChart_range k)

/-- The complex embedding of a pass entry is the block entry of the numbered passage. -/
theorem numberedPassage_read (s : Bool) (k : EntranceTableKey D period phasePeriod DL DR)
    (j i : Fin q) (a b : Fin (E.letter k).dim) :
    E.K.complexEmbedding (E.pass s (tableLetterIndex D DL DR k, false) j.val i.val a.val b.val) =
      passageBlock (E.numberedPassage s k).operator j i a b := by
  rw [E.pass_index s k false]
  change E.K.complexEmbedding ((E.letter k).pass s j.val i.val a.val b.val) = _
  rw [E.passRead k s, natBlock_lt _ j.isLt i.isLt a.isLt b.isLt, passageBlock_reindexPassage]
  change _ = passageBlock (transportCodePassage (chartComparison _ (E.numberedChart k)) _) j i a b
  rw [transportCodePassage_block, transportCodePassage_block]
  simp only [Matrix.submatrix_apply, Fin.eta, Equiv.refl_symm, Equiv.refl_apply, chartComparison, numberedChart,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id]

/-- The pass of a flipped letter is the transposed pass. -/
theorem orientedPass_true (s : Bool) (k : EntranceTableKey D period phasePeriod DL DR) (j i a b : ℕ) :
    E.pass s (tableLetterIndex D DL DR k, true) j i a b = E.pass s (tableLetterIndex D DL DR k, false) i j b a := by
  rw [E.pass_index s k true, E.pass_index s k false]
  simp [orientedPass]

omit [Nonempty (Fin q)] in
/-- A column reindexing of an isometry is an isometry with the same range projection. -/
theorem reindex_chart {B S F : Type} [Fintype B] [Fintype S] [DecidableEq S] [Fintype F] [DecidableEq F]
    (Tm : Matrix B S ℂ) (e : F ≃ S) (iso : Tmᴴ * Tm = 1) :
    (Tm.submatrix id e)ᴴ * Tm.submatrix id e = 1 ∧ Tm.submatrix id e * (Tm.submatrix id e)ᴴ = Tm * Tmᴴ := by
  rw [Matrix.conjTranspose_submatrix]
  exact ⟨(Matrix.submatrix_mul_equiv Tmᴴ Tm e (Equiv.refl _) e).trans (by rw [iso, Matrix.submatrix_one_equiv]),
    Matrix.submatrix_mul_equiv Tm Tmᴴ (Equiv.refl _) e (Equiv.refl _)⟩

/-- The coordinates of a bank current as a matrix on the colour pairs, read in `ℂ`. -/
def bankChart (s : Bool) (x : TableBank DL DR s) :
    Matrix (Fin q × Fin q) (Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s x))) ℂ :=
  fun w a => E.K.complexEmbedding (E.tableBankCoord s x a.val w.1.val w.2.val)

/-- The bank chart, in terms of the coordinates of the bank key. -/
theorem bankChart_eq (s : Bool) (x : TableBank DL DR s) :
    let bk := bankKey (period := period) (phasePeriod := phasePeriod) DL DR s x
    ∀ (w : Fin q × Fin q) (a : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s x))),
      E.bankChart s x w a = E.J bk (fun t => physicalChannelNumbering (bankShoreColour q s) w (Fin.cast (by
        cases s <;> rfl) t)) ((E.eX bk).symm (Fin.cast (E.dim_index bk) a)) := by
  intro bk w a
  obtain ⟨u, v⟩ := w
  unfold bankChart tableBankCoord
  rw [dite_eq_left_of_eq_true (eq_true ⟨u.isLt, v.isLt⟩)]
  cases s
  · exact E.embed_read bk (Fin.cast (E.dim_index bk) a) _
  · exact E.embed_read bk (Fin.cast (E.dim_index bk) a) _

/-- The left bank chart is an isometry onto the carried atom probe chart. -/
theorem bankChart_spec_left (x : DL.Label) :
    (E.bankChart false x)ᴴ * E.bankChart false x = 1 ∧
      E.bankChart false x * (E.bankChart false x)ᴴ =
        L.carriedAtomProbeChart (ActualCurrentBank.selected x).representative DL.root *
          (L.carriedAtomProbeChart (ActualCurrentBank.selected x).representative DL.root)ᴴ := by
  let bk := bankKey (period := period) (phasePeriod := phasePeriod) DL DR false x
  let pins := physicalChannelNumbering (bankShoreColour q false)
  have chartEq : E.bankChart false x = ((E.J bk).submatrix pins id).submatrix id
      ((finCongr (E.dim_index bk)).trans (E.eX bk).symm) := by
    ext w a
    exact E.bankChart_eq false x w a
  have range : E.J bk * (E.J bk)ᴴ =
      (physicalPinChart pins * L.carriedAtomProbeChart (ActualCurrentBank.selected x).representative
        DL.root) * (physicalPinChart pins * L.carriedAtomProbeChart
          (ActualCurrentBank.selected x).representative DL.root)ᴴ := by
    rw [E.range bk]
    change (DL.labelPacketCut x).chart * (DL.labelPacketCut x).chartᴴ = _
    rw [DL.labelPacketCut_chart x]
    rfl
  obtain ⟨iso₀, range₀⟩ := pinned_chart pins (E.J bk) _ (E.iso bk) range
  obtain ⟨iso₁, range₁⟩ := reindex_chart ((E.J bk).submatrix pins id)
    ((finCongr (E.dim_index bk)).trans (E.eX bk).symm) iso₀
  rw [chartEq]
  exact ⟨iso₁, range₁.trans range₀⟩

/-- The right bank chart is an isometry onto the carried atom probe chart. -/
theorem bankChart_spec_right (x : DR.Label) :
    (E.bankChart true x)ᴴ * E.bankChart true x = 1 ∧
      E.bankChart true x * (E.bankChart true x)ᴴ =
        T.carriedAtomProbeChart (ActualCurrentBank.selected x).representative DR.root *
          (T.carriedAtomProbeChart (ActualCurrentBank.selected x).representative DR.root)ᴴ := by
  let bk := bankKey (period := period) (phasePeriod := phasePeriod) DL DR true x
  let pins := physicalChannelNumbering (bankShoreColour q true)
  have chartEq : E.bankChart true x = ((E.J bk).submatrix pins id).submatrix id
      ((finCongr (E.dim_index bk)).trans (E.eX bk).symm) := by
    ext w a
    exact E.bankChart_eq true x w a
  have range : E.J bk * (E.J bk)ᴴ =
      (physicalPinChart pins * T.carriedAtomProbeChart (ActualCurrentBank.selected x).representative
        DR.root) * (physicalPinChart pins * T.carriedAtomProbeChart
          (ActualCurrentBank.selected x).representative DR.root)ᴴ := by
    rw [E.range bk]
    change (DR.labelPacketCut x).chart * (DR.labelPacketCut x).chartᴴ = _
    rw [DR.labelPacketCut_chart x]
    rfl
  obtain ⟨iso₀, range₀⟩ := pinned_chart pins (E.J bk) _ (E.iso bk) range
  obtain ⟨iso₁, range₁⟩ := reindex_chart ((E.J bk).submatrix pins id)
    ((finCongr (E.dim_index bk)).trans (E.eX bk).symm) iso₀
  rw [chartEq]
  exact ⟨iso₁, range₁.trans range₀⟩

private theorem mate_operator_eq {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
    {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
    {A : NativePacketCut R embed u p X} (W : NativePacketPassage A side colour) :
    W.mate.operator = checkerboardMatePassage W.operator := rfl

private theorem passageBlock_checkerboardMate {X C : Type} (P : Matrix (X × C) (C × X) ℂ) (j i : C) (a b : X) :
    passageBlock (checkerboardMatePassage P) j i a b = passageBlock P i j b a := rfl

/-- **The range of the cable of a letter** (for Lemma 14.13): for every letter of the replay table (a carry,
a bank current or a pad) in either orientation `y = (k, o)` and every current `M` of the bank of the
shore `s`, there is a current `N` of the same bank such that, with the blocks `h = pass s y` of the
strand `A_s` through `y` and the coordinates `Mc`, `Nc` of the two currents (`tableBankCoord`),
the cable maps `y ⊗ M` into `N ⊗ y` (the first clause: the `Nc`-coordinates of the cable of `e_b ⊗ Mc a`
expand back to it) and its adjoint maps `N ⊗ y` into `y ⊗ M` (the second clause). The words of the
carries carry port currents. -/
theorem letterRange (s : Bool) (k : EntranceTableKey D period phasePeriod DL DR) (o : Bool)
    (M : TableBank DL DR s) :
    ∃ N : TableBank DL DR s,
      (∀ b a u v j, b < E.dim (tableLetterIndex D DL DR k) →
        a < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) → u < q → v < q →
        j < E.dim (tableLetterIndex D DL DR k) →
        ∑ n : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s N)),
          E.tableBankCoord s N n.val u v *
            (∑ u' : Fin q, ∑ v' : Fin q, star (E.tableBankCoord s N n.val u'.val v'.val) *
              ∑ a' : Fin q, ∑ b'' : Fin q,
                (∑ c : Fin (E.dim (tableLetterIndex D DL DR k)),
                  E.pass s (tableLetterIndex D DL DR k, o) b''.val v'.val j c.val *
                    E.pass s (tableLetterIndex D DL DR k, o) a'.val u'.val c.val b) *
                  E.tableBankCoord s M a a'.val b''.val) =
          ∑ a' : Fin q, ∑ b'' : Fin q,
            (∑ c : Fin (E.dim (tableLetterIndex D DL DR k)),
              E.pass s (tableLetterIndex D DL DR k, o) b''.val v j c.val *
                E.pass s (tableLetterIndex D DL DR k, o) a'.val u c.val b) *
              E.tableBankCoord s M a a'.val b''.val) ∧
      (∀ n' b'' b₀ k' j, n' < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s N) →
        b'' < E.dim (tableLetterIndex D DL DR k) → b₀ < E.dim (tableLetterIndex D DL DR k) → k' < q → j < q →
        ∑ a₀ : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M)),
          (∑ u : Fin q, ∑ v : Fin q, star (E.tableBankCoord s N n' u.val v.val) *
            ∑ a' : Fin q, ∑ e : Fin q,
              (∑ c : Fin (E.dim (tableLetterIndex D DL DR k)),
                E.pass s (tableLetterIndex D DL DR k, o) e.val v.val b'' c.val *
                  E.pass s (tableLetterIndex D DL DR k, o) a'.val u.val c.val b₀) *
                E.tableBankCoord s M a₀.val a'.val e.val) * star (E.tableBankCoord s M a₀.val k' j) =
          ∑ u : Fin q, ∑ v : Fin q, star (E.tableBankCoord s N n' u.val v.val) *
            ∑ c : Fin (E.dim (tableLetterIndex D DL DR k)),
              E.pass s (tableLetterIndex D DL DR k, o) j v.val b'' c.val *
                E.pass s (tableLetterIndex D DL DR k, o) k' u.val c.val b₀) := by
  rw [E.dim_index k]
  have readFalse := E.numberedPassage_read s k
  have readTrue (j i : Fin q) (a b : Fin (E.letter k).dim) :
      E.K.complexEmbedding (E.pass s (tableLetterIndex D DL DR k, true) j.val i.val a.val b.val) =
        passageBlock (E.numberedPassage s k).mate.operator j i a b := by
    rw [E.orientedPass_true s k, readFalse, mate_operator_eq, passageBlock_checkerboardMate]
  cases s
  · cases o
    · exact rangeFacts_of_packetPassage E.K.complexEmbedding E.K.complexEmbedding_injective E.star_emb _
        (E.numberedPassage false k) readFalse DL _ (E.tableBankCoord false) (E.bankChart false)
        (fun _ _ _ _ => rfl) (fun x => (E.bankChart_spec_left x).1) (fun x => (E.bankChart_spec_left x).2) M
    · exact rangeFacts_of_packetPassage E.K.complexEmbedding E.K.complexEmbedding_injective E.star_emb _
        (E.numberedPassage false k).mate readTrue DL _ (E.tableBankCoord false) (E.bankChart false)
        (fun _ _ _ _ => rfl) (fun x => (E.bankChart_spec_left x).1) (fun x => (E.bankChart_spec_left x).2) M
  · cases o
    · exact rangeFacts_of_packetPassage E.K.complexEmbedding E.K.complexEmbedding_injective E.star_emb _
        (E.numberedPassage true k) readFalse DR _ (E.tableBankCoord true) (E.bankChart true)
        (fun _ _ _ _ => rfl) (fun x => (E.bankChart_spec_right x).1) (fun x => (E.bankChart_spec_right x).2) M
    · exact rangeFacts_of_packetPassage E.K.complexEmbedding E.K.complexEmbedding_injective E.star_emb _
        (E.numberedPassage true k).mate readTrue DR _ (E.tableBankCoord true) (E.bankChart true)
        (fun _ _ _ _ => rfl) (fun x => (E.bankChart_spec_right x).1) (fun x => (E.bankChart_spec_right x).2) M

end EvenTableLetters

end Table

end SymPlGH.Record.Direct
