module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireDatum
public import SymPlGH.Evaluation.Odd.Record.Snake
public import SymPlGH.Evaluation.Odd.Record.StandardBends
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjoint
public import SymPlGH.Evaluation.Odd.Record.OldFrameWire

@[expose] public section

attribute [local simp] Function.swap

/-!
# The wire letters read off a letter of a datum (Lemma 15.17)

Lemma 15.17 (the wire, with `S := eF_A(V)`, `S_c := z_c F_R(V)`; (d) the leg expansion `V → V^v ⊗ V`).

When the wire `V` of Lemma 15.17 is a letter `x` of a record datum, the wire letters `V`, `V^v` are the letter `x` and
its
dual, read in the coordinates of `x` (`RecordDatum.letterWire`): the dual letter has the dimension of `x` and the dual
of the dual is `x`, and the coordinates of `x^v` and of `x^vv` are identified with those of `x` (`dualCast`,
`ddCast`). The datum with the wire letters adjoined carries a copy of `x` and of its dual.

* `RecordDatum.letterWire_laws`: the laws of the wire letters, from the laws of the datum, its snake identities and
  its standard bends, at `x` and at its dual.
* `chargedWire`, `chargedWire_laws`: at the charged datum the wire `V` of Lemma 15.17 is the charged letter `l(s, −1)`,
  whose carrier is the leg expanded by the coupon `l(s, −1) → l(s, 1) l(s, −1)`, and `V^v` is its dual `l(s, 1)`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (x : Fin R.letters)
  (hdim : R.letterDim (R.dual x) = R.letterDim x) (hdd : R.dual (R.dual x) = x)

/-- The coordinates of the dual letter, identified with those of `x`. -/
def dualCast : Fin (R.letterDim x) ≃ Fin (R.letterDim (R.dual x)) := finCongr hdim.symm

/-- The coordinates of the dual of the dual letter, identified with those of `x`. -/
def ddCast : Fin (R.letterDim x) ≃ Fin (R.letterDim (R.dual (R.dual x))) :=
  finCongr (congrArg R.letterDim hdd).symm

/-- **The wire letters read off the letter `x` and its dual** (Lemma 15.17). -/
def letterWire : R.WireLetters where
  dim := R.letterDim x
  sort := R.letterSort x
  sortDual := R.letterSort (R.dual x)
  readerSys := R.readerSys x
  readerSysDual := R.readerSys (R.dual x)
  pass := R.passage x
  passDual := (R.passage (R.dual x)).submatrix (Prod.map (R.dualCast x hdim) id) (Prod.map id (R.dualCast x hdim))
  reader := R.reader x
  readerDual i := (R.reader (R.dual x) i).submatrix (Prod.map id (R.dualCast x hdim))
    (Prod.map id (R.dualCast x hdim))
  cup := (R.cup x).submatrix (fun p => (p.1, (R.dualCast x hdim p.2.1, ()))) id
  cupDual := (R.cup (R.dual x)).submatrix (fun p => (R.dualCast x hdim p.1, (R.ddCast x hdd p.2.1, ()))) id
  cap := (R.cap x).submatrix id (fun p => (R.dualCast x hdim p.1, (p.2.1, ())))
  capDual := (R.cap (R.dual x)).submatrix id (fun p => (R.ddCast x hdd p.1, (R.dualCast x hdim p.2.1, ())))

/-! ## The laws at the dual letter, read in the coordinates of `x` -/

/-- The passage of the dual letter in the coordinates of `x` is unitary, first form. -/
theorem letterWire_passDual_unitary_left (laws : R.Laws) :
    R.adj (R.letterWire x hdim hdd).passDual * (R.letterWire x hdim hdd).passDual = 1 := by
  change R.adj ((R.passage (R.dual x)).submatrix (Equiv.prodCongr (R.dualCast x hdim) (Equiv.refl _))
      (Equiv.prodCongr (Equiv.refl _) (R.dualCast x hdim))) *
    (R.passage (R.dual x)).submatrix (Equiv.prodCongr (R.dualCast x hdim) (Equiv.refl _))
      (Equiv.prodCongr (Equiv.refl _) (R.dualCast x hdim)) = 1
  rw [adj_submatrix, Matrix.submatrix_mul_equiv, laws.passage_unitary_left, Matrix.submatrix_one_equiv]

/-- The passage of the dual letter in the coordinates of `x` is unitary, second form. -/
theorem letterWire_passDual_unitary_right (laws : R.Laws) :
    (R.letterWire x hdim hdd).passDual * R.adj (R.letterWire x hdim hdd).passDual = 1 := by
  change (R.passage (R.dual x)).submatrix (Equiv.prodCongr (R.dualCast x hdim) (Equiv.refl _))
      (Equiv.prodCongr (Equiv.refl _) (R.dualCast x hdim)) *
    R.adj ((R.passage (R.dual x)).submatrix (Equiv.prodCongr (R.dualCast x hdim) (Equiv.refl _))
      (Equiv.prodCongr (Equiv.refl _) (R.dualCast x hdim))) = 1
  rw [adj_submatrix, Matrix.submatrix_mul_equiv, laws.passage_unitary_right, Matrix.submatrix_one_equiv]

/-- The passage of the dual letter in the coordinates of `x`, entrywise. -/
theorem letterWire_passDual_apply (y' : Fin (R.letterDim x)) (v u : R.Reg) (y : Fin (R.letterDim x)) :
    (R.letterWire x hdim hdd).passDual (y', v) (u, y) =
      R.passage (R.dual x) (R.dualCast x hdim y', v) (u, R.dualCast x hdim y) :=
  rfl

/-- The product law of the passage of the dual letter in the coordinates of `x`. -/
theorem letterWire_passDual_mul (laws : R.Laws) (y' : Fin (R.letterDim x)) (v a : R.Reg) (y : Fin (R.letterDim x))
    (y'' : R.Reg) :
    ∑ t, (R.letterWire x hdim hdd).passDual (y', v) (t, y) * R.mul t (a, y'') =
      ∑ y₁, ∑ s, ∑ t, (R.letterWire x hdim hdd).passDual (y₁, s) (y'', y) *
        (R.letterWire x hdim hdd).passDual (y', t) (a, y₁) * R.mul v (t, s) := by
  simp only [letterWire_passDual_apply]
  rw [laws.passage_mul (R.dual x) (R.dualCast x hdim y') v a (R.dualCast x hdim y) y'']
  exact (Equiv.sum_comp (R.dualCast x hdim) _).symm

/-- The unit law of the passage of the dual letter in the coordinates of `x`. -/
theorem letterWire_passDual_unit (laws : R.Laws) (y' : Fin (R.letterDim x)) (v : R.Reg) (y : Fin (R.letterDim x)) :
    ∑ u, R.unit u * (R.letterWire x hdim hdd).passDual (y', v) (u, y) = if y' = y then R.unit v else 0 := by
  simp only [letterWire_passDual_apply]
  rw [laws.passage_unit (R.dual x) (R.dualCast x hdim y') v (R.dualCast x hdim y)]
  simp only [(R.dualCast x hdim).injective.eq_iff]

/-- The slot naturality of the passage of the dual letter in the coordinates of `x`. -/
theorem letterWire_passDual_slotAction (laws : R.Laws) (g : R.Perms) (y' : Fin (R.letterDim x)) (v u : R.Reg)
    (y : Fin (R.letterDim x)) :
    ∑ t, (R.letterWire x hdim hdd).passDual (y', v) (t, y) * R.slotAction g t u =
      ∑ t, R.slotAction g v t * (R.letterWire x hdim hdd).passDual (y', t) (u, y) := by
  simp only [letterWire_passDual_apply]
  exact laws.passage_slotAction (R.dual x) g (R.dualCast x hdim y') v u (R.dualCast x hdim y)

/-- The reindexing of the coordinates of the dual letter, on a regular coordinate and a letter coordinate. -/
abbrev dualIdx : R.Reg × Fin (R.letterDim x) ≃ R.Reg × Fin (R.letterDim (R.dual x)) :=
  Equiv.prodCongr (Equiv.refl _) (R.dualCast x hdim)

/-- The readers of the dual letter in the coordinates of `x` are self-adjoint. -/
theorem letterWire_readerDual_herm (laws : R.Laws) (i : Fin (R.readerCount (R.dual x))) :
    R.adj ((R.letterWire x hdim hdd).readerDual i) = (R.letterWire x hdim hdd).readerDual i := by
  change R.adj ((R.reader (R.dual x) i).submatrix (R.dualIdx x hdim) (R.dualIdx x hdim)) =
    (R.reader (R.dual x) i).submatrix (R.dualIdx x hdim) (R.dualIdx x hdim)
  rw [adj_submatrix, laws.reader_herm]

/-- The readers of the dual letter in the coordinates of `x` are orthogonal idempotents. -/
theorem letterWire_readerDual_orth (laws : R.Laws) (i j : Fin (R.readerCount (R.dual x))) :
    (R.letterWire x hdim hdd).readerDual i * (R.letterWire x hdim hdd).readerDual j =
      if i = j then (R.letterWire x hdim hdd).readerDual i else 0 := by
  change (R.reader (R.dual x) i).submatrix (R.dualIdx x hdim) (R.dualIdx x hdim) *
      (R.reader (R.dual x) j).submatrix (R.dualIdx x hdim) (R.dualIdx x hdim) =
    if i = j then (R.reader (R.dual x) i).submatrix (R.dualIdx x hdim) (R.dualIdx x hdim) else 0
  rw [Matrix.submatrix_mul_equiv, laws.reader_orth]
  split_ifs <;> simp

/-- The readers of the dual letter in the coordinates of `x` sum to the identity. -/
theorem letterWire_readerDual_sum (laws : R.Laws) :
    ∑ i, (R.letterWire x hdim hdd).readerDual i = 1 := by
  change ∑ i, (R.reader (R.dual x) i).submatrix (R.dualIdx x hdim) (R.dualIdx x hdim) = 1
  have h : ∑ i, (R.reader (R.dual x) i).submatrix (R.dualIdx x hdim) (R.dualIdx x hdim) =
      (∑ i, R.reader (R.dual x) i).submatrix (R.dualIdx x hdim) (R.dualIdx x hdim) := by
    ext p q; simp [Matrix.sum_apply]
  rw [h, laws.reader_sum, Matrix.submatrix_one_equiv]

/-- The readers of the dual letter in the coordinates of `x` are left module maps. -/
theorem letterWire_readerDual_left (laws : R.Laws) (i : Fin (R.readerCount (R.dual x)))
    (p : R.Reg × Fin (R.letterDim x)) (a₀ b₀ : R.Reg) (y : Fin (R.letterDim x)) :
    ∑ t, (R.letterWire x hdim hdd).readerDual i p (t, y) * R.mul t (a₀, b₀) =
      ∑ s, ∑ y₁, R.mul p.1 (a₀, s) * (if y₁ = p.2 then 1 else 0) *
        (R.letterWire x hdim hdd).readerDual i (s, y₁) (b₀, y) := by
  change ∑ t, R.reader (R.dual x) i (p.1, R.dualCast x hdim p.2) (t, R.dualCast x hdim y) * R.mul t (a₀, b₀) =
    ∑ s, ∑ y₁, R.mul p.1 (a₀, s) * (if y₁ = p.2 then 1 else 0) *
      R.reader (R.dual x) i (s, R.dualCast x hdim y₁) (b₀, R.dualCast x hdim y)
  rw [laws.reader_left (R.dual x) i (p.1, R.dualCast x hdim p.2) a₀ b₀ (R.dualCast x hdim y)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Equiv.sum_comp (R.dualCast x hdim)]
  simp only [(R.dualCast x hdim).injective.eq_iff]

/-- The identity on the coordinates of `x`, read on the coordinates of the dual letter. -/
theorem kron_one_dualIdx (M : Matrix R.Reg R.Reg L.K) :
    (M ⊗ₖ (1 : Matrix (Fin (R.letterDim x)) (Fin (R.letterDim x)) L.K)) =
      (M ⊗ₖ (1 : Matrix (Fin (R.letterDim (R.dual x))) (Fin (R.letterDim (R.dual x))) L.K)).submatrix
        (R.dualIdx x hdim) (R.dualIdx x hdim) := by
  ext ⟨r, i⟩ ⟨r', i'⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, (R.dualCast x hdim).injective.eq_iff]

/-- The readers of the dual letter in the coordinates of `x` are transported by the slot permutations. -/
theorem letterWire_readerDual_slotAction (laws : R.Laws) (i : Fin (R.readerCount (R.dual x))) (g : R.Perms) :
    (R.slotAction g ⊗ₖ
        (1 : Matrix (Fin (R.letterWire x hdim hdd).dim) (Fin (R.letterWire x hdim hdd).dim) L.K)) *
        (R.letterWire x hdim hdd).readerDual i =
      (R.letterWire x hdim hdd).readerDual (R.readerAct g (R.dual x) i) *
        (R.slotAction g ⊗ₖ
          (1 : Matrix (Fin (R.letterWire x hdim hdd).dim) (Fin (R.letterWire x hdim hdd).dim) L.K)) := by
  change (R.slotAction g ⊗ₖ (1 : Matrix (Fin (R.letterDim x)) (Fin (R.letterDim x)) L.K)) *
      (R.reader (R.dual x) i).submatrix (R.dualIdx x hdim) (R.dualIdx x hdim) =
    (R.reader (R.dual x) (R.readerAct g (R.dual x) i)).submatrix (R.dualIdx x hdim) (R.dualIdx x hdim) *
      (R.slotAction g ⊗ₖ (1 : Matrix (Fin (R.letterDim x)) (Fin (R.letterDim x)) L.K))
  rw [kron_one_dualIdx, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, laws.reader_slotAction]

/-- A reindexed reader, tensored with the identity on the reference. -/
theorem submatrix_dualIdx_kron_one
    (M : Matrix (R.Reg × Fin (R.letterDim (R.dual x))) (R.Reg × Fin (R.letterDim (R.dual x))) L.K) :
    (M.submatrix (R.dualIdx x hdim) (R.dualIdx x hdim) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) =
      (M ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)).submatrix (Equiv.prodCongr (R.dualIdx x hdim) (Equiv.refl R.Reg))
        (Equiv.prodCongr (R.dualIdx x hdim) (Equiv.refl R.Reg)) := by
  ext p q
  rfl

/-- The right action of the reference at the dual wire letter, read off that at the dual letter. -/
theorem letterWire_rightAct_wireDual :
    (R.adjoinWire (R.letterWire x hdim hdd)).rightAct wireDual =
      (R.rightAct (R.dual x)).submatrix (R.dualIdx x hdim) (Equiv.prodCongr (R.dualIdx x hdim) (Equiv.refl R.Reg)) := by
  ext p q
  rfl

/-- The readers of the dual letter in the coordinates of `x` are right module maps. -/
theorem letterWire_readerDual_right (laws : R.Laws) (i : Fin (R.readerCount (R.dual x))) :
    (R.adjoinWire (R.letterWire x hdim hdd)).reader wireDual i *
        (R.adjoinWire (R.letterWire x hdim hdd)).rightAct wireDual =
      (R.adjoinWire (R.letterWire x hdim hdd)).rightAct wireDual *
        ((R.adjoinWire (R.letterWire x hdim hdd)).reader wireDual i ⊗ₖ 1) := by
  rw [letterWire_rightAct_wireDual]
  change (R.reader (R.dual x) i).submatrix (R.dualIdx x hdim) (R.dualIdx x hdim) *
      (R.rightAct (R.dual x)).submatrix (R.dualIdx x hdim) (Equiv.prodCongr (R.dualIdx x hdim) (Equiv.refl R.Reg)) =
    (R.rightAct (R.dual x)).submatrix (R.dualIdx x hdim) (Equiv.prodCongr (R.dualIdx x hdim) (Equiv.refl R.Reg)) *
      ((R.reader (R.dual x) i).submatrix (R.dualIdx x hdim) (R.dualIdx x hdim) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K))
  rw [submatrix_dualIdx_kron_one, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, laws.reader_right]
  exact rfl

/-! ## The bends of the wire letters -/

/-- The coordinates of a word of two letters, read on pairs of coordinates of one letter. -/
def letterPairIdx {d : ℕ} (a b : Fin R.letters) (ea : Fin d ≃ Fin (R.letterDim a)) (eb : Fin d ≃ Fin (R.letterDim b)) :
    Fin d × (Fin d × Unit) ≃ WordIdx R.letterDim [a, b] :=
  Equiv.prodCongr ea (Equiv.prodCongr eb (Equiv.refl Unit))

/-- The passage of the dual of the dual letter, read in the coordinates of `x`. -/
theorem passage_ddCast (i : Fin (R.letterDim x)) (t u : R.Reg) (j : Fin (R.letterDim x)) :
    R.passage (R.dual (R.dual x)) (R.ddCast x hdd i, t) (u, R.ddCast x hdd j) = R.passage x (i, t) (u, j) := by
  have key : ∀ (b : Fin R.letters) (h : b = x),
      R.passage b (finCongr (congrArg R.letterDim h).symm i, t) (u, finCongr (congrArg R.letterDim h).symm j) =
        R.passage x (i, t) (u, j) := by
    rintro b rfl
    rfl
  exact key _ hdd

/-- The passage through the word `V^v V`, read off the passage through `x^v x^vv`. -/
theorem letterWire_wordC_cupDual (i j : Fin (R.letterDim x)) (u v : R.Reg) (z₁ z₂ : Fin (R.letterDim x)) :
    wordC (R.adjoinWire (R.letterWire x hdim hdd)).passage [wireDual, wire] ((i, (j, ())), u) (v, (z₁, (z₂, ()))) =
      wordC R.passage [R.dual x, R.dual (R.dual x)] ((R.dualCast x hdim i, (R.ddCast x hdd j, ())), u)
        (v, (R.dualCast x hdim z₁, (R.ddCast x hdd z₂, ()))) := by
  show (∑ t, R.passage (R.dual x) (R.dualCast x hdim i, t) (v, R.dualCast x hdim z₁) *
      ∑ t', R.passage x (j, t') (t, z₂) * (if u = t' then (1 : L.K) else 0)) =
    ∑ t, R.passage (R.dual x) (R.dualCast x hdim i, t) (v, R.dualCast x hdim z₁) *
      ∑ t', R.passage (R.dual (R.dual x)) (R.ddCast x hdd j, t') (t, R.ddCast x hdd z₂) *
        (if u = t' then (1 : L.K) else 0)
  simp only [R.passage_ddCast x hdd]

/-- The passage through the word `V V^v`, read off the passage through `x^vv x^v`. -/
theorem letterWire_wordC_capDual (z₁ z₂ : Fin (R.letterDim x)) (u v : R.Reg) (i j : Fin (R.letterDim x)) :
    wordC (R.adjoinWire (R.letterWire x hdim hdd)).passage [wire, wireDual] ((z₁, (z₂, ())), u) (v, (i, (j, ()))) =
      wordC R.passage [R.dual (R.dual x), R.dual x] ((R.ddCast x hdd z₁, (R.dualCast x hdim z₂, ())), u)
        (v, (R.ddCast x hdd i, (R.dualCast x hdim j, ()))) := by
  show (∑ t, R.passage x (z₁, t) (v, i) *
      ∑ t', R.passage (R.dual x) (R.dualCast x hdim z₂, t') (t, R.dualCast x hdim j) *
        (if u = t' then (1 : L.K) else 0)) =
    ∑ t, R.passage (R.dual (R.dual x)) (R.ddCast x hdd z₁, t) (v, R.ddCast x hdd i) *
      ∑ t', R.passage (R.dual x) (R.dualCast x hdim z₂, t') (t, R.dualCast x hdim j) *
        (if u = t' then (1 : L.K) else 0)
  simp only [R.passage_ddCast x hdd]

/-- The cup of `V` is natural. -/
theorem letterWire_cup_natural (laws : R.Laws) (p : (R.adjoinWire (R.letterWire x hdim hdd)).Reg × Unit)
    (q : WordIdx (R.adjoinWire (R.letterWire x hdim hdd)).letterDim [wire, wireDual] ×
      (R.adjoinWire (R.letterWire x hdim hdd)).Reg) :
    ∑ z, wordC (R.adjoinWire (R.letterWire x hdim hdd)).passage [wire, wireDual] q (p.1, z) *
        (R.adjoinWire (R.letterWire x hdim hdd)).cup wire z p.2 =
      ∑ y, (R.adjoinWire (R.letterWire x hdim hdd)).cup wire q.1 y *
        wordC (R.adjoinWire (R.letterWire x hdim hdd)).passage [] (y, q.2) p := by
  refine (Fintype.sum_equiv (R.letterPairIdx x (R.dual x) (Equiv.refl _) (R.dualCast x hdim)) _ _ ?_).trans
    (laws.cup_natural x p (R.letterPairIdx x (R.dual x) (Equiv.refl _) (R.dualCast x hdim) q.1, q.2))
  intro z
  rfl

/-- The cap of `V` is natural. -/
theorem letterWire_cap_natural (laws : R.Laws)
    (p : (R.adjoinWire (R.letterWire x hdim hdd)).Reg ×
      WordIdx (R.adjoinWire (R.letterWire x hdim hdd)).letterDim [wireDual, wire])
    (q : Unit × (R.adjoinWire (R.letterWire x hdim hdd)).Reg) :
    ∑ z, wordC (R.adjoinWire (R.letterWire x hdim hdd)).passage [] q (p.1, z) *
        (R.adjoinWire (R.letterWire x hdim hdd)).cap wire z p.2 =
      ∑ y, (R.adjoinWire (R.letterWire x hdim hdd)).cap wire q.1 y *
        wordC (R.adjoinWire (R.letterWire x hdim hdd)).passage [wireDual, wire] (y, q.2) p := by
  refine (laws.cap_natural x (p.1, R.letterPairIdx (R.dual x) x (R.dualCast x hdim) (Equiv.refl _) p.2) q).trans
    (Fintype.sum_equiv (R.letterPairIdx (R.dual x) x (R.dualCast x hdim) (Equiv.refl _)) _ _ ?_).symm
  intro z
  rfl

/-- The cup of `V^v` is natural. -/
theorem letterWire_cup_natural_dual (laws : R.Laws) (p : (R.adjoinWire (R.letterWire x hdim hdd)).Reg × Unit)
    (q : WordIdx (R.adjoinWire (R.letterWire x hdim hdd)).letterDim [wireDual, wire] ×
      (R.adjoinWire (R.letterWire x hdim hdd)).Reg) :
    ∑ z, wordC (R.adjoinWire (R.letterWire x hdim hdd)).passage [wireDual, wire] q (p.1, z) *
        (R.adjoinWire (R.letterWire x hdim hdd)).cup wireDual z p.2 =
      ∑ y, (R.adjoinWire (R.letterWire x hdim hdd)).cup wireDual q.1 y *
        wordC (R.adjoinWire (R.letterWire x hdim hdd)).passage [] (y, q.2) p := by
  obtain ⟨v, ⟨⟩⟩ := p
  obtain ⟨⟨i, ⟨j, ⟨⟩⟩⟩, u⟩ := q
  refine (Fintype.sum_equiv (R.letterPairIdx (R.dual x) (R.dual (R.dual x)) (R.dualCast x hdim) (R.ddCast x hdd))
    _ _ ?_).trans (laws.cup_natural (R.dual x) (v, ())
      (R.letterPairIdx (R.dual x) (R.dual (R.dual x)) (R.dualCast x hdim) (R.ddCast x hdd) (i, (j, ())), u))
  rintro ⟨z₁, ⟨z₂, ⟨⟩⟩⟩
  exact congrArg (· * _) (R.letterWire_wordC_cupDual x hdim hdd i j u v z₁ z₂)

/-- The cap of `V^v` is natural. -/
theorem letterWire_cap_natural_dual (laws : R.Laws)
    (p : (R.adjoinWire (R.letterWire x hdim hdd)).Reg ×
      WordIdx (R.adjoinWire (R.letterWire x hdim hdd)).letterDim [wire, wireDual])
    (q : Unit × (R.adjoinWire (R.letterWire x hdim hdd)).Reg) :
    ∑ z, wordC (R.adjoinWire (R.letterWire x hdim hdd)).passage [] q (p.1, z) *
        (R.adjoinWire (R.letterWire x hdim hdd)).cap wireDual z p.2 =
      ∑ y, (R.adjoinWire (R.letterWire x hdim hdd)).cap wireDual q.1 y *
        wordC (R.adjoinWire (R.letterWire x hdim hdd)).passage [wire, wireDual] (y, q.2) p := by
  obtain ⟨v, ⟨i, ⟨j, ⟨⟩⟩⟩⟩ := p
  obtain ⟨⟨⟩, u⟩ := q
  refine (laws.cap_natural (R.dual x)
    (v, R.letterPairIdx (R.dual (R.dual x)) (R.dual x) (R.ddCast x hdd) (R.dualCast x hdim) (i, (j, ()))) ((), u)).trans
    (Fintype.sum_equiv (R.letterPairIdx (R.dual (R.dual x)) (R.dual x) (R.ddCast x hdd) (R.dualCast x hdim))
      _ _ ?_).symm
  rintro ⟨z₁, ⟨z₂, ⟨⟩⟩⟩
  exact congrArg (_ * ·) (R.letterWire_wordC_capDual x hdim hdd z₁ z₂ u v i j)

/-- The snake identity of `V`, first form. -/
theorem letterWire_snake_left (hs : R.Snake) (z z' : Fin (R.letterDim x)) :
    ∑ y : Fin (R.letterDim x), (R.letterWire x hdim hdd).cup (z, (y, ())) () *
      (R.letterWire x hdim hdd).cap () (y, (z', ())) = if z = z' then 1 else 0 :=
  (Equiv.sum_comp (R.dualCast x hdim) fun y => R.cup x (z, (y, ())) () * R.cap x () (y, (z', ()))).trans
    (hs.snake_left x z z')

/-- The snake identity of `V`, second form. -/
theorem letterWire_snake_right (hs : R.Snake) (y y' : Fin (R.letterDim x)) :
    ∑ z : Fin (R.letterDim x), (R.letterWire x hdim hdd).cap () (y, (z, ())) *
      (R.letterWire x hdim hdd).cup (z, (y', ())) () = if y = y' then 1 else 0 := by
  refine (hs.snake_right x (R.dualCast x hdim y) (R.dualCast x hdim y')).trans ?_
  simp only [(R.dualCast x hdim).injective.eq_iff]

/-- The snake identity of `V^v`, first form. -/
theorem letterWire_snake_left_dual (hs : R.Snake) (z z' : Fin (R.letterDim x)) :
    ∑ y : Fin (R.letterDim x), (R.letterWire x hdim hdd).cupDual (z, (y, ())) () *
      (R.letterWire x hdim hdd).capDual () (y, (z', ())) = if z = z' then 1 else 0 := by
  refine ((Equiv.sum_comp (R.ddCast x hdd) fun y => R.cup (R.dual x) (R.dualCast x hdim z, (y, ())) () *
    R.cap (R.dual x) () (y, (R.dualCast x hdim z', ()))).trans (hs.snake_left (R.dual x) _ _)).trans ?_
  simp only [(R.dualCast x hdim).injective.eq_iff]

/-- The snake identity of `V^v`, second form. -/
theorem letterWire_snake_right_dual (hs : R.Snake) (y y' : Fin (R.letterDim x)) :
    ∑ z : Fin (R.letterDim x), (R.letterWire x hdim hdd).capDual () (y, (z, ())) *
      (R.letterWire x hdim hdd).cupDual (z, (y', ())) () = if y = y' then 1 else 0 := by
  refine ((Equiv.sum_comp (R.dualCast x hdim) fun z => R.cap (R.dual x) () (R.ddCast x hdd y, (z, ())) *
    R.cup (R.dual x) (z, (R.ddCast x hdd y', ())) ()).trans (hs.snake_right (R.dual x) _ _)).trans ?_
  simp only [(R.ddCast x hdd).injective.eq_iff]

/-- **The laws of the wire letters read off a letter** (for Lemma 15.23): the laws of the datum at `x` and at its dual,
with the snake identities and the standard bends there. -/
theorem letterWire_laws (laws : R.Laws) (hs : R.Snake) (hb : R.StandardBends) :
    (R.letterWire x hdim hdd).Laws where
  passage_unitary_left a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact laws.passage_unitary_left x
    · exact R.letterWire_passDual_unitary_left x hdim hdd laws
  passage_unitary_right a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact laws.passage_unitary_right x
    · exact R.letterWire_passDual_unitary_right x hdim hdd laws
  passage_mul a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact laws.passage_mul x
    · exact R.letterWire_passDual_mul x hdim hdd laws
  passage_unit a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact laws.passage_unit x
    · exact R.letterWire_passDual_unit x hdim hdd laws
  passage_slotAction a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact laws.passage_slotAction x
    · exact R.letterWire_passDual_slotAction x hdim hdd laws
  reader_left a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact laws.reader_left x
    · exact R.letterWire_readerDual_left x hdim hdd laws
  reader_right a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact laws.reader_right x
    · exact R.letterWire_readerDual_right x hdim hdd laws
  reader_herm a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact laws.reader_herm x
    · exact R.letterWire_readerDual_herm x hdim hdd laws
  reader_orth a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact laws.reader_orth x
    · exact R.letterWire_readerDual_orth x hdim hdd laws
  reader_sum a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact laws.reader_sum x
    · exact R.letterWire_readerDual_sum x hdim hdd laws
  reader_slotAction a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact laws.reader_slotAction x
    · exact R.letterWire_readerDual_slotAction x hdim hdd laws
  cup_natural a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact R.letterWire_cup_natural x hdim hdd laws
    · exact R.letterWire_cup_natural_dual x hdim hdd laws
  cap_natural a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact R.letterWire_cap_natural x hdim hdd laws
    · exact R.letterWire_cap_natural_dual x hdim hdd laws
  snake_left a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact R.letterWire_snake_left x hdim hdd hs
    · exact R.letterWire_snake_left_dual x hdim hdd hs
  snake_right a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact R.letterWire_snake_right x hdim hdd hs
    · exact R.letterWire_snake_right_dual x hdim hdd hs
  standard a ha := by
    rcases wire_mem_cases ha with rfl | rfl
    · exact fun y z => hb x (R.dualCast x hdim y) z
    · exact fun y z => hb (R.dual x) (R.ddCast x hdd y) (R.dualCast x hdim z)

end RecordDatum

section Charged

open SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted

variable (N : ℕ) [NeZero N] {q : ℕ} (Pr : Presentation q q) (Res : ResiduePalette Pr)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (V W : ℕ → F.Carrier (Fin q))
  (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
  (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (letterSort : Fin (2 * N) → σ)
  (rd : ∀ a, F.Reader (chargedCarrier N V W a) (letterSort a)) (h e : Fin k → ℂ)
  (L : ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K)

end Charged

end SymPlGH.Evaluation.Odd.Record
