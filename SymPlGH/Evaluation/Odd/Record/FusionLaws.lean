module

public import SymPlGH.Evaluation.Odd.Record.Fusion
public import SymPlGH.Evaluation.Odd.Record.Consistency

/-!
# The laws of the fused datum

Lemma 13.19 (the passage through a word is the successive passage; the product law holds for words),
Lemma 15.17.

* `wordC_mul`: the product law of the passage through a word.
* `RecordDatum.fuse_passage_eq`: the passage of a fused letter is the passage through its word, reindexed.
* `FuseData.Laws`: the clauses of `RecordDatum.Laws` at the fused letters that are not consequences of those of the
  datum: the reader clauses of the readers of the fused letters (Lemma 15.17: the points of `J` on a pair), and the
  naturality of the nested cups and caps of the words.
* `RecordDatum.fuse_laws`: the laws of the fused datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The product law of the passage through a word** (Lemma 13.19: a word is passed by successive
passages, and the product law still holds since in passing two factors through two letters the middle two
passages are disjoint). -/
theorem wordC_mul (laws : R.Laws) : ∀ (w : List (Fin R.letters)) (y' : WordIdx R.letterDim w) (v x : R.Reg)
    (y : WordIdx R.letterDim w) (y'' : R.Reg),
    ∑ t, wordC R.passage w (y', v) (t, y) * R.mul t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, wordC R.passage w (y₁, s) (y'', y) * wordC R.passage w (y', t) (x, y₁) * R.mul v (t, s)
  | [], y', v, x, y, y'' => by
    simp only [wordC, Matrix.of_apply]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul, mul_ite]
  | a :: w, ⟨ya, yw⟩, v, x, ⟨za, zw⟩, y'' => by
    simp only [wordC, Matrix.of_apply, Fintype.sum_prod_type]
    have ih := wordC_mul laws w yw v
    calc ∑ t, (∑ r, R.passage a (ya, r) (t, za) * wordC R.passage w (yw, v) (r, zw)) * R.mul t (x, y'')
        = ∑ r, wordC R.passage w (yw, v) (r, zw) * ∑ t, R.passage a (ya, r) (t, za) * R.mul t (x, y'') := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ r, wordC R.passage w (yw, v) (r, zw) * ∑ a1, ∑ s, ∑ t, R.passage a (a1, s) (y'', za) *
            R.passage a (ya, t) (x, a1) * R.mul r (t, s) := by
          refine Finset.sum_congr rfl fun r _ => by rw [laws.passage_mul]
      _ = ∑ a1, ∑ s, ∑ t, R.passage a (a1, s) (y'', za) * R.passage a (ya, t) (x, a1) *
            ∑ r, wordC R.passage w (yw, v) (r, zw) * R.mul r (t, s) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ a1, ∑ s, ∑ t, R.passage a (a1, s) (y'', za) * R.passage a (ya, t) (x, a1) *
            ∑ w1, ∑ s', ∑ t', wordC R.passage w (w1, s') (s, zw) * wordC R.passage w (yw, t') (t, w1) *
              R.mul v (t', s') := by
          refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
          rw [ih]
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          conv_lhs => enter [2, s]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w1 _ => ?_
          conv_lhs => enter [2, s]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ => ?_
          conv_lhs => enter [2, s]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
          ring


variable (F : R.FuseData)

/-- The passage of a fused letter is the passage through its word, reindexed. -/
theorem fuse_passage_eq (k : Fin F.n) : (R.fuse F).passage k =
    (wordC R.passage (F.word k)).submatrix (Equiv.prodCongr (F.coord k) (Equiv.refl _))
      (Equiv.prodCongr (Equiv.refl _) (F.coord k)) := rfl

/-- **The clauses of the laws at the fused letters** that do not follow from those of the datum: the reader clauses
of the given readers of the fused letters (Lemma 15.17) and the naturality of their nested cups and caps. -/
structure FuseData.Laws : Prop where
  reader_left : ∀ (a : Fin F.n) i p a₀ b₀ y, ∑ t, (R.fuse F).reader a i p (t, y) * R.mul t (a₀, b₀) =
    ∑ s, ∑ y₁, R.mul p.1 (a₀, s) * (if y₁ = p.2 then 1 else 0) * (R.fuse F).reader a i (s, y₁) (b₀, y)
  reader_right : ∀ (a : Fin F.n) i, (R.fuse F).reader a i * (R.fuse F).rightAct a =
    (R.fuse F).rightAct a * ((R.fuse F).reader a i ⊗ₖ 1)
  reader_herm : ∀ (a : Fin F.n) i, R.adj ((R.fuse F).reader a i) = (R.fuse F).reader a i
  reader_orth : ∀ (a : Fin F.n) i j, (R.fuse F).reader a i * (R.fuse F).reader a j =
    if i = j then (R.fuse F).reader a i else 0
  reader_sum : ∀ a : Fin F.n, ∑ i, (R.fuse F).reader a i = 1
  reader_slotAction : ∀ (a : Fin F.n) i (g : R.Perms),
    (R.slotAction g ⊗ₖ (1 : Matrix (Fin (F.dim a)) (Fin (F.dim a)) L.K)) * (R.fuse F).reader a i =
      (R.fuse F).reader a (F.readerAct g a i) * (R.slotAction g ⊗ₖ (1 : Matrix (Fin (F.dim a)) (Fin (F.dim a)) L.K))
  cup_natural : ∀ (a : Fin F.n) (p : R.Reg × Unit) (q : WordIdx F.dim [a, F.dual a] × R.Reg),
    ∑ x, wordC (R.fuse F).passage [a, F.dual a] q (p.1, x) * (R.fuse F).cup a x p.2 =
      ∑ y, (R.fuse F).cup a q.1 y * wordC (R.fuse F).passage [] (y, q.2) p
  cap_natural : ∀ (a : Fin F.n) (p : R.Reg × WordIdx F.dim [F.dual a, a]) (q : Unit × R.Reg),
    ∑ x, wordC (R.fuse F).passage [] q (p.1, x) * (R.fuse F).cap a x p.2 =
      ∑ y, (R.fuse F).cap a q.1 y * wordC (R.fuse F).passage [F.dual a, a] (y, q.2) p

/-- The passage of a fused letter is an isometry. -/
theorem fuse_passage_unitary_left (laws : R.Laws) (k : Fin F.n) :
    (R.fuse F).adj ((R.fuse F).passage k) * (R.fuse F).passage k = 1 := by
  rw [fuse_passage_eq]
  have h := (wordPassage (R.refPassage laws) (F.word k)).cinv_c
  rw [wordPassage_cinv_eq_adj laws, wordPassage_c] at h
  change R.adj (wordC R.passage (F.word k)) * wordC R.passage (F.word k) = 1 at h
  rw [show (R.fuse F).adj ((wordC R.passage (F.word k)).submatrix (Equiv.prodCongr (F.coord k) (Equiv.refl _))
      (Equiv.prodCongr (Equiv.refl _) (F.coord k))) = (R.adj (wordC R.passage (F.word k))).submatrix
        (Equiv.prodCongr (Equiv.refl _) (F.coord k)) (Equiv.prodCongr (F.coord k) (Equiv.refl _)) from rfl,
    Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

/-- The passage of a fused letter is a coisometry. -/
theorem fuse_passage_unitary_right (laws : R.Laws) (k : Fin F.n) :
    (R.fuse F).passage k * (R.fuse F).adj ((R.fuse F).passage k) = 1 := by
  rw [fuse_passage_eq]
  have h := (wordPassage (R.refPassage laws) (F.word k)).c_cinv
  rw [wordPassage_cinv_eq_adj laws, wordPassage_c] at h
  change wordC R.passage (F.word k) * R.adj (wordC R.passage (F.word k)) = 1 at h
  rw [show (R.fuse F).adj ((wordC R.passage (F.word k)).submatrix (Equiv.prodCongr (F.coord k) (Equiv.refl _))
      (Equiv.prodCongr (Equiv.refl _) (F.coord k))) = (R.adj (wordC R.passage (F.word k))).submatrix
        (Equiv.prodCongr (Equiv.refl _) (F.coord k)) (Equiv.prodCongr (F.coord k) (Equiv.refl _)) from rfl,
    Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

/-- The passage of a fused letter passes the product of the regular algebra. -/
theorem fuse_passage_mul (laws : R.Laws) (k : Fin F.n) (y' : Fin (F.dim k)) (v x : R.Reg) (y : Fin (F.dim k))
    (y'' : R.Reg) :
    ∑ t, (R.fuse F).passage k (y', v) (t, y) * R.mul t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, (R.fuse F).passage k (y₁, s) (y'', y) * (R.fuse F).passage k (y', t) (x, y₁) *
        R.mul v (t, s) := by
  simp only [Matrix.of_apply]
  rw [wordC_mul laws]
  exact (Fintype.sum_equiv (F.coord k) _ _ fun y₁ => rfl).symm

/-- The passage of a fused letter passes the unit of the regular algebra. -/
theorem fuse_passage_unit (laws : R.Laws) (k : Fin F.n) (y' : Fin (F.dim k)) (v : R.Reg) (y : Fin (F.dim k)) :
    ∑ u, R.unit u * (R.fuse F).passage k (y', v) (u, y) = if y' = y then R.unit v else 0 := by
  simp only [Matrix.of_apply]
  rw [wordC_unit laws]
  exact if_congr (F.coord k).injective.eq_iff rfl rfl

/-- The passage of a fused letter commutes with the slot actions. -/
theorem fuse_passage_slotAction (laws : R.Laws) (k : Fin F.n) (g : R.Perms) (y' : Fin (F.dim k)) (v u : R.Reg)
    (y : Fin (F.dim k)) :
    ∑ t, (R.fuse F).passage k (y', v) (t, y) * R.slotAction g t u =
      ∑ t, R.slotAction g v t * (R.fuse F).passage k (y', t) (u, y) := by
  simp only [Matrix.of_apply]
  exact wordC_slot R R.passage (R.slotAction g) (fun a y' v u y => laws.passage_slotAction a g y' v u y) _ _ _ _ _

/-- **The laws of the fused datum**, from those of the datum and the clauses at the fused letters. -/
theorem fuse_laws (laws : R.Laws) (hF : F.Laws) : (R.fuse F).Laws where
  conj_embedding := laws.conj_embedding
  mul_assoc := laws.mul_assoc
  unit_mul := laws.unit_mul
  mul_unit := laws.mul_unit
  special := laws.special
  frobenius := laws.frobenius
  slotAction_one := laws.slotAction_one
  slotAction_mul := laws.slotAction_mul
  slotAction_unitary := laws.slotAction_unitary
  slotAction_mul_hom := laws.slotAction_mul_hom
  slotAction_unit := laws.slotAction_unit
  pi_orth := laws.pi_orth
  pi_complete := laws.pi_complete
  passage_unitary_left := fuse_passage_unitary_left F laws
  passage_unitary_right := fuse_passage_unitary_right F laws
  passage_mul := fuse_passage_mul F laws
  passage_unit := fuse_passage_unit F laws
  passage_slotAction k g := fuse_passage_slotAction F laws k g
  reader_left := hF.reader_left
  reader_right := hF.reader_right
  reader_herm := hF.reader_herm
  reader_orth := hF.reader_orth
  reader_sum := hF.reader_sum
  reader_slotAction := hF.reader_slotAction
  cup_natural := hF.cup_natural
  cap_natural := hF.cap_natural
  root_central := laws.root_central
  root_idem := laws.root_idem
  reading_mul := laws.reading_mul
  reading_unit := laws.reading_unit
  reading_star := laws.reading_star
  reading_root := laws.reading_root

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
