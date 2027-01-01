module

public import SymPlGH.Evaluation.Odd.Record.FusionLaws

/-!
# The cups and caps of the fused letters pass the reference

Section 15 (the cups and caps of a pair pass the reference), Lemma 15.17.

The nested cup and cap of a word pass the reference (`cupMat_natural`, `capMat_natural`), by induction on the word from
the cups and caps of its letters; so the cups and caps of the fused letters pass the reference (`fuse_cup_natural`,
`fuse_cap_natural`), and the laws of the fused datum need only the reader clauses of the readers of the fused letters
(`FuseData.ReaderLaws`, `fuse_laws_of_readers`).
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

/-- The passage through a word read along an equality of words. -/
theorem wordC_castIdx {w w' : List (Fin R.letters)} (h : w = w') (y : WordIdx R.letterDim w) (v u : R.Reg)
    (x : WordIdx R.letterDim w) :
    wordC R.passage w' (cast (congrArg (WordIdx R.letterDim) h) y, v) (u, cast (congrArg (WordIdx R.letterDim) h) x) =
      wordC R.passage w (y, v) (u, x) := by
  subst h; rfl

/-- The passage through `(a w)^v = w^v a^v`. -/
theorem wordC_revDual_cons (a : Fin R.letters) (w : List (Fin R.letters)) (y : WordIdx R.letterDim (R.revDual (a :: w)))
    (v t : R.Reg) (x : WordIdx R.letterDim (R.revDual (a :: w))) :
    wordC R.passage (R.revDual (a :: w)) (y, v) (t, x) =
      ∑ r, wordC R.passage (R.revDual w) ((R.revSplit a w y).1, r) (t, (R.revSplit a w x).1) *
        R.passage (R.dual a) ((R.revSplit a w y).2, v) (r, (R.revSplit a w x).2) := by
  rw [← wordC_castIdx (revDual_cons a w) y v t x, wordC_append]
  refine Finset.sum_congr rfl fun r _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  simp only [wordC, Matrix.of_apply]
  rw [Finset.sum_eq_single v]
  · simp only [ite_true, mul_one]
    rfl
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- The cup of a letter passes the reference, in coordinates. -/
theorem cup_pass (laws : R.Laws) (a : Fin R.letters) (za : Fin (R.letterDim a)) (z2a : Fin (R.letterDim (R.dual a)))
    (v u : R.Reg) :
    ∑ xa, ∑ x2a, ∑ s, R.passage a (za, s) (u, xa) * R.passage (R.dual a) (z2a, v) (s, x2a) *
      R.cup a (xa, (x2a, ())) () = if v = u then R.cup a (za, (z2a, ())) () else 0 := by
  have h := laws.cup_natural a (u, ()) ((za, (z2a, ())), v)
  simp only [wordC, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul] at h
  exact h

/-- **The nested cup of a word passes the reference** (from the letter cups, Section 15). -/
theorem cupMat_natural (laws : R.Laws) : ∀ (w : List (Fin R.letters)) (z1 : WordIdx R.letterDim w)
    (z2 : WordIdx R.letterDim (R.revDual w)) (v u : R.Reg),
    ∑ x1, ∑ x2, (∑ t, wordC R.passage w (z1, t) (u, x1) * wordC R.passage (R.revDual w) (z2, v) (t, x2)) *
      R.cupMat w x1 x2 = if v = u then R.cupMat w z1 z2 else 0
  | [], z1, z2, v, u => by
    show ∑ x1 : Unit, ∑ x2 : Unit, (∑ t, (if t = u then (1 : L.K) else 0) * (if v = t then 1 else 0)) *
      (1 : Matrix Unit Unit L.K) x1 x2 = if v = u then (1 : Matrix Unit Unit L.K) z1 z2 else 0
    rcases z1 with ⟨⟩
    rcases z2 with ⟨⟩
    simp only [Fintype.sum_unique, Matrix.one_apply_eq, mul_one, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | a :: w, ⟨za, zw⟩, z2, v, u => by
    have ih := cupMat_natural laws w zw (R.revSplit a w z2).1
    rw [Fintype.sum_prod_type]
    have hre : ∀ (xa : Fin (R.letterDim a)) (xw : WordIdx R.letterDim w),
        ∑ x2 : WordIdx R.letterDim (R.revDual (a :: w)),
          (∑ t, wordC R.passage (a :: w) ((za, zw), t) (u, (xa, xw)) *
            wordC R.passage (R.revDual (a :: w)) (z2, v) (t, x2)) * R.cupMat (a :: w) (xa, xw) x2 =
        ∑ x2w, ∑ x2a, ∑ t, ∑ s, ∑ r, R.passage a (za, s) (u, xa) * wordC R.passage w (zw, t) (s, xw) *
          (wordC R.passage (R.revDual w) ((R.revSplit a w z2).1, r) (t, x2w) *
            R.passage (R.dual a) ((R.revSplit a w z2).2, v) (r, x2a)) *
          (R.cup a (xa, (x2a, ())) () * R.cupMat w xw x2w) := by
      intro xa xw
      rw [← Fintype.sum_equiv (R.revSplit a w).symm (fun p => (∑ t, wordC R.passage (a :: w) ((za, zw), t) (u, (xa, xw)) *
            wordC R.passage (R.revDual (a :: w)) (z2, v) (t, (R.revSplit a w).symm p)) *
              R.cupMat (a :: w) (xa, xw) ((R.revSplit a w).symm p)) _ fun p => rfl, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x2w _ => ?_
      refine Finset.sum_congr rfl fun x2a _ => ?_
      simp only [wordC_revDual_cons, Equiv.apply_symm_apply]
      simp only [wordC, Matrix.of_apply, cupMat, Equiv.apply_symm_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
    simp only [hre]
    -- reorder [xw x2w x2a t s r] to [x2a s r xw x2w t] under xa
    conv_lhs => enter [2, xa, 2, xw]; rw [Finset.sum_comm]
    conv_lhs => enter [2, xa]; rw [Finset.sum_comm]
    conv_lhs => enter [2, xa, 2, x2a, 2, xw, 2, x2w]; rw [Finset.sum_comm]
    conv_lhs => enter [2, xa, 2, x2a, 2, xw]; rw [Finset.sum_comm]
    conv_lhs => enter [2, xa, 2, x2a]; rw [Finset.sum_comm]
    conv_lhs => enter [2, xa, 2, x2a, 2, s, 2, xw, 2, x2w]; rw [Finset.sum_comm]
    conv_lhs => enter [2, xa, 2, x2a, 2, s, 2, xw]; rw [Finset.sum_comm]
    conv_lhs => enter [2, xa, 2, x2a, 2, s]; rw [Finset.sum_comm]
    have step : ∀ (xa : Fin (R.letterDim a)) (x2a : Fin (R.letterDim (R.dual a))) (s r : R.Reg),
        ∑ xw, ∑ x2w, ∑ t, R.passage a (za, s) (u, xa) * wordC R.passage w (zw, t) (s, xw) *
          (wordC R.passage (R.revDual w) ((R.revSplit a w z2).1, r) (t, x2w) *
            R.passage (R.dual a) ((R.revSplit a w z2).2, v) (r, x2a)) *
          (R.cup a (xa, (x2a, ())) () * R.cupMat w xw x2w) =
        R.passage a (za, s) (u, xa) * R.passage (R.dual a) ((R.revSplit a w z2).2, v) (r, x2a) *
          R.cup a (xa, (x2a, ())) () * (if r = s then R.cupMat w zw (R.revSplit a w z2).1 else 0) := by
      intro xa x2a s r
      rw [← ih r s]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xw _ => Finset.sum_congr rfl fun x2w _ => Finset.sum_congr rfl fun t _ => ?_
      ring
    simp only [step, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show (∑ xa, ∑ x2a, ∑ s, R.passage a (za, s) (u, xa) * R.passage (R.dual a) ((R.revSplit a w z2).2, v) (s, x2a) *
        R.cup a (xa, (x2a, ())) () * R.cupMat w zw (R.revSplit a w z2).1) =
        (∑ xa, ∑ x2a, ∑ s, R.passage a (za, s) (u, xa) * R.passage (R.dual a) ((R.revSplit a w z2).2, v) (s, x2a) *
          R.cup a (xa, (x2a, ())) ()) * R.cupMat w zw (R.revSplit a w z2).1 by simp only [Finset.sum_mul],
      cup_pass laws, ite_mul, zero_mul]
    rfl

/-- The cap of a letter passes the reference, in coordinates. -/
theorem cap_pass (laws : R.Laws) (a : Fin R.letters) (x2a : Fin (R.letterDim (R.dual a))) (xa : Fin (R.letterDim a))
    (v u : R.Reg) :
    ∑ y2a, ∑ ya, ∑ s, R.cap a () (y2a, (ya, ())) * R.passage (R.dual a) (y2a, s) (u, x2a) *
      R.passage a (ya, v) (s, xa) = if v = u then R.cap a () (x2a, (xa, ())) else 0 := by
  have h := laws.cap_natural a (u, (x2a, (xa, ()))) ((), v)
  simp only [wordC, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum] at h
  rw [ite_mul, one_mul, zero_mul] at h
  refine (Finset.sum_congr rfl fun y2a _ => Finset.sum_congr rfl fun ya _ =>
    Finset.sum_congr rfl fun s _ => ?_).trans h.symm
  ring

/-- **The nested cap of a word passes the reference** (from the letter caps, Section 15). -/
theorem capMat_natural (laws : R.Laws) : ∀ (w : List (Fin R.letters)) (x1 : WordIdx R.letterDim (R.revDual w))
    (x2 : WordIdx R.letterDim w) (v u : R.Reg),
    ∑ y1, ∑ y2, R.capMat w y1 y2 *
      (∑ t, wordC R.passage (R.revDual w) (y1, t) (u, x1) * wordC R.passage w (y2, v) (t, x2)) =
      if v = u then R.capMat w x1 x2 else 0
  | [], x1, x2, v, u => by
    show ∑ y1 : Unit, ∑ y2 : Unit, (1 : Matrix Unit Unit L.K) y1 y2 *
      (∑ t, (if t = u then (1 : L.K) else 0) * (if v = t then 1 else 0)) = if v = u then (1 : Matrix Unit Unit L.K) x1 x2 else 0
    rcases x1 with ⟨⟩
    rcases x2 with ⟨⟩
    simp only [Fintype.sum_unique, Matrix.one_apply_eq, one_mul, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | a :: w, x1, ⟨x2a, x2w⟩, v, u => by
    have ih := capMat_natural laws w (R.revSplit a w x1).1 x2w
    have hre : ∑ y1 : WordIdx R.letterDim (R.revDual (a :: w)), ∑ y2 : WordIdx R.letterDim (a :: w),
        R.capMat (a :: w) y1 y2 * (∑ t, wordC R.passage (R.revDual (a :: w)) (y1, t) (u, x1) *
          wordC R.passage (a :: w) (y2, v) (t, (x2a, x2w))) =
        ∑ y1w, ∑ y1a, ∑ ya, ∑ yw, ∑ t, ∑ r, ∑ s, R.capMat w y1w yw * R.cap a () (y1a, (ya, ())) *
          (wordC R.passage (R.revDual w) (y1w, r) (u, (R.revSplit a w x1).1) *
            R.passage (R.dual a) (y1a, t) (r, (R.revSplit a w x1).2)) *
          (R.passage a (ya, s) (t, x2a) * wordC R.passage w (yw, v) (s, x2w)) := by
      rw [← Fintype.sum_equiv (R.revSplit a w).symm (fun p => ∑ y2 : WordIdx R.letterDim (a :: w),
        R.capMat (a :: w) ((R.revSplit a w).symm p) y2 * (∑ t, wordC R.passage (R.revDual (a :: w))
          ((R.revSplit a w).symm p, t) (u, x1) * wordC R.passage (a :: w) (y2, v) (t, (x2a, x2w)))) _ fun p => rfl,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y1w _ => Finset.sum_congr rfl fun y1a _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ya _ => Finset.sum_congr rfl fun yw _ => ?_
      simp only [wordC_revDual_cons, Equiv.apply_symm_apply]
      simp only [wordC, Matrix.of_apply, capMat, Equiv.apply_symm_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      try (exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring)
    rw [hre]
    -- reorder [y1a ya yw t r s] to [yw r s y1a ya t] under y1w
    conv_lhs => enter [2, y1w, 2, y1a]; rw [Finset.sum_comm]
    conv_lhs => enter [2, y1w]; rw [Finset.sum_comm]
    conv_lhs => enter [2, y1w, 2, yw, 2, y1a, 2, ya]; rw [Finset.sum_comm]
    conv_lhs => enter [2, y1w, 2, yw, 2, y1a]; rw [Finset.sum_comm]
    conv_lhs => enter [2, y1w, 2, yw]; rw [Finset.sum_comm]
    conv_lhs => enter [2, y1w, 2, yw, 2, r, 2, y1a, 2, ya]; rw [Finset.sum_comm]
    conv_lhs => enter [2, y1w, 2, yw, 2, r, 2, y1a]; rw [Finset.sum_comm]
    conv_lhs => enter [2, y1w, 2, yw, 2, r]; rw [Finset.sum_comm]
    have step : ∀ (y1w : WordIdx R.letterDim (R.revDual w)) (yw : WordIdx R.letterDim w) (r s : R.Reg),
        ∑ y1a, ∑ ya, ∑ t, R.capMat w y1w yw * R.cap a () (y1a, (ya, ())) *
          (wordC R.passage (R.revDual w) (y1w, r) (u, (R.revSplit a w x1).1) *
            R.passage (R.dual a) (y1a, t) (r, (R.revSplit a w x1).2)) *
          (R.passage a (ya, s) (t, x2a) * wordC R.passage w (yw, v) (s, x2w)) =
        R.capMat w y1w yw * wordC R.passage (R.revDual w) (y1w, r) (u, (R.revSplit a w x1).1) *
          wordC R.passage w (yw, v) (s, x2w) *
          (if s = r then R.cap a () ((R.revSplit a w x1).2, (x2a, ())) else 0) := by
      intro y1w yw r s
      rw [← cap_pass laws a _ x2a s r]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y1a _ => Finset.sum_congr rfl fun ya _ => Finset.sum_congr rfl fun t _ => ?_
      ring
    simp only [step, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show (∑ y1w, ∑ yw, ∑ r, R.capMat w y1w yw * wordC R.passage (R.revDual w) (y1w, r) (u, (R.revSplit a w x1).1) *
          wordC R.passage w (yw, v) (r, x2w) * R.cap a () ((R.revSplit a w x1).2, (x2a, ()))) =
        (∑ y1w, ∑ yw, R.capMat w y1w yw * (∑ r, wordC R.passage (R.revDual w) (y1w, r) (u, (R.revSplit a w x1).1) *
          wordC R.passage w (yw, v) (r, x2w))) * R.cap a () ((R.revSplit a w x1).2, (x2a, ())) by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y1w _ => Finset.sum_congr rfl fun yw _ => Finset.sum_congr rfl fun r _ => ?_
        ring,
      ih, ite_mul, zero_mul]
    rfl

variable (F : R.FuseData)

/-- The cup of a fused letter passes the reference. -/
theorem fuse_cup_natural (laws : R.Laws) (k : Fin F.n) (p : R.Reg × Unit) (q : WordIdx F.dim [k, F.dual k] × R.Reg) :
    ∑ x, wordC (R.fuse F).passage [k, F.dual k] q (p.1, x) * (R.fuse F).cup k x p.2 =
      ∑ y, (R.fuse F).cup k q.1 y * wordC (R.fuse F).passage [] (y, q.2) p := by
  obtain ⟨⟨y1, y2, ⟨⟩⟩, v⟩ := q
  obtain ⟨u, ⟨⟩⟩ := p
  have h2 : ∀ (t : R.Reg) (x2 : Fin (F.dim (F.dual k))),
      wordC (R.fuse F).passage [F.dual k] ((y2, ()), v) (t, (x2, ())) =
        wordC R.passage (R.revDual (F.word k)) (F.dualCoord k y2, v) (t, F.dualCoord k x2) := by
    intro t x2
    simp only [wordC, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact (wordC_castIdx (F.word_dual k) (F.coord (F.dual k) y2) v t (F.coord (F.dual k) x2)).symm
  have hL : ∑ x : WordIdx F.dim [k, F.dual k], wordC (R.fuse F).passage [k, F.dual k] ((y1, (y2, ())), v) (u, x) *
      (R.fuse F).cup k x () = ∑ x1, ∑ x2, (∑ t, wordC R.passage (F.word k) (F.coord k y1, t) (u, x1) *
        wordC R.passage (R.revDual (F.word k)) (F.dualCoord k y2, v) (t, x2)) * R.cupMat (F.word k) x1 x2 := by
    rw [Fintype.sum_prod_type]
    rw [← Fintype.sum_equiv (F.coord k).symm (fun x1 => ∑ x2 : WordIdx F.dim [F.dual k],
      wordC (R.fuse F).passage [k, F.dual k] ((y1, (y2, ())), v) (u, ((F.coord k).symm x1, x2)) *
        (R.fuse F).cup k ((F.coord k).symm x1, x2) ()) _ fun x1 => rfl]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    rw [← Fintype.sum_equiv (F.dualCoord k).symm (fun x2 => wordC (R.fuse F).passage [k, F.dual k] ((y1, (y2, ())), v)
      (u, ((F.coord k).symm x1, ((F.dualCoord k).symm x2, default))) *
        (R.fuse F).cup k ((F.coord k).symm x1, ((F.dualCoord k).symm x2, default)) ()) _ fun x2 => rfl]
    refine Finset.sum_congr rfl fun x2 _ => ?_
    change (∑ t, (R.fuse F).passage k (y1, t) (u, (F.coord k).symm x1) *
      wordC (R.fuse F).passage [F.dual k] ((y2, ()), v) (t, ((F.dualCoord k).symm x2, ()))) *
        R.cupMat (F.word k) (F.coord k ((F.coord k).symm x1)) (F.dualCoord k ((F.dualCoord k).symm x2)) = _
    simp only [h2, Equiv.apply_symm_apply, Matrix.of_apply]
  rw [hL, cupMat_natural laws]
  simp only [wordC, Matrix.of_apply, Fintype.sum_unique, mul_ite, mul_one, mul_zero]

/-- The cap of a fused letter passes the reference. -/
theorem fuse_cap_natural (laws : R.Laws) (k : Fin F.n) (p : R.Reg × WordIdx F.dim [F.dual k, k]) (q : Unit × R.Reg) :
    ∑ x, wordC (R.fuse F).passage [] q (p.1, x) * (R.fuse F).cap k x p.2 =
      ∑ y, (R.fuse F).cap k q.1 y * wordC (R.fuse F).passage [F.dual k, k] (y, q.2) p := by
  obtain ⟨u, ⟨x2, x1, ⟨⟩⟩⟩ := p
  obtain ⟨⟨⟩, v⟩ := q
  have h1 : ∀ (t : R.Reg) (y1 : Fin (F.dim k)),
      wordC (R.fuse F).passage [k] ((y1, ()), v) (t, (x1, ())) =
        wordC R.passage (F.word k) (F.coord k y1, v) (t, F.coord k x1) := by
    intro t y1
    simp only [wordC, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hR : ∑ y : WordIdx F.dim [F.dual k, k], (R.fuse F).cap k () y *
      wordC (R.fuse F).passage [F.dual k, k] (y, v) (u, (x2, (x1, ()))) =
      ∑ y1, ∑ y2, R.capMat (F.word k) y1 y2 * (∑ t, wordC R.passage (R.revDual (F.word k)) (y1, t) (u, F.dualCoord k x2) *
        wordC R.passage (F.word k) (y2, v) (t, F.coord k x1)) := by
    rw [Fintype.sum_prod_type]
    rw [← Fintype.sum_equiv (F.dualCoord k).symm (fun y1 => ∑ y2 : WordIdx F.dim [k],
      (R.fuse F).cap k () ((F.dualCoord k).symm y1, y2) *
        wordC (R.fuse F).passage [F.dual k, k] (((F.dualCoord k).symm y1, y2), v) (u, (x2, (x1, ())))) _ fun y1 => rfl]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    rw [← Fintype.sum_equiv (F.coord k).symm (fun y2 => (R.fuse F).cap k () ((F.dualCoord k).symm y1,
      ((F.coord k).symm y2, default)) * wordC (R.fuse F).passage [F.dual k, k]
        (((F.dualCoord k).symm y1, ((F.coord k).symm y2, default)), v) (u, (x2, (x1, ())))) _ fun y2 => rfl]
    refine Finset.sum_congr rfl fun y2 _ => ?_
    change R.capMat (F.word k) (F.dualCoord k ((F.dualCoord k).symm y1)) (F.coord k ((F.coord k).symm y2)) *
      (∑ t, (R.fuse F).passage (F.dual k) ((F.dualCoord k).symm y1, t) (u, x2) *
        wordC (R.fuse F).passage [k] ((((F.coord k).symm y2), ()), v) (t, (x1, ()))) = _
    simp only [h1, Equiv.apply_symm_apply, Matrix.of_apply]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine (wordC_castIdx (F.word_dual k) (F.coord (F.dual k) ((F.dualCoord k).symm y1)) t u
      (F.coord (F.dual k) x2)).symm.trans ?_
    congr 3
    exact (F.dualCoord k).apply_symm_apply y1
  rw [hR, capMat_natural laws]
  simp only [wordC, Matrix.of_apply, Fintype.sum_unique, ite_mul, one_mul, zero_mul]

/-- **The reader clauses at the fused letters** (Lemma 15.17: the points of `J` on a pair are
bimodule projections summing
to one, transported by the slot permutations). -/
structure FuseData.ReaderLaws : Prop where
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

/-- **The laws of the fused datum** from those of the datum and the reader clauses of the fused letters. -/
theorem fuse_laws_of_readers (laws : R.Laws) (hF : F.ReaderLaws) : (R.fuse F).Laws :=
  fuse_laws F laws
    { reader_left := hF.reader_left
      reader_right := hF.reader_right
      reader_herm := hF.reader_herm
      reader_orth := hF.reader_orth
      reader_sum := hF.reader_sum
      reader_slotAction := hF.reader_slotAction
      cup_natural := fuse_cup_natural F laws
      cap_natural := fuse_cap_natural F laws }

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
