module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjointTensor

/-!
# The monoidal laws of opened maps

Lemma 13.19 (opened maps `E F(u) → F(v)`, the tensor rule with the second branch
carried past `F(u)` by the passage; the passage through a word is the cable of the passages of its
letters).

The value at the unit of an opened map `f : u → v` followed by the inverse passage of its source is
`ohalf f : R ⊗ F(v) → F(u) ⊗ R`. For the tensor rule it is the contraction over `R` of the two halves
(`ohalf_otensor`): `ohalf (f ⊗ g)(i, (v, v'))((y, y'), j) = ∑_s ohalf f (i, v)(y, s) ohalf g (s, v')(y', j)`.
Opened maps of left-linear type are determined by their halves (`eq_of_ohalf`). From this:

* `otensor_assoc`: the tensor product is associative, up to the transport along `List.append_assoc`;
* `oid_nil_otensor`, `otensor_oid_nil`: the empty word is a unit;
* `otensor_oid_oid`: `1_u ⊗ 1_{u'} = 1_{u u'}`;
* `obimod_ocup`, `obimod_ocap`, `obimod_capWord`, `obimod_cupWord`: cups and caps are bimodule maps
  (the naturality laws `cup_natural`, `cap_natural` of the datum);
* `otensor_ocomp_obimod`: the interchange law for bimodule maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-! ## Reassociating the coordinates of words -/

section Words

variable {n : ℕ} (dim : Fin n → ℕ)

/-- The coordinates of `(u u') u''` read as those of `u (u' u'')`. -/
def assocIdx : ∀ u u' u'' : List (Fin n), WordIdx dim ((u ++ u') ++ u'') → WordIdx dim (u ++ (u' ++ u''))
  | [], _, _, x => x
  | _ :: u, u', u'', x => (x.1, assocIdx u u' u'' x.2)

/-- The coordinates of `u []` read as those of `u`. -/
def nilIdx : ∀ u : List (Fin n), WordIdx dim (u ++ []) → WordIdx dim u
  | [], x => x
  | _ :: u, x => (x.1, nilIdx u x.2)

/-- Casting a word index of `a :: l` along an equality keeps the head and casts the tail. -/
theorem wordIdx_cast_cons (a : Fin n) {l l' : List (Fin n)} (h : a :: l = a :: l') (i : Fin (dim a))
    (x : WordIdx dim l) :
    cast (congrArg (WordIdx dim) h) ((i, x) : WordIdx dim (a :: l)) =
      ((i, cast (congrArg (WordIdx dim) (List.cons.inj h).2) x) : WordIdx dim (a :: l')) := by
  obtain rfl := (List.cons.inj h).2
  rfl

/-- Casting a word index along associativity of concatenation is the associator index map. -/
theorem cast_assoc_eq : ∀ (u u' u'' : List (Fin n)) (h : (u ++ u') ++ u'' = u ++ (u' ++ u''))
    (x : WordIdx dim ((u ++ u') ++ u'')),
    cast (congrArg (WordIdx dim) h) x = assocIdx dim u u' u'' x
  | [], _, _, _, _ => rfl
  | a :: u, u', u'', h, x => by
    obtain ⟨i, x⟩ := x
    exact (wordIdx_cast_cons dim a h i x).trans
      (congrArg (Prod.mk i) (cast_assoc_eq u u' u'' (List.append_assoc u u' u'') x))

/-- Casting a word index of `u ++ []` to `u` is the right unit index map. -/
theorem cast_nil_eq : ∀ (u : List (Fin n)) (h : u ++ [] = u) (x : WordIdx dim (u ++ [])),
    cast (congrArg (WordIdx dim) h) x = nilIdx dim u x
  | [], _, _ => rfl
  | a :: u, h, x => by
    obtain ⟨i, x⟩ := x
    exact (wordIdx_cast_cons dim a h i x).trans
      (congrArg (Prod.mk i) (cast_nil_eq u (List.append_nil u) x))

/-- Splitting the associator image of an index of `(u ++ u') ++ u''` gives the iterated split. -/
theorem appendEquiv_assocIdx : ∀ (u u' u'' : List (Fin n)) (x : WordIdx dim ((u ++ u') ++ u'')),
    appendEquiv dim u (u' ++ u'') (assocIdx dim u u' u'' x) =
      ((appendEquiv dim u u' (appendEquiv dim (u ++ u') u'' x).1).1,
        (appendEquiv dim u' u'').symm
          ((appendEquiv dim u u' (appendEquiv dim (u ++ u') u'' x).1).2,
            (appendEquiv dim (u ++ u') u'' x).2))
  | [], u', u'', x => by
    change ((), x) = ((), (appendEquiv dim u' u'').symm ((appendEquiv dim u' u'' x).1,
      (appendEquiv dim u' u'' x).2))
    rw [Prod.mk.eta, Equiv.symm_apply_apply]
  | a :: u, u', u'', x => by
    obtain ⟨i, x⟩ := x
    have ih := appendEquiv_assocIdx u u' u'' x
    change ((i, (appendEquiv dim u (u' ++ u'') (assocIdx dim u u' u'' x)).1),
        (appendEquiv dim u (u' ++ u'') (assocIdx dim u u' u'' x)).2) = _
    rw [ih]
    rfl

/-- Splitting an index of `u ++ []` gives the right unit image and the unique empty index. -/
theorem appendEquiv_nil_right : ∀ (u : List (Fin n)) (x : WordIdx dim (u ++ [])),
    appendEquiv dim u [] x = (nilIdx dim u x, ())
  | [], _ => rfl
  | a :: u, x => by
    obtain ⟨i, x⟩ := x
    have ih := appendEquiv_nil_right u x
    change ((i, (appendEquiv dim u [] x).1), (appendEquiv dim u [] x).2) = _
    rw [ih]
    rfl

end Words

/-! ## The half of an opened map and the tensor rule -/

section Generic

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

/-- A triple sum can be rotated. -/
theorem sum_rot3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → 𝕜) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

omit [Fintype V] [DecidableEq V] in
/-- **The tensor rule read through the inverse cabled passage** is the contraction over `R` of the
two halves. -/
theorem tensorConj_mul_cable_cinv (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (PY' : RefPassage Λ Y' 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜)
    (i : Λ) (v : V) (v' : V') (y : Y) (y' : Y') (j : Λ) :
    (tensorConj A PY Z X * (PY.cable PY').cinv) (i, (v, v')) ((y, y'), j) =
      ∑ s, (atUnit A Z * PY.cinv) (i, v) (y, s) * (atUnit A X * PY'.cinv) (s, v') (y', j) := by
  have e1 : (PY.cable PY').cinv = passFirstInv PY Y' *
      ((1 : Matrix Y Y 𝕜) ⊗ₖ PY'.cinv).submatrix id (Equiv.prodAssoc Y Y' Λ) := by
    show _ * _ = _ * _
    congr 1
  rw [e1, tensorConj_eq, Matrix.mul_assoc _ (passFirst PY Y'), ← Matrix.mul_assoc (passFirst PY Y'),
    passFirst_mul_inv, Matrix.one_mul]
  generalize atUnit A Z * PY.cinv = H
  generalize atUnit A X = G
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, onFirst, onSecond, Matrix.of_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, id, Equiv.prodAssoc_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact (sum_rot3 _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring)

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The half of an opened map** `f : u → v`: its value at the unit followed by the inverse passage of
its source, `R ⊗ F(v) → F(u) ⊗ R`. -/
def ohalf {u v : List (Fin R.letters)} (f : R.OMap u v) :
    Matrix (R.Reg × WordIdx R.letterDim v) (WordIdx R.letterDim u × R.Reg) L.K :=
  atUnit (R.regAlgebra laws) f * (wordPassage (R.refPassage laws) u).cinv

/-- **The half of a tensor product is the contraction over `R` of the halves.** -/
theorem ohalf_otensor {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (g : R.OMap u' v')
    (i : R.Reg) (w : WordIdx R.letterDim (v ++ v')) (x : WordIdx R.letterDim (u ++ u')) (j : R.Reg) :
    ohalf laws (otensor laws f g) (i, w) (x, j) =
      ∑ s, ohalf laws f (i, (appendEquiv R.letterDim v v' w).1) ((appendEquiv R.letterDim u u' x).1, s) *
        ohalf laws g (s, (appendEquiv R.letterDim v v' w).2) ((appendEquiv R.letterDim u u' x).2, j) := by
  rw [ohalf, atUnit_otensor, Expr.wordPassage_append_cinv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_apply]
  exact tensorConj_mul_cable_cinv _ _ _ f g i _ _ _ _ j

/-- The unit reading of an opened map is its half times the passage matrix of its source. -/
theorem atUnit_eq_ohalf_mul {u v : List (Fin R.letters)} (f : R.OMap u v) :
    atUnit (R.regAlgebra laws) f = ohalf laws f * (wordPassage (R.refPassage laws) u).c := by
  rw [ohalf, Matrix.mul_assoc, RefPassage.cinv_c, Matrix.mul_one]

/-- **Left-linear opened maps are determined by their halves.** -/
theorem eq_of_ohalf {u v : List (Fin R.letters)} {f g : R.OMap u v} (hf : R.LeftLinear f)
    (hg : R.LeftLinear g) (h : ∀ p q, ohalf laws f p q = ohalf laws g p q) : f = g := by
  rw [R.eq_leftExtend_atUnit laws hf, R.eq_leftExtend_atUnit laws hg, atUnit_eq_ohalf_mul,
    atUnit_eq_ohalf_mul, Matrix.ext h]

/-- The tensor product of opened maps is left linear. -/
theorem leftLinear_otensor {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (g : R.OMap u' v') :
    R.LeftLinear (otensor laws f g) :=
  R.leftLinear_submatrix laws (R.leftLinear_leftExtend laws _) _ _

/-- Left linearity is preserved by transport. -/
theorem leftLinear_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    (hf : R.LeftLinear f) : R.LeftLinear (ocast R hu hv f) := by
  subst hu hv; exact hf

/-- The identity is left linear. -/
theorem leftLinear_oid (u : List (Fin R.letters)) : R.LeftLinear (oid laws u) := by
  rw [oid_eq_leftExtend]; exact R.leftLinear_leftExtend laws _

/-- The half of a transported map is the half of the map at the transported indices. -/
theorem ohalf_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v)
    (i : R.Reg) (w : WordIdx R.letterDim v') (x : WordIdx R.letterDim u') (j : R.Reg) :
    ohalf laws (ocast R hu hv f) (i, w) (x, j) =
      ohalf laws f (i, cast (congrArg (WordIdx R.letterDim) hv.symm) w)
        (cast (congrArg (WordIdx R.letterDim) hu.symm) x, j) := by
  subst hu hv; rfl

/-- **The tensor product is associative.** -/
theorem otensor_assoc {u v u' v' u'' v'' : List (Fin R.letters)} (f : R.OMap u v) (g : R.OMap u' v')
    (h : R.OMap u'' v'') :
    otensor laws (otensor laws f g) h =
      ocast R (List.append_assoc u u' u'').symm (List.append_assoc v v' v'').symm
        (otensor laws f (otensor laws g h)) := by
  refine eq_of_ohalf laws (leftLinear_otensor laws _ _) (leftLinear_ocast _ _ (leftLinear_otensor laws _ _))
    fun ⟨i, w⟩ ⟨x, j⟩ => ?_
  rw [ohalf_ocast, cast_assoc_eq R.letterDim u u' u'' (List.append_assoc u u' u''),
    cast_assoc_eq R.letterDim v v' v'' (List.append_assoc v v' v''), ohalf_otensor, ohalf_otensor,
    appendEquiv_assocIdx, appendEquiv_assocIdx]
  simp only [ohalf_otensor, Equiv.apply_symm_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The half of the identity of the empty word is the Kronecker delta on the register. -/
theorem ohalf_oid_nil (p : R.Reg × WordIdx R.letterDim []) (q : WordIdx R.letterDim [] × R.Reg) :
    ohalf laws (oid laws []) p q = if p.1 = q.2 then 1 else 0 := by
  rw [ohalf, oid_eq_leftExtend, atUnit_leftExtend, Matrix.one_mul]
  rfl

/-- **The empty word is a left unit.** -/
theorem oid_nil_otensor {u v : List (Fin R.letters)} (f : R.OMap u v) (hf : R.LeftLinear f) :
    otensor laws (oid laws []) f = f := by
  refine eq_of_ohalf laws (leftLinear_otensor laws _ _) hf fun ⟨i, w⟩ ⟨x, j⟩ => ?_
  rw [ohalf_otensor, Finset.sum_eq_single i (fun s _ hs => by
    rw [ohalf_oid_nil]; simp [Ne.symm hs]) (by simp), ohalf_oid_nil]
  simp only [ite_true, one_mul]
  rfl

/-- **The empty word is a right unit.** -/
theorem otensor_oid_nil {u v : List (Fin R.letters)} (f : R.OMap u v) (hf : R.LeftLinear f) :
    otensor laws f (oid laws []) = ocast R (List.append_nil u).symm (List.append_nil v).symm f := by
  refine eq_of_ohalf laws (leftLinear_otensor laws _ _) (leftLinear_ocast _ _ hf) fun ⟨i, w⟩ ⟨x, j⟩ => ?_
  rw [ohalf_otensor, ohalf_ocast, cast_nil_eq R.letterDim u (List.append_nil u),
    cast_nil_eq R.letterDim v (List.append_nil v), appendEquiv_nil_right, appendEquiv_nil_right,
    Finset.sum_eq_single j (fun s _ hs => by rw [ohalf_oid_nil]; simp [hs]) (by simp), ohalf_oid_nil]
  simp only [ite_true, mul_one]

/-- **`1_u ⊗ 1_{u'} = 1_{u u'}`.** -/
theorem otensor_oid_oid (u u' : List (Fin R.letters)) :
    otensor laws (oid laws u) (oid laws u') = oid laws (u ++ u') := by
  rw [oid_eq_ocomplete, oid_eq_ocomplete, oid_eq_ocomplete, otensor_ocomplete, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

/-! ## Bimodule maps -/

/-- The identity commutes with the left action. -/
theorem leftComm_oid (u : List (Fin R.letters)) : R.LeftComm laws (oid laws u) := by
  intro x
  rw [oid_eq_leftExtend, atUnit_leftExtend, Matrix.mul_one, Matrix.one_mul]

/-- **The opened identity is a bimodule map.** -/
theorem obimod_oid (u : List (Fin R.letters)) : R.OBimod laws (oid laws u) :=
  ⟨leftLinear_oid laws u, leftComm_oid laws u, olin_oid u⟩

/-- A plain map commuting with the passages (`c_v (1 ⊗ M) = (M ⊗ 1) c_u`) is completed to `1_R ⊗ M`
at the unit. -/
theorem atUnit_ocomplete_of_natural {u v : List (Fin R.letters)}
    (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K)
    (hM : ∀ (q : WordIdx R.letterDim v × R.Reg) (p : R.Reg × WordIdx R.letterDim u),
      ∑ x, (wordPassage (R.refPassage laws) v).c q (p.1, x) * M x p.2 =
        ∑ y, M q.1 y * (wordPassage (R.refPassage laws) u).c (y, q.2) p) :
    atUnit (R.regAlgebra laws) (ocomplete laws M) =
      Matrix.of fun p q => (if p.1 = q.1 then 1 else 0) * M p.2 q.2 := by
  have hK : (wordPassage (R.refPassage laws) v).c *
      (Matrix.of fun p q => (if p.1 = q.1 then 1 else 0) * M p.2 q.2 :
        Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) =
      (M ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) * (wordPassage (R.refPassage laws) u).c := by
    ext q p
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hM q p
  rw [ocomplete, completion_eq_leftExtend, atUnit_leftExtend, conjugate, Matrix.mul_assoc, ← hK,
    ← Matrix.mul_assoc, RefPassage.cinv_c, Matrix.one_mul]

/-- The completion of a matrix natural for the passages commutes with the left action. -/
theorem leftComm_ocomplete_of_natural {u v : List (Fin R.letters)}
    (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K)
    (hM : ∀ (q : WordIdx R.letterDim v × R.Reg) (p : R.Reg × WordIdx R.letterDim u),
      ∑ x, (wordPassage (R.refPassage laws) v).c q (p.1, x) * M x p.2 =
        ∑ y, M q.1 y * (wordPassage (R.refPassage laws) u).c (y, q.2) p) :
    R.LeftComm laws (ocomplete laws M) := by
  intro x
  rw [atUnit_ocomplete_of_natural laws M hM]
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact mul_comm _ _

/-- The completion of a matrix natural for the passages is a bimodule map. -/
theorem obimod_ocomplete_of_natural {u v : List (Fin R.letters)}
    (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K)
    (hM : ∀ (q : WordIdx R.letterDim v × R.Reg) (p : R.Reg × WordIdx R.letterDim u),
      ∑ x, (wordPassage (R.refPassage laws) v).c q (p.1, x) * M x p.2 =
        ∑ y, M q.1 y * (wordPassage (R.refPassage laws) u).c (y, q.2) p) :
    R.OBimod laws (ocomplete laws M) :=
  ⟨by rw [ocomplete, completion_eq_leftExtend]; exact R.leftLinear_leftExtend laws _,
    leftComm_ocomplete_of_natural laws M hM, olin_ocomplete M⟩

/-- **The opened cup is a bimodule map** (`cup_natural`). -/
theorem obimod_ocup (a : Fin R.letters) : R.OBimod laws (ocup laws a) := by
  refine obimod_ocomplete_of_natural laws (R.cup a) fun q p => ?_
  rw [wordPassage_c, wordPassage_c]
  exact laws.cup_natural a p q

/-- **The opened cap is a bimodule map** (`cap_natural`). -/
theorem obimod_ocap (a : Fin R.letters) : R.OBimod laws (ocap laws a) := by
  refine obimod_ocomplete_of_natural laws (R.cap a) fun q p => ?_
  rw [wordPassage_c, wordPassage_c]
  exact laws.cap_natural a p q

/-- **The nested cap of a word is a bimodule map.** -/
theorem obimod_capWord : ∀ w : List (Fin R.letters), R.OBimod laws (capWord laws w)
  | [] => obimod_oid laws []
  | a :: w => obimod_ocomp (obimod_capWord w)
      (obimod_ocast _ rfl (obimod_otensor (obimod_oid laws _)
        (obimod_otensor (obimod_ocap laws a) (obimod_oid laws w))))

/-- **The nested cup of a word is a bimodule map.** -/
theorem obimod_cupWord : ∀ w : List (Fin R.letters), R.OBimod laws (cupWord laws w)
  | [] => obimod_oid laws []
  | a :: w => obimod_ocast rfl _ (obimod_ocomp (obimod_otensor (obimod_oid laws _)
      (obimod_otensor (obimod_cupWord w) (obimod_oid laws _))) (obimod_ocup laws a))

section Passages

variable {p : ℕ} {base : Fin p → Fin R.letters} (pass : R.Passages base)

/-- **The passage of a word of letter algebras is a bimodule map** when the passages are. -/
theorem obimod_passWord (hp : ∀ a b, R.OBimod laws (pass a b)) (b : Fin R.letters) :
    ∀ U : List (Fin p), R.OBimod laws (passWord laws pass b U)
  | [] => obimod_oid laws [b]
  | a :: U => obimod_ocast _ _ (obimod_ocomp (obimod_otensor (hp a b) (obimod_oid laws _))
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_passWord hp b U))))

/-- **The nesting of a word of letter algebras is a bimodule map** when the passages are. -/
theorem obimod_nest (hp : ∀ a b, R.OBimod laws (pass a b)) :
    ∀ U : List (Fin p), R.OBimod laws (nest laws pass U)
  | [] => obimod_oid laws []
  | _ :: U => obimod_ocast _ _ (obimod_otensor (obimod_oid laws _)
      (obimod_ocomp (obimod_otensor (obimod_nest hp U) (obimod_oid laws _))
        (obimod_oadj laws (obimod_passWord laws pass hp _ U))))

end Passages

/-- **The interchange law for bimodule maps.** -/
theorem otensor_ocomp_obimod {u v w u' v' w' : List (Fin R.letters)} (g : R.OMap v w) (g' : R.OMap v' w')
    (f : R.OMap u v) (f' : R.OMap u' v') (hf : R.OBimod laws f) (hg' : R.OBimod laws g') :
    ocomp laws (otensor laws g g') (otensor laws f f') =
      otensor laws (ocomp laws g f) (ocomp laws g' f') :=
  otensor_ocomp laws g g' f f' hf.2.2 hg'.2.1

/-! ## Zero -/

/-- Composition with zero on the right is zero. -/
theorem ocomp_zero_right {u v w : List (Fin R.letters)} (g : R.OMap v w) :
    ocomp laws g (0 : R.OMap u v) = 0 := by
  ext p q
  simp [ocomp, compNode]

/-- The tensor product with zero on the left is zero. -/
theorem otensor_zero_left {u v u' v' : List (Fin R.letters)} (g : R.OMap u' v') :
    otensor laws (0 : R.OMap u v) g = 0 := by
  have h0 : atUnit (R.regAlgebra laws) (0 : R.OMap u v) = 0 := by
    ext p q
    simp [atUnit]
  ext p q
  simp [otensor, tensorNode, tensorConj, leftExtend, h0]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
