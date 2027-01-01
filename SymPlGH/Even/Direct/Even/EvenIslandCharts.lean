module

public import SymPlGH.Even.Direct.Even.EvenBankCable
public import SymPlGH.Even.Direct.Table.TableIsland

/-!
# The charts of the currents in the coupon table of an even datum

See Section 14. The chart of a current `M` of the bank of the shore `s` is read on the word
`[(M, false), (A_s, true), (A_s, false)]` with the entry `chart_t(z, x) = conj M_t(x, z)`: the coordinate `t` read on
the dual letter `(M, true)` is the element `T_t = M_t^*` of the inverse current `N = M^v` (Section 14), and
`chart_t(z, x) = T_t(z, x)`. In these coordinates:

* the charts are orthonormal (`chart_isometry`, Lemma 14.13) and their columns are orthogonal of square norm `q⁻¹`
  (`chart_columns`, Lemma 14.13);
* the conjugate charts have constant row sums, and the flagged vacuum is the unit `vacUnit` times them
  (`chart_rows`, `vacuum_rows`, Lemma 14.13);
* the own blocks of the dual letter are `q conj(chart_t'(i, j)) chart_t(i, j)` (`chart_own`, Lemma 14.13);
* the chart carries the coefficients of the crossing to the opposite passage of the dual letter (`chart_opposite`,
  Lemmas 14.13 and 14.20), from the cable mapping the current into itself (`bankCoord_cable`) and the symmetries
  `conj s_1(a, w; j, x) = s_1(x, w; j, a)`, `conj s_1(f, c; y, x) = s_1(f, y; c, x)` of the crossing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped BigOperators

section Crossing

variable {K : Type} [Field K] [StarRing K] {q : ℕ}

/-- **The crossing is symmetric under conjugation and the exchange of the outer colours** (Theorem 14.1):
`conj s_1(f, c; y, x) = s_1(x, c; y, f)`. -/
theorem star_crossingEntry_outer (H : Matrix (Fin q) (Fin q) K) (f c y x : ℕ) :
    star (crossingEntry H f c y x) = crossingEntry H x c y f := by
  simp only [crossingEntry, star_mul', star_star, star_inv₀, star_natCast]
  ring

/-- **The crossing is symmetric under conjugation and the exchange of the inner colours** (Theorem 14.1):
`conj s_1(f, c; y, x) = s_1(f, y; c, x)`. -/
theorem star_crossingEntry_inner (H : Matrix (Fin q) (Fin q) K) (f c y x : ℕ) :
    star (crossingEntry H f c y x) = crossingEntry H f y c x := by
  simp only [crossingEntry, star_mul', star_star, star_inv₀, star_natCast]
  ring

end Crossing

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The coordinates of a bank letter are orthonormal (Lemma 14.13). -/
theorem bankCoord_orthonormal (s : Bool) (M : TableBank DL DR s) (a' a : ℕ) (ha' : a' < E.dim (E.bankN s M))
    (ha : a < E.dim (E.bankN s M)) :
    ∑ u : Fin q, ∑ v : Fin q, star (E.bankCoord s M a' u v) * E.bankCoord s M a u v = if a' = a then 1 else 0 := by
  cases s
  · exact E.bankCoordL_orthonormal M a' a ha' ha
  · exact E.bankCoordR_orthonormal M a' a ha' ha

/-- The columns of the coordinates of a bank letter (Lemma 14.13). -/
theorem bankCoord_column (s : Bool) (M : TableBank DL DR s) (a' a : ℕ) (ha' : a' < E.dim (E.bankN s M))
    (ha : a < E.dim (E.bankN s M)) (w : Fin q) :
    ∑ u : Fin q, star (E.bankCoord s M a' u w) * E.bankCoord s M a u w = if a' = a then (q : E.K.K)⁻¹ else 0 := by
  cases s
  · exact E.bankCoordL_column M a' a ha' ha w
  · exact E.bankCoordR_column M a' a ha' ha w

/-- The rows of a coordinate of a bank letter have one sum (Section 14). -/
theorem bankCoord_row (s : Bool) (M : TableBank DL DR s) (a : ℕ) (ha : a < E.dim (E.bankN s M)) (u u' : Fin q) :
    ∑ v : Fin q, E.bankCoord s M a u v = ∑ v : Fin q, E.bankCoord s M a u' v := by
  cases s
  · exact E.bankCoordL_row M a ha u u'
  · exact E.bankCoordR_row M a ha u u'

/-- The own blocks of a bank letter (for Lemma 14.13): `h_(z x)(a', a) = q conj(M_(a')(x, z)) M_a(x, z)`. -/
theorem bankOwn_coord (s : Bool) (M : TableBank DL DR s) (z x a' a : ℕ) (hz : z < q) (hx : x < q)
    (ha' : a' < E.dim (E.bankN s M)) (ha : a < E.dim (E.bankN s M)) :
    E.pass s (E.bankN s M, false) z x a' a =
      (q : E.K.K) * star (E.bankCoord s M a' ⟨x, hx⟩ ⟨z, hz⟩) * E.bankCoord s M a ⟨x, hx⟩ ⟨z, hz⟩ := by
  cases s
  · exact E.bankOwnBlockL M z x a' a hz hx ha' ha
  · exact E.bankOwnBlockR M z x a' a hz hx ha' ha

/-- The flagged vacuum of a current of the bank of the shore `s` is the unit `vacUnit` times the row sums of the
coordinates (for Lemma 14.13). -/
theorem oldEntry_vacuum {St : Bool → Type} {Cat : Type} (Cpl : E.CompletedCoupons Cat) (s : Bool)
    (M : TableBank DL DR s) (a : ℕ) (ha : a < E.dim (E.bankN s M)) (u : Fin q) :
    E.oldEntry Cpl (.vacuum s M : TableLabel (TableBank DL DR) St Cat) [a] =
      E.vacUnit s M * ∑ v : Fin q, E.bankCoord s M a u v := by
  cases s
  · exact E.vacUnit_spec_false M a ha u
  · exact E.vacUnit_spec_true M a ha u

/-- The word of the chart of a current of the bank of the shore `s`: the letter, then the doubled strand. -/
def chartWordOf (s : Bool) (M : TableBank DL DR s) : Word :=
  [(E.bankN s M, false), (E.strandLetter s, true), (E.strandLetter s, false)]

/-- The row sum of the conjugate charts: the sum of a row of the coordinate (Lemma 14.13). -/
def chartRowSum (s : Bool) (M : TableBank DL DR s) (t : ℕ) : E.K.K :=
  ∑ v : Fin q, E.bankCoord s M t (Classical.arbitrary (Fin q)) v

end EvenTableLetters

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

/-- The number of a label of the table. -/
abbrev labelNumber (x : TableLabel (TableBank DL DR) St Cat) : ℕ := TableLabel.number x

/-- The chart coupon at its type: the conjugate matrix coordinate. -/
theorem tableCoupon_chart (s : Bool) (M : TableBank DL DR s) (t : ℕ) (x z : Fin q) :
    I.tableCoupon (labelNumber (.chart s M : TableLabel (TableBank DL DR) St Cat)) [] (E.chartWordOf s M)
      [t, z.val, x.val] [] = star (E.bankCoord s M t x z) := by
  rw [labelNumber, I.tableCoupon_number]
  simp [tableEntry, EvenTableLetters.chartWordOf, EvenTableLetters.chartEntry, x.isLt, z.isLt]

/-- The unnormalised chart coupon is the inverse of the unit of the vacuum times the chart coupon (Lemma 14.22). -/
theorem tableCoupon_chartRaw (s : Bool) (M : TableBank DL DR s) (t x z : ℕ) :
    I.tableCoupon (labelNumber (.chartRaw s M : TableLabel (TableBank DL DR) St Cat)) [] (E.chartWordOf s M)
      [t, x, z] [] = ((E.vacUnit s M)⁻¹ : E.K.Kˣ) *
        I.tableCoupon (labelNumber (.chart s M : TableLabel (TableBank DL DR) St Cat)) [] (E.chartWordOf s M)
          [t, x, z] [] := by
  rw [labelNumber, labelNumber, I.tableCoupon_number, I.tableCoupon_number]
  simp [tableEntry, EvenTableLetters.chartWordOf]

/-- The vacuum coupon at its type is the unit `vacUnit` times the row sums of the coordinates (for Lemma 14.13). -/
theorem tableCoupon_vacuum (s : Bool) (M : TableBank DL DR s) (t : ℕ) (ht : t < E.dim (E.bankN s M)) (u : Fin q) :
    I.tableCoupon (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) [] [(E.bankN s M, true)] [t] [] =
      E.vacUnit s M * ∑ v : Fin q, E.bankCoord s M t u v := by
  rw [labelNumber, I.tableCoupon_number]
  simp only [tableEntry, oldWord, I.catalogue_entry, and_self, ite_true]
  exact E.oldEntry_vacuum I.Cpl s M t ht u

/-- **The charts are orthonormal** (Lemma 14.13). -/
theorem chart_isometry (s : Bool) (M : TableBank DL DR s) (t t' : ℕ) (ht : t < E.dim (E.bankN s M))
    (ht' : t' < E.dim (E.bankN s M)) :
    ∑ x : Fin q, ∑ z : Fin q,
        star (I.tableCoupon (labelNumber (.chart s M : TableLabel (TableBank DL DR) St Cat)) [] (E.chartWordOf s M)
          [t, x.val, z.val] []) *
        I.tableCoupon (labelNumber (.chart s M : TableLabel (TableBank DL DR) St Cat)) [] (E.chartWordOf s M)
          [t', x.val, z.val] [] = if t = t' then 1 else 0 := by
  simp only [I.tableCoupon_chart, star_star]
  rw [Finset.sum_comm]
  have e := congrArg star (E.bankCoord_orthonormal s M t t' ht ht')
  simp only [star_sum, star_mul', star_star] at e
  rw [e]
  by_cases h : t = t' <;> simp [h]

/-- **The columns of the charts are orthonormal up to `q`** (Lemma 14.13). -/
theorem chart_columns (s : Bool) (M : TableBank DL DR s) (t t' : ℕ) (ht : t < E.dim (E.bankN s M))
    (ht' : t' < E.dim (E.bankN s M)) (i : Fin q) :
    (q : E.K.K) * ∑ x : Fin q,
        I.tableCoupon (labelNumber (.chart s M : TableLabel (TableBank DL DR) St Cat)) [] (E.chartWordOf s M)
          [t, i.val, x.val] [] *
        star (I.tableCoupon (labelNumber (.chart s M : TableLabel (TableBank DL DR) St Cat)) [] (E.chartWordOf s M)
          [t', i.val, x.val] []) = if t = t' then 1 else 0 := by
  simp only [I.tableCoupon_chart, star_star]
  rw [E.bankCoord_column s M t t' ht ht' i]
  split_ifs
  · exact mul_inv_cancel₀ E.q_nonzero
  · exact mul_zero _

/-- **The conjugate charts have constant row sums** (Lemma 14.13). -/
theorem chart_rows (s : Bool) (M : TableBank DL DR s) (t : ℕ) (ht : t < E.dim (E.bankN s M)) (x : Fin q) :
    ∑ z : Fin q, star (I.tableCoupon (labelNumber (.chart s M : TableLabel (TableBank DL DR) St Cat)) []
        (E.chartWordOf s M) [t, z.val, x.val] []) = E.chartRowSum s M t := by
  simp only [I.tableCoupon_chart, star_star, EvenTableLetters.chartRowSum]
  exact E.bankCoord_row s M t ht x _

/-- **The vacuum in the chart** (Lemma 14.13): the vacuum coupon is the unit `vacUnit` times the row sums. -/
theorem vacuum_rows (s : Bool) (M : TableBank DL DR s) (t : ℕ) (ht : t < E.dim (E.bankN s M)) :
    I.tableCoupon (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) [] [(E.bankN s M, true)] [t] [] =
      (E.vacUnit s M : E.K.K) * E.chartRowSum s M t :=
  I.tableCoupon_vacuum s M t ht _

/-- **The own blocks of the dual letter in the chart** (Lemma 14.13): `S_(j i)(t', t) = q conj(chart_t'(i, j))
chart_t(i, j)`. -/
theorem chart_own (s : Bool) (M : TableBank DL DR s) (j i : Fin q) (t' t : ℕ) (ht' : t' < E.dim (E.bankN s M))
    (ht : t < E.dim (E.bankN s M)) :
    E.pass s (E.bankN s M, true) j.val i.val t' t =
      (q : E.K.K) * star (I.tableCoupon (labelNumber (.chart s M : TableLabel (TableBank DL DR) St Cat)) []
          (E.chartWordOf s M) [t', i.val, j.val] []) *
        I.tableCoupon (labelNumber (.chart s M : TableLabel (TableBank DL DR) St Cat)) [] (E.chartWordOf s M)
          [t, i.val, j.val] [] := by
  simp only [I.tableCoupon_chart, star_star]
  rw [show (E.bankN s M, true) = ((E.bankN s M, false).1, !(E.bankN s M, false).2) from rfl,
    E.mate s _ (E.bankKey_mem s M), E.bankOwn_coord s M i.val j.val t t' i.isLt j.isLt ht ht']
  ring

/-- The opposite coefficients of the crossing (`islandKappa` for the crossing of the table). -/
theorem chart_opposite (s : Bool) (M : TableBank DL DR s) (i j a b : Fin q) (t : ℕ) (ht : t < E.dim (E.bankN s M)) :
    ∑ t' : Fin (E.dim (E.bankN s M)),
        I.tableCoupon (labelNumber (.chart s M : TableLabel (TableBank DL DR) St Cat)) [] (E.chartWordOf s M)
          [t'.val, b.val, a.val] [] * E.pass (!s) (E.bankN s M, true) j.val i.val t'.val t =
      ∑ x : Fin q, ∑ z : Fin q,
        I.tableCoupon (labelNumber (.chart s M : TableLabel (TableBank DL DR) St Cat)) [] (E.chartWordOf s M)
          [t, z.val, x.val] [] *
        islandKappa (q := q) (crossingEntry E.H) (crossingEntry E.H) s i.val j.val x.val z.val a.val b.val := by
  simp only [I.tableCoupon_chart]
  -- the dual letter: mate, then the self-adjointness of the blocks
  have hmate : ∀ t' : Fin (E.dim (E.bankN s M)), E.pass (!s) (E.bankN s M, true) j.val i.val t'.val t =
      star (E.pass (!s) (E.bankN s M, false) i.val j.val t'.val t) := by
    intro t'
    rw [show (E.bankN s M, true) = ((E.bankN s M, false).1, !(E.bankN s M, false).2) from rfl,
      E.mate (!s) _ (E.bankKey_mem s M), (E.magic (!s)).selfAdjoint _ (E.bankKey_mem s M)]
  simp only [hmate, ← star_mul', ← star_sum]
  rw [E.bankCoord_cable s M t ht j.val i.val j.isLt i.isLt a b]
  cases s
  · simp only [crossingCable, EvenTableLetters.bankCrossing, islandKappa, Bool.false_eq_true, ite_false, star_sum,
      star_mul', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun l _ => ?_
    rw [star_crossingEntry_outer E.H v'.val l.val i.val b.val]
    ring
  · simp only [crossingCable, EvenTableLetters.bankCrossing, islandKappa, ite_true, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← star_crossingEntry_inner E.H i.val v'.val b.val l.val]
    ring

end EvenTableInputs

end SymPlGH.Record.Direct
