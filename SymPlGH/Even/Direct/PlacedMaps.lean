module

public import SymPlGH.Even.Direct.WordProjections
public import SymPlGH.Even.Direct.EntranceLetter

/-!
# Placed maps between physical words

Theorem 14.1 (every generator realised at a boundary fixing shores and charges, the
passage of a word as the composite of the passages of its letters). A map `F` between two physical words `u`, `v`
(lists of shores, with current words `pu`, `pv`) is **placed** when a nonzero multiple of it is the table of an
actual placed operator on these words, read in the field `K'` by `ι` (`PlacedMap`). Placed maps compose in series
(`PlacedMap.series`: the middle word summed) and in parallel (`PlacedMap.parallel`: the words concatenated). Words
are lists, so a placed map moves along equalities of words by substitution.

* `PlacedMap`, `PlacedMap.series`, `PlacedMap.parallel`, `PlacedMap.of_ofFn`, `PlacedMap.congr`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P) {K' : Type} [Field K'] (ι : P.field.K →+* K')

local notation "Colour" => Fin q ⊕ Fin q

/-- **A placed map between physical words** (Theorem 14.1): a nonzero multiple of `F` is the table of an actual placed
operator from the word `u` with the currents `pu` to the word `v` with the currents `pv`, the table read on
lists of colours. -/
def PlacedMap (u v : List Bool) (pu pv : List R.PortCurrent) (F : List Colour → List Colour → K') : Prop :=
  ∃ (G : MarkedRectangularOperator R u.get v.get (currentAt R pu) (currentAt R pv)) (c : K'), c ≠ 0 ∧
    ∀ y z, ι (G.table y z) = c * F (List.ofFn y) (List.ofFn z)

variable {R ι}

/-- A placed map is placed for every map agreeing with it on lists of the lengths of its words. -/
theorem PlacedMap.congr {u v : List Bool} {pu pv : List R.PortCurrent} {F F' : List Colour → List Colour → K'}
    (h : PlacedMap R ι u v pu pv F)
    (e : ∀ Y Z, Y.length = v.length → Z.length = u.length → F Y Z = F' Y Z) :
    PlacedMap R ι u v pu pv F' := by
  obtain ⟨G, c, hc, hG⟩ := h
  exact ⟨G, c, hc, fun y z => by rw [hG, e _ _ (by simp) (by simp)]⟩

/-- A placed operator on functions of words read as lists is a placed map. -/
theorem PlacedMap.of_ofFn {b d : ℕ} {u : Fin b → Bool} {v : Fin d → Bool} {pu : Fin b → R.PortCurrent}
    {pv : Fin d → R.PortCurrent} (G : MarkedRectangularOperator R u v pu pv) (c : K') (hc : c ≠ 0)
    (F : List Colour → List Colour → K') (hG : ∀ y z, ι (G.table y z) = c * F (List.ofFn y) (List.ofFn z)) :
    PlacedMap R ι (List.ofFn u) (List.ofFn v) (List.ofFn pu) (List.ofFn pv) F := by
  have hb : (List.ofFn u).length = b := by simp
  have hd : (List.ofFn v).length = d := by simp
  have hpu : (List.ofFn pu).length = b := by simp
  have hcur : ∀ {n k : ℕ} (p : Fin n → R.PortCurrent) (h : k = n) (i : Fin k),
      (p ∘ Fin.cast h) i = currentAt R (List.ofFn p) i := by
    intro n k p h i
    have hi : (i : ℕ) < n := h ▸ i.isLt
    simp [currentAt, List.getD_eq_getElem?_getD, Fin.cast, hi]
  refine ⟨recastOperator G hb hd (funext fun i => by simp only [Function.comp_apply, List.get_ofFn])
    (funext fun i => by simp only [Function.comp_apply, List.get_ofFn])
    (funext fun i => hcur pu hb i) (funext fun i => hcur pv hd i), c, hc, fun y z => ?_⟩
  rw [recastOperator_table, hG]
  congr 2
  · exact (List.ofFn_congr hd.symm _).trans (by congr 1)
  · exact (List.ofFn_congr hb.symm _).trans (by congr 1)

/-- **Placed maps compose in series** (Theorem 14.1): the middle word is summed. -/
theorem PlacedMap.series {u v w : List Bool} {pu pv pw : List R.PortCurrent} {F G : List Colour → List Colour → K'}
    (hF : PlacedMap R ι u v pu pv F) (hG : PlacedMap R ι v w pv pw G) :
    PlacedMap R ι u w pu pw (fun Y Z => ∑ m : Fin v.length → Colour, G Y (List.ofFn m) * F (List.ofFn m) Z) := by
  obtain ⟨A, a, ha, hA⟩ := hF
  obtain ⟨B, b, hb, hB⟩ := hG
  refine ⟨A.series B, b * a, mul_ne_zero hb ha, fun y z => ?_⟩
  rw [table_series, Matrix.mul_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, hA, hB]
  ring

/-- **Placed maps compose in parallel** (Theorem 14.1): the words are concatenated and the map reads the two parts. -/
theorem PlacedMap.parallel {u v u' v' : List Bool} {pu pv pu' pv' : List R.PortCurrent}
    {F F' : List Colour → List Colour → K'}
    (hF : PlacedMap R ι u v pu pv F) (hF' : PlacedMap R ι u' v' pu' pv' F')
    (hpu : pu.length = u.length) (hpv : pv.length = v.length) (hpu' : pu'.length = u'.length)
    (hpv' : pv'.length = v'.length) :
    PlacedMap R ι (u ++ u') (v ++ v') (pu ++ pu') (pv ++ pv')
      (fun Y Z => F (Y.take v.length) (Z.take u.length) * F' (Y.drop v.length) (Z.drop u.length)) := by
  obtain ⟨A, a, ha, hA⟩ := hF
  obtain ⟨B, b, hb, hB⟩ := hF'
  have hT := PlacedMap.of_ofFn (A.parallel B) (a * b) (mul_ne_zero ha hb)
    (fun Y Z => F (Y.take v.length) (Z.take u.length) * F' (Y.drop v.length) (Z.drop u.length)) (fun y z => by
      obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (Fin.appendEquiv v.length v'.length).surjective y
      obtain ⟨⟨z₁, z₂⟩, rfl⟩ := (Fin.appendEquiv u.length u'.length).surjective z
      change ι ((A.parallel B).table (Fin.append y₁ y₂) (Fin.append z₁ z₂)) =
        a * b * (F ((List.ofFn (Fin.append y₁ y₂)).take v.length) ((List.ofFn (Fin.append z₁ z₂)).take u.length) *
          F' ((List.ofFn (Fin.append y₁ y₂)).drop v.length) ((List.ofFn (Fin.append z₁ z₂)).drop u.length))
      rw [table_parallel, map_mul, hA, hB, List.ofFn_fin_append, List.ofFn_fin_append]
      simp only [List.take_left', List.drop_left', List.length_ofFn]
      ring)
  have ofFn_cur : ∀ (l : List R.PortCurrent) (n : ℕ) (h : l.length = n), List.ofFn (currentAt R l : Fin n → _) = l :=
    fun l n h => ofFn_currentAt_eq l h
  rw [List.ofFn_fin_append, List.ofFn_fin_append, List.ofFn_fin_append, List.ofFn_fin_append, List.ofFn_get,
    List.ofFn_get, List.ofFn_get, List.ofFn_get, ofFn_cur pu _ hpu, ofFn_cur pv _ hpv, ofFn_cur pu' _ hpu',
    ofFn_cur pv' _ hpv'] at hT
  exact hT

variable (ι) in
/-- The table of a placed operator read on lists of colours (zero off the lengths of its words). -/
def readTable {b d : ℕ} {u : Fin b → Bool} {v : Fin d → Bool} {pu : Fin b → R.PortCurrent} {pv : Fin d → R.PortCurrent}
    (G : MarkedRectangularOperator R u v pu pv) (Y Z : List Colour) : K' :=
  if h : Y.length = d ∧ Z.length = b then
    ι (G.table (fun k => Y[k.val]'(h.1 ▸ k.isLt)) (fun k => Z[k.val]'(h.2 ▸ k.isLt)))
  else 0

/-- Reading the table at lists of entries is the embedded table entry. -/
theorem readTable_ofFn {b d : ℕ} {u : Fin b → Bool} {v : Fin d → Bool} {pu : Fin b → R.PortCurrent}
    {pv : Fin d → R.PortCurrent} (G : MarkedRectangularOperator R u v pu pv) (y : Fin d → Colour) (z : Fin b → Colour) :
    readTable ι G (List.ofFn y) (List.ofFn z) = ι (G.table y z) := by
  simp [readTable]

/-- **A placed operator is a placed map** with its table read on lists. -/
theorem PlacedMap.of_operator {u v : List Bool} {pu pv : List R.PortCurrent}
    (G : MarkedRectangularOperator R u.get v.get (currentAt R pu) (currentAt R pv)) :
    PlacedMap R ι u v pu pv (readTable ι G) :=
  ⟨G, 1, one_ne_zero, fun y z => by rw [readTable_ofFn, one_mul]⟩

/-- **A placed operator on functions of words is a placed map** on the lists of its words. -/
theorem PlacedMap.of_fn_operator {b d : ℕ} {u : Fin b → Bool} {v : Fin d → Bool} {pu : Fin b → R.PortCurrent}
    {pv : Fin d → R.PortCurrent} (G : MarkedRectangularOperator R u v pu pv) :
    PlacedMap R ι (List.ofFn u) (List.ofFn v) (List.ofFn pu) (List.ofFn pv) (readTable ι G) :=
  PlacedMap.of_ofFn G 1 one_ne_zero _ fun y z => by rw [readTable_ofFn, one_mul]

end SymPlGH.Record.Direct
