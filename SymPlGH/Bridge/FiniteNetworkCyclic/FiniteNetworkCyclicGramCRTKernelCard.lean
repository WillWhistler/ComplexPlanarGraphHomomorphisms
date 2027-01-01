module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTGeneratorKernelCard

/-!
# CRT cardinality for a physical numeric Gram table

The same square list of natural entries defines a row map over every
cyclic modulus. Coordinatewise Chinese remaindering intertwines these
maps, so the coefficient kernel over a coprime product has the product
of the two component cardinalities. No symmetry or nondegeneracy of
the printed table is needed.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical BigOperators

/-- The row equations of a printed square Gram table, with total
defaulted reads for malformed physical input. -/
def gramTypedRowHom (modulus width : ℕ)
    (rows : List (List ℕ)) :
    (Fin width → ZMod modulus) →+
      (Fin width → ZMod modulus) where
  toFun coefficients := fun row =>
    ∑ column : Fin width,
      ((rows[row.val]?.getD [])[column.val]?.getD 0 : ZMod modulus) *
        coefficients column
  map_zero' := by
    funext row
    simp
  map_add' := by
    intro left right
    funext row
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Raw Gram rows commute with coordinatewise CRT reduction. -/
theorem gramTypedRowHom_crtProjection
    (m n width : ℕ) (hcoprime : m.Coprime n)
    (rows : List (List ℕ))
    (coefficients : Fin width → ZMod (m * n))
    (row : Fin width) :
    (ZMod.chineseRemainder hcoprime)
        (gramTypedRowHom (m * n) width rows coefficients row) =
      (gramTypedRowHom m width rows
          (crtCoefficientEquiv m n hcoprime width
            coefficients).1 row,
        gramTypedRowHom n width rows
          (crtCoefficientEquiv m n hcoprime width
            coefficients).2 row) := by
  change (ZMod.chineseRemainder hcoprime)
      (∑ column : Fin width,
        ((rows[row.val]?.getD [])[column.val]?.getD 0 :
          ZMod (m * n)) * coefficients column) =
    (∑ column : Fin width,
        ((rows[row.val]?.getD [])[column.val]?.getD 0 :
          ZMod m) *
          (ZMod.chineseRemainder hcoprime
            (coefficients column)).1,
      ∑ column : Fin width,
        ((rows[row.val]?.getD [])[column.val]?.getD 0 :
          ZMod n) *
          (ZMod.chineseRemainder hcoprime
            (coefficients column)).2)
  simp only [map_sum, map_mul, map_natCast]
  apply Prod.ext
  · change (AddMonoidHom.fst (ZMod m) (ZMod n))
        (∑ column : Fin width,
          (((rows[row.val]?.getD [])[column.val]?.getD 0 : ℕ) :
            ZMod m × ZMod n) *
            (ZMod.chineseRemainder hcoprime
              (coefficients column))) = _
    rw [map_sum]
    simp
  · change (AddMonoidHom.snd (ZMod m) (ZMod n))
        (∑ column : Fin width,
          (((rows[row.val]?.getD [])[column.val]?.getD 0 : ℕ) :
            ZMod m × ZMod n) *
            (ZMod.chineseRemainder hcoprime
              (coefficients column))) = _
    rw [map_sum]
    simp

/-- Exact cardinality of the printed Gram row kernel across two
coprime factors, including singular and empty Gram tables. -/
theorem gramTypedRowHom_crtKernelCard
    (m n : ℕ) (hcoprime : m.Coprime n)
    (hm : 0 < m) (hn : 0 < n)
    (width : ℕ)
    (rows : List (List ℕ)) :
    letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    letI : NeZero (m * n) :=
      ⟨Nat.ne_of_gt (Nat.mul_pos hm hn)⟩
    Fintype.card (gramTypedRowHom (m * n) width rows).ker =
      Fintype.card (gramTypedRowHom m width rows).ker *
        Fintype.card (gramTypedRowHom n width rows).ker := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  letI : NeZero (m * n) :=
    ⟨Nat.ne_of_gt (Nat.mul_pos hm hn)⟩
  exact crt_compatible_generator_kernel_card m n width
    width hcoprime hm hn
    (gramTypedRowHom (m * n) width rows)
    (gramTypedRowHom m width rows)
    (gramTypedRowHom n width rows)
    (gramTypedRowHom_crtProjection m n width hcoprime rows)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
