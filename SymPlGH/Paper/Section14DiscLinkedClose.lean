module

public import SymPlGH.Paper.Section14DiscLinkedDefs
public import SymPlGH.Paper.Section14RecordPlusRunsOffset

/-!
# The letters linked through a pairing (Section 14.10, Lemma 14.55)

A pairing `L Y Y^∨ R → L R` after an expression joins, through its cap, the letter at the place `k` of `Y` in the
target of the expression to the letter at the mirror place of `Y^∨`: both are joined by the bands of the composite to
the one letter that the cap reads at both of its sides (`stepLinked_comp_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (ws : WordProgram)

/-- **Two letters of the target of the first arm of a composite meeting one letter of the source of the second** are
linked, by two bands. -/
theorem stepLinked_band_head {F H : CExpr P.R.signature} {a b : ℕ} {x y z : ℕ × ℕ}
    (hx : ((runTgt ws F 0).map Prod.fst)[a]? = some x) (hy : ((runTgt ws F 0).map Prod.fst)[b]? = some y)
    (hza : ((runSrc ws H (leafCount F)).map Prod.fst)[a]? = some z)
    (hzb : ((runSrc ws H (leafCount F)).map Prod.fst)[b]? = some z) :
    StepLinked ws (.comp F H) x y := by
  have j : ∀ k u, ((runTgt ws F 0).map Prod.fst)[k]? = some u →
      ((runSrc ws H (leafCount F)).map Prod.fst)[k]? = some z →
      ∃ st, StepJoins ws (plusPasses ws) (.comp F H) st u z := fun k u hu hz =>
    ⟨.band 0 k, (runTgt ws F 0).map Prod.fst, (runSrc ws H (leafCount F)).map Prod.fst,
      by simp [compPairs], hu, hz⟩
  exact .trans _ _ _ (.rel _ _ (j a x hx hza)) (.symm _ _ (.rel _ _ (j b y hy hzb)))

/-- The source of a cap reads the letter `m - 1 - k` at the place `k`. -/
theorem runSrc_cap_fst_lt (w : ℕ × Bool) (o : ℕ) {k : ℕ} (hk : k < (portWordAt ws w).length) :
    ((runSrc ws (CExpr.cap (S := P.R.signature) w) o).map Prod.fst)[k]? =
      some (o, (portWordAt ws w).length - 1 - k) := by
  simp only [runSrc, lettersAt, List.map_append, List.map_reverse, List.map_map]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by simp; omega)]
  simp only [List.getElem?_map, List.length_map, List.length_range]
  rw [List.getElem?_range (by omega)]
  rfl

/-- The source of a cap reads the letter `k` at the place `m + k`. -/
theorem runSrc_cap_fst_ge (w : ℕ × Bool) (o : ℕ) {k : ℕ} (hk : k < (portWordAt ws w).length) :
    ((runSrc ws (CExpr.cap (S := P.R.signature) w) o).map Prod.fst)[(portWordAt ws w).length + k]? =
      some (o, k) := by
  simp only [runSrc, lettersAt, List.map_append, List.map_reverse, List.map_map]
  rw [List.getElem?_append_right (by simp)]
  simp [hk]

theorem length_runSrc_cap (w : ℕ × Bool) (o : ℕ) :
    (runSrc ws (CExpr.cap (S := P.R.signature) w) o).length = 2 * (portWordAt ws w).length := by
  simp [runSrc, lettersAt]; omega

/-- **A cap beside a prefix and a suffix** reads one letter at the places `n + k` and `n + m + (m - 1 - k)`,
`n` the length of the source of the prefix. -/
theorem runSrc_capMid (A B : CExpr P.R.signature) (w : ℕ × Bool) (o : ℕ) {k : ℕ}
    (hk : k < (portWordAt ws w).length) :
    ((runSrc ws (CExpr.tensor A (.tensor (.cap w) B)) o).map Prod.fst)[(runSrc ws A o).length + k]? =
        some (o + leafCount A, (portWordAt ws w).length - 1 - k) ∧
      ((runSrc ws (CExpr.tensor A (.tensor (.cap w) B)) o).map Prod.fst)[(runSrc ws A o).length +
          ((portWordAt ws w).length + ((portWordAt ws w).length - 1 - k))]? =
        some (o + leafCount A, (portWordAt ws w).length - 1 - k) := by
  have hl := length_runSrc_cap (P := P) ws w (o + leafCount A)
  rw [show runSrc ws (CExpr.tensor A (.tensor (.cap w) B)) o = runSrc ws A o ++
    (runSrc ws (CExpr.cap w) (o + leafCount A) ++ runSrc ws B (o + leafCount A + leafCount (CExpr.cap (S := P.R.signature) w)))
    from rfl, List.map_append, List.map_append]
  constructor
  · rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
    simpa using runSrc_cap_fst_lt ws w (o + leafCount A) hk
  · rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
    simpa using runSrc_cap_fst_ge ws w (o + leafCount A) (k := (portWordAt ws w).length - 1 - k) (by omega)

/-- **A pairing after an expression** links the letter at the place `n + k` of its target to that at the mirror
place `n + m + (m - 1 - k)`, `n` the length of the source of the prefix beside the cap. -/
theorem stepLinked_comp_cap {F A B : CExpr P.R.signature} {w : ℕ × Bool} {k : ℕ} {x y : ℕ × ℕ}
    (hk : k < (portWordAt ws w).length)
    (hx : ((runTgt ws F 0).map Prod.fst)[(runSrc ws A (leafCount F)).length + k]? = some x)
    (hy : ((runTgt ws F 0).map Prod.fst)[(runSrc ws A (leafCount F)).length +
      ((portWordAt ws w).length + ((portWordAt ws w).length - 1 - k))]? = some y) :
    StepLinked ws (.comp F (.tensor A (.tensor (.cap w) B))) x y :=
  stepLinked_band_head ws hx hy (runSrc_capMid ws A B w (leafCount F) hk).1 (runSrc_capMid ws A B w (leafCount F) hk).2

end SymPlGH.Paper.Section14Composite
