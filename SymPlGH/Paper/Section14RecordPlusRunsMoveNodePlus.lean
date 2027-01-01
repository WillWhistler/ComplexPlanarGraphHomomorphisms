module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotExpr
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChain

/-!
# The expansions of the nodes that the moves write

The expansion of a node `rotate a n` of the expressions is the rotation (`PlusCatalogue.rotE`) of the expansion of
`a` by the ports of the first `n` letters of the target of `a` (`plusFrom_rotate`); that of `juxt a b` and of
`mtensor a b` is the tensor of the expansions (`plusFrom_juxt`, `plusFrom_mtensor`), and that of `apply m a` and of
`mcomp a m` their composite (`plusFrom_apply`, `plusFrom_mcomp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (legs : ℕ → Option (List Item × List Item)) (es : List ENode)

/-- **The expansion of a rotated node**, from the expansion and the items of the node it rotates. -/
theorem plusFrom_rotate {i a n : ℕ} (hi : i < es.length) (he : es[i] = .rotate a n) (ha : a < i) :
    (Cat.plusFrom ws leg K legs 0 [] es).getD i none =
      ((Cat.plusFrom ws leg K legs 0 [] es).getD a none).bind fun x => (legs a).bind fun la =>
        (splitItems ws n la.2).map fun c => Cat.rotE ws x (Cat.ports ws c.1) (Cat.ports ws c.2) := by
  have e := plusFrom_eq Cat ws leg K legs [] es
  simp only [List.length_nil] at e
  rw [e, foldApp_getD _ _ _ hi, he]
  simp only [nodePlus, getD_take, ha, ↓reduceIte]
  rfl

/-- **The expansion of a juxtaposition.** -/
theorem plusFrom_juxt {i a b : ℕ} (hi : i < es.length) (he : es[i] = .juxt a b) (ha : a < i) (hb : b < i) :
    (Cat.plusFrom ws leg K legs 0 [] es).getD i none =
      ((Cat.plusFrom ws leg K legs 0 [] es).getD a none).bind fun x =>
        ((Cat.plusFrom ws leg K legs 0 [] es).getD b none).map fun y => .tensor x y := by
  have e := plusFrom_eq Cat ws leg K legs [] es
  simp only [List.length_nil] at e
  rw [e, foldApp_getD _ _ _ hi, he]
  simp only [nodePlus, getD_take, ha, hb, ↓reduceIte]

/-- **The expansion of a tensor of maps.** -/
theorem plusFrom_mtensor {i a b : ℕ} (hi : i < es.length) (he : es[i] = .mtensor a b) (ha : a < i) (hb : b < i) :
    (Cat.plusFrom ws leg K legs 0 [] es).getD i none =
      ((Cat.plusFrom ws leg K legs 0 [] es).getD a none).bind fun x =>
        ((Cat.plusFrom ws leg K legs 0 [] es).getD b none).map fun y => .tensor x y := by
  have e := plusFrom_eq Cat ws leg K legs [] es
  simp only [List.length_nil] at e
  rw [e, foldApp_getD _ _ _ hi, he]
  simp only [nodePlus, getD_take, ha, hb, ↓reduceIte]

/-- **The expansion of a map applied to a node.** -/
theorem plusFrom_apply {i m a : ℕ} (hi : i < es.length) (he : es[i] = .apply m a) (hm : m < i) (ha : a < i) :
    (Cat.plusFrom ws leg K legs 0 [] es).getD i none =
      ((Cat.plusFrom ws leg K legs 0 [] es).getD a none).bind fun x =>
        ((Cat.plusFrom ws leg K legs 0 [] es).getD m none).map fun y => .comp x y := by
  have e := plusFrom_eq Cat ws leg K legs [] es
  simp only [List.length_nil] at e
  rw [e, foldApp_getD _ _ _ hi, he]
  simp only [nodePlus, getD_take, hm, ha, ↓reduceIte]

/-- **The expansion of a composite of maps.** -/
theorem plusFrom_mcomp {i a b : ℕ} (hi : i < es.length) (he : es[i] = .mcomp a b) (ha : a < i) (hb : b < i) :
    (Cat.plusFrom ws leg K legs 0 [] es).getD i none =
      ((Cat.plusFrom ws leg K legs 0 [] es).getD a none).bind fun x =>
        ((Cat.plusFrom ws leg K legs 0 [] es).getD b none).map fun y => .comp x y := by
  have e := plusFrom_eq Cat ws leg K legs [] es
  simp only [List.length_nil] at e
  rw [e, foldApp_getD _ _ _ hi, he]
  simp only [nodePlus, getD_take, ha, hb, ↓reduceIte]

end PlusCatalogue

end SymPlGH.Paper.Section14Record
