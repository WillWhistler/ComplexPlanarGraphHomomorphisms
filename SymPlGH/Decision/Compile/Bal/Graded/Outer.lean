module

public import SymPlGH.Decision.Compile.Bal.Graded.ModelTab
public import SymPlGH.Decision.Compile.Bal.SlotModel

/-!
# The letters outside the shape of a grading part

Section 44: the grading letters, and the objects `B_r`, `A_Z` of the rules
and of the input letters, are bimodules over the reference that need not be letters of the concrete category `T`
of the shape. A grading part lists them as outer letters: codes `nT + 1, …, nT + m` after the codes of the shape,
each with its size and the slots of the actions of the basis of the reference (`GPart.outer`).

* `Shape.withOuter s o`: the shape with the outer letters appended to its letters and their action slots;
* `Shape.actionChecks_withOuter`: the action checks of the shape and the checks of every outer letter give the
  action checks of the shape with the outer letters appended (the letters of the shape keep their checks,
  `Shape.letterChecks_withOuter`);
* `OuterFacts M g`: a model of the shape whose outer codes carry the outer letters (their sizes and the actions
  of the reference read from their slots);
* `Model.ofWithOuter`: a model of the shape with the outer letters appended is a model of the shape, with the
  outer facts (`Model.ofWithOuter_outer`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal.Graded
open scoped Matrix

namespace Shape

/-- **The shape with the outer letters appended**: their sizes after the letters of the shape, their action
slots after those of the reference and of the letters of the shape. -/
def withOuter (s : Shape) (o : List OuterC) : Shape :=
  (s.dims ++ o.map (·.1), s.nsym, s.mats, s.swaps, s.remPass, s.bmaps, s.eblocks, s.symGens, s.catGens,
    s.queries, s.extra, s.kdim,
    (List.range (s.dims.length + 1)).map (fun c => s.actL.getD c []) ++ o.map (·.2.1),
    (List.range (s.dims.length + 1)).map (fun c => s.actR.getD c []) ++ o.map (·.2.2))

variable (s : Shape) (o : List OuterC)

/-- Adding outer letters keeps the number of symmetric letters. -/
theorem withOuter_nsym : (s.withOuter o).nsym = s.nsym := rfl
/-- Extending a shape by outer letters does not change its matrices. -/
theorem withOuter_mat (A : ℕ → FM) (k : ℕ) : (s.withOuter o).mat A k = s.mat A k := rfl
/-- The letter dimensions of the extended shape are those of the shape followed by those of the
    outer letters. -/
theorem withOuter_dims : (s.withOuter o).dims = s.dims ++ o.map (·.1) := rfl

/-- Adding outer letters keeps the dimensions of the letters of the shape. -/
theorem withOuter_dim {g : ℕ} (hg : g < s.dims.length) : (s.withOuter o).dim g = s.dim g := by
  simp only [dim, withOuter_dims]
  rw [List.getD_append _ _ _ _ hg]

/-- Extending a shape by outer letters keeps the dimensions of its own letters. -/
theorem withOuter_cdim {c : ℕ} (hc : c ≤ s.dims.length) : (s.withOuter o).cdim c = s.cdim c := by
  rcases c with _ | c
  · rfl
  · simp only [cdim, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact withOuter_dim s o (by omega)

/-- The `m`-th outer letter of the extended shape has its listed dimension. -/
theorem withOuter_cdim_outer {m : ℕ} (hm : m < o.length) :
    (s.withOuter o).cdim (s.dims.length + 1 + m) = (o.getD m default).1 := by
  simp only [cdim, show s.dims.length + 1 + m ≠ 0 by omega, ↓reduceIte, dim, withOuter_dims]
  rw [show s.dims.length + 1 + m - 1 = s.dims.length + m by omega, List.getD_append_right _ _ _ _ (by omega),
    show s.dims.length + m - s.dims.length = m by omega, List.getD_eq_getElem _ _ (by simpa using hm),
    List.getD_eq_getElem _ _ hm, List.getElem_map]

/-- The left action table after adding outer letters is the padded table followed by the left
    actions of the outer letters. -/
theorem withOuter_actL : (s.withOuter o).actL =
    (List.range (s.dims.length + 1)).map (fun c => s.actL.getD c []) ++ o.map (·.2.1) := rfl

/-- The right action table after adding outer letters is the padded table followed by the right
    actions of the outer letters. -/
theorem withOuter_actR : (s.withOuter o).actR =
    (List.range (s.dims.length + 1)).map (fun c => s.actR.getD c []) ++ o.map (·.2.2) := rfl

/-- Extending a shape by outer letters keeps the left action slots of its own letters. -/
theorem withOuter_actLIdx {c : ℕ} (hc : c ≤ s.dims.length) (i : ℕ) :
    (s.withOuter o).actLIdx c i = s.actLIdx c i := by
  simp only [actLIdx, withOuter_actL]
  rw [List.getD_append _ _ _ _ (by simp; omega)]
  have e : ((List.range (s.dims.length + 1)).map fun c => s.actL.getD c []).getD c [] = s.actL.getD c [] := by
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  rw [e]

/-- Extending a shape by outer letters keeps the right action slots of its own letters. -/
theorem withOuter_actRIdx {c : ℕ} (hc : c ≤ s.dims.length) (i : ℕ) :
    (s.withOuter o).actRIdx c i = s.actRIdx c i := by
  simp only [actRIdx, withOuter_actR]
  rw [List.getD_append _ _ _ _ (by simp; omega)]
  have e : ((List.range (s.dims.length + 1)).map fun c => s.actR.getD c []).getD c [] = s.actR.getD c [] := by
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  rw [e]

/-- Adding outer letters does not decrease the number of codes. -/
theorem ncode_le_withOuter : s.ncode ≤ (s.withOuter o).ncode := by
  simp only [ncode, withOuter_dims, withOuter_nsym, List.length_append]
  omega

/-- The code of every outer letter is at most the number of codes after adding outer letters. -/
theorem withOuter_le_ncode {m : ℕ} (hm : m < o.length) : s.dims.length + 1 + m ≤ (s.withOuter o).ncode :=
  le_max_of_le_left (by simp only [withOuter_dims, List.length_append, List.length_map]; omega)

/-- The left action slots of the `m`-th outer letter of the extended shape are those listed for it. -/
theorem withOuter_actLIdx_outer {m : ℕ} (hm : m < o.length) (i : ℕ) :
    (s.withOuter o).actLIdx (s.dims.length + 1 + m) i = (o.getD m default).2.1.getD i 0 := by
  simp only [actLIdx, withOuter_actL]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_map, List.length_range]
  rw [show s.dims.length + 1 + m - (s.dims.length + 1) = m by omega]
  have e : (o.map (·.2.1)).getD m [] = (o.getD m default).2.1 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getD_eq_getElem _ _ hm]
    simp
  rw [e]

/-- The right action slots of the `m`-th outer letter of the extended shape are those listed for
    it. -/
theorem withOuter_actRIdx_outer {m : ℕ} (hm : m < o.length) (i : ℕ) :
    (s.withOuter o).actRIdx (s.dims.length + 1 + m) i = (o.getD m default).2.2.getD i 0 := by
  simp only [actRIdx, withOuter_actR]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_map, List.length_range]
  rw [show s.dims.length + 1 + m - (s.dims.length + 1) = m by omega]
  have e : (o.map (·.2.2)).getD m [] = (o.getD m default).2.2 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getD_eq_getElem _ _ hm]
    simp
  rw [e]

/-! ### The action checks with the outer letters appended -/

variable (A : ℕ → FM)

/-- Extending a shape by outer letters does not change its left regular actions. -/
theorem withOuter_regL : (s.withOuter o).regL A = s.regL A := by
  funext i
  simp only [regL, withOuter_actLIdx s o (Nat.zero_le _)]
  rfl

/-- Adding outer letters keeps the right regular actions. -/
theorem withOuter_regR : (s.withOuter o).regR A = s.regR A := by
  funext i
  simp only [regR, withOuter_actRIdx s o (Nat.zero_le _)]
  rfl

/-- Adding outer letters keeps the structure constants. -/
theorem withOuter_cst : (s.withOuter o).cst A = s.cst A := by
  funext l i j
  simp only [cst, withOuter_regL]
  rfl

/-- **The checks of one letter at a size**, for left and right action matrices `L`, `R`, structure constants
`cs` and traces `tr` of the regular matrices of the reference (the fields of `LetterChecks`). -/
structure LetterAt (k n : ℕ) (L R : ℕ → FM) (cs : Fin k → Fin k → Fin k → ℂ) (tr : Fin k → ℂ) : Prop where
  mulL : ∀ i j : Fin k, fmat n (L i) * fmat n (L j) = ∑ l, cs l i j • fmat n (L l)
  unitL : ∑ i : Fin k, tr i • fmat n (L i) = 1
  saL : ∀ i : Fin k, (fmat n (L i))ᴴ = fmat n (L i)
  mulR : ∀ i j : Fin k, fmat n (R i) * fmat n (R j) = ∑ l, cs l j i • fmat n (R l)
  unitR : ∑ i : Fin k, tr i • fmat n (R i) = 1
  saR : ∀ i : Fin k, (fmat n (R i))ᴴ = fmat n (R i)
  comm : ∀ i j : Fin k, fmat n (L i) * fmat n (R j) = fmat n (R j) * fmat n (L i)

/-- The letter checks of a letter are the action identities `LetterAt` at its stored action
    matrices. -/
theorem letterChecks_iff (gl : ℕ) :
    s.LetterChecks A gl ↔ LetterAt s.kdim (s.dim gl) (fun i => s.mat A (s.actLIdx (gl + 1) i))
      (fun i => s.mat A (s.actRIdx (gl + 1) i)) (s.cst A) (fun i => Matrix.trace (s.regL A i)) :=
  ⟨fun h => ⟨h.mulL, h.unitL, h.saL, h.mulR, h.unitR, h.saR, h.comm⟩,
    fun h => ⟨h.mulL, h.unitL, h.saL, h.mulR, h.unitR, h.saR, h.comm⟩⟩

/-- **The letters of the shape keep their checks** with the outer letters appended. -/
theorem letterChecks_withOuter {gl : ℕ} (hgl : gl < s.dims.length) (h : s.LetterChecks A gl) :
    (s.withOuter o).LetterChecks A gl := by
  rw [letterChecks_iff] at h ⊢
  have hL : (fun i => (s.withOuter o).mat A ((s.withOuter o).actLIdx (gl + 1) i)) =
      fun i => s.mat A (s.actLIdx (gl + 1) i) := by
    funext i
    rw [withOuter_actLIdx s o (by omega)]
    rfl
  have hR : (fun i => (s.withOuter o).mat A ((s.withOuter o).actRIdx (gl + 1) i)) =
      fun i => s.mat A (s.actRIdx (gl + 1) i) := by
    funext i
    rw [withOuter_actRIdx s o (by omega)]
    rfl
  rw [withOuter_dim s o hgl, hL, hR, withOuter_cst, withOuter_regL]
  exact h

/-- **The action checks with the outer letters appended**: the action checks of the shape and the checks of
every outer letter. -/
theorem actionChecks_withOuter (ha : s.ActionChecks A)
    (hO : ∀ m < o.length, (s.withOuter o).LetterChecks A (s.dims.length + m)) :
    (s.withOuter o).ActionChecks A where
  sa := by rw [withOuter_regL]; exact ha.sa
  orth := by rw [withOuter_regL]; exact ha.orth
  sumSq := by rw [withOuter_regL]; exact ha.sumSq
  mul := by rw [withOuter_regL, withOuter_cst]; exact ha.mul
  regLeft := by rw [withOuter_regL, withOuter_cst]; exact ha.regLeft
  regRight := by rw [withOuter_regR, withOuter_cst]; exact ha.regRight
  letters gl hgl := by
    rcases lt_or_ge gl s.dims.length with h | h
    · exact letterChecks_withOuter s o A h (ha.letters gl h)
    · obtain ⟨m, rfl⟩ : ∃ m, gl = s.dims.length + m := ⟨gl - s.dims.length, by omega⟩
      have hm : m < o.length := by
        simp only [withOuter_dims, List.length_append, List.length_map] at hgl
        omega
      exact hO m hm

end Shape

end SymPlGH.Decision.Compile.Bal

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal

/-- **The outer letters of a grading part in a model** of its shape: the outer codes carry the listed sizes,
and the actions of the basis of the reference on them are read from their action slots. -/
structure OuterFacts {s : Shape} {A : ℕ → FM} (M : Model s A) (g : GPart) : Prop where
  dim : ∀ m < g.outer.length, M.r.dim (s.dims.length + 1 + m) = (g.outer.getD m default).1
  lact : ∀ m < g.outer.length, ∀ i < s.kdim, M.r.lact [s.dims.length + 1 + m] i =
    fbox (g.outer.getD m default).1 (g.outer.getD m default).1 (s.mat A ((g.outer.getD m default).2.1.getD i 0))
  ract : ∀ m < g.outer.length, ∀ i < s.kdim, M.r.ract [s.dims.length + 1 + m] i =
    fbox (g.outer.getD m default).1 (g.outer.getD m default).1 (s.mat A ((g.outer.getD m default).2.2.getD i 0))

end SymPlGH.Decision.Compile.Bal.Graded

namespace SymPlGH.Decision.Compile.Bal.Model

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded

variable {s : Shape} {A : ℕ → FM} {o : List OuterC}

/-- When the symmetric letters are among the letters, the number of codes is the number of letters. -/
theorem ncode_eq (hns : s.nsym ≤ s.dims.length) : s.ncode = s.dims.length := by
  simp only [Shape.ncode]; omega

/-- **A model of the shape with the outer letters appended is a model of the shape.** -/
def ofWithOuter (M : Model (s.withOuter o) A) (hns : s.nsym ≤ s.dims.length) : Model s A where
  C := M.C
  d := M.d
  r := M.r
  Lt := M.Lt
  ol_Lt := M.ol_Lt
  u_eq := M.u_eq
  dim_eq c hc := by
    have hc' : c ≤ s.dims.length := by rw [← ncode_eq hns]; exact hc
    rw [M.dim_eq c (hc.trans (Shape.ncode_le_withOuter s o)), Shape.withOuter_cdim s o hc']
  lact_one c hc i hi := by
    have hc' : c ≤ s.dims.length := by rw [← ncode_eq hns]; exact hc
    rw [M.lact_one c (hc.trans (Shape.ncode_le_withOuter s o)) i hi, Shape.withOuter_cdim s o hc',
      Shape.withOuter_actLIdx s o hc', Shape.withOuter_mat]
  ract_one c hc i hi := by
    have hc' : c ≤ s.dims.length := by rw [← ncode_eq hns]; exact hc
    rw [M.ract_one c (hc.trans (Shape.ncode_le_withOuter s o)) i hi, Shape.withOuter_cdim s o hc',
      Shape.withOuter_actRIdx s o hc', Shape.withOuter_mat]
  lact_cons := M.lact_cons
  ract_cons := M.ract_cons
  fProgram_single := M.fProgram_single
  fProgram_cons := M.fProgram_cons

/-- **The outer facts of a restricted model**: the outer codes of a model of the shape with the outer letters
appended carry the outer letters. -/
theorem ofWithOuter_outer {g : GPart} (M : Model (s.withOuter g.outer) A) (hns : s.nsym ≤ s.dims.length) :
    OuterFacts (M.ofWithOuter hns) g where
  dim m hm := by
    show M.r.dim _ = _
    rw [M.dim_eq _ (Shape.withOuter_le_ncode s g.outer hm), Shape.withOuter_cdim_outer s g.outer hm]
  lact m hm i hi := by
    show M.r.lact _ i = _
    rw [M.lact_one _ (Shape.withOuter_le_ncode s g.outer hm) i hi, Shape.withOuter_cdim_outer s g.outer hm,
      Shape.withOuter_actLIdx_outer s g.outer hm]
    rfl
  ract m hm i hi := by
    show M.r.ract _ i = _
    rw [M.ract_one _ (Shape.withOuter_le_ncode s g.outer hm) i hi, Shape.withOuter_cdim_outer s g.outer hm,
      Shape.withOuter_actRIdx_outer s g.outer hm]
    rfl

end SymPlGH.Decision.Compile.Bal.Model
