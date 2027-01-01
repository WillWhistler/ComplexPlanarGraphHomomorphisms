module

public import SymPlGH.Paper.Choices.ClassTests

/-!
# Both shores and ordinary mode

Section 47, the columns and the ordinary mode. The columns of
every statement are the rows of the transposed data (`LiftData.transpose`,
`TransportInput.transpose`), so the class tests pass to the second
purification on both shores (`TransportInput.m1_pass'`).

In ordinary mode a lift is a two-shore lift with one copy map and one
endpoint factor on both shores (`OrdinaryLiftData.toLiftData`), and the
transported presentation of an ordinary presentation is ordinary
(`TransportInput.presentation_isOrdinary`): both shores read the same
copies, the same normalized endpoint factors and the same labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure SymPlGH.Paper.Formula
open scoped BigOperators

variable {l r q : ℕ}

/-- The lift of the transposed table. -/
def LiftData.transpose {B : Fin l → Fin r → ℂ} (L : LiftData B) : LiftData (transposeTable B) where
  m := L.n
  n := L.m
  E := L.E'
  E' := L.E
  onto := L.onto'
  onto' := L.onto
  k := L.k
  power := ⟨L.power.1, L.power.2.2, L.power.2.1⟩
  c := L.c'
  c' := L.c
  c_pos := L.c'_pos
  c'_pos := L.c_pos
  mult := L.mult'
  mult' := L.mult
  t := L.t'
  t' := L.t
  t_pos := L.t'_pos
  t'_pos := L.t_pos
  t_norm := L.t'_norm
  t'_norm := L.t_norm

theorem LiftData.transpose_table {B : Fin l → Fin r → ℂ} (L : LiftData B) :
    L.transpose.table = transposeTable L.table :=
  (copyTable_transpose B L.E L.E' _ _).symm

/-- The class tests on the transposed table. -/
theorem m1Pass_transpose {B : Fin l → Fin r → ℂ} (h : M1Pass B) : M1Pass (transposeTable B) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨h1.symm, ?_⟩, h4, h3⟩
  rw [show Matrix.of (transposeTable B) = (Matrix.of B).transpose from rfl,
    Matrix.rank_transpose, h2, h1]

namespace TransportInput

variable {B B' : Fin l → Fin r → ℂ} (I : TransportInput B B')

/-- The data of Section 47 on the transposed tables. -/
def transpose : TransportInput (transposeTable B) (transposeTable B') where
  T := I.T.transpose
  L := I.L.transpose
  L' := I.L'.transpose
  pass := m1Pass_transpose I.pass
  live := fun y x => I.live x y
  hl := I.hr
  hr := I.hl
  G := presentationOfEq I.L.transpose_table.symm I.G.transpose

/-- **The class tests pass to the second purification** (Section 47), given
the rank test of its lift. -/
theorem m1_pass' (rank : RankTest I.L'.table) : M1Pass B' :=
  ⟨rankTest_of_copyTable B' I.L'.E I.L'.E' _ _ I.L'.onto I.L'.onto' I.L't_ne_zero
      I.L't'_ne_zero rank,
    I.row_profile_law', I.transpose.row_profile_law'⟩

end TransportInput

section Ordinary

/-- A symmetric table has the same levels on rows and columns. -/
theorem rowLevel_transpose_of_symm {B : Fin q → Fin q → ℂ} (hB : transposeTable B = B) :
    rowLevel (transposeTable B) = rowLevel B := by
  rw [hB]

/-- An ordinary lift as a two-shore lift with equal data on both shores. -/
def OrdinaryLiftData.toLiftData {B : Fin q → Fin q → ℂ} (L : OrdinaryLiftData B)
    (hB : transposeTable B = B) : LiftData B where
  m := L.m
  n := L.m
  E := L.E
  E' := L.E
  onto := L.onto
  onto' := L.onto
  k := L.k
  power := ⟨L.power.1, L.power.2.1, by rw [hB]; exact L.power.2.1⟩
  c := L.c
  c' := L.c
  c_pos := L.c_pos
  c'_pos := L.c_pos
  mult := L.mult
  mult' := by rw [rowLevel_transpose_of_symm hB]; exact L.mult
  t := L.t
  t' := L.t
  t_pos := L.t_pos
  t'_pos := L.t_pos
  t_norm := L.t_norm
  t'_norm := by rw [rowLevel_transpose_of_symm hB]; exact L.t_norm

namespace TransportInput

/-- The data of Section 47 in ordinary mode. -/
def ofOrdinary {B B' : Fin q → Fin q → ℂ} (T : RelationTransport B B') (L : OrdinaryLiftData B)
    (L' : OrdinaryLiftData B') (hB : transposeTable B = B) (hB' : transposeTable B' = B')
    (pass : M1Pass B) (live : ∀ x y, B x y ≠ 0) (hq : 0 < q) (G : GridPresentation L.table) :
    TransportInput B B' where
  T := T
  L := L.toLiftData hB
  L' := L'.toLiftData hB'
  pass := pass
  live := live
  hl := hq
  hr := hq
  G := G

/-- **Ordinary mode** (Section 47): the transported
presentation of an ordinary presentation is ordinary. -/
theorem ofOrdinary_isOrdinary {B B' : Fin q → Fin q → ℂ} (T : RelationTransport B B')
    (L : OrdinaryLiftData B) (L' : OrdinaryLiftData B') (hB : transposeTable B = B)
    (hB' : transposeTable B' = B') (pass : M1Pass B) (live : ∀ x y, B x y ≠ 0) (hq : 0 < q)
    (G : GridPresentation L.table) (hG : G.IsOrdinary) :
    (ofOrdinary T L L' hB hB' pass live hq G).presentation.IsOrdinary := by
  obtain ⟨hc, hw, hp, hs⟩ := hG
  refine ⟨?_, ?_, ?_, hs⟩
  · funext j
    exact congrFun hc _
  · funext j
    exact congrFun hw _
  · funext j
    exact congrArg (· / _) (congrFun hp _)

end TransportInput

end Ordinary

end SymPlGH.Paper.Choices
