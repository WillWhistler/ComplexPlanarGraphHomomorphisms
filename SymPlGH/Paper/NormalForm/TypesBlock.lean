module

public import SymPlGH.Paper.NormalForm.HardnessBipartiteConverse

/-!
# All Hadamard parts of one block have the same type

Every normal form of a zero-free symmetric block has a run witness for the
complex embedding of the algebraic numbers (`nonempty_runWitness`), and the
sheets of two passing runs have finite type together (Section 47). Hence the Hadamard parts of any
two normal forms of one block,
with any admissible multiplicities, have finite type together
(`NormalForm.finiteType_hadamardPart_iff_of_normalForm`), and so do any two
Hadamard parts of any two normal forms (`NormalForm.finiteType_iff_of_normalForm`).
The same holds for bipartite blocks
(`BipartiteNormalForm.finiteTypeBlock_hadamardPart_iff_of_normalForm`). The sheet of
any passing run, at any words, has finite raw type exactly when the block has
a normal form whose Hadamard part has finite type
(`ordinaryFRT_ordinarySheet_iff_hasFiniteTypeNormalForm`,
`sortedFRT_sheet_iff_hasFiniteTypeBipartiteNormalForm`).
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Paper

namespace NormalForm

variable {q : ℕ} {A : Fin q → Fin q → Qbar}

/-- **All Hadamard parts of one block have the same type.** For a zero-free
symmetric block on at least one colour, the Hadamard parts of any two normal
forms, with any admissible multiplicities, have finite type together. -/
theorem finiteType_hadamardPart_iff_of_normalForm (hq : 0 < q) (hA : ∀ x y, A x y ≠ 0)
    (symm : ∀ x y, A x y = A y x) (F F' : NormalForm A) {n : Fin F.twins → ℕ}
    {n' : Fin F'.twins → ℕ} (hn : F.Admissible n) (hn' : F'.Admissible n') :
    FiniteType (F.hadamardPart n) ↔ FiniteType (F'.hadamardPart n') :=
  finiteType_hadamardPart_iff_of_runWitness hq hA symm (nonempty_runWitness hq hA symm F).some
    (nonempty_runWitness hq hA symm F').some hn hn'

/-- **Any two Hadamard parts of one block have the same type**: a Hadamard part
of one normal form and a Hadamard part of another, in the sense of
`IsHadamardPartOf`, have finite type together. -/
theorem finiteType_iff_of_normalForm (hq : 0 < q) (hA : ∀ x y, A x y ≠ 0)
    (symm : ∀ x y, A x y = A y x) {F F' : NormalForm A} {C C' : Type} [Fintype C] [Fintype C']
    {D : Matrix C C Qbar} {D' : Matrix C' C' Qbar} (hD : F.IsHadamardPartOf D)
    (hD' : F'.IsHadamardPartOf D') : FiniteType D ↔ FiniteType D' := by
  obtain ⟨n, hn⟩ := F.exists_admissible
  obtain ⟨n', hn'⟩ := F'.exists_admissible
  rw [← F.finiteType_iff_of_isHadamardPartOf (F.isHadamardPartOf_hadamardPart hn) hD,
    ← F'.finiteType_iff_of_isHadamardPartOf (F'.isHadamardPartOf_hadamardPart hn') hD']
  exact finiteType_hadamardPart_iff_of_normalForm hq hA symm F F' hn hn'

/-- **Finite type of one Hadamard part is finite type of all.** For a zero-free
symmetric block, if some normal form has a Hadamard part of finite type, then
every Hadamard part of every normal form has finite type. -/
theorem finiteType_hadamardPart_of_hasFiniteTypeNormalForm (hq : 0 < q) (hA : ∀ x y, A x y ≠ 0)
    (symm : ∀ x y, A x y = A y x) (h : HasFiniteTypeNormalForm A) (F : NormalForm A)
    {n : Fin F.twins → ℕ} (hn : F.Admissible n) : FiniteType (F.hadamardPart n) := by
  obtain ⟨F', n', hn', hft⟩ := h
  exact (finiteType_hadamardPart_iff_of_normalForm hq hA symm F F' hn hn').2 hft

end NormalForm

open SymPlGH.Structure SymPlGH.Paper.Choices SymPlGH.FiniteType

/-- **The sheet of a passing run has the type of the Hadamard parts.** For a
zero-free symmetric block `A` of algebraic numbers on at least one colour, a
run of the reduction on its complex image that passes the class tests, with a
reduced ordinary presentation `G` of its lift, the sheet of `G` at any word has
finite raw type exactly when `A` has a normal form whose Hadamard part has
finite type. -/
theorem ordinaryFRT_ordinarySheet_iff_hasFiniteTypeNormalForm {q : ℕ} {A : Fin q → Fin q → Qbar}
    (hq : 0 < q) (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x)
    (R : OrdinaryRun fun x y => SymPlGH.Bridge.qbarComplexEmbedding (A x y)) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (ord : G.IsOrdinary) (red : G.Reduced) (w : G.Axis → Bool) :
    OrdinaryFRT (G.ordinarySheet w) ↔ HasFiniteTypeNormalForm A := by
  have hA' : ∀ x y, SymPlGH.Bridge.qbarComplexEmbedding (A x y) ≠ 0 :=
    fun x y => (map_ne_zero _).2 (hA x y)
  let W := ordinaryRunWitness hA' R pass hq G ord red
  have hsheet : OrdinaryFRT (G.ordinarySheet w) ↔ OrdinaryFRT (G.ordinarySheet fun _ => false) :=
    OrdinaryRun.ordinaryFRT_sheet_iff hA' (fun x y => by rw [symm x y]) hq R R pass G G ord ord
      red red w fun _ => false
  have hW : FiniteType ((ordinaryRunForm hA' R pass.2 hq G ord red).hadamardPart W.mult) ↔
      OrdinaryFRT (G.ordinarySheet fun _ => false) := W.finiteType_iff W.admissible
  rw [hsheet, ← hW]
  constructor
  · intro h
    exact ⟨_, W.mult, W.admissible, h⟩
  · rintro ⟨F, n, hn, h⟩
    exact (NormalForm.finiteType_hadamardPart_iff_of_normalForm hq hA symm F _ hn W.admissible).1 h

namespace BipartiteNormalForm

variable {l r : ℕ} {A : Fin l → Fin r → Qbar}

/-- **All Hadamard parts of one bipartite block have the same type.** For a
zero-free rectangular block on two nonempty shores, the Hadamard parts of any
two bipartite normal forms, with any admissible multiplicities, have finite
type together. -/
theorem finiteTypeBlock_hadamardPart_iff_of_normalForm (hl : 0 < l) (hr : 0 < r)
    (hA : ∀ x y, A x y ≠ 0) (F F' : BipartiteNormalForm A) {n : Fin F.rowTwins → ℕ}
    {n' : Fin F.colTwins → ℕ} {m : Fin F'.rowTwins → ℕ} {m' : Fin F'.colTwins → ℕ}
    (hn : F.RowAdmissible n) (hn' : F.ColAdmissible n') (hm : F'.RowAdmissible m)
    (hm' : F'.ColAdmissible m') :
    FiniteTypeBlock (F.hadamardPart n n') ↔ FiniteTypeBlock (F'.hadamardPart m m') :=
  finiteTypeBlock_hadamardPart_iff_of_runWitness hl hr
    (nonempty_bipartiteRunWitness hl hr hA F).some
    (nonempty_bipartiteRunWitness hl hr hA F').some hn hn' hm hm'

/-- **Any two Hadamard parts of one bipartite block have the same type.** -/
theorem finiteTypeBlock_iff_of_normalForm (hl : 0 < l) (hr : 0 < r) (hA : ∀ x y, A x y ≠ 0)
    {F F' : BipartiteNormalForm A} {L₁ R₁ L₂ R₂ : Type} [Fintype L₁] [Fintype R₁] [Fintype L₂]
    [Fintype R₂] {D : Matrix L₁ R₁ Qbar} {D' : Matrix L₂ R₂ Qbar} (hD : F.IsHadamardPartOf D)
    (hD' : F'.IsHadamardPartOf D') : FiniteTypeBlock D ↔ FiniteTypeBlock D' := by
  obtain ⟨n, hn⟩ := F.exists_rowAdmissible
  obtain ⟨n', hn'⟩ := F.exists_colAdmissible
  obtain ⟨m, hm⟩ := F'.exists_rowAdmissible
  obtain ⟨m', hm'⟩ := F'.exists_colAdmissible
  rw [← F.finiteTypeBlock_iff_of_isHadamardPartOf (F.isHadamardPartOf_hadamardPart hn hn') hD,
    ← F'.finiteTypeBlock_iff_of_isHadamardPartOf (F'.isHadamardPartOf_hadamardPart hm hm') hD']
  exact finiteTypeBlock_hadamardPart_iff_of_normalForm hl hr hA F F' hn hn' hm hm'

end BipartiteNormalForm

/-- **The sheet of a passing two-shore run has the type of the Hadamard
parts.** For a zero-free rectangular block `A` of algebraic numbers on two
nonempty shores, a run of the reduction on its complex image that passes the
class tests, with a reduced presentation `G` of its lift, the sheet of `G` at
any words has finite raw type exactly when `A` has a bipartite normal form
whose Hadamard part has finite type. -/
theorem sortedFRT_sheet_iff_hasFiniteTypeBipartiteNormalForm {l r : ℕ} {A : Fin l → Fin r → Qbar}
    (hl : 0 < l) (hr : 0 < r) (hA : ∀ x y, A x y ≠ 0)
    (R : Run fun x y => SymPlGH.Bridge.qbarComplexEmbedding (A x y)) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (red : G.Reduced) (s u : G.Axis → Bool) :
    SortedFRT (G.sheet s u) ↔ HasFiniteTypeBipartiteNormalForm A := by
  have hA' : ∀ x y, SymPlGH.Bridge.qbarComplexEmbedding (A x y) ≠ 0 :=
    fun x y => (map_ne_zero _).2 (hA x y)
  let F := sortedRunForm hA' R pass.2 hl hr G red
  let W := (nonempty_bipartiteRunWitness hl hr hA F).some
  obtain ⟨n, hn⟩ := F.exists_rowAdmissible
  obtain ⟨n', hn'⟩ := F.exists_colAdmissible
  have hsheet : SortedFRT (G.sheet s u) ↔
      SortedFRT (W.presentation.sheet W.rowWord W.colWord) :=
    Run.sortedFRT_sheet_iff hl hr R W.run pass G W.presentation red W.reduced s u W.rowWord
      W.colWord
  rw [hsheet, ← W.finiteTypeBlock_iff hn hn']
  constructor
  · intro h
    exact ⟨F, n, n', hn, hn', h⟩
  · rintro ⟨F', m, m', hm, hm', h⟩
    exact (BipartiteNormalForm.finiteTypeBlock_hadamardPart_iff_of_normalForm hl hr hA F' F hm hm'
      hn hn').1 h

end SymPlGH.Paper
