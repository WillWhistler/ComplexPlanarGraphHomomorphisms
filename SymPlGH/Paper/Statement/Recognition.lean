module

public import SymPlGH.Paper.Statement.Defs
public import SymPlGH.Paper.Statement.LiftTransport
public import SymPlGH.Paper.Statement.Gadget
public import SymPlGH.Paper.Statement.Reindex
public import SymPlGH.Paper.Statement.SheetTest

/-!
# Theorem D: recognition of finite type

Section 41 to Section 45. The finite disjunction of Theorem 45.2 (`boundedTest`, with the
specification, lists and checks of the decision of the dichotomy) decides
finite raw type at every sheet code that describes a sheet
(`boundedTest_correct`; no admissibility of the code enters). The code of a
whole matrix as one block (`blockCode`, the entries as fractions over the
selected embedding of Section 40) is computed from the matrix code and
describes the matrix re-embedded along the selected embedding
(`denotes_blockCode`). A twinned Hadamard matrix is a periodic lift at every
complex embedding (`ordinaryLift_of_isTwinnedHadamard`), and finite type is
finite raw type and does not depend on the numbering of the colours
(`finiteType_iff_ordinaryFRT`, `finiteType_submatrix`). The same holds for a
twinned Hadamard block read off the code of its bipartite double, given the
number of rows.
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision SymPlGH.Assembly
open SymPlGH.Assembly.OuterJoin SymPlGH.Decision.Bounded SymPlGH.Decision.Run
  SymPlGH.Decision.RealTest
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OrdPal SymPlGH.Decision.Branch
open SymPlGH.Decision.Even.Cert SymPlGH.Algorithm.Language

/-! ### The blocks of a whole matrix and of a bipartite double -/

theorem getD_range {n : ℕ} (x : Fin (List.range n).length) : (List.range n).getD x 0 = x := by
  rw [List.getD_eq_getElem _ _ x.isLt, List.getElem_range]

theorem getD_range_shift (l : ℕ) {n : ℕ} (x : Fin ((List.range n).map (l + ·)).length) :
    ((List.range n).map (l + ·)).getD x 0 = l + x := by
  rw [List.getD_eq_getElem _ _ x.isLt, List.getElem_map, List.getElem_range]

/-- The whole matrix as one block is the matrix, renumbered. -/
theorem listPres_range_table {q : ℕ} (P : Presentation q) (x y : Fin (List.range q).length) :
    (listPres P (List.range q)).interaction.table x y =
      P.interaction.table (finCongr List.length_range x) (finCongr List.length_range y) := by
  show tab P _ _ = _
  rw [getD_range, getD_range]
  exact tab_fin P (finCongr List.length_range x) (finCongr List.length_range y)

/-- The rectangular block of a bipartite double is the block, renumbered. -/
theorem listBlock_bipartiteDouble {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (a : Fin (List.range l).length) (c : Fin ((List.range r).map (l + ·)).length) :
    listBlock (bipartiteDouble F B) (List.range l) ((List.range r).map (l + ·)) a c =
      B (finCongr List.length_range a)
        (finCongr (by rw [List.length_map, List.length_range]) c) := by
  unfold listBlock
  rw [getD_range, getD_range_shift]
  have ha : (a : ℕ) < l := by simpa using a.isLt
  have hc : (c : ℕ) < r := by simpa using c.isLt
  refine (tab_fin (bipartiteDouble F B) ⟨a, by omega⟩ ⟨l + c, by omega⟩).trans ?_
  show blockTable (Matrix.of B) (finSumFinEquiv.symm (Fin.castAdd r ⟨a, ha⟩))
    (finSumFinEquiv.symm (Fin.natAdd l ⟨c, hc⟩)) = _
  rw [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-! ### Recognition -/

/-- **Theorem D, symmetric twinned Hadamard matrices.** -/
theorem recognition_symmetric : ∃ test : MatrixCode → Bool, Computable test ∧
    ∀ (q : ℕ) (P : Presentation q), IsTwinnedHadamard P →
      (test (matrixCode P) = true ↔ HasFiniteType P) := by
  obtain ⟨test, htest, hcorrect⟩ := exists_sheetTest
  refine ⟨fun c => test (wholeCode c), htest.comp wholeCode_computable, fun q P h => ?_⟩
  let e : Fin (List.range q).length ≃ Fin q := finCongr List.length_range
  have hw : wholeCode (matrixCode P) =
      blockCode (selectEmbedding (matrixCode P)) (matrixCode P)
        (true, List.range q, List.range q) := by
    simp only [wholeCode, wholeBlock, codeRows_matrixCode]
  have hd := denotes_blockCode P (true, List.range q, List.range q) (by simp) (by simp) fun _ => rfl
  have hsheet : (blockEdge (selected P) (true, List.range q, List.range q)).IsSheet := by
    obtain ⟨L⟩ := h
    obtain ⟨φ, hφ⟩ := exists_qbar_complex P.field (selected P).field.complexEmbedding
    show Nonempty (OrdinaryLift fun x y =>
      (selected P).field.complexEmbedding ((listPres (selected P)
        (List.range q)).interaction.table x y))
    have hfun : (fun x y => (selected P).field.complexEmbedding
        ((listPres (selected P) (List.range q)).interaction.table x y)) =
        fun x y => φ (P.denotation.table (e x) (e y)) := by
      funext x y
      rw [listPres_range_table]
      exact (hφ _).symm
    rw [hfun]
    exact ⟨(L.reindex e).toOrdinaryLift φ⟩
  show test (wholeCode (matrixCode P)) = true ↔ _
  rw [hw, hcorrect _ _ hd hsheet]
  show SymPlGH.FiniteType.OrdinaryFRT (Matrix.of
    (listPres (selected P) (List.range q)).interaction.table) ↔
    FiniteType (Matrix.of P.interaction.table)
  have hm : Matrix.of (listPres (selected P) (List.range q)).interaction.table =
      (Matrix.of P.interaction.table).submatrix e e := by
    ext x y
    exact listPres_range_table (selected P) x y
  rw [← finiteType_iff_ordinaryFRT, hm]
  exact finiteType_submatrix (Matrix.of P.interaction.table) e

/-- **Theorem D, twinned Hadamard blocks**, read off the number of rows and the
matrix code of the bipartite double. -/
theorem recognition_block : ∃ test : ℕ × MatrixCode → Bool, Computable test ∧
    ∀ (l r : ℕ) (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
      IsTwinnedHadamardBlock F B →
      (test (l, matrixCode (bipartiteDouble F B)) = true ↔ HasFiniteTypeBlock F B) := by
  obtain ⟨test, htest, hcorrect⟩ := exists_sheetTest
  refine ⟨fun x => test (splitCode x), htest.comp splitCode_computable, fun l r F B h => ?_⟩
  let D := bipartiteDouble F B
  let eL : Fin (List.range l).length ≃ Fin l := finCongr List.length_range
  let eR : Fin ((List.range r).map (l + ·)).length ≃ Fin r :=
    finCongr (by rw [List.length_map, List.length_range])
  have hs : splitCode (l, matrixCode D) =
      blockCode (selectEmbedding (matrixCode D)) (matrixCode D)
        (false, List.range l, (List.range r).map (l + ·)) := by
    simp only [splitCode, splitBlock, codeRows_matrixCode, Nat.add_sub_cancel_left]
  have hd := denotes_blockCode D (false, List.range l, (List.range r).map (l + ·))
    (fun i hi => by simp at hi; omega) (fun j hj => by simp at hj; omega) fun h => by cases h
  have hsheet : (blockEdge (selected D) (false, List.range l,
    (List.range r).map (l + ·))).IsSheet := by
    obtain ⟨L⟩ := h
    obtain ⟨φ, hφ⟩ := exists_qbar_complex F (selected D).field.complexEmbedding
    show Nonempty (PeriodicLift fun x y =>
      (selected D).field.complexEmbedding
        (listBlock (selected D) (List.range l) ((List.range r).map (l + ·)) x y))
    have hfun : (fun x y => (selected D).field.complexEmbedding
        (listBlock (selected D) (List.range l) ((List.range r).map (l + ·)) x y)) =
        fun x y => φ (F.intoQbar (B (eL x) (eR y))) := by
      funext x y
      rw [show listBlock (selected D) (List.range l) ((List.range r).map (l + ·)) x y =
        listBlock D (List.range l) ((List.range r).map (l + ·)) x y from rfl,
        listBlock_bipartiteDouble]
      exact (hφ _).symm
    rw [hfun]
    exact ⟨(L.reindex eL eR).toPeriodicLift φ⟩
  show test (splitCode (l, matrixCode D)) = true ↔ _
  rw [hs, hcorrect _ _ hd hsheet]
  show SymPlGH.FiniteType.SortedFRT
      (Matrix.of (listBlock (selected D) (List.range l) ((List.range r).map (l + ·)))) ↔
    FiniteTypeBlock (Matrix.of B)
  have hm : Matrix.of (listBlock (selected D) (List.range l) ((List.range r).map (l + ·))) =
      (Matrix.of B).submatrix eL eR := by
    ext x y
    exact listBlock_bipartiteDouble F B x y
  rw [← finiteTypeBlock_iff_sortedFRT, hm]
  exact finiteTypeBlock_submatrix (Matrix.of B) eL eR

end SymPlGH.Paper
