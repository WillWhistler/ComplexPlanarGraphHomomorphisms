module

public import SymPlGH.Paper.OddWeightEveryInstanceFamily
public import SymPlGH.Evaluation.Odd.Record.CompiledSupport
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelFamily
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLegNorm
public import SymPlGH.Assembly.Final

/-!
# Lemma 15.19 (Family), as printed

There is one closed family of finite type, on one fixed label set, such that for every instance the
table, with its labels expanded on the label set, is zero or a nonzero multiple of a member of the
family; the kernels of Lemma 15.23 lie in the same family.

The family is the planar family of the code legs of the record datum. Its members with any fixed
number of positions lie on finitely many lines; at the square of the size of the label set this is
finite type (Section 12). The kernels of Lemma 15.23 are of two kinds: the squared norm before an arc
(two copies of the labelled tree) and the kernel of the cap order (four copies). Both are, for every
compiled expression, zero or a nonzero multiple of a member of the family, at the number of
positions of their labels.

* `atCompiledChoicePos`: one compilation with its support data at every support pair (Theorem 15.1);
* `lemma_15_19_printed` (**Lemma 15.19**).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Core

/-- A function in a closed family with zero adjoined, scaled, is zero or a nonzero multiple of a
member of the family. -/
theorem eq_zero_or_mem_scaled_of_withZero {d : ℕ} {P : SymPlGH.Statement.Presentation d}
    (family : ClosedRecordFamily P) {n : ℕ} {f : (Fin n → Fin d) → P.K}
    (h : f ∈ family.withZero.scaled.functions n) : f = 0 ∨ f ∈ family.scaled.functions n := by
  obtain ⟨c, hc, g, hg | hg, rfl⟩ := h
  · exact Or.inr ⟨c, hc, g, hg, rfl⟩
  · rw [Set.mem_singleton_iff] at hg
    subst hg
    exact Or.inl (smul_zero c)

open SymPlGH.Assembly.OuterJoin SymPlGH.Assembly.Final in
/-- **One compilation with its support data at every support pair** (Theorem 15.1). -/
theorem atCompiledChoicePos : AtCompiledChoicePos :=
  atCompiledChoicePos_of_openInputs
    ⟨(cellCodesPartsOf jCutDataEvery
      (cellsJBinderOf jCutDataEvery cellsJWholeDiag (cellsJBaseCrossLaws jCutDataEvery)
        (cells_j_legs_words_base jCutDataEvery)
        (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag)
        (cellsJLegsLam jCutDataEvery cellsJWholeDiag
          (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag))
        cellsJLegs_placeAction
        (fun C hs finite roots pair _ _ S cell L =>
          cell.jScaledPieceCountsAt_of_frames L
            (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag C hs finite roots
            pair S cell) _ (cellsJFrameCounts C hs finite roots pair S cell L))
        (fun C hs finite roots pair _ _ S cell L =>
          cellsJReadersSelector C hs finite roots pair S cell L))).rnatCodesAtCells,
     rnatEntry_of_bentCellsMemClosed (fun h => rnatEntry_route_class h) rnatBentCellsMem,
     rnatCapTests_of_classFrames (rnatCapClassFramesAt_of_cellsMem rnatBentCellsMem)⟩

/-- **Lemma 15.19 (Family)**: for every two-power cyclic presentation of entry period `2^s`, `s ≥ 2`,
of finite raw type with conjugation roots, and every support pair with flat normalizations, there is
an odd record evaluation `E` and one closed family `E.family` on the fixed label set `Fin E.q`, the
planar family of code legs `CL`, such that:
* its members with `E.q * E.q` positions lie on finitely many lines (finite type), and so do its
  members with any number `k` of positions;
* for every instance the table, with its labels expanded on `Fin E.q`, is zero or a nonzero multiple
  of a member of the family;
* the kernels of Lemma 15.23 lie in the same family: for every compiled expression and every arc of
  its cap order, the squared norm before the arc and the kernel of the arc are zero or a nonzero
  multiple of a member of the family. -/
theorem lemma_15_19_printed {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s)))
    (left : pair.left.FlatSupportResources) (right : pair.right.FlatSupportResources) :
    ∃ (E : OddRecordEvaluation D (2 ^ s)) (CL : RecordCodeLegs E.datum E.laws E.q),
      E.family = planarFamily E.datum E.laws CL ∧
      (projectiveRay (E.L.toMatrixValuePresentation E.q).K '' E.family.functions (E.q * E.q)).Finite ∧
      (∀ k, (projectiveRay (E.L.toMatrixValuePresentation E.q).K '' E.family.functions k).Finite) ∧
      (∀ x : Instance E,
        blockRecord (fun k => E.width (everyInstanceKind E x k)) (fun k => E.decode (everyInstanceKind E x k))
            (everyInstanceTable E x) = 0 ∨
          blockRecord (fun k => E.width (everyInstanceKind E x k))
            (fun k => E.decode (everyInstanceKind E x k)) (everyInstanceTable E x) ∈
            E.family.scaled.functions (∑ k, E.width (everyInstanceKind E x k))) ∧
      ∃ A : E.datum.TermAdjoints E.laws, ∀ x : OddContext D (2 ^ s) E.ι,
        A.Good (E.compilation.expr x) ∧
        ∀ j < E.datum.capSteps (E.compilation.expr x),
          (∃ f : (Fin (E.datum.legArity E.laws CL (E.compilation.expr x)) → Fin E.q) → E.L.K,
            (f = 0 ∨ f ∈ E.family.scaled.functions (E.datum.legArity E.laws CL (E.compilation.expr x))) ∧
            ∀ t, E.L.complexEmbedding (f t) =
              (E.datum.capMLoc E.code E.hr CL (E.compilation.expr x) j t).trace) ∧
          (∃ k : (Fin (E.datum.legArity E.laws CL (E.compilation.expr x) +
              E.datum.legArity E.laws CL (E.compilation.expr x)) → Fin E.q) → E.L.K,
            (k = 0 ∨ k ∈ E.family.scaled.functions (E.datum.legArity E.laws CL (E.compilation.expr x) +
              E.datum.legArity E.laws CL (E.compilation.expr x))) ∧
            ∀ u, E.L.complexEmbedding (k u) = E.datum.capK0Loc E.code E.hr CL (E.compilation.expr x) j u) := by
  obtain ⟨I, hsnake, parts, h⟩ := atCompiledChoicePos C hs finite roots pair left right
  obtain ⟨q, hq, CL, PF, closure, top, rays, hRS, hself, hb, hpiv, A, S, Cm, hcaps, hletter, hgood, hprog,
    horder⟩ := h
  have hfin := planarFamily_rays_finite_of_physical closure top rays (q * q)
  obtain ⟨witness, sound⟩ := blockSupport_of_capTestPhys I hq CL hfin hRS hself hsnake hb hpiv S Cm hcaps hgood
    hprog horder
  obtain ⟨Ep⟩ := recordReadEntryProgramOn_of_labelParts I.code parts
  have hC : ∀ x, ∀ y : ShapedInput I.datum, y.expr = Cm.expr x → I.datum.LetterCapInput I.laws y := fun x y hy => by
    obtain ⟨_, _, _, h₁, hl⟩ := hletter x
    obtain ⟨_, _, _, h₂, hn⟩ := hcaps x
    exact I.datum.letterCapInput_of_expr_eq I.laws (hy.trans h₁) hl (hy.trans h₂) hn
  let E : OddRecordEvaluation D (2 ^ s) :=
    oddRecordEvaluationOfReadPrograms I.ι I.datum I.laws I.root Cm I.hd I.code I.hr Ep hC
      (CL.legKinds I.code I.hr hq) (planarFamily I.datum I.laws CL)
      hfin (fun x => record_mem_planarFamily I.datum I.laws CL I.code I.hr (Cm.expr x)) witness sound
  refine ⟨E, CL, rfl, hfin, fun k => planarFamily_rays_finite_of_physical closure top rays k,
    everyInstance_member E, A, fun x => ⟨hgood x, fun j hj => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨f, hf, hfe⟩ := RecordDatum.norms_capMLoc A hRS hself S (Cm.readShape x) (hgood x) hj
    exact ⟨f, eq_zero_or_mem_scaled_of_withZero _ hf, hfe⟩
  · obtain ⟨k, hk, hke⟩ := RecordDatum.kernels_capK0Loc I.code I.hr CL hsnake hb hpiv hRS hself S
      (Cm.readShape x) (hgood x) hj
    exact ⟨k, eq_zero_or_mem_scaled_of_withZero _ hk, hke⟩

end SymPlGH.Paper.OddWeightEveryInstance
