module

public import SymPlGH.Paper.OddWeightEveryInstanceSupport
public import SymPlGH.Paper.Section15FamilyEntryEveryField

/-!
# The clauses of Lemmas 15.18 and 15.19 at an odd record evaluation

* `FamilyClauses`: the clauses of Lemma 15.19 (the planar family of the code legs, finite type, the tables of the
  instances and the kernels of the caps in the family);
* `TableClauses`: the tables of Lemma 15.18 (the expansion of Lemma 15.7, a plane tree closed by arcs, the table the
  reading of the labelled term at the base point, the value identity and the gate);
* `lemma_15_19_table`: both at the evaluation of Lemma 15.19.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Paper.Section15
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Core

/-- **The clauses of Lemma 15.19 at an odd record evaluation** `E` with code legs `CL`: the family of `E` is the planar
family of the code legs; its members with `E.q * E.q` positions, and with any number of positions, lie on finitely
many lines; for every instance the table, with its labels expanded on `Fin E.q`, is zero or a nonzero multiple of a
member of the family; and for every compiled expression and every arc of its cap order the squared norm before the arc
and the kernel of the arc are zero or a nonzero multiple of a member of the family. -/
def FamilyClauses {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (E : OddRecordEvaluation D (2 ^ s)) (CL : RecordCodeLegs E.datum E.laws E.q) : Prop :=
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
          ∀ u, E.L.complexEmbedding (k u) = E.datum.capK0Loc E.code E.hr CL (E.compilation.expr x) j u)

/-- **The table of Lemma 15.18 at an odd record evaluation** `E`: the closed expression `E.compilation.expr c` of
every admitted context `c` is the expansion of Lemma 15.7, of value `n^{-|E|/2} Z(G)` (with `E.root` for `√n`), and it
is a plane tree `t` closed by arcs `cap` that do not cross (`Expr.comp (Bend.readAll t) cap`, every cap of `cap` a
natural coupon, and also a letter cap); for every admitted instance the table `F`, with its number of labels and the
kind of each label, is the record of that expression on tuples, `F(z) = h(c(z)^* t(z))`, the labelled term read at the
root and by the character of the base point (`RecordDatum.recordOf`); for every other instance the table is that of
its components (`productData`); and for every instance `Z(G) = √n^{|E|} ∑_z F(z)` and `F(z) = 0` unless every label of
`z` belongs to its sort. -/
def TableClauses {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (E : OddRecordEvaluation D (2 ^ s)) : Prop :=
  (∀ c : OddContext D (2 ^ s) E.ι, oddValue E.ι c =
    E.root ^ edgeCount c * Expr.value E.datum.letterDim E.datum.signatureMat (E.compilation.expr c) () ()) ∧
  (∀ c : OddContext D (2 ^ s) E.ι, ∃ (w : List (Fin E.datum.letters)) (t : Expr E.datum.signature [] w)
      (cap : Expr E.datum.signature w []),
      E.compilation.expr c = Expr.comp (Bend.readAll t) cap ∧ E.datum.CapsUse (E.datum.NaturalCoupon E.laws) cap) ∧
  (∀ c : OddContext D (2 ^ s) E.ι, ∃ (w : List (Fin E.datum.letters)) (t : Expr E.datum.signature [] w)
      (cap : Expr E.datum.signature w []),
      E.compilation.expr c = Expr.comp (Bend.readAll t) cap ∧ E.datum.CapsUse E.datum.IsLetterCap cap) ∧
  (∀ (x : Instance E) (h : IsAdmitted E x),
    instanceData E x = ⟨compiledArity E.compilation (admittedContext E x h),
      Expr.tupleRecord E.code (E.datum.recordOf E.laws (E.compilation.expr (admittedContext E x h))),
      E.kindOf (admittedContext E x h)⟩) ∧
  (∀ x : Instance E, ¬ IsAdmitted E x → instanceData E x = productData E x) ∧
  (∀ x : Instance E, instanceValue E x = E.root ^ instanceEdges E x * ∑ z, everyInstanceTable E x z) ∧
  (∀ (x : Instance E) (z : Fin (everyInstanceArity E x) → Fin E.d), everyInstanceTable E x z ≠ 0 →
    ∀ j, ∃ b, E.decode (everyInstanceKind E x j) (z j) = some b)

/-- **Lemmas 15.18 and 15.19 at one odd record evaluation**: for every two-power cyclic presentation of entry period
`2^s`, `s ≥ 2`, of finite raw type with conjugation roots, and every support pair with flat normalizations, the odd
record evaluation `E` of the compilation with its support data (`atCompiledChoicePos`) has the clauses of Lemma 15.19
(`FamilyClauses`) and its tables are those of Lemma 15.18 (`TableClauses`). -/
theorem lemma_15_19_table {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s)))
    (left : pair.left.FlatSupportResources) (right : pair.right.FlatSupportResources) :
    ∃ (E : OddRecordEvaluation D (2 ^ s)) (CL : RecordCodeLegs E.datum E.laws E.q),
      FamilyClauses E CL ∧ TableClauses E := by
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
  refine ⟨E, CL, ⟨rfl, hfin, fun k => planarFamily_rays_finite_of_physical closure top rays k,
    everyInstance_member E, A, fun x => ⟨hgood x, fun j hj => ⟨?_, ?_⟩⟩⟩,
    fun c => Cm.value_eq c, fun c => hcaps c, fun c => hletter c,
    fun x h => everyInstanceTable_of_admitted E x h, fun x h => everyInstanceTable_of_not_admitted E x h,
    everyInstance_value E, fun x z hz j => everyInstanceTable_gate E x z hz j⟩
  · obtain ⟨f, hf, hfe⟩ := RecordDatum.norms_capMLoc A hRS hself S (Cm.readShape x) (hgood x) hj
    exact ⟨f, eq_zero_or_mem_scaled_of_withZero _ hf, hfe⟩
  · obtain ⟨k, hk, hke⟩ := RecordDatum.kernels_capK0Loc I.code I.hr CL hsnake hb hpiv hRS hself S
      (Cm.readShape x) (hgood x) hj
    exact ⟨k, eq_zero_or_mem_scaled_of_withZero _ hk, hke⟩

end SymPlGH.Paper.OddWeightEveryInstance
