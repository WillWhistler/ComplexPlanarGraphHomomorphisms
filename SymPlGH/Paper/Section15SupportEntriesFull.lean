module

public import SymPlGH.Paper.Section15ExpansionNamed

/-!
# Lemmas 15.23 and 15.24, as printed

Lemmas 15.23 (Support) and 15.24 (Entries) speak of the table `F` of Lemma 15.18 of every instance, with its labels
expanded on the label set of the family of Lemma 15.19. Every two-power cyclic presentation of entry period `2^s`,
`s ≥ 2`, of finite raw type is presented, with the same weighted matrix, over a field with a conjugation and the square
roots (`RootsPresentationOf`); at that presentation, at every support pair (whose flat normalizations follow from
finite type, Lemma 15.8), the odd record evaluation `E` of Lemma 15.19 has

* the clauses of Lemma 15.19 (`FamilyClauses`), and tables that are those of Lemma 15.18 (`TableClauses`): the
  expression of an admitted instance is the expansion of Lemma 15.7, a plane tree closed by arcs, and its table is
  the reading at the base point of the labelled term, `F(z) = h(c(z)^* t(z))` (`lemma_15_19_table`);
* the program `witnessProgram E`, polynomial-time, returning a witness set of the support of the table of every
  instance, with its labels expanded on the label set (`support_polytime_full`, Lemma 15.23);
* the program `entryProgram E`, polynomial-time, returning for every instance and every complete labelling `z` the
  entry `F(z)` (`entries_polytime_full`, Lemma 15.24).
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

/-- A witness set of the support of a record is one of every nonzero multiple of it. -/
theorem isSupportWitness_mul {K : ExactFieldPresentation} {d n : ℕ} {f : (Fin n → Fin d) → K.K} {c : K.K}
    (hc : c ≠ 0) {w : List Unit × List (List (Fin d))} (h : IsSupportWitness K f w) :
    IsSupportWitness K (fun z => c * f z) w := by
  have e : (fun z => c * f z ≠ 0) = (fun z => f z ≠ 0) := funext fun z => propext (by simp [hc])
  exact ⟨h.arity, h.rowLengths, by rw [e]; exact h.frame⟩

/-- Expanding the labels commutes with a constant factor. -/
theorem blockRecord_mul {K : Type} [CommRing K] {m D d : ℕ} {sz : Fin m → ℕ} {β : (j : Fin m) → Fin D →
    Option (Fin (sz j) → Fin d)} (c : K) (f : (Fin m → Fin D) → K) :
    blockRecord sz β (fun z => c * f z) = fun t => c * blockRecord sz β f t := by
  funext t
  unfold blockRecord
  split_ifs <;> simp

/-- **The evaluation at the printed objects** (Lemmas 15.7, 15.18): `E` is read at the named expansion
(`ExpansionPin`), its root is `1`, `r` is `√n` in its field (`n` the order of the matrix), and the table at the
normalised edge (`printedTable E r`) satisfies `Z(G) = √n^{|E|} ∑_z F(z)` for every instance and its gate; for a set
`K` of coupons with one in the expression of every context for each of its edges, the edge coupons carrying the
weighted matrix `C` (`EdgeCouponPin`), the table of
every admitted instance is the record of its expression with the edge `C̃ = C/√n` in place of `C`
(`cnormRecord E K r`). -/
def PrintedAt {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) (E : OddRecordEvaluation D (2 ^ s))
    (r : E.L.K) : Prop :=
  ExpansionPin C finite pair E ∧ E.root = 1 ∧ E.L.complexEmbedding r = SymPlGH.CopyPartition.balancedCopyScale p ∧
    (∀ x : Instance E, instanceValue E x = r ^ instanceEdges E x * ∑ z, printedTable E r x z) ∧
    (∀ (x : Instance E) (z : Fin (everyInstanceArity E x) → Fin E.d), printedTable E r x z ≠ 0 →
      ∀ j, ∃ b, E.decode (everyInstanceKind E x j) (z j) = some b) ∧
    ∃ (K : Fin E.datum.signature.coupons → Prop) (_ : DecidablePred K),
      (∀ c, Expr.couponCountOf K (E.compilation.expr c) = edgeCount c) ∧ EdgeCouponPin C finite pair E K ∧
      ∀ (x : Instance E) (h : IsAdmitted E x),
        (⟨everyInstanceArity E x, printedTable E r x⟩ : Σ n, (Fin n → Fin E.d) → E.L.K) =
          ⟨_, cnormRecord E K r (admittedContext E x h)⟩

/-- **Lemma 15.19 at the printed objects**: the evaluation of `lemma_15_19_named`, with `√n` in its field, is at the
printed objects (`PrintedAt`). -/
theorem lemma_15_19_printedAt {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s)))
    (left : pair.left.FlatSupportResources) (right : pair.right.FlatSupportResources) :
    ∃ (E : OddRecordEvaluation D (2 ^ s)) (CL : RecordCodeLegs E.datum E.laws E.q) (r : E.L.K),
      FamilyClauses E CL ∧ TableClauses E ∧ PrintedAt C finite pair E r ∧ r ≠ 0 := by
  obtain ⟨E, CL, hF, hT, hP, hroot, ⟨r, hr⟩, K, hKd, hcount, hpin⟩ :=
    lemma_15_19_named C hs finite roots pair left right
  have h1 : E.root = 1 := E.L.complexEmbedding.injective (by rw [hroot, map_one])
  have hp : 0 < p := colours_pos_of_cyclic C
  have hr0 : r ≠ 0 := fun h => by
    rw [h, map_zero] at hr
    have : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp))
    exact this hr.symm
  exact ⟨E, CL, r, hF, hT, ⟨hP, h1, hr, printedTable_value E h1 r hr0, printedTable_gate E r, K, hKd, hcount, hpin,
    fun x h => printedTable_eq_cnormRecord E K r hcount x h⟩, hr0⟩

/-- **Lemma 15.23 (Support)**, as printed: every two-power cyclic presentation of entry period `2^s`, `s ≥ 2`, of
finite raw type is presented, with the same weighted matrix, over a field with a conjugation and the square roots,
with finite raw type, and at that presentation, for every support pair, which has the flat normalizations of
Lemma 15.8 (from finite type), the odd record evaluation `E` of Lemma 15.19 (`FamilyClauses`, `TableClauses`), read at
the named expansion with `r = √n` (`PrintedAt`), has the program `witnessProgram E`, computable in polynomial time,
which returns for every instance a witness set of the support of its table `F` at the normalised edge, with its labels
expanded on the label set `Fin E.q`. -/
theorem support_polytime_full {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (p ^ 1) (p ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' (2 ^ s)) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ pair : OddSupportPair (FramedCyclicPresentation.localPalette D' (2 ^ s)),
        pair.left.FlatSupportResources ∧ pair.right.FlatSupportResources ∧
        ∃ (E : OddRecordEvaluation D' (2 ^ s)) (CL : RecordCodeLegs E.datum E.laws E.q) (r : E.L.K),
          FamilyClauses E CL ∧ TableClauses E ∧ PrintedAt C' finite' pair E r ∧
          PolytimeComputable (instanceBits E) (physicalTypeSearchSourceEncoding E.q) (witnessProgram E).run ∧
          ∀ x, IsSupportWitness E.L (blockRecord (fun k => E.width (everyInstanceKind E x k))
            (fun k => E.decode (everyInstanceKind E x k)) (printedTable E r x)) ((witnessProgram E).run x) := by
  obtain ⟨P', R', D', C', roots', finite', rep⟩ := exists_rootsPresentation C finite
  refine ⟨P', R', D', C', finite', roots', rep, fun pair => ?_⟩
  obtain ⟨left, right⟩ := pair.flatSupportResources (fun side => C'.finite_markedRays_of_rawType finite' _)
  obtain ⟨E, CL, r, hF, hT, hP, hr0⟩ := lemma_15_19_printedAt C' hs finite' roots' pair left right
  refine ⟨left, right, E, CL, r, hF, hT, hP, (witnessProgram E).polytime, fun x => ?_⟩
  have e : printedTable E r x = fun z => (r ^ instanceEdges E x)⁻¹ * everyInstanceTable E x z := rfl
  rw [e, blockRecord_mul]
  exact isSupportWitness_mul (inv_ne_zero (pow_ne_zero _ hr0)) (witnessProgram_sound E x)

/-- **Lemma 15.23 (Support).** The printed statement: `support_polytime_full`. -/
alias support_polytime := support_polytime_full

/-- **Lemma 15.24 (Entries)**, as printed: every two-power cyclic presentation of entry period `2^s`, `s ≥ 2`, of
finite raw type is presented, with the same weighted matrix, over a field with a conjugation and the square roots,
with finite raw type, and at that presentation, for every support pair, which has the flat normalizations of
Lemma 15.8 (from finite type), the odd record evaluation `E` of Lemma 15.19 (`FamilyClauses`, `TableClauses`), read at
the named expansion with `r = √n` (`PrintedAt`), has the procedure `printedEntryProgram E r` (the entry program
multiplied by `√n^{-|E|}`), computable in polynomial time, which returns for every instance and every complete
labelling `z` the number `F(z)` of the table at the normalised edge. -/
theorem entries_polytime_full {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (p ^ 1) (p ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' (2 ^ s)) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ pair : OddSupportPair (FramedCyclicPresentation.localPalette D' (2 ^ s)),
        pair.left.FlatSupportResources ∧ pair.right.FlatSupportResources ∧
        ∃ (E : OddRecordEvaluation D' (2 ^ s)) (CL : RecordCodeLegs E.datum E.laws E.q) (r : E.L.K),
          FamilyClauses E CL ∧ TableClauses E ∧ PrintedAt C' finite' pair E r ∧
          PolytimeComputable (queryBits E) (fieldBits E.L) (printedEntryProgram E r).run ∧
          ∀ x (z : Fin (everyInstanceArity E x) → Fin E.d),
            (printedEntryProgram E r).run (x, List.ofFn z) = printedTable E r x z := by
  obtain ⟨P', R', D', C', roots', finite', rep⟩ := exists_rootsPresentation C finite
  refine ⟨P', R', D', C', finite', roots', rep, fun pair => ?_⟩
  obtain ⟨left, right⟩ := pair.flatSupportResources (fun side => C'.finite_markedRays_of_rawType finite' _)
  obtain ⟨E, CL, r, hF, hT, hP, -⟩ := lemma_15_19_printedAt C' hs finite' roots' pair left right
  exact ⟨left, right, E, CL, r, hF, hT, hP, printedEntryProgram_polytime E r, printedEntryProgram_run E r⟩

/-- **Lemma 15.24 (Entries).** The printed statement: `entries_polytime_full`. -/
alias entries_polytime := entries_polytime_full

end SymPlGH.Paper.OddWeightEveryInstance
