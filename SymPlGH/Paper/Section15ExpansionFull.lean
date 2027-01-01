module

public import SymPlGH.Paper.Section15SupportEntriesFull
public import SymPlGH.Paper.Section15ExpansionProgram
public import SymPlGH.Paper.Section15EdgeScaling

/-!
# Lemmas 15.7, 15.19 and 15.25 at the printed objects

Every two-power cyclic presentation of entry period `2^s`, `s ≥ 2`, of finite raw type is presented, with the same
weighted matrix, over a field with a conjugation and the square roots (`RootsPresentationOf`). At that presentation,
at every support pair (whose flat normalizations follow from finite type), the odd record evaluation `E` of
Lemma 15.19, read at the named expansion with `r = √n` (`PrintedAt`), has:

* `lemma_15_7_full`: **Lemma 15.7**: the program printing the compiled expressions exists at `E`; for every instance
  `Z = √n^{|E|}` times the value of its expression read with the normalised edge `C̃ = C/√n` on the edge coupons
  (`printedJuxtValue`), over one finite set of tensors (the record datum and the copying calculus of each side), and a
  polynomial-time program prints that expression;
* `lemma_15_19_full`: **Lemma 15.19**: one closed family of finite type on one label set, the table `F`, at the
  normalised edge, of every instance, its labels expanded, zero or a nonzero multiple of a member, and the kernels
  in the same family;
* `lemma_15_25_full`: **Lemma 15.25**: the factor `√n^{|E|} = r^{|E|}` is computed in polynomial time
  (`printedScaleProgram`).

* `Expr.value_scaleCoupons`: the value of an expression is homogeneous in the coupons of a set `K`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.Expr

open Matrix
open scoped Kronecker

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜]

/-- **The value of an expression is homogeneous in the coupons of `K`**: scaling their matrices by `c` scales the
value by `c ^ m`, `m` the number of coupons of `K` in the expression. -/
theorem value_scaleCoupons (dim : Fin n → ℕ)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (K : Fin S.coupons → Prop) [DecidablePred K] (c : 𝕜) :
    ∀ {u v : List (Fin n)} (e : Expr S u v),
      value dim (scaleCoupons K c mat) e = c ^ couponCountOf K e • value dim mat e
  | _, _, coupon k => by
    simp only [value, scaleCoupons, couponCountOf]
    split_ifs
    · rw [pow_one]
    · rw [pow_zero, one_smul]
  | _, _, id _ => by simp only [value, couponCountOf, pow_zero, one_smul]
  | _, _, read _ => by simp only [value, couponCountOf, pow_zero, one_smul]
  | _, _, comp f g => by
    simp only [value, couponCountOf]
    rw [value_scaleCoupons dim mat K c f, value_scaleCoupons dim mat K c g, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, pow_add, mul_comm]
  | _, _, tensor f g => by
    simp only [value, couponCountOf]
    rw [value_scaleCoupons dim mat K c f, value_scaleCoupons dim mat K c g, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul, pow_add, mul_comm]
    rfl

end SymPlGH.Evaluation.Odd.Record.Expr

namespace SymPlGH.Paper.OddWeightEveryInstance

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Paper.Section15
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Core

section Generic

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  (E : OddRecordEvaluation D period)

/-- **The value of a piece at the normalised edge**: a piece over the record datum is read with the matrices of the
coupons of `K` (the edge coupons) divided by `r`, i.e. with the edge `C̃ = C/√n` in place of `C`; a piece over the
copying calculus of a side is read as it is. -/
def printedPieceValue (K : Fin E.datum.signature.coupons → Prop) [DecidablePred K] (r : E.L.K) :
    Piece E → E.L.K
  | .inl e => Expr.value E.datum.letterDim (Expr.scaleCoupons K r⁻¹ E.datum.signatureMat) e () ()
  | .inr (.inl e) => sideValue (left_weights E) e
  | .inr (.inr e) => sideValue (right_weights E) e

/-- **The value of a juxtaposition of closed pieces at the normalised edge**: the product of their values. -/
def printedJuxtValue (K : Fin E.datum.signature.coupons → Prop) [DecidablePred K] (r : E.L.K)
    (es : List (Piece E)) : E.L.K :=
  (es.map (printedPieceValue E K r)).prod

/-- The number of edge coupons of a piece. -/
def edgeCouponCount (K : Fin E.datum.signature.coupons → Prop) [DecidablePred K] : Piece E → ℕ
  | .inl e => Expr.couponCountOf K e
  | .inr _ => 0

theorem printedPieceValue_eq (K : Fin E.datum.signature.coupons → Prop) [DecidablePred K] (r : E.L.K)
    (c : Piece E) : printedPieceValue E K r c = r⁻¹ ^ edgeCouponCount E K c * pieceValue E c := by
  rcases c with e | e | e
  · simp only [printedPieceValue, edgeCouponCount, pieceValue]
    rw [Expr.value_scaleCoupons]
    rfl
  · simp [printedPieceValue, edgeCouponCount, pieceValue]
  · simp [printedPieceValue, edgeCouponCount, pieceValue]

theorem printedJuxtValue_eq (K : Fin E.datum.signature.coupons → Prop) [DecidablePred K] (r : E.L.K)
    (es : List (Piece E)) :
    printedJuxtValue E K r es = r⁻¹ ^ (es.map (edgeCouponCount E K)).sum * juxtValue E es := by
  induction es with
  | nil => simp [printedJuxtValue, juxtValue]
  | cons a es ih =>
    simp only [printedJuxtValue, juxtValue, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    rw [ih, printedPieceValue_eq, pow_add]
    ring

theorem printedJuxtValue_append (K : Fin E.datum.signature.coupons → Prop) [DecidablePred K] (r : E.L.K)
    (a b : List (Piece E)) :
    printedJuxtValue E K r (a ++ b) = printedJuxtValue E K r a * printedJuxtValue E K r b := by
  simp [printedJuxtValue, List.map_append, List.prod_append]

theorem printedJuxtValue_flatten (K : Fin E.datum.signature.coupons → Prop) [DecidablePred K] (r : E.L.K)
    (es : List (List (Piece E))) :
    printedJuxtValue E K r es.flatten = (es.map (printedJuxtValue E K r)).prod := by
  induction es with
  | nil => simp [printedJuxtValue]
  | cons a es ih => rw [List.flatten_cons, printedJuxtValue_append, ih, List.map_cons, List.prod_cons]

variable {E} in
/-- The value of an admitted piece list at the normalised edge. -/
theorem juxtValue_admitted_eq (K : Fin E.datum.signature.coupons → Prop) [DecidablePred K] (r : E.L.K)
    (hr : r ≠ 0) (hcount : ∀ c, Expr.couponCountOf K (E.compilation.expr c) = edgeCount c)
    (y : Instance E) (h : IsAdmitted E y) :
    juxtValue E [.inl (E.compilation.expr (admittedContext E y h))] =
      r ^ instanceEdges E y * printedJuxtValue E K r [.inl (E.compilation.expr (admittedContext E y h))] := by
  rw [printedJuxtValue_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, edgeCouponCount, hcount,
    edgeCount_admittedContext]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr, one_pow, one_mul]

variable {E} in
/-- The value of the expression of a component at the normalised edge. -/
theorem juxtValue_partPieces_eq (K : Fin E.datum.signature.coupons → Prop) [DecidablePred K] (r : E.L.K)
    (hr : r ≠ 0) (hcount : ∀ c, Expr.couponCountOf K (E.compilation.expr c) = edgeCount c)
    (y : Instance E) (hy : 0 < instanceEdges E y → IsConnected E y) :
    juxtValue E (partPieces E y) = r ^ instanceEdges E y * printedJuxtValue E K r (partPieces E y) := by
  unfold partPieces
  by_cases ha : IsAdmitted E y
  · rw [dite_eq_left ha]
    exact juxtValue_admitted_eq K r hr hcount y ha
  · rw [dite_eq_right ha, printedJuxtValue_eq]
    have hzero : (vertexPieces E y).map (edgeCouponCount E K) = List.replicate (vertexPieces E y).length 0 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨List.length_map _, fun b hb => ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      unfold vertexPieces at hc
      rcases List.mem_append.mp hc with h | h
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; rfl
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; rfl
    rw [hzero, List.sum_replicate, smul_zero, pow_zero, one_mul]
    by_cases he : instanceEdges E y = 0
    · rw [he, pow_zero, one_mul]
    · have hpos : 0 < instanceEdges E y := Nat.pos_of_ne_zero he
      have hz : y.val.HasZeroMarkState := by
        by_contra hz
        exact ha ⟨hpos, hy hpos, hz⟩
      have h0 : juxtValue E (vertexPieces E y) = 0 := by
        rw [juxtValue_vertexPieces]
        rcases hz with ⟨v, hv⟩ | ⟨v, hv⟩
        · rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp only [hv, Finset.sum_const_zero]), zero_mul]
        · rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp only [hv, Finset.sum_const_zero]), mul_zero]
      rw [h0, mul_zero]

variable {E} in
/-- **The expression of every instance at the normalised edge**: when the edge coupons `K` of the expression of
every context number its edges, the value of the expression of every instance is `r^{|E|}` times its value with the
edge `C̃ = C/r`. -/
theorem juxtValue_instancePieces_eq (K : Fin E.datum.signature.coupons → Prop) [DecidablePred K] (r : E.L.K)
    (hr : r ≠ 0) (hcount : ∀ c, Expr.couponCountOf K (E.compilation.expr c) = edgeCount c) (x : Instance E) :
    juxtValue E (instancePieces E x) = r ^ instanceEdges E x * printedJuxtValue E K r (instancePieces E x) := by
  unfold instancePieces
  by_cases ha : IsAdmitted E x
  · rw [dite_eq_left ha]
    exact juxtValue_admitted_eq K r hr hcount x ha
  · rw [dite_eq_right ha, juxtValue_flatten, printedJuxtValue_flatten, List.map_ofFn, List.map_ofFn,
      List.prod_ofFn, List.prod_ofFn, ← edges_eq_sum_components E x, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ =>
      juxtValue_partPieces_eq K r hr hcount _ (fun _ => component_connected E x i))

/-- **The program of the factor `√n^{|E|}`** at a number `r` of the record field: one factor `r` for each edge (the
program `scaleProgram` with the constant `r` in place of the root). -/
def printedScaleProgram (r : E.L.K) : Program (Instance E) E.L.K (instanceBits E) (fieldBits E.L) :=
  let C := E.L.toValueCodecPresentation
  let base := constant (instanceBits E) C.bitEncoding r
  let markers := unaryMarkers.comp (GraphCode.edgeLengthProgram.comp (graphCodeProgram E))
  C.fieldPowerMarkersProgram.comp (base.fanout markers)

/-- The program returns `r ^ |E|`. -/
theorem printedScaleProgram_run (r : E.L.K) (x : Instance E) :
    (printedScaleProgram E r).run x = r ^ instanceEdges E x := by
  change E.L.toValueCodecPresentation.fieldPowerMarkersProgram.run
    (r, List.replicate (GraphCode.edgeLengthProgram.run ((graphCodeProgram E).run x)) ()) = _
  refine (SymPlGH.Statement.Presentation.fieldPowerMarkersProgram_run
    (P := E.L.toValueCodecPresentation) r _).trans ?_
  rw [List.length_replicate, GraphCode.edgeLengthProgram_run, graphCodeProgram_run]
  rfl

end Generic

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}

/-- Transport a compilation program along the equalities in an expansion pin. -/
private theorem program_of_heq
    {L L' : ExactFieldPresentation}
    {i : D.presentation.field.K →ₐ[ℚ] L.K} {i' : D.presentation.field.K →ₐ[ℚ] L'.K}
    {A : RecordDatum L} {A' : RecordDatum L'} {u : L.K} {u' : L'.K}
    {c : RecordCompilation (D := D) (period := 2 ^ s) i A u}
    (cp : RecordCompilationProgram (D := D) (period := 2 ^ s) i' A' u')
    (hl : L = L') (hi : HEq i i') (hd : HEq A A') (hu : HEq u u')
    (hc : HEq c cp.toRecordCompilation) :
    ∃ pr : RecordCompilationProgram (D := D) (period := 2 ^ s) i A u, pr.toRecordCompilation = c := by
  subst L'
  cases eq_of_heq hi
  cases eq_of_heq hd
  cases eq_of_heq hu
  exact ⟨cp, (eq_of_heq hc).symm⟩

/-- **The program of the compiled expressions at the named expansion**: at an evaluation read at the named expansion
(`ExpansionPin`), the compilation is that of a program printing the compiled expression of every context, the
program of the compilation `X.rnatCompilationSys` of the cell's record frame. -/
theorem exists_compilationProgram_of_pin {C : FramedCyclicPresentation D (2 ^ s)} {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))} {E : OddRecordEvaluation D (2 ^ s)}
    (pin : ExpansionPin C finite pair E) :
    ∃ Cp : RecordCompilationProgram (period := 2 ^ s) E.ι E.datum E.root, Cp.toRecordCompilation = E.compilation := by
  obtain ⟨S, cell, N, Np, hN, Cd, k', R', X, Ex, hL, hι, hdat, hroot, hcomp, -⟩ := pin
  exact program_of_heq (D := D) (s := s)
    (X.rnatCompilationSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).toRecordCompilationProgram
    hL hι hdat hroot hcomp

/-- **Lemma 15.7 (the expansion)** at the printed objects: every two-power cyclic presentation of entry period `2^s`,
`s ≥ 2`, of finite raw type is presented, with the same weighted matrix, over a field with a conjugation and the
square roots, with finite raw type; at that presentation, for every support pair, which has the flat normalizations of
Lemma 15.8, the odd record evaluation `E` of Lemma 15.19 read at the named expansion with `r = √n` (`PrintedAt`) has a
polynomial-time program printing the compiled expression of every context (`RecordCompilationProgram`, its
compilation that of `E`), and a set `K` of edge coupons (one in the expression of every context for each of its
edges, carrying the weighted matrix `C`) such that the value of every plane instance is `√n^{|E|} = r^{|E|}` times
the value of a closed plane expression over one finite set of tensors (the record datum with the edge `C̃ = C/√n` on
the coupons of `K`, and the copying calculus of each side; `printedJuxtValue`), which a polynomial-time program prints
from the instance. -/
theorem lemma_15_7_full (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (p ^ 1) (p ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' (2 ^ s)) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ pair : OddSupportPair (FramedCyclicPresentation.localPalette D' (2 ^ s)),
        pair.left.FlatSupportResources ∧ pair.right.FlatSupportResources ∧
        ∃ (E : OddRecordEvaluation D' (2 ^ s)) (CL : RecordCodeLegs E.datum E.laws E.q) (r : E.L.K),
          FamilyClauses E CL ∧ TableClauses E ∧ PrintedAt C' finite' pair E r ∧
          (∃ Cp : RecordCompilationProgram (period := 2 ^ s) E.ι E.datum E.root,
            Cp.toRecordCompilation = E.compilation) ∧
          ∃ (K : Fin E.datum.signature.coupons → Prop) (_ : DecidablePred K),
            (∀ c, Expr.couponCountOf K (E.compilation.expr c) = edgeCount c) ∧ EdgeCouponPin C' finite' pair E K ∧
            ∃ expr : Instance E → List (Piece E),
              (∀ x, instanceValue E x = r ^ instanceEdges E x * printedJuxtValue E K r (expr x)) ∧
              ∃ program : Program (Instance E) (List (ℕ × List ExprToken)) (instanceBits E) printedBits,
                ∀ x, program.run x = (expr x).map (pieceTokens E) := by
  obtain ⟨P', R', D', C', roots', finite', rep⟩ := exists_rootsPresentation C finite
  refine ⟨P', R', D', C', finite', roots', rep, fun pair => ?_⟩
  obtain ⟨left, right⟩ := pair.flatSupportResources (fun side => C'.finite_markedRays_of_rawType finite' _)
  obtain ⟨E, CL, r, hF, hT, hP, hr0⟩ := lemma_15_19_printedAt C' hs finite' roots' pair left right
  obtain ⟨Cp, hCp⟩ := exists_compilationProgram_of_pin hP.1
  have h1 := hP.2.1
  obtain ⟨K, hKd, hcount, hpin, -⟩ := hP.2.2.2.2.2
  refine ⟨left, right, E, CL, r, hF, hT, hP, ⟨Cp, hCp⟩, K, hKd, hcount, hpin, instancePieces E, fun x => ?_,
    expansionProgram E Cp, expansionProgram_run E Cp hCp⟩
  rw [instanceValue_eq_juxtValue E x, h1, one_pow, one_mul]
  exact juxtValue_instancePieces_eq K r hr0 hcount x

/-- **Lemma 15.19 (Family)** at the printed objects: every two-power cyclic presentation of entry period `2^s`,
`s ≥ 2`, of finite raw type is presented, with the same weighted matrix, over a field with a conjugation and the
square roots, with finite raw type; at that presentation, for every support pair, which has the flat normalizations
of Lemma 15.8 (from finite type), the odd record evaluation `E` read at the named expansion with `r = √n`
(`PrintedAt`) has the clauses of Lemma 15.19 (`FamilyClauses`: one closed family `planarFamily` of finite type on the
label set `Fin E.q`, finitely many rays at every arity, the kernels of Lemma 15.23 in the same family) and the tables
of Lemma 15.18 (`TableClauses`); and for every instance the table `F` at the normalised edge (`printedTable E r`), with
its labels expanded on the label set, is zero or a nonzero multiple of a member of the family. -/
theorem lemma_15_19_full (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (p ^ 1) (p ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' (2 ^ s)) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ pair : OddSupportPair (FramedCyclicPresentation.localPalette D' (2 ^ s)),
        pair.left.FlatSupportResources ∧ pair.right.FlatSupportResources ∧
        ∃ (E : OddRecordEvaluation D' (2 ^ s)) (CL : RecordCodeLegs E.datum E.laws E.q) (r : E.L.K),
          FamilyClauses E CL ∧ TableClauses E ∧ PrintedAt C' finite' pair E r ∧
          ∀ x : Instance E,
            blockRecord (fun k => E.width (everyInstanceKind E x k)) (fun k => E.decode (everyInstanceKind E x k))
                (printedTable E r x) = 0 ∨
              blockRecord (fun k => E.width (everyInstanceKind E x k))
                (fun k => E.decode (everyInstanceKind E x k)) (printedTable E r x) ∈
                E.family.scaled.functions (∑ k, E.width (everyInstanceKind E x k)) := by
  obtain ⟨P', R', D', C', roots', finite', rep⟩ := exists_rootsPresentation C finite
  refine ⟨P', R', D', C', finite', roots', rep, fun pair => ?_⟩
  obtain ⟨left, right⟩ := pair.flatSupportResources (fun side => C'.finite_markedRays_of_rawType finite' _)
  obtain ⟨E, CL, r, hF, hT, hP, hr0⟩ := lemma_15_19_printedAt C' hs finite' roots' pair left right
  refine ⟨left, right, E, CL, r, hF, hT, hP, fun x => ?_⟩
  have e : printedTable E r x = fun z => (r ^ instanceEdges E x)⁻¹ * everyInstanceTable E x z := rfl
  rw [e, blockRecord_mul]
  have hc : (r ^ instanceEdges E x)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hr0)
  rcases hF.2.2.2.1 x with h | ⟨z, hz, f, hf, hfe⟩
  · left
    rw [h]
    funext t
    simp
  · right
    have hz' : (show E.L.K from z) ≠ 0 := hz
    have hcz := mul_ne_zero hc hz'
    refine ⟨(r ^ instanceEdges E x)⁻¹ * (show E.L.K from z), hcz, f, hf, ?_⟩
    rw [hfe]
    funext t
    change (r ^ instanceEdges E x)⁻¹ * ((show E.L.K from z) * (show E.L.K from f t)) =
      ((r ^ instanceEdges E x)⁻¹ * (show E.L.K from z)) * (show E.L.K from f t)
    exact (mul_assoc _ _ _).symm

/-- **Lemma 15.18 (Table).** The printed statement: `SymPlGH.Paper.OddWeightEveryInstance.lemma_15_19_full`. -/
alias _root_.SymPlGH.Paper.PrintedFirstB.lemma_15_18_printed := SymPlGH.Paper.OddWeightEveryInstance.lemma_15_19_full

/-- **Lemma 15.19 (Family).** The printed statement: `lemma_15_19_full`. -/
alias lemma_15_19_everyField := lemma_15_19_full

/-- **Lemma 15.25 (Scale)** at the printed objects: every two-power cyclic presentation of entry period `2^s`,
`s ≥ 2`, of finite raw type is presented, with the same weighted matrix, over a field with a conjugation and the
square roots, with finite raw type; at that presentation, for every support pair, the odd record evaluation `E` read
at the named expansion with `r = √n` (`PrintedAt`) has the program `printedScaleProgram E r`, computable in polynomial
time, which returns the factor `√n^{|E|} = r^{|E|}` of every instance. -/
theorem lemma_15_25_full (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (p ^ 1) (p ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' (2 ^ s)) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ pair : OddSupportPair (FramedCyclicPresentation.localPalette D' (2 ^ s)),
        pair.left.FlatSupportResources ∧ pair.right.FlatSupportResources ∧
        ∃ (E : OddRecordEvaluation D' (2 ^ s)) (CL : RecordCodeLegs E.datum E.laws E.q) (r : E.L.K),
          FamilyClauses E CL ∧ TableClauses E ∧ PrintedAt C' finite' pair E r ∧
          PolytimeComputable (instanceBits E) (fieldBits E.L) (fun x => r ^ instanceEdges E x) ∧
          ∀ x, (printedScaleProgram E r).run x = r ^ instanceEdges E x := by
  obtain ⟨P', R', D', C', roots', finite', rep⟩ := exists_rootsPresentation C finite
  refine ⟨P', R', D', C', finite', roots', rep, fun pair => ?_⟩
  obtain ⟨left, right⟩ := pair.flatSupportResources (fun side => C'.finite_markedRays_of_rawType finite' _)
  obtain ⟨E, CL, r, hF, hT, hP, -⟩ := lemma_15_19_printedAt C' hs finite' roots' pair left right
  have h := (printedScaleProgram E r).polytime
  have e : (printedScaleProgram E r).run = fun x => r ^ instanceEdges E x := funext (printedScaleProgram_run E r)
  rw [e] at h
  exact ⟨left, right, E, CL, r, hF, hT, hP, h, printedScaleProgram_run E r⟩

/-- **Lemma 15.25 (Scale).** The printed statement: `lemma_15_25_full`. -/
alias scale_polytime := lemma_15_25_full

end SymPlGH.Paper.OddWeightEveryInstance
