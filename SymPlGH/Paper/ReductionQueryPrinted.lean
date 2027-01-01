module

public import SymPlGH.Paper.FiniteTypeCompletion
public import SymPlGH.Paper.GaussSumComputable
public import SymPlGH.Paper.WeightedPartsPrinted
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponExactValue
public import SymPlGH.Problem.TwoSorted.TwoSortedDegreeMomentFactorProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedBareBridgeTransport
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# The value of `Ψ` from one value of `𝒲` (Theorem 11.1(c))

The bipartite problem of a block `B` over an exact number field takes a plane bipartite
graph `G` with its two sides named and returns `Σ_ξ ∏_{lr ∈ E} B(ξ(l), ξ(r))`
(`bareValue (unmarkedPresentation F B)`).

The computational problem of the two-power part `𝒲` (`twoPartPresentation`,
`twoPartPalette`): an instance `(G, w)` is a plane bipartite graph with its sides named
and, at each vertex, a list of the weights `f_d` (`d` modulo the period `N`) of its side
whose degrees add up to the degree of the vertex modulo `2^t`; its value is
`Σ_a ∏_{lr ∈ E} C(a_l, a_r) ∏_v w_v(a_v)` (`residueValue`). The odd part `𝒲_odd` is the
same problem with the matrix `χ` and the weights `g_d` (`oddPartPresentation`).

* `degreeMarksInput`: the instance `(G, w)` with the one weight of the degree of each
  vertex, written by a polynomial-time program from `G` (`degreeMarksInputProgram`).
* `weightedBaseValue_tensor`: the value of a graph for a tensor product matrix with
  weights in product form separates (the identity of Theorem 11.1(a) on graph codes).
* `TwinnedHadamardBlock.twoPart_query`: Theorem 11.1(c).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.TwoSorted
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.Paper.QuadraticPhase
open scoped BigOperators Classical

/-! ### The instance with the weights of the degrees -/

section DegreeMarks

variable {q q' : ℕ} (P : Presentation q q') {N : ℕ} (hN : 0 < N)
  (hL : P.leftFields.length = N) (hR : P.rightFields.length = N)

/-- The weight of the degree `d` on the left: the field numbered `d mod N`. -/
def leftDegreeMark (d : ℕ) : Fin P.leftFields.length := Fin.cast hL.symm ⟨d % N, Nat.mod_lt _ hN⟩

/-- The weight of the degree `d` on the right: the field numbered `d mod N`. -/
def rightDegreeMark (d : ℕ) : Fin P.rightFields.length := Fin.cast hR.symm ⟨d % N, Nat.mod_lt _ hN⟩

/-- **The instance `(G, w)` with the weight of the degree at every vertex.** -/
def degreeMarksInput (input : PlaneInput) : FieldedInput P where
  graph := input
  leftMarks v := [leftDegreeMark P hN hL (input.val.leftDegree v)]
  rightMarks v := [rightDegreeMark P hN hR (input.val.rightDegree v)]

abbrev ReductionQueryPrinted.NatBits := natBitEncoding
open ReductionQueryPrinted
abbrev ReductionQueryPrinted.RowBits := listBitEncoding NatBits

def degreeRowProgram (period : ℕ) : Program (List ℕ) (List ℕ) RowBits RowBits := by
  let length := unaryToBinary.comp (framedListLengthUnary NatBits)
  let remainder := (projectSecond NatBits NatBits).comp
    (naturalDivMod.comp (length.fanout (constant RowBits NatBits period)))
  exact (singletonFramedList NatBits).comp remainder

private theorem degreeRowProgram_run (period : ℕ) (row : List ℕ) :
    (degreeRowProgram period).run row = [row.length % period] := by
  simp [degreeRowProgram]

def degreeRecordProgram (period : ℕ) :
    Program PlaneInput (PlaneInput × (MarkRows × MarkRows)) publicInputBits canonicalRecordBits :=
  let rows := mapFramedList (degreeRowProgram period)
  ((rows.parallel rows).mapSecond publicInputBits).comp incidenceGaugeRecordProgram

theorem degreeRecordProgram_run (input : PlaneInput) :
    (degreeRecordProgram N).run input = (degreeMarksInput P hN hL hR input).publicRecord := by
  change
    (input,
      (input.val.leftIncidenceRows.map (degreeRowProgram N).run,
       input.val.rightIncidenceRows.map (degreeRowProgram N).run)) = _
  rw [GraphCode.leftIncidenceRows_eq_ofFn, GraphCode.rightIncidenceRows_eq_ofFn]
  simp only [List.map_ofFn, Function.comp_def, degreeRowProgram_run, List.length_replicate]
  rfl

def degreeCertifiedProgram :
    Program PlaneInput (CertifiedFieldedRecord P) publicInputBits
      (BitEncoding.restrict canonicalRecordBits (FieldedRecordValid P)) :=
  (degreeRecordProgram N).certifyOutput (fun input => by
    rw [degreeRecordProgram_run P hN hL hR]
    exact (degreeMarksInput P hN hL hR input).publicRecord_valid)

theorem degreeCertifiedProgram_eq (input : PlaneInput) :
    ((degreeCertifiedProgram P hN hL hR).run input).toFieldedInput = degreeMarksInput P hN hL hR input := by
  apply FieldedInput.publicRecord_injective P
  rw [CertifiedFieldedRecord.toFieldedInput_publicRecord]
  exact degreeRecordProgram_run P hN hL hR input

variable (R : ResiduePalette P)
  (legalL : ∀ d, R.left_grade (leftDegreeMark P hN hL d) % R.leftOrder = d % R.leftOrder)
  (legalR : ∀ d, R.right_grade (rightDegreeMark P hN hR d) % R.rightOrder = d % R.rightOrder)

include legalL legalR in
theorem degreeMarksInput_law (input : PlaneInput) : R.Law (degreeMarksInput P hN hL hR input) := by
  constructor
  · intro v
    simp only [degreeMarksInput, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact legalL _
  · intro v
    simp only [degreeMarksInput, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact legalR _

/-- The legal instance with the weight of the degree at every vertex. -/
def degreeMarksResidueInput (input : PlaneInput) : ResidueInput R :=
  ⟨degreeMarksInput P hN hL hR input, degreeMarksInput_law P hN hL hR R legalL legalR input⟩

/-- **The instance with the weights of the degrees is written in polynomial time.** -/
def degreeMarksInputProgram :
    Program PlaneInput (ResidueInput R) publicInputBits (residueInputBits R) :=
  ((certifiedRecordToFieldedProgram P).comp (degreeCertifiedProgram P hN hL hR)).certifyOutput
    (fun input => by
      change R.Law ((degreeCertifiedProgram P hN hL hR).run input).toFieldedInput
      rw [degreeCertifiedProgram_eq]
      exact degreeMarksInput_law P hN hL hR R legalL legalR input)

theorem degreeMarksInputProgram_run (input : PlaneInput) :
    (degreeMarksInputProgram P hN hL hR R legalL legalR).run input =
      degreeMarksResidueInput P hN hL hR R legalL legalR input :=
  Subtype.ext (degreeCertifiedProgram_eq P hN hL hR input)

end DegreeMarks

/-! ### The value of a tensor product separates -/

/-- **The value of a graph code for a tensor product matrix with weights in product form**
is the product of the numbers of the vertices, the value for the first factor with the
first weights, and the value for the second factor with the second weights. -/
theorem weightedBaseValue_tensor {K : Type*} [CommRing K] (g : TwoSorted.GraphCode) (valid : g.Valid)
    {L R L₁ L₂ R₁ R₂ : Type*} [Fintype L] [Fintype R] [Fintype L₁] [Fintype L₂] [Fintype R₁]
    [Fintype R₂] (row : L ≃ L₁ × L₂) (column : R ≃ R₁ × R₂)
    (core : L → R → K) (A : L₁ → R₁ → K) (B : L₂ → R₂ → K)
    (tensor : ∀ i j, core i j = A (row i).1 (column j).1 * B (row i).2 (column j).2)
    (left : Fin g.leftVertices → L → K) (right : Fin g.rightVertices → R → K)
    (cl : Fin g.leftVertices → K) (gl : Fin g.leftVertices → L₁ → K) (fl : Fin g.leftVertices → L₂ → K)
    (cr : Fin g.rightVertices → K) (gr : Fin g.rightVertices → R₁ → K) (fr : Fin g.rightVertices → R₂ → K)
    (hl : ∀ v i, left v i = cl v * gl v (row i).1 * fl v (row i).2)
    (hr : ∀ v j, right v j = cr v * gr v (column j).1 * fr v (column j).2) :
    g.weightedBaseValue valid core left right =
      ((∏ v, cl v) * ∏ v, cr v) * g.weightedBaseValue valid A gl gr *
        g.weightedBaseValue valid B fl fr := by
  unfold TwoSorted.GraphCode.weightedBaseValue
  let Φl : (Fin g.leftVertices → L) ≃ (Fin g.leftVertices → L₁) × (Fin g.leftVertices → L₂) :=
    (Equiv.piCongrRight fun _ => row).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  let Φr : (Fin g.rightVertices → R) ≃ (Fin g.rightVertices → R₁) × (Fin g.rightVertices → R₂) :=
    (Equiv.piCongrRight fun _ => column).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have hl' (p : (Fin g.leftVertices → L₁) × (Fin g.leftVertices → L₂)) (v : Fin g.leftVertices) :
      row (Φl.symm p v) = (p.1 v, p.2 v) := by
    simp [Φl, Equiv.arrowProdEquivProdArrow]
  have hr' (p : (Fin g.rightVertices → R₁) × (Fin g.rightVertices → R₂)) (v : Fin g.rightVertices) :
      column (Φr.symm p v) = (p.1 v, p.2 v) := by
    simp [Φr, Equiv.arrowProdEquivProdArrow]
  rw [← Φl.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [← Φr.symm.sum_comp, Fintype.sum_prod_type]
  rw [mul_assoc, Fintype.sum_mul_sum]
  simp_rw [Fintype.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  simp only [tensor, hl, hr, hl', hr', Finset.prod_mul_distrib]
  ring

/-! ### The problems of the two parts -/

/-- **The problem of the two-power part `𝒲`** over an exact field: the matrix `C` and on the
side `s` the weights `f_{s,d}`, `d < N`. -/
def twoPartPresentation (F : ExactFieldPresentation) {n N : ℕ} (Cf : Matrix (Fin n) (Fin n) F.K)
    (fK : Fin 2 → Fin N → Fin n → F.K) : Presentation n n where
  field := F
  block := Cf
  leftFields := List.ofFn (fK 0)
  rightFields := List.ofFn (fK 1)

/-- The degrees of the weights of `𝒲`: the weight `f_{s,d}` has the degree `d` modulo `2^t`. -/
def twoPartPalette (F : ExactFieldPresentation) {n N : ℕ} (Cf : Matrix (Fin n) (Fin n) F.K)
    (fK : Fin 2 → Fin N → Fin n → F.K) (t : ℕ) : ResiduePalette (twoPartPresentation F Cf fK) where
  leftOrder := 2 ^ t
  rightOrder := 2 ^ t
  leftPositive := by positivity
  rightPositive := by positivity
  left_grade k := k.val % 2 ^ t
  right_grade k := k.val % 2 ^ t
  leftGrade_lt _ := Nat.mod_lt _ (by positivity)
  rightGrade_lt _ := Nat.mod_lt _ (by positivity)

/-- **The problem of the odd part `𝒲_odd`** over an exact field: the matrix `χ` and on the
side `s` the weights `g_{s,d}`, `d < N`, of degree `d` modulo `N`. -/
def oddPartPresentation (F : ExactFieldPresentation) {m N : ℕ} (A : Matrix (Fin m) (Fin m) F.K)
    (gK : Fin 2 → Fin N → Fin m → F.K) : Presentation m m where
  field := F
  block := A
  leftFields := List.ofFn (gK 0)
  rightFields := List.ofFn (gK 1)

/-- The degrees of the weights of `𝒲_odd`. -/
def oddPartPalette (F : ExactFieldPresentation) {m N : ℕ} (A : Matrix (Fin m) (Fin m) F.K)
    (gK : Fin 2 → Fin N → Fin m → F.K) (hN : 0 < N) : ResiduePalette (oddPartPresentation F A gK) where
  leftOrder := N
  rightOrder := N
  leftPositive := hN
  rightPositive := hN
  left_grade k := k.val % N
  right_grade k := k.val % N
  leftGrade_lt _ := Nat.mod_lt _ hN
  rightGrade_lt _ := Nat.mod_lt _ hN

theorem oddPartPresentation_leftFields_get (F : ExactFieldPresentation) {m N : ℕ}
    (A : Matrix (Fin m) (Fin m) F.K) (gK : Fin 2 → Fin N → Fin m → F.K)
    (k : Fin (oddPartPresentation F A gK).leftFields.length) (a : Fin m) :
    (oddPartPresentation F A gK).leftFields.get k a =
      gK 0 ⟨k.val, lt_of_lt_of_eq k.isLt List.length_ofFn⟩ a := by
  rw [List.get_eq_getElem]
  exact congrFun (List.getElem_ofFn _) _

theorem oddPartPresentation_rightFields_get (F : ExactFieldPresentation) {m N : ℕ}
    (A : Matrix (Fin m) (Fin m) F.K) (gK : Fin 2 → Fin N → Fin m → F.K)
    (k : Fin (oddPartPresentation F A gK).rightFields.length) (a : Fin m) :
    (oddPartPresentation F A gK).rightFields.get k a =
      gK 1 ⟨k.val, lt_of_lt_of_eq k.isLt List.length_ofFn⟩ a := by
  rw [List.get_eq_getElem]
  exact congrFun (List.getElem_ofFn _) _

theorem twoPartPresentation_leftFields_get (F : ExactFieldPresentation) {n N : ℕ}
    (Cf : Matrix (Fin n) (Fin n) F.K) (fK : Fin 2 → Fin N → Fin n → F.K)
    (k : Fin (twoPartPresentation F Cf fK).leftFields.length) (x : Fin n) :
    (twoPartPresentation F Cf fK).leftFields.get k x =
      fK 0 ⟨k.val, lt_of_lt_of_eq k.isLt List.length_ofFn⟩ x := by
  rw [List.get_eq_getElem]
  exact congrFun (List.getElem_ofFn _) _

theorem twoPartPresentation_rightFields_get (F : ExactFieldPresentation) {n N : ℕ}
    (Cf : Matrix (Fin n) (Fin n) F.K) (fK : Fin 2 → Fin N → Fin n → F.K)
    (k : Fin (twoPartPresentation F Cf fK).rightFields.length) (x : Fin n) :
    (twoPartPresentation F Cf fK).rightFields.get k x =
      fK 1 ⟨k.val, lt_of_lt_of_eq k.isLt List.length_ofFn⟩ x := by
  rw [List.get_eq_getElem]
  exact congrFun (List.getElem_ofFn _) _

abbrev ReductionQueryPrinted.ValueBits (F : ExactFieldPresentation) := valueBitEncoding F.toValueCodecPresentation
open ReductionQueryPrinted

namespace TwinnedHadamardBlock

open SymPlGH.TwoSorted.TwinPhaseCompletionData

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

/-- **Theorem 11.1(c).** In the standing hypothesis of Section 11, over an exact field with
the block `Ψ`, the matrix `C` and the weights `f_d`, the value of every plane bipartite graph
`G` with named sides for `Ψ` is computed in polynomial time with one call to the oracle of
`𝒲`, on the instance `(G, f)` of the same graph with the weight `f_{deg v}` at every vertex
`v`: the answer is multiplied by `∏_v c_{deg v}` and by the Gauss sum `Pf(𝒲_odd; G, g)`. -/
theorem twoPart_query (scaleOne : T.scale = 1) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (c c' : ℕ → Qbar) (g g' : ℕ → Fin m → Qbar) (f : Fin 2 → ℕ → Fin n → Qbar)
    (left : ∀ d a b, T.sideMoment 0 (row.symm (a, b)) d = c d * g d a * f 0 d b)
    (right : ∀ d a b, T.sideMoment 1 (column.symm (a, b)) d = c' d * g' d a * f 1 d b)
    (gq : ∀ d, IsQuadraticMark (fun a : Additive G =>
      SymPlGH.Bridge.qbarComplexEmbedding (g d (oddRows.symm a.toMul))))
    (gq' : ∀ d, IsQuadraticMark (fun b : Additive (G →* ℂˣ) =>
      SymPlGH.Bridge.qbarComplexEmbedding (g' d (oddColumns.symm b.toMul)))) :
    ∃ (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) (Cf : Matrix (Fin n) (Fin n) F.K)
      (fK : Fin 2 → Fin N → Fin n → F.K),
      (∀ x y, F.intoQbar (B x y) = Ψ x y) ∧ (∀ a b, F.intoQbar (Cf a b) = Cm a b) ∧
      (∀ s d x, F.intoQbar (fK s d x) = f s d x) ∧
      ∃ Q : StructuredFiniteQuery publicInputBits (residueInputBits (twoPartPalette F Cf fK t))
          (ValueBits F) (ValueBits F) (bareValue (unmarkedPresentation F B))
          (residueValue (twoPartPalette F Cf fK t)),
        ∀ input, ∃ w, Q.queries input = [w] ∧
          w.val = degreeMarksInput (twoPartPresentation F Cf fK) hN.pos List.length_ofFn
            List.length_ofFn input := by
  have Npos : 0 < N := hN.pos
  let S : Finset Qbar := Finset.univ.image (fun p : Fin m × Fin m => χ p.1 p.2) ∪
    Finset.univ.image (fun p : Fin n × Fin n => Cm p.1 p.2) ∪
    Finset.univ.image (fun d : Fin N => c d) ∪ Finset.univ.image (fun d : Fin N => c' d) ∪
    Finset.univ.image (fun p : Fin N × Fin m => g p.1 p.2) ∪
    Finset.univ.image (fun p : Fin N × Fin m => g' p.1 p.2) ∪
    Finset.univ.image (fun p : Fin 2 × Fin N × Fin n => f p.1 p.2.1 p.2.2)
  obtain ⟨C, hS⟩ := T.exists_completion S hN
  let ι := C.field.intoQbar
  have inj := C.intoQbar_injective
  let lift : Qbar → C.field.K := fun z => if h : z ∈ S then (hS z h).choose else 0
  have lift_read (z : Qbar) (h : z ∈ S) : ι (lift z) = z := by
    simp only [lift, h, dite_true]; exact (hS z h).choose_spec
  have memχ (i j : Fin m) : χ i j ∈ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(i, j), rfl⟩)))))
  have memCm (i j : Fin n) : Cm i j ∈ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)))))
  have memc (d : ℕ) (hd : d < N) : c d ∈ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨d, hd⟩, rfl⟩))))
  have memc' (d : ℕ) (hd : d < N) : c' d ∈ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨d, hd⟩, rfl⟩)))
  have memg (d : ℕ) (hd : d < N) (a : Fin m) : g d a ∈ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inr ⟨(⟨d, hd⟩, a), rfl⟩))
  have memg' (d : ℕ) (hd : d < N) (a : Fin m) : g' d a ∈ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨(⟨d, hd⟩, a), rfl⟩)
  have memf (s : Fin 2) (d : ℕ) (hd : d < N) (x : Fin n) : f s d x ∈ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨(s, ⟨d, hd⟩, x), rfl⟩
  let A : Matrix (Fin m) (Fin m) C.field.K := fun i j => lift (χ i j)
  let Cf : Matrix (Fin n) (Fin n) C.field.K := fun i j => lift (Cm i j)
  let gK : Fin 2 → Fin N → Fin m → C.field.K := fun s d a => if s = 0 then lift (g d a) else lift (g' d a)
  let fK : Fin 2 → Fin N → Fin n → C.field.K := fun s d x => lift (f s d x)
  let B := phasedBlock C.data.leftClass C.data.rightClass C.data.core C.data.leftPhase C.data.rightPhase
  have Bread (x : Fin l) (y : Fin r) : ι (B x y) = Ψ x y := by
    show C.field.intoQbar _ = _
    simp only [B, phasedBlock, map_mul, C.leftPhase_read, C.core_read, C.rightPhase_read,
      C.leftClass_eq, C.rightClass_eq]
    rw [T.entry, scaleOne]; ring
  refine ⟨C.field, B, Cf, fK, Bread, fun a b => lift_read _ (memCm a b),
    fun s d x => lift_read _ (memf s d d.isLt x), ?_⟩
  let P2 := twoPartPresentation C.field Cf fK
  let R2 := twoPartPalette C.field Cf fK t
  let P1 := oddPartPresentation C.field A gK
  let R1 := oddPartPalette C.field A gK Npos
  have twoDvd : 2 ^ t ∣ N := ⟨oddPeriod, by rw [period]; ring⟩
  have legal2L : ∀ d, R2.left_grade (leftDegreeMark P2 Npos List.length_ofFn d) % R2.leftOrder =
      d % R2.leftOrder := by
    intro d
    show d % N % 2 ^ t % 2 ^ t = d % 2 ^ t
    rw [Nat.mod_mod, Nat.mod_mod_of_dvd _ twoDvd]
  have legal2R : ∀ d, R2.right_grade (rightDegreeMark P2 Npos List.length_ofFn d) % R2.rightOrder =
      d % R2.rightOrder := by
    intro d
    show d % N % 2 ^ t % 2 ^ t = d % 2 ^ t
    rw [Nat.mod_mod, Nat.mod_mod_of_dvd _ twoDvd]
  have legal1L : ∀ d, R1.left_grade (leftDegreeMark P1 Npos List.length_ofFn d) % R1.leftOrder =
      d % R1.leftOrder := by
    intro d
    show d % N % N % N = d % N
    rw [Nat.mod_mod, Nat.mod_mod]
  have legal1R : ∀ d, R1.right_grade (rightDegreeMark P1 Npos List.length_ofFn d) % R1.rightOrder =
      d % R1.rightOrder := by
    intro d
    show d % N % N % N = d % N
    rw [Nat.mod_mod, Nat.mod_mod]
  let toTwo := degreeMarksInputProgram P2 Npos List.length_ofFn List.length_ofFn R2 legal2L legal2R
  let toOdd := degreeMarksInputProgram P1 Npos List.length_ofFn List.length_ofFn R1 legal1L legal1R
  have entry (a b : Fin m) : P1.field.complexEmbedding (P1.block a b) = (oddColumns b (oddRows a) : ℂ) := by
    show SymPlGH.Bridge.qbarComplexEmbedding (ι (lift (χ a b))) = _
    rw [lift_read _ (memχ a b), read]
  have leftQ (k : Fin P1.leftFields.length) : IsQuadraticMark (fun α : Additive G =>
      P1.field.complexEmbedding (P1.leftFields.get k (oddRows.symm α.toMul))) := by
    have e : (fun α : Additive G => P1.field.complexEmbedding (P1.leftFields.get k (oddRows.symm α.toMul))) =
        fun α => SymPlGH.Bridge.qbarComplexEmbedding (g k.val (oddRows.symm α.toMul)) := by
      funext α
      show SymPlGH.Bridge.qbarComplexEmbedding (ι (P1.leftFields.get k (oddRows.symm α.toMul))) = _
      rw [oddPartPresentation_leftFields_get]
      show SymPlGH.Bridge.qbarComplexEmbedding (ι (if (0 : Fin 2) = 0 then _ else _)) = _
      simp only [↓reduceIte]
      rw [lift_read _ (memg _ (lt_of_lt_of_eq k.isLt List.length_ofFn) _)]
    rw [e]; exact gq k.val
  have rightQ (k : Fin P1.rightFields.length) : IsQuadraticMark (fun β : Additive (G →* ℂˣ) =>
      P1.field.complexEmbedding (P1.rightFields.get k (oddColumns.symm β.toMul))) := by
    have e : (fun β : Additive (G →* ℂˣ) =>
        P1.field.complexEmbedding (P1.rightFields.get k (oddColumns.symm β.toMul))) =
        fun β => SymPlGH.Bridge.qbarComplexEmbedding (g' k.val (oddColumns.symm β.toMul)) := by
      funext β
      show SymPlGH.Bridge.qbarComplexEmbedding (ι (P1.rightFields.get k (oddColumns.symm β.toMul))) = _
      rw [oddPartPresentation_rightFields_get]
      show SymPlGH.Bridge.qbarComplexEmbedding (ι (if (1 : Fin 2) = 0 then _ else _)) = _
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      rw [lift_read _ (memg' _ (lt_of_lt_of_eq k.isLt List.length_ofFn) _)]
    rw [e]; exact gq' k.val
  obtain ⟨gauss, gaussRun⟩ :=
    SymPlGH.TwoSorted.QuadraticTypeEvaluation.exists_residueProgram_of_quadraticType R1 oddRows oddColumns
      entry leftQ rightQ
  let cL : Fin C.data.period → C.field.K := fun j => lift (c j.val)
  let cR : Fin C.data.period → C.field.K := fun j => lift (c' j.val)
  let factor := C.data.degreeResidueFactorProgram 1 cL cR
  have hp : C.data.period = N := C.period_eq
  have hlt (d : ℕ) : d % C.data.period < N := lt_of_lt_of_eq (Nat.mod_lt _ C.data.period_pos) hp
  have tensorF (i j : Fin T.order) :
      C.data.core i j = A (row i).1 (column j).1 * Cf (row i).2 (column j).2 := by
    apply inj
    rw [map_mul]
    show C.field.intoQbar _ = ι (lift _) * ι (lift _)
    rw [lift_read _ (memχ _ _), lift_read _ (memCm _ _), C.core_read, tensor]
  have momL (d : ℕ) (hd : d < N) (i : Fin T.order) :
      classMoment C.data.leftClass C.data.leftPhase i d =
        lift (c d) * lift (g d (row i).1) * lift (f 0 d (row i).2) := by
    apply inj
    rw [map_mul, map_mul]
    show C.field.intoQbar _ = ι (lift _) * ι (lift _) * ι (lift _)
    rw [lift_read _ (memc d hd), lift_read _ (memg d hd _), lift_read _ (memf 0 d hd _),
      C.leftMoment_read]
    have h := left d (row i).1 (row i).2
    rwa [Prod.mk.eta, Equiv.symm_apply_apply] at h
  have momR (d : ℕ) (hd : d < N) (j : Fin T.order) :
      classMoment C.data.rightClass C.data.rightPhase j d =
        lift (c' d) * lift (g' d (column j).1) * lift (f 1 d (column j).2) := by
    apply inj
    rw [map_mul, map_mul]
    show C.field.intoQbar _ = ι (lift _) * ι (lift _) * ι (lift _)
    rw [lift_read _ (memc' d hd), lift_read _ (memg' d hd _), lift_read _ (memf 1 d hd _),
      C.rightMoment_read]
    have h := right d (column j).1 (column j).2
    rwa [Prod.mk.eta, Equiv.symm_apply_apply] at h
  have key (input : PlaneInput) :
      Mul.mul (α := C.field.K) (Mul.mul (α := C.field.K) (factor.run input) (gauss.run (toOdd.run input)))
          (residueValue R2 (toTwo.run input)) =
        bareValue (unmarkedPresentation C.field B) input := by
    have e1 : toOdd.run input = degreeMarksResidueInput P1 Npos List.length_ofFn List.length_ofFn R1
        legal1L legal1R input := degreeMarksInputProgram_run ..
    have e2 : toTwo.run input = degreeMarksResidueInput P2 Npos List.length_ofFn List.length_ofFn R2
        legal2L legal2R input := degreeMarksInputProgram_run ..
    have e3 : factor.run input = C.data.degreeResidueFactor 1 cL cR input :=
      TwinPhaseCompletionData.degreeResidueFactorProgram_run ..
    rw [gaussRun, e1, e2, e3]
    show _ = bareValue C.data.originalPresentation input
    rw [C.data.bareValue_eq_degreeCompletion, C.data.completedValue_eq_moments]
    show _ = input.val.weightedBaseValue (Classical.choose input.property) C.data.core
      (fun v i => classMoment C.data.leftClass C.data.leftPhase i (input.val.leftDegree v % C.data.period))
      (fun v j => classMoment C.data.rightClass C.data.rightPhase j (input.val.rightDegree v % C.data.period))
    rw [weightedBaseValue_tensor _ _ row column C.data.core A Cf tensorF _ _
      (fun v => lift (c (input.val.leftDegree v % C.data.period)))
      (fun v a => lift (g (input.val.leftDegree v % C.data.period) a))
      (fun v x => lift (f 0 (input.val.leftDegree v % C.data.period) x))
      (fun v => lift (c' (input.val.rightDegree v % C.data.period)))
      (fun v a => lift (g' (input.val.rightDegree v % C.data.period) a))
      (fun v x => lift (f 1 (input.val.rightDegree v % C.data.period) x))
      (fun v i => momL _ (hlt _) i) (fun v j => momR _ (hlt _) j)]
    unfold residueValue degreeMarksResidueInput
    rw [fieldedValue_eq_weightedBaseValue, fieldedValue_eq_weightedBaseValue]
    refine congrArg₂ (Mul.mul (α := C.field.K)) (congrArg₂ (Mul.mul (α := C.field.K)) ?_ ?_) ?_
    · unfold TwinPhaseCompletionData.degreeResidueFactor
      rw [one_pow, one_mul]
      rfl
    · show input.val.weightedBaseValue (Classical.choose input.property) A
          (fun v a => ([leftDegreeMark P1 Npos List.length_ofFn (input.val.leftDegree v)].map
            fun label => P1.leftFields.get label a).prod)
          (fun v a => ([rightDegreeMark P1 Npos List.length_ofFn (input.val.rightDegree v)].map
            fun label => P1.rightFields.get label a).prod) = _
      congr 1 <;> funext v a <;>
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      · refine (oddPartPresentation_leftFields_get C.field A gK _ a).trans ?_
        show lift (g (input.val.leftDegree v % N) a) = _
        rw [hp]
      · refine (oddPartPresentation_rightFields_get C.field A gK _ a).trans ?_
        show lift (g' (input.val.rightDegree v % N) a) = _
        rw [hp]
    · show input.val.weightedBaseValue (Classical.choose input.property) Cf
          (fun v x => ([leftDegreeMark P2 Npos List.length_ofFn (input.val.leftDegree v)].map
            fun label => P2.leftFields.get label x).prod)
          (fun v x => ([rightDegreeMark P2 Npos List.length_ofFn (input.val.rightDegree v)].map
            fun label => P2.rightFields.get label x).prod) = _
      congr 1 <;> funext v x <;>
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      · refine (twoPartPresentation_leftFields_get C.field Cf fK _ x).trans ?_
        show lift (f 0 (input.val.leftDegree v % N) x) = _
        rw [hp]
      · refine (twoPartPresentation_rightFields_get C.field Cf fK _ x).trans ?_
        show lift (f 1 (input.val.rightDegree v % N) x) = _
        rw [hp]
  let I := publicInputBits
  let V := ValueBits C.field
  let mult := bitizedFieldMultiplicationProgram C.field.toValueCodecPresentation
  let gaussOdd : Program PlaneInput C.field.K I V := gauss.comp toOdd
  let recover : Program (PlaneInput × C.field.K) C.field.K (prodBitEncoding I V) V :=
    mult.comp ((mult.comp ((factor.comp (projectFirst I V)).fanout
      (gaussOdd.comp (projectFirst I V)))).fanout (projectSecond I V))
  let reduction : ProgramRecovery I (residueInputBits R2) V V
      (bareValue (unmarkedPresentation C.field B)) (residueValue R2) :=
    { transformProgram := toTwo
      recoverProgram := recover
      correct := fun input => by
        change Mul.mul (α := C.field.K) (Mul.mul (α := C.field.K) (factor.run input)
          (gauss.run (toOdd.run input))) (residueValue R2 (toTwo.run input)) = _
        exact key input }
  refine ⟨reduction.toStructuredFiniteQuery 0, fun input => ⟨toTwo.run input, rfl, ?_⟩⟩
  have e : toTwo.run input = degreeMarksResidueInput P2 Npos List.length_ofFn List.length_ofFn R2
      legal2L legal2R input := degreeMarksInputProgram_run ..
  rw [e]
  rfl

end TwinnedHadamardBlock

end SymPlGH.Paper
