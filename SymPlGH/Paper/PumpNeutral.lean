module

public import SymPlGH.FiniteType.ReturnProof

@[expose] public section

attribute [local simp] Function.swap

/-!
# A pump at neutral terminals

If every one-terminal value of the twinned Hadamard matrix at a
neutral terminal is torsion and the matrix has infinite type, then it has a pump; and it has one
that is a nonzero multiple of `F Fᵀ` for a two-terminal value `F` which is a complex multiple of
a matrix with nonnegative entries, or a nonzero multiple of `F ∘ F̄` for a two-terminal value `F`.

A terminal is neutral when its degree is a multiple of the full period. The test at neutral
terminals gives the test at every terminal: the value `u` of a gadget with one terminal of degree
`d`, joined to itself `p` times at the terminal, has the value `u ^ p` at a terminal of degree
`p d` (`typed_oneMark_mul`), and a quotient whose `p`-th power is a root of unity is a root of
unity.

* `ordinaryNeutralUnaries`, `sortedNeutralUnaries`: the one-terminal values at a terminal of
  degree a multiple of `p`, on the chosen shore;
* `EdgeProblem.NeutralUnaryTest`: every one-terminal value at a neutral terminal has torsion
  ratios;
* `EdgeProblem.unaryTest_of_neutralUnaryTest`: the test at neutral terminals gives the test at
  every terminal;
* `EdgeProblem.pump_of_neutralUnaryTest`: the pump, of one of the two forms.
-/

noncomputable section

namespace SymPlGH.Paper.PumpNeutral

open PlanarHom PlanarHom.MultiGraph SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped Classical BigOperators Matrix ComplexConjugate

/-- The degree of a vertex of a graph whose edges are those of two graphs, each mapped into it
by a vertex map that hits the vertex exactly at one given vertex. -/
theorem degree_sum_of_maps {V₁ V₂ U E F : Type} [Fintype E] [Fintype F]
    (G : MultiGraph V₁ E) (H : MultiGraph V₂ F) (J : MultiGraph U (E ⊕ F))
    (φ : V₁ → U) (ψ : V₂ → U)
    (hs : ∀ e, J.src (.inl e) = φ (G.src e)) (hd : ∀ e, J.dst (.inl e) = φ (G.dst e))
    (hs' : ∀ f, J.src (.inr f) = ψ (H.src f)) (hd' : ∀ f, J.dst (.inr f) = ψ (H.dst f))
    (w : U) (v₁ : V₁) (v₂ : V₂) (hφ : ∀ u, φ u = w ↔ u = v₁) (hψ : ∀ u, ψ u = w ↔ u = v₂) :
    J.degree w = G.degree v₁ + H.degree v₂ := by
  rw [degree_eq_sum, degree_eq_sum, degree_eq_sum, Fintype.sum_sum_type]
  simp only [hs, hd, hs', hd', hφ, hψ]

section Typed

variable {D K S : Type} [Fintype D] [Field K]

/-- **Two gadgets joined at their one terminal.** For two typed graph values with one terminal of
the sort `σ`, there is a typed graph value with one terminal of the sort `σ` whose value is the
product and whose terminal has the sum of the two degrees. -/
theorem typed_oneMark_mul (A : Matrix D D K) (tag : D → S) (σ : S)
    {V W E F : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    (G : MultiGraph (Fin 1 ⊕ V) E) (H : MultiGraph (Fin 1 ⊕ W) F)
    (hG : Nonempty (OrderedBoundaryDrawing G)) (hH : Nonempty (OrderedBoundaryDrawing H))
    (sG : V → S) (sH : W → S) :
    ∃ (U X : Type) (_ : Fintype U) (_ : Fintype X) (J : MultiGraph (Fin 1 ⊕ U) X),
      Nonempty (OrderedBoundaryDrawing J) ∧
      J.degree (.inl 0) = G.degree (.inl 0) + H.degree (.inl 0) ∧
      ∃ sJ : U → S, ∀ y : Fin 1 → D,
        typedBoundaryGraphValue J (fun _ => A) tag (Sum.elim (fun _ => σ) sJ) y =
          typedBoundaryGraphValue G (fun _ => A) tag (Sum.elim (fun _ => σ) sG) y *
            typedBoundaryGraphValue H (fun _ => A) tag (Sum.elim (fun _ => σ) sH) y := by
  obtain ⟨DG⟩ := hG
  obtain ⟨DH⟩ := hH
  let Ls := Sum.elim (fun _ : Fin (1 + 0) => σ) sG ∘ splitBoundaryVertexEquiv
  let Rs := Sum.elim (fun _ : Fin (1 + 0) => σ) sH ∘ splitBoundaryVertexEquiv
  let S₀ := boundarySeamGraph (splitBoundaryGraph (a := 1) (b := 0) G)
    (splitBoundaryGraph (a := 1) (b := 0) H)
  have D₀ : OrderedBoundaryDrawing S₀ := SplitBoundaryDrawing.joinOrderedSeam (b := 0) DG DH
  let J := copyGatherGraph (a := 0) (b := 1) S₀
  have DJ : OrderedBoundaryDrawing J :=
    OrderedBoundaryDrawing.gatherCopyTail (a := 0) (b := 1) (G := S₀) D₀
  have fin1 : ∀ i j : Fin (0 + 1), i = j := fun i j =>
    Fin.ext (by have := i.isLt; have := j.isLt; omega)
  have hsort : boundarySeamSort Ls Rs =
      Sum.elim (fun _ => σ) (fun v => boundarySeamSort Ls Rs (.inr v)) := by
    funext u
    rcases u with i | v
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [boundarySeamSort, Ls, Fin.addCases_left, Function.comp_apply]
        rw [splitBoundaryVertexEquiv_kept]
        rfl
      · simp only [boundarySeamSort, Rs, Fin.addCases_right, Function.comp_apply]
        rw [splitBoundaryVertexEquiv_kept]
        rfl
    · rfl
  -- the value of the joined graph at two terminals
  have value₀ (x : Fin 1 → D) (y : Fin 1 → D) :
      typedBoundaryGraphValue S₀ (fun _ => A) tag
        (Sum.elim (fun _ => σ) (fun v => boundarySeamSort Ls Rs (.inr v)))
        (Fin.append x (y ∘ Fin.rev)) =
      typedBoundaryGraphValue G (fun _ => A) tag (Sum.elim (fun _ => σ) sG) x *
        typedBoundaryGraphValue H (fun _ => A) tag (Sum.elim (fun _ => σ) sH) y := by
    have read := typedBoundaryGraphValue_boundarySeam_all Ls Rs
      (splitBoundaryGraph (a := 1) (b := 0) G) (splitBoundaryGraph (a := 1) (b := 0) H)
      (fun _ => A) (fun _ => A) tag (fun j => Fin.elim0 j) x y
    rw [hsort] at read
    have labels : (Sum.elim (fun _ : E => A) (fun _ : F => A)) = fun _ => A :=
      funext fun e => by rcases e with e | e <;> rfl
    rw [labels] at read
    rw [read, Fintype.sum_unique, splitTypedSeamValue_splitBoundaryGraph,
      splitTypedSeamValue_splitBoundaryGraph]
    congr 1 <;> congr 1 <;> funext i <;> rw [Fin.append_right_nil _ _ rfl] <;> rfl
  -- the gathering of the two terminals
  let π : Fin (0 + (1 + 1)) → Fin (0 + 1) := Fin.addCases (Fin.castAdd 1) (fun _ => Fin.last 0)
  have hmap (v : Fin (0 + (1 + 1)) ⊕ (Fin 0 ⊕ (V ⊕ W))) : copyGatherVertex v = Sum.map π id v := by
    rcases v with i | v
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact j.elim0
      · simp only [copyGatherVertex_merged, Sum.map_inl, π, Fin.addCases_right]
    · rfl
  have hπ : Function.Surjective π := fun k => ⟨Fin.natAdd 0 0, fin1 _ _⟩
  refine ⟨Fin 0 ⊕ (V ⊕ W), E ⊕ F, inferInstance, inferInstance, J, ⟨DJ⟩, ?_,
    fun v => boundarySeamSort Ls Rs (.inr v), fun y => ?_⟩
  · -- the degree of the gathered terminal
    refine degree_sum_of_maps G H J
      (fun u => Sum.map π id (seamLeft (c := 1) ((splitBoundaryVertexEquiv (a := 1) (b := 0)).symm u)))
      (fun u => Sum.map π id (seamRight (a := 1) ((splitBoundaryVertexEquiv (a := 1) (b := 0)).symm u)))
      (fun e => hmap _) (fun e => hmap _) (fun e => hmap _) (fun e => hmap _) _ _ _ ?_ ?_
    · rintro (i | v)
      · have e : i = 0 := Subsingleton.elim _ _
        subst e
        simp only [iff_true]
        exact congrArg Sum.inl (fin1 _ _)
      · simp [splitBoundaryVertexEquiv, seamLeft]
    · rintro (i | v)
      · have e : i = 0 := Subsingleton.elim _ _
        subst e
        simp only [iff_true]
        exact congrArg Sum.inl (fin1 _ _)
      · simp [splitBoundaryVertexEquiv, seamRight]
  · have port := typedBoundaryGraphValue_portMap S₀ J π hπ (fun e => hmap _) (fun e => hmap _)
      (fun _ => A) tag (fun _ => σ) (fun v => boundarySeamSort Ls Rs (.inr v)) y
    rw [port]
    have split : y ∘ π = Fin.append y (y ∘ Fin.rev) := by
      funext i
      refine Fin.addCases (fun j => j.elim0) (fun j => ?_) i
      simp only [Function.comp_apply, π, Fin.addCases_right]
      generalize (Fin.natAdd 0 j : Fin (1 + 1)) = k
      refine Fin.addCases (m := 1) (n := 1) (fun a => ?_) (fun b => ?_) k
      · rw [Fin.append_left]
        exact congrArg y (fin1 _ _)
      · rw [Fin.append_right]
        exact congrArg y (fin1 _ _)
    have sorts : (Sum.elim (fun i => (fun _ : Fin (0 + 1) => σ) (π i))
        (fun v => boundarySeamSort Ls Rs (.inr v))) =
        Sum.elim (fun _ => σ) (fun v => boundarySeamSort Ls Rs (.inr v)) := rfl
    rw [sorts, split, value₀]

/-- Typed graph values with one terminal of the sort `σ` and of degree `d`. -/
def TypedOneMark (A : Matrix D D K) (tag : D → S) (σ : S) (d : ℕ) : Set ((Fin 1 → D) → K) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 1 ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ G.degree (.inl 0) = d ∧
      ∃ s : V → S, f = typedBoundaryGraphValue G (fun _ => A) tag (Sum.elim (fun _ => σ) s)}

theorem typedOneMark_mul {A : Matrix D D K} {tag : D → S} {σ : S} {d₁ d₂ : ℕ}
    {f g : (Fin 1 → D) → K} (hf : f ∈ TypedOneMark A tag σ d₁) (hg : g ∈ TypedOneMark A tag σ d₂) :
    (fun y => f y * g y) ∈ TypedOneMark A tag σ (d₁ + d₂) := by
  obtain ⟨V, E, _, _, G, hG, dG, sG, rfl⟩ := hf
  obtain ⟨W, F, _, _, H, hH, dH, sH, rfl⟩ := hg
  obtain ⟨U, X, _, _, J, hJ, dJ, sJ, val⟩ := typed_oneMark_mul A tag σ G H hG hH sG sH
  exact ⟨U, X, inferInstance, inferInstance, J, hJ, by rw [dJ, dG, dH], sJ,
    funext fun y => (val y).symm⟩

theorem typedOneMark_pow {A : Matrix D D K} {tag : D → S} {σ : S} {d : ℕ}
    {f : (Fin 1 → D) → K} (hf : f ∈ TypedOneMark A tag σ d) :
    ∀ k : ℕ, (fun y => f y ^ (k + 1)) ∈ TypedOneMark A tag σ ((k + 1) * d)
  | 0 => by simpa using hf
  | k + 1 => by
    have := typedOneMark_mul (typedOneMark_pow hf k) hf
    have e : (k + 1) * d + d = (k + 1 + 1) * d := by ring
    rw [e] at this
    simpa only [← pow_succ] using this

end Typed

/-- A quotient whose positive power is a root of unity is a root of unity. -/
theorem hasTorsionRatios_of_pow {I K : Type} [Field K] {f : I → K} {p : ℕ} (hp : 0 < p)
    (h : HasTorsionRatios (fun i => f i ^ p)) : HasTorsionRatios f := by
  intro i j hi hj
  have := h i j (pow_ne_zero p hi) (pow_ne_zero p hj)
  rw [← div_pow] at this
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_iff_pow_eq_one).mp this
  exact (isOfFinOrder_iff_pow_eq_one).mpr ⟨p * n, Nat.mul_pos hp hn, by rw [pow_mul, hpow]⟩

section Ordinary

variable {C K : Type} [Fintype C] [Field K]

theorem typed_unit_eq {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
    (G : MultiGraph (I ⊕ V) E) (A : E → Matrix C C K) (sort : I ⊕ V → Unit) (pins : I → C) :
    typedBoundaryGraphValue G A (fun _ => ()) sort pins =
      boundaryGraphValue G A (fun _ => 1) pins := by
  rw [typedBoundaryGraphValue_eq_pinned G A (fun _ => ()) sort pins (fun _ => rfl)]
  simp only [ite_true, boundaryGraphValue]

theorem degTensors_iff_typedOneMark (M : Matrix C C K) (d : ℕ) (f : (Fin 1 → C) → K) :
    f ∈ degTensors M 1 (fun _ => d) ↔ f ∈ TypedOneMark M (fun _ : C => ()) () d := by
  constructor
  · rintro ⟨V, E, _, _, G, hG, hdeg, rfl⟩
    exact ⟨V, E, inferInstance, inferInstance, G, hG, hdeg 0, fun _ => (),
      funext fun y => (typed_unit_eq G _ _ y).symm⟩
  · rintro ⟨V, E, _, _, G, hG, hdeg, s, rfl⟩
    refine ⟨V, E, inferInstance, inferInstance, G, hG, fun i => ?_,
      funext fun y => typed_unit_eq G _ _ y⟩
    rw [Subsingleton.elim i 0, hdeg]

/-- The ordinary one-terminal values at a terminal of degree a multiple of `p`. -/
def ordinaryNeutralUnaries (M : Matrix C C K) (p : ℕ) : Set ((Fin 1 → C) → K) :=
  {f | ∃ d, p ∣ d ∧ f ∈ degTensors M 1 (fun _ => d)}

/-- The test at neutral terminals gives the test at every terminal, ordinary mode. -/
theorem ordinary_unaryTest_of_neutral (M : Matrix C C K) {p : ℕ} (hp : 0 < p)
    (neutral : ∀ f ∈ ordinaryNeutralUnaries M p, HasTorsionRatios f) :
    ∀ f ∈ ordinaryMarkedTensors M 1, HasTorsionRatios f := by
  intro f hf
  obtain ⟨d, hd⟩ := degTensors_of_mem hf
  have hd' : f ∈ degTensors M 1 (fun _ => d 0) := by
    convert hd using 2
    funext i
    rw [Subsingleton.elim i 0]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have pw := typedOneMark_pow ((degTensors_iff_typedOneMark M _ f).mp hd') k
  refine hasTorsionRatios_of_pow hp (neutral _ ⟨(k + 1) * d 0, dvd_mul_right _ _, ?_⟩)
  exact (degTensors_iff_typedOneMark M _ _).mpr pw

end Ordinary

section Sorted

variable {L R K : Type} [Fintype L] [Fintype R] [Field K]

/-- The sorted one-terminal values at a terminal of the row shore of degree a multiple of `p`. -/
def sortedNeutralUnaries (B : Matrix L R K) (p : ℕ) : Set ((Fin 1 → L ⊕ R) → K) :=
  {f | ∃ d, p ∣ d ∧ f ∈ TypedOneMark (doubleTable B) shoreOf (0 : Fin 2) d}

/-- The test at neutral terminals gives the test at every terminal, sorted mode. -/
theorem sorted_unaryTest_of_neutral (B : Matrix L R K) {p : ℕ} (hp : 0 < p)
    (neutral : ∀ f ∈ sortedNeutralUnaries B p, HasTorsionRatios f) :
    ∀ f ∈ sortedMarkedTensors B (fun _ : Fin 1 => (0 : Fin 2)), HasTorsionRatios f := by
  rintro f ⟨V, E, _, _, G, hG, sort, rfl⟩
  have hf : typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf
      (Sum.elim (fun _ => (0 : Fin 2)) sort) ∈
      TypedOneMark (doubleTable B) shoreOf (0 : Fin 2) (G.degree (.inl 0)) :=
    ⟨V, E, inferInstance, inferInstance, G, hG, rfl, sort, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  exact hasTorsionRatios_of_pow hp
    (neutral _ ⟨_, dvd_mul_right _ _, typedOneMark_pow hf k⟩)

end Sorted

/-- **The test at neutral terminals** (the hypothesis of Theorem 26.7): every one-terminal value
on the chosen shore at a terminal whose degree is a multiple of the full period has torsion
ratios. -/
def _root_.SymPlGH.Assembly.EdgeProblem.NeutralUnaryTest :
    (S : EdgeProblem) → S.IsSheet → Prop
  | .ordinary P, h => ∀ f ∈ ordinaryNeutralUnaries (Matrix.of P.interaction.table)
      ((EdgeProblem.ordinary P).sheetPeriod h), HasTorsionRatios f
  | .sorted F B, h => ∀ f ∈ sortedNeutralUnaries (Matrix.of B)
      ((EdgeProblem.sorted F B).sheetPeriod h), HasTorsionRatios f

/-- The test at neutral terminals gives the test at every terminal. -/
theorem _root_.SymPlGH.Assembly.EdgeProblem.unaryTest_of_neutralUnaryTest (S : EdgeProblem)
    (h : S.IsSheet) (neutral : S.NeutralUnaryTest h) : S.UnaryTest := by
  have hp := S.sheetPeriod_pos h
  cases S with
  | ordinary P => exact ordinary_unaryTest_of_neutral _ hp neutral
  | sorted F B => exact sorted_unaryTest_of_neutral _ hp neutral


section Form

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]

theorem isPump_ne_zero {N : Matrix C C ℝ} (hN : IsPump N) : N ≠ 0 := by
  rintro rfl
  obtain ⟨-, hpsd, i, -, hi, -, -⟩ := hN
  have := (hpsd.isHermitian.eigenvalues_eq_zero_iff).mpr rfl
  rw [this] at hi
  exact lt_irrefl _ hi

/-- **A pump in the printed form** among the tables `Ex`: a pump `P` that is a nonzero complex
multiple of a table of `Ex`, and which is a nonzero multiple of `F Fᵀ` for a table `F` of `Ex`
that is a complex multiple of a matrix with nonnegative entries, or a nonzero multiple of
`F ∘ F̄` for a table `F` of `Ex`. -/
def PrintedPump (ι : K →+* ℂ) (Ex : Set (Matrix C C K)) : Prop :=
  ∃ P : Matrix C C ℝ, IsPump P ∧
    (∃ t ∈ Ex, ∃ c : ℂ, c ≠ 0 ∧ P.map Complex.ofReal = c • t.map ι) ∧
    ((∃ t ∈ Ex, (∃ (c : ℂ) (N : Matrix C C ℝ), (∀ x y, 0 ≤ N x y) ∧
        t.map ι = c • N.map Complex.ofReal) ∧
      ∃ k : ℂ, k ≠ 0 ∧ P.map Complex.ofReal = k • (t.map ι * (t.map ι)ᵀ)) ∨
    (∃ t ∈ Ex, ∃ k : ℂ, k ≠ 0 ∧
      P.map Complex.ofReal = k • Matrix.of fun x y => ι (t x y) * conj (ι (t x y))))

/-- An actual return is a pump in the printed form. -/
theorem printedPump_of_actualReturn {ι : K →+* ℂ} {Ex : Set (Matrix C C K)}
    (hR : ActualReturn ι Ex) : PrintedPump ι Ex := by
  obtain ⟨P, hP, ⟨t, ht, c, hc⟩, source⟩ := hR
  have live : ∀ {Q : Matrix C C ℂ} {c : ℂ} {u : Matrix C C K}, Q = c • u.map ι →
      Q ≠ 0 → c ≠ 0 := by
    rintro Q c u rfl hQ rfl
    exact hQ (by simp)
  have hP0 : P.map Complex.ofReal ≠ (0 : Matrix C C ℂ) := by
    intro zero
    apply isPump_ne_zero hP
    ext x y
    have := congrFun (congrFun zero x) y
    simpa using this
  refine ⟨P, hP, ⟨t, ht, c, live hc hP0, hc⟩, ?_⟩
  rcases source with ⟨R, hR0, ⟨u, hu, c', hc'⟩, hPR⟩ | ⟨D, ⟨u, hu, c', hc'⟩, hPD⟩
  · have hR : R.map Complex.ofReal ≠ (0 : Matrix C C ℂ) := by
      intro zero
      apply hP0
      have : R = 0 := by
        ext x y
        have := congrFun (congrFun zero x) y
        simpa using this
      rw [hPR, this]
      simp
    have c0 := live hc' hR
    refine Or.inl ⟨u, hu, ⟨c'⁻¹, R, hR0, ?_⟩, c' ^ 2, pow_ne_zero 2 c0, ?_⟩
    · rw [hc', smul_smul, inv_mul_cancel₀ c0, one_smul]
    · have e : P.map Complex.ofReal = R.map Complex.ofReal * (R.map Complex.ofReal)ᵀ := by
        rw [hPR]
        ext x y
        simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [e, hc', Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  · have hD : D ≠ 0 := by
      rintro rfl
      apply hP0
      rw [hPD]
      ext x y
      simp
    have c0 := live hc' hD
    refine Or.inr ⟨u, hu, (Complex.normSq c' : ℂ),
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr c0).ne', ?_⟩
    rw [hPD, hc']
    ext x y
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.normSq_mul, Complex.ofReal_mul, ← Complex.mul_conj]

end Form

/-- **A pump in the printed form for a sheet**: a pump in the printed form among the connected
two-terminal values at two distinct terminals of the chosen shore, both of degree exactly the
full period. -/
def _root_.SymPlGH.Assembly.EdgeProblem.PrintedNeutralPump :
    (S : EdgeProblem) → S.IsSheet → Prop
  | .ordinary P, h => PrintedPump P.field.complexEmbedding
      (ordinaryExactTables (Matrix.of P.interaction.table) ((EdgeProblem.ordinary P).sheetPeriod h))
  | .sorted F B, h => PrintedPump F.complexEmbedding
      (sortedExactTables (Matrix.of B) ((EdgeProblem.sorted F B).sheetPeriod h))

/-- **A pump at neutral terminals.** If every one-terminal value of a sheet at a neutral
terminal is torsion and the sheet has infinite type, then it has a pump; and it has one that is a
nonzero multiple of `F Fᵀ` for a two-terminal value `F` which is a complex multiple of a matrix
with nonnegative entries, or a nonzero multiple of `F ∘ F̄` for a two-terminal value `F`. -/
theorem _root_.SymPlGH.Assembly.EdgeProblem.pump_of_neutralUnaryTest (S : EdgeProblem)
    (h : S.IsSheet) (neutral : S.NeutralUnaryTest h) (infinite : ¬ S.FRT) :
    S.NeutralReturn h ∧ S.PrintedNeutralPump h := by
  have ret := S.neutralReturn_of_unaryTest h (S.unaryTest_of_neutralUnaryTest h neutral) infinite
  refine ⟨ret, ?_⟩
  cases S with
  | ordinary P => exact printedPump_of_actualReturn ret
  | sorted F B => exact printedPump_of_actualReturn ret

end SymPlGH.Paper.PumpNeutral
