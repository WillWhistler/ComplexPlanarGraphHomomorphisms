module

public import SymPlGH.Problem.Paid.PaidCompensatedClassComponentRank
public import SymPlGH.Problem.QuotientSupportRank

/-!
# Full quotient rank from a placed normalized Gram

The modulus-square label descends to the actual proportional-row
quotient because row normalization removes the positive scale and
the modulus removes the phase. Its public nonnegative class supplies
the support split. The paid component-rank theorem then applies to
each component.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement (PublicFiniteQuery publicInputBits notTuringHard_of_publicFiniteQuery
  publicToOneLabelMixedFiniteQuery realNonnegative_publicClass_of_notHard)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open PlanarHom.Boolean
open SymPlGH.Reduction.Exact
open scoped Classical Matrix

/-- The component charts of a normalized row Gram. Coordinates are
on the proportional-row classes; the gauge is on the original rows. -/
structure NormalizedGramComponentChart {X J : Type} [Fintype J]
    (A : Matrix X J ℂ) where
  count : ℕ
  part : ProportionalRowClass A → Fin count
  onto : Function.Surjective part
  phase : X → ℂ
  phaseNorm : ∀ x, ‖phase x‖ = 1
  support : ∀ x y, unitNormalizedRowGram A x y ≠ 0 ↔
    part (proportionalRowClassOf A x) = part (proportionalRowClassOf A y)
  phased : ∀ x y, unitNormalizedRowGram A x y =
    phase x * (‖unitNormalizedRowGram A x y‖ : ℂ) * star (phase y)
  dimension : Fin count → ℕ
  coordinates : ∀ s, Cube (dimension s) ≃ {i // part i = s}
  parameter : ∀ s, Fin (dimension s) → ℝ
  parameterStrict : ∀ s j, 0 < parameter s j ∧ parameter s j < 1
  quotientNorm : ∀ s x y,
    ‖representativeRowGram A (coordinates s x).val (coordinates s y).val‖ =
      tensor (parameter s) x y

namespace NormalizedGramComponentChart

variable {X J : Type} [Fintype J] {A : Matrix X J ℂ}

/-- The support-component map on physical rows. -/
def component (C : NormalizedGramComponentChart A) (x : X) : Fin C.count :=
  C.part (proportionalRowClassOf A x)

/-- The component map of a normalized Gram chart is surjective. -/
theorem component_surjective (C : NormalizedGramComponentChart A) :
    Function.Surjective C.component :=
  C.onto.comp (fun q => ⟨Quotient.out q, proportionalRowClassOf_out A q⟩)

end NormalizedGramComponentChart

/-- The placed normalized Gram gives full quotient rank, its exact
support components and a compatible phase on every physical row. -/
theorem structure_of_paidNormalizedGram
    {q b u dt hostColours : ℕ} {J : Type} [Fintype J]
    (host : SymPlGH.GHStatement.Presentation hostColours) (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (gram modulus : Fin b) (tag : Fin dt)
    (gramPlaced : B gram tag tag) (modulusPlaced : B modulus tag tag)
    (A : Matrix (D tag) J ℂ) (live : ∀ i, ∃ j, A i j ≠ 0)
    (gramRead : ∀ i j : D tag, F.complexEmbedding (M gram i.val j.val) =
      unitNormalizedRowGram A i j)
    (square : ∀ i j, F.complexEmbedding (M modulus i j) =
      ((‖F.complexEmbedding (M gram i j)‖ ^ 2 : ℝ) : ℂ))
    (width : ℕ) (positive : 0 < width)
    (fibres : ∀ c : ProportionalRowClass A,
      Fintype.card {x : D tag // proportionalRowClassOf A x = c} = width)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      publicInputBits.toFinEncoding (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    A.rank = Fintype.card (ProportionalRowClass A) ∧
      Nonempty (NormalizedGramComponentChart A) := by
  let C := ProportionalRowClass A
  let S := proportionalRowsSetoid A
  let N := representativeRowGram A
  let e := (Fintype.equivFin C).symm
  let Y : Fin 1 → Matrix C C F.K := fun _ i j =>
    M modulus (Quotient.out i).val (Quotient.out j).val
  have normRead (i j : D tag) : F.complexEmbedding (M modulus i.val j.val) =
      ((‖N (proportionalRowClassOf A i) (proportionalRowClassOf A j)‖ ^ 2 : ℝ) : ℂ) := by
    rw [square, gramRead, unitNormalizedRowGram_norm_eq_classNorm A live]
  have yRead (i j : C) :
      F.complexEmbedding (Y 0 i j) = ((‖N i j‖ ^ 2 : ℝ) : ℂ) := by
    change F.complexEmbedding (M modulus (Quotient.out i).val (Quotient.out j).val) = _
    rw [normRead, proportionalRowClassOf_out, proportionalRowClassOf_out]
  have tableReads (l : Fin 1) (i j : D tag) :
      M modulus i.val j.val = Y l (proportionalRowClassOf A i) (proportionalRowClassOf A j) := by
    have eq : l = 0 := Subsingleton.elim _ _
    subst l
    apply F.complexEmbedding.injective
    rw [normRead, yRead]
  have isHermitian : N.IsHermitian :=
    (unitNormalizedRowGram_hermitian A).submatrix Quotient.out
  let V : SymPlGH.GHStatement.Presentation (Fintype.card C) :=
    { field := F
      interaction := {
        table i j := Y 0 (e i) (e j)
        symmetric i j := by
          apply F.complexEmbedding.injective
          rw [yRead, yRead, ← isHermitian.apply (e i) (e j), norm_star] } }
  let Q : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) ℝ :=
    fun i j => ‖N (e i) (e j)‖ ^ 2
  have vRead (i j : Fin (Fintype.card C)) :
      V.field.complexEmbedding (V.interaction.table i j) = (Q i j : ℂ) :=
    yRead (e i) (e j)
  let desc := constantDomainClassPaletteStructuredFiniteQuery F.planarHomBasis
    M U D B T (fun _ : Fin 1 => modulus) tag (fun _ => modulusPlaced)
    (proportionalRowClassOf A) width positive
    (fun c => (Nat.card_eq_fintype_card).trans (fibres c)) Y tableReads
  let rename := PlanarHom.ActualTwins.reindexStructuredFiniteQuery F.planarHomBasis
    (Y 0) (fun _ => 1) e
  have query : PublicFiniteQuery V host :=
    available.comp (desc.comp (rename.comp (publicToOneLabelMixedFiniteQuery V)))
  have VnotHard := notTuringHard_of_publicFiniteQuery V host query notHard
  have classifies := realNonnegative_publicClass_of_notHard V (fun i j => ⟨Q i j, vRead i j⟩)
    (fun i j => by rw [vRead, Complex.ofReal_re]; exact sq_nonneg _) VnotHard
  have eq : (fun i j => (V.field.complexEmbedding (V.interaction.table i j)).re) = Q := by
    funext i j
    rw [vRead, Complex.ofReal_re]
  rw [eq] at classifies
  have diag (i : Fin (Fintype.card C)) : Q i i = 1 := by
    simp [Q, N, representativeRowGram_diagonal A live]
  obtain ⟨m, parts, onto, partition⟩ :=
    UniformPositiveTensorClass.exists_supportBlock Q 1 zero_lt_one
      (nonnegativeClass_uniformPositiveTensor_of_constantDiagonal Q 1 zero_lt_one diag classifies)
  let part : C → Fin m := parts ∘ e.symm
  have posRead (i j : C) : Q (e.symm i) (e.symm j) = ‖N i j‖ ^ 2 := by
    change ‖N (e (e.symm i)) (e (e.symm j))‖ ^ 2 = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have Ysupport (i j : C) : Y 0 i j ≠ 0 ↔ part i = part j := by
    change Y 0 i j ≠ 0 ↔ parts (e.symm i) = parts (e.symm j)
    rw [← partition (e.symm i) (e.symm j), posRead, ← map_ne_zero_iff F.complexEmbedding F.complexEmbedding.injective,
      yRead, Complex.ofReal_ne_zero]
    exact ⟨fun h => (sq_nonneg _).lt_of_ne h.symm, ne_of_gt⟩
  have nz (i j : C) (h : part i ≠ part j) : N i j = 0 := by
    by_contra hn
    apply h
    apply (Ysupport i j).mp
    intro zero
    have h := yRead i j
    rw [zero, map_zero] at h
    exact (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))) h.symm
  have localStructure (selected : Fin m) :=
    representativeGramComponent_structure_of_paidNormalizedGram host F M U D B T
    gram modulus tag gramPlaced square S width positive fibres (proportionalRowPhase A)
    (fun i => proportionalRowPhase_unit A i live) N
    (fun i j => (gramRead i j).trans (unitNormalizedRowGram_classPhase A live i j))
    (representativeRowGram_diagonal A live) isHermitian
    (fun _ _ => representativeRowGram_norm_lt_one_of_ne A live)
    Y (fun _ : Fin 1 => modulus) (fun _ => modulusPlaced) tableReads 0 rfl part selected nz
    (fun l i j h => by
      have eq : l = 0 := Subsingleton.elim _ _
      subst l
      by_contra different
      exact h ((Ysupport i j).mp different))
    Ysupport available notHard

  refine ⟨rank_eq_proportionalRowClass_card_of_componentInjectivity A live part nz
    (fun selected => (localStructure selected).1), ?_⟩
  have partOnto : Function.Surjective part := onto.comp e.symm.surjective
  have shape (selected : Fin m) :=
    (localStructure selected).2 (by
      obtain ⟨i,hi⟩ := partOnto selected
      exact ⟨⟨i,hi⟩⟩)
  choose dim chart rho gauge rhoBounds gaugeUnit cubeRead using shape
  let classGauge (i : C) :=
    gauge (part i) ((chart (part i)).symm ⟨i,rfl⟩)
  have atComponent (s : Fin m) (i : {i : C // part i = s}) :
      classGauge i.val = gauge s ((chart s).symm i) := by
    obtain ⟨i,eq⟩ := i
    subst s
    rfl
  let cls := proportionalRowClassOf A
  let component := part ∘ cls
  let phase (x : D tag) := proportionalRowPhase A x * classGauge (cls x)
  have classUnit (i : C) : ‖classGauge i‖ = 1 := gaugeUnit _ _
  have phaseUnit (x : D tag) : ‖phase x‖ = 1 := by
    unfold phase
    rw [norm_mul,proportionalRowPhase_unit A x live,classUnit,one_mul]
  have readInside (x y : D tag) (same : component x = component y) :
      ∃ a : ℝ, 0 < a ∧ unitNormalizedRowGram A x y = phase x * (a : ℂ) * star (phase y) := by
    let s := component x
    let p : {i : C // part i = s} := ⟨cls x,rfl⟩
    let q : {i : C // part i = s} := ⟨cls y,same.symm⟩
    let p' := (chart s).symm p
    let q' := (chart s).symm q
    refine ⟨tensor (rho s) p' q', tensor_pos (fun i => (rhoBounds s i).1) p' q', ?_⟩
    have h := cubeRead s p' q'
    simp only [p',q',Equiv.apply_symm_apply] at h
    change N (cls x) (cls y) = gauge s p' * (tensor (rho s) p' q' : ℂ) * star (gauge s q') at h
    have gx : classGauge (cls x) = gauge s p' := atComponent s p
    have gy : classGauge (cls y) = gauge s q' := atComponent s q
    rw [unitNormalizedRowGram_classPhase A live x y]
    change proportionalRowPhase A x * star (proportionalRowPhase A y) * N (cls x) (cls y) = _
    rw [h]
    simp only [phase,gx,gy,star_mul]
    ring
  have readOutside (x y : D tag) (different : component x ≠ component y) :
      unitNormalizedRowGram A x y = 0 := by
    rw [unitNormalizedRowGram_classPhase A live]
    change _ * N (cls x) (cls y) = 0
    rw [nz (cls x) (cls y) different,mul_zero]
  refine ⟨{
    count := m
    part := part
    onto := partOnto
    phase := phase
    phaseNorm := phaseUnit
    support := ?_
    phased := ?_
    dimension := dim
    coordinates := chart
    parameter := rho
    parameterStrict := rhoBounds
    quotientNorm := ?_ }⟩
  · intro x y
    constructor
    · intro liveEntry
      by_contra different
      exact liveEntry (readOutside x y different)
    · intro same
      obtain ⟨a,positive,read⟩ := readInside x y same
      have size : ‖unitNormalizedRowGram A x y‖ = a := by
        rw [read,norm_mul,norm_mul,norm_star,phaseUnit,phaseUnit,one_mul,mul_one,
          Complex.norm_of_nonneg positive.le]
      exact norm_ne_zero_iff.mp (size.trans_ne positive.ne')
  · intro x y
    by_cases same : component x = component y
    · obtain ⟨a,positive,read⟩ := readInside x y same
      have size : ‖unitNormalizedRowGram A x y‖ = a := by
        rw [read,norm_mul,norm_mul,norm_star,phaseUnit,phaseUnit,one_mul,mul_one,
          Complex.norm_of_nonneg positive.le]
      rw [size]
      exact read
    · rw [readOutside x y same,norm_zero,Complex.ofReal_zero,mul_zero,zero_mul]
  · intro c x y
    change ‖N (chart c x).val (chart c y).val‖ = tensor (rho c) x y
    rw [cubeRead, norm_mul, norm_mul, norm_star, gaugeUnit, gaugeUnit, one_mul, mul_one,
      Complex.norm_of_nonneg (tensor_nonneg (fun i => (rhoBounds c i).1.le) _ _)]

end SymPlGH.TwoSorted
