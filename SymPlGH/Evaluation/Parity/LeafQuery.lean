module

public import SymPlGH.Evaluation.Parity.LeafValue
public import SymPlGH.Evaluation.Parity.EvenPad
public import SymPlGH.Problem.TwoSorted.TwoSortedPeriodicMacroLabels
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedPendantFiniteQuery

/-!
# The leaf rule as a costed reduction

See Lemma 16.7: a new right leaf at a left inner vertex raises its degree by one at cost `√q`, so for
any desired `W(2r)` at most `L-1` leaves bring the left degree to `r mod L`. The class-level block `Λ` with
the moments `W(s)`, `s < W`, as left fields (`classBlock`) is evaluated on inputs with at most one
mark per vertex by one query to the physical sorted edge `φ_x Λ(i(x), α)`: a vertex with the mark
`W(s)` (or with no mark, `s = 0`) receives `e ≡ s - deg (mod W)` right leaves, and the answer is
divided by the fixed local scalars.

* `classBlock`: the fielded class-level block.
* `leafRecovery`: the program recovery.
* `classBlock_fp_of_physical`: an evaluator of the physical sorted edge
  evaluates the class-level block on single-mark inputs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open SymPlGH.TwoSorted PlanarCounting.Statement
open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact SymPlGH.Bridge
open PlanarHom.Complexity (FP)
open scoped BigOperators Classical

variable {fld : ExactFieldPresentation} {q n W : ℕ} (cls : Fin q → Fin n) (φ : Fin q → fld.K)
  (Λ : Fin n → Fin n → fld.K)

/-- **The class-level fielded block** with the moments `W(s)`, `s < W`. -/
abbrev classBlock (W : ℕ) : SymPlGH.TwoSorted.Presentation n n where
  field := fld
  block := Λ
  leftFields := List.ofFn fun s : Fin W => fun i => classMoment cls φ i s
  rightFields := []

/-- The class block has `W` left fields. -/
theorem classBlock_leftLength : (classBlock cls φ Λ W).leftFields.length = W := List.length_ofFn

/-- The left field `s` of the class block at `i` is the class moment `classMoment cls φ i s`. -/
theorem classBlock_get (s : Fin (classBlock cls φ Λ W).leftFields.length) (i : Fin n) :
    (classBlock cls φ Λ W).leftFields.get s i = classMoment cls φ i s.val := by
  exact congrFun (List.get_ofFn (fun s : Fin W => fun i => classMoment cls φ i s) s) i

/-- The padded class-level block. -/
abbrev paddedBlock (W : ℕ) := padPresentation (classBlock cls φ Λ W)

/-- The labels of the leaf query. -/
abbrev slots (W : ℕ) := periodicSlotPresentation (paddedBlock cls φ Λ W) W 1

/-- The target residue of a left slot: its mark, or zero at the unit mark. -/
def slotResidue (i : Fin (slots cls φ Λ W).leftFields.length) : ℕ :=
  let m := ((periodicLeftSlotNumber W 1 (paddedBlock cls φ Λ W)).symm i).2
  if m.val < W then m.val else 0

/-- The number of leaves of a left slot. -/
def slotLeaves (i : Fin (slots cls φ Λ W).leftFields.length) : ℕ :=
  let k := ((periodicLeftSlotNumber W 1 (paddedBlock cls φ Λ W)).symm i).1
  (slotResidue cls φ Λ i + W - k.val) % W

/-- The number of slot leaves is at most `W`. -/
theorem slotLeaves_le (hW : 0 < W) (i : Fin (slots cls φ Λ W).leftFields.length) :
    slotLeaves cls φ Λ i ≤ W := (Nat.mod_lt _ hW).le

variable (ρ t : fld.K)

/-- The local scalar of a left slot: `ρ^e n^(W-e)`, times the class size
at the unit mark. -/
def slotFactor (i : Fin (slots cls φ Λ W).leftFields.length) : fld.K :=
  ρ ^ slotLeaves cls φ Λ i * (n : fld.K) ^ (W - slotLeaves cls φ Λ i) *
    (if ((periodicLeftSlotNumber W 1 (paddedBlock cls φ Λ W)).symm i).2.val < W then 1 else t)

/-- The local scalar of a right slot. -/
def rootFactor (_ : Fin (slots cls φ Λ W).rightFields.length) : fld.K := (q : fld.K) ^ W

/-- Adding the leaves fixes the degree residue modulo `W`. -/
theorem mod_add_leaves (d s W : ℕ) (hW : 0 < W) : (d + (s + W - d % W) % W) % W = s % W := by
  have h : d % W + (s + W - d % W) = s + W := by have := Nat.mod_lt d hW; omega
  have e2 : ∀ a b : ℕ, (a % W + b) % W = (a + b) % W := fun a b => by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  calc (d + (s + W - d % W) % W) % W = (d + (s + W - d % W)) % W := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    _ = (d % W + (s + W - d % W)) % W := (e2 _ _).symm
    _ = s % W := by rw [h, Nat.add_mod_right]

/-- The labelled input of the leaf query. -/
abbrev leafLabels (hW : 0 < W) (y : FieldedInput (classBlock cls φ Λ W))
    (hy : AtMostOneMark (classBlock cls φ Λ W) y) :=
  SingleResidueInput.periodicMacroLabels W 1 hW Nat.one_pos
    (⟨padInput _ y, padInput_singleLaw _ y hy⟩ : SingleResidueInput (freeResiduePalette (paddedBlock cls φ Λ W)))

/-- Class block inputs have no right marks. -/
theorem rightMarks_classBlock (y : FieldedInput (classBlock cls φ Λ W)) (v) : y.rightMarks v = [] :=
  list_fin_zero_eq_nil _

/-- **The leaf rule** (for Lemma 16.7): the physical value of the leaf query is the
class-level fielded value times the fixed local scalars. -/
theorem leafQuery_value (hW : 0 < W) (hφ : ∀ x, φ x ^ W = 1) (hρ : ∀ i, ∑ α, Λ i α = ρ)
    (ht : ∀ i, classMoment cls φ i 0 = t)
    (y : FieldedInput (classBlock cls φ Λ W)) (hy : AtMostOneMark (classBlock cls φ Λ W) y) :
    bareValue (physicalPresentation cls φ Λ)
        (leafQuery cls φ Λ (slotLeaves cls φ Λ) (slotLeaves_le cls φ Λ hW) (leafLabels cls φ Λ hW y hy)) =
      ((∏ v, slotFactor cls φ Λ ρ t (LabelledMacroPlaneInput.leftLabel (leafLabels cls φ Λ hW y hy) v)) *
        ∏ w, rootFactor cls φ Λ (LabelledMacroPlaneInput.rightLabel (leafLabels cls φ Λ hW y hy) w)) *
        fieldedValue (classBlock cls φ Λ W) y := by
  set input := leafLabels cls φ Λ hW y hy
  rw [bareValue_leafQuery cls φ Λ (slotLeaves cls φ Λ) (slotLeaves_le cls φ Λ hW) ρ hρ input,
    fieldedValue_eq_weightedBaseValue]
  let padded : SingleResidueInput (freeResiduePalette (paddedBlock cls φ Λ W)) :=
    ⟨padInput _ y, padInput_singleLaw _ y hy⟩
  let extra (v : Fin y.graph.val.leftVertices) : fld.K := if y.leftMarks v = [] then t else 1
  have label (v : Fin y.graph.val.leftVertices) :
      (periodicLeftSlotNumber W 1 (paddedBlock cls φ Λ W)).symm
          (LabelledMacroPlaneInput.leftLabel input v) =
        (⟨y.graph.val.leftDegree v % W, Nat.mod_lt _ hW⟩, padded.literalLeftLabel v) :=
    (congrArg _ (SingleResidueInput.periodicMacroLabels_left W 1 hW Nat.one_pos padded v)).trans
      (Equiv.symm_apply_apply _ _)
  have lit (v : Fin y.graph.val.leftVertices) :
      [padded.literalLeftLabel v] =
        if y.leftMarks v = [] then [unitLeft (classBlock cls φ Λ W)]
        else (y.leftMarks v).map (padLeft (classBlock cls φ Λ W)) :=
    (padded.leftMarks_eq_literalSingleton v).symm
  -- the target residue at each vertex
  let res (v : Fin y.graph.val.leftVertices) : ℕ :=
    if (padded.literalLeftLabel v).val < W then (padded.literalLeftLabel v).val else 0
  have hres (v : Fin y.graph.val.leftVertices) :
      slotLeaves cls φ Λ (LabelledMacroPlaneInput.leftLabel input v) =
        (res v + W - y.graph.val.leftDegree v % W) % W := by
    simp only [slotLeaves, slotResidue, label]
    rfl
  have cases_mark (v : Fin y.graph.val.leftVertices) :
      (y.leftMarks v = [] ∧ (padded.literalLeftLabel v).val = W) ∨
        ∃ m, y.leftMarks v = [m] ∧ (padded.literalLeftLabel v).val = m.val ∧ m.val < W := by
    by_cases h : y.leftMarks v = []
    · left
      refine ⟨h, ?_⟩
      have := lit v
      simp only [h, ite_true] at this
      rw [List.singleton_inj.mp this]
      exact classBlock_leftLength cls φ Λ
    · right
      obtain ⟨m, hm⟩ : ∃ m, y.leftMarks v = [m] := by
        have := hy.1 v
        rcases hl : y.leftMarks v with _ | ⟨m, _ | ⟨m', t'⟩⟩
        · exact absurd hl h
        · exact ⟨m, rfl⟩
        · rw [hl] at this; simp at this
      have := lit v
      simp only [hm, List.map_singleton] at this
      exact ⟨m, hm, by rw [List.singleton_inj.mp this]; rfl,
        m.isLt.trans_eq (classBlock_leftLength cls φ Λ)⟩
  have key (v : Fin y.graph.val.leftVertices) (i : Fin n) :
      classMoment cls φ i (y.graph.val.leftDegree v + slotLeaves cls φ Λ (LabelledMacroPlaneInput.leftLabel input v)) =
        extra v * ((y.leftMarks v).map (fun label => (classBlock cls φ Λ W).leftFields.get label i)).prod := by
    rw [hres, classMoment_eq_of_modEq cls φ W hφ (mod_add_leaves _ _ W hW)]
    rcases cases_mark v with ⟨h, hv⟩ | ⟨m, hm, hv, hmW⟩
    · simp only [res, hv, lt_irrefl, ite_false, extra, h, ite_true, List.map_nil,
        List.prod_nil, mul_one]
      exact ht i
    · simp only [res, hv, hmW, ite_true, extra, hm, List.cons_ne_nil, ite_false,
        one_mul, List.map_singleton, List.prod_singleton]
      exact (classBlock_get cls φ Λ m i).symm
  have hleft : (fun v i => classMoment cls φ i (y.graph.val.leftDegree v +
        slotLeaves cls φ Λ (LabelledMacroPlaneInput.leftLabel input v))) =
      fun v i => extra v * ((y.leftMarks v).map (fun label => (classBlock cls φ Λ W).leftFields.get label i)).prod :=
    funext fun v => funext fun i => key v i
  have hright : (fun (w : Fin y.graph.val.rightVertices) (j : Fin n) =>
      ((y.rightMarks w).map (fun label => (classBlock cls φ Λ W).rightFields.get label j)).prod) =
      fun _ _ => 1 := by
    funext w j; rw [rightMarks_classBlock]; rfl
  change ((∏ v, ρ ^ slotLeaves cls φ Λ (LabelledMacroPlaneInput.leftLabel input v) *
        (n : fld.K) ^ (W - slotLeaves cls φ Λ (LabelledMacroPlaneInput.leftLabel input v))) *
      ∏ _w : Fin y.graph.val.rightVertices, (q : fld.K) ^ W) *
      y.graph.val.weightedBaseValue (Classical.choose y.graph.property) Λ
        (fun v i => classMoment cls φ i (y.graph.val.leftDegree v +
          slotLeaves cls φ Λ (LabelledMacroPlaneInput.leftLabel input v))) (fun _ _ => 1) = _
  rw [hleft, hright]
  have scal := weightedBaseValue_mul_vertexScalars y.graph.val (Classical.choose y.graph.property) Λ
    (fun v i => ((y.leftMarks v).map (fun label => (classBlock cls φ Λ W).leftFields.get label i)).prod)
    (fun _ _ => (1 : fld.K)) extra (fun _ => 1)
  simp only [mul_one] at scal
  rw [scal]
  have fac (v : Fin y.graph.val.leftVertices) :
      slotFactor cls φ Λ ρ t (LabelledMacroPlaneInput.leftLabel input v) =
        (ρ ^ slotLeaves cls φ Λ (LabelledMacroPlaneInput.leftLabel input v) *
          (n : fld.K) ^ (W - slotLeaves cls φ Λ (LabelledMacroPlaneInput.leftLabel input v))) * extra v := by
    unfold slotFactor
    congr 1
    rw [label]
    rcases cases_mark v with ⟨h, hv⟩ | ⟨m, hm, hv, hmW⟩
    · simp only [hv, lt_irrefl, ite_false, extra, h, ite_true]
    · simp only [hv, hmW, ite_true, extra, hm, List.cons_ne_nil, ite_false]
  have hprod : (∏ v, slotFactor cls φ Λ ρ t (LabelledMacroPlaneInput.leftLabel input v)) =
      ((∏ v : Fin input.val.1.val.leftVertices, ρ ^ slotLeaves cls φ Λ (LabelledMacroPlaneInput.leftLabel input v)) *
        ∏ v : Fin input.val.1.val.leftVertices,
          (n : fld.K) ^ (W - slotLeaves cls φ Λ (LabelledMacroPlaneInput.leftLabel input v))) *
        ∏ v : Fin input.val.1.val.leftVertices, extra v := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => fac v
  rw [hprod]
  simp only [rootFactor, Finset.prod_mul_distrib, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have e : ((q : fld.K) ^ W) ^ input.val.1.val.rightVertices = ((q : fld.K) ^ W) ^ y.graph.val.rightVertices :=
    rfl
  have e2 : (∏ v : Fin input.val.1.val.leftVertices, extra v) = ∏ v : Fin y.graph.val.leftVertices, extra v :=
    rfl
  rw [e, e2]
  ring

private theorem ofFn_castLabels {A B : Type*} (labels : List A) {size : ℕ}
    (correct : labels.length = size) (f : A → B) :
    List.ofFn (fun i : Fin size => f (labels.get (Fin.cast correct.symm i))) = labels.map f := by
  subst size
  exact List.ofFn_getElem_eq_map labels f

abbrev LeafQuery.VB (fld : ExactFieldPresentation) := valueBitEncoding fld.toValueCodecPresentation
open LeafQuery

/-- Single-mark class block inputs have at most one mark per vertex. -/
theorem atMostOneMark_of_singleMark (y : SingleMarkInput (classBlock cls φ Λ W)) :
    AtMostOneMark (classBlock cls φ Λ W) y.val :=
  ⟨y.property, fun v => by rw [rightMarks_classBlock]; exact Nat.zero_le _⟩

/-- **The leaf adjustment as a costed reduction** (Section 16, the leaf rule):
an evaluator of the physical sorted edge evaluates the class-level block
on inputs with at most one mark per vertex. -/
theorem classBlock_fp_of_physical (hW : 0 < W) (hφ : ∀ x, φ x ^ W = 1) (hρ : ∀ i, ∑ α, Λ i α = ρ)
    (ht : ∀ i, classMoment cls φ i 0 = t) (hρ0 : ρ ≠ 0) (ht0 : t ≠ 0) (hn0 : (n : fld.K) ≠ 0)
    (hq0 : (q : fld.K) ≠ 0)
    (bare : FP (PlanarHom.Complexity.BitEncoding.ofLocal publicInputBits)
      (PlanarHom.Complexity.BitEncoding.ofLocal (VB fld)) (bareValue (physicalPresentation cls φ Λ))) :
    FP (PlanarHom.Complexity.BitEncoding.ofLocal (singleMarkBits (classBlock cls φ Λ W)))
      (PlanarHom.Complexity.BitEncoding.ofLocal (VB fld))
      (fun y : SingleMarkInput (classBlock cls φ Λ W) => fieldedValue (classBlock cls φ Λ W) y.val) := by
  let Q := classBlock cls φ Λ W
  let R := freeResiduePalette (paddedBlock cls φ Λ W)
  obtain ⟨lab, labRun⟩ := exists_periodicMacroLabelsProgram W 1 hW Nat.one_pos R
  let pad : Program (SingleMarkInput Q) (SingleResidueInput R) (singleMarkBits Q) (singleResidueBits R) :=
    ((padInputProgram Q).restrictInput (predicate := SingleMark Q)).certifyOutput (fun y => by
      change R.SingleLaw ((padInputProgram Q).run y.val)
      rw [padInputProgram_run]
      exact padInput_singleLaw Q y.val (atMostOneMark_of_singleMark cls φ Λ y))
  let labels := lab.comp pad
  have labelsRun (y : SingleMarkInput Q) :
      labels.run y = leafLabels cls φ Λ hW y.val (atMostOneMark_of_singleMark cls φ Λ y) := by
    change lab.run (pad.run y) = _
    rw [labRun]
    congr 1
    apply Subtype.ext
    exact padInputProgram_run Q y.val
  let a := (slots cls φ Λ W).leftFields.length
  let b := (slots cls φ Λ W).rightFields.length
  let graph := (LabelledMacroPlaneInput.variableQueryProgram
    (fun i => (leftLeaf cls φ Λ (slotLeaves cls φ Λ) (slotLeaves_le cls φ Λ hW) i).code)
    (fun i => (rightRoot cls φ Λ (rightLabels := b) i).code)
    (fun i => (leftLeaf cls φ Λ (slotLeaves cls φ Λ) (slotLeaves_le cls φ Λ hW) i).plane)
    (fun i => (rightRoot cls φ Λ (rightLabels := b) i).plane)).comp labels
  let leftBits := listBitEncoding (finBitEncoding a)
  let rightBits := listBitEncoding (finBitEncoding b)
  let select := (projectSecond publicInputBits (prodBitEncoding leftBits rightBits)).restrictInput
    (predicate := fun p => p.2.1.length = p.1.val.leftVertices ∧ p.2.2.length = p.1.val.rightVertices)
  let leftInv := (FramedPendantMacroTables.inverseScalarList fld (slotFactor cls φ Λ ρ t)).comp (projectFirst leftBits rightBits)
  let rightInv := (FramedPendantMacroTables.inverseScalarList fld (rootFactor cls φ Λ (q := q))).comp (projectSecond leftBits rightBits)
  let factors := ((appendFramedList (VB fld)).comp (leftInv.fanout rightInv)).comp select
  let source := projectFirst (singleMarkBits Q) (VB fld)
  let answer := projectSecond (singleMarkBits Q) (VB fld)
  let entries := (appendSingletonFramedList (VB fld)).comp ((factors.comp (labels.comp source)).fanout answer)
  let recover := (bitizedFieldListProductProgram fld.toValueCodecPresentation).comp entries
  let reduction : ProgramRecovery (singleMarkBits Q) publicInputBits (VB fld) (VB fld)
      (fun y : SingleMarkInput Q => fieldedValue Q y.val) (bareValue (physicalPresentation cls φ Λ)) :=
    { transformProgram := graph
      recoverProgram := recover
      correct := fun y => by
        have hy := atMostOneMark_of_singleMark cls φ Λ y
        set input := leafLabels cls φ Λ hW y.val hy
        have hg : graph.run y = leafQuery cls φ Λ (slotLeaves cls φ Λ) (slotLeaves_le cls φ Λ hW) input := by
          simp only [graph, Program.comp_run, labelsRun]
          rfl
        simp only [recover, entries, source, answer, Program.comp_run, Program.fanout_run,
          bitizedFieldListProductProgram_run, projectSecond_run]
        rw [hg]
        set z : fld.toValueCodecPresentation.K := bareValue (physicalPresentation cls φ Λ)
          (leafQuery cls φ Λ (slotLeaves cls φ Λ) (slotLeaves_le cls φ Λ hW) input) with hz
        have h1 : (factors.comp (labels.comp (projectFirst (singleMarkBits Q) (VB fld)))).run (y, z) =
            factors.run input := by
          change factors.run (labels.run y) = _
          rw [labelsRun]
        rw [h1]
        have h2 : ((appendSingletonFramedList (VB fld)).run (factors.run input, z)).prod =
            (factors.run input).prod * z := by
          change (factors.run input ++ [z]).prod = _
          rw [List.prod_append, List.prod_singleton]
        rw [h2, hz, leafQuery_value cls φ Λ ρ t hW hφ hρ ht y.val hy]
        have hf : factors.run input =
            input.val.2.1.map (fun i => (slotFactor cls φ Λ ρ t i)⁻¹) ++
              input.val.2.2.map (fun i => (rootFactor cls φ Λ (q := q) i)⁻¹) := by
          change (FramedPendantMacroTables.inverseScalarList fld _).run input.val.2.1 ++ (FramedPendantMacroTables.inverseScalarList fld _).run input.val.2.2 = _
          rw [FramedPendantMacroTables.inverseScalarList_run, FramedPendantMacroTables.inverseScalarList_run]
        have hl : (input.val.2.1.map (fun i => (slotFactor cls φ Λ ρ t i)⁻¹)).prod =
            (∏ v, slotFactor cls φ Λ ρ t (LabelledMacroPlaneInput.leftLabel input v))⁻¹ := by
          rw [← ofFn_castLabels _ input.property.1, List.prod_ofFn, Finset.prod_inv_distrib]
          rfl
        have hr : (input.val.2.2.map (fun i => (rootFactor cls φ Λ (q := q) i)⁻¹)).prod =
            (∏ w, rootFactor cls φ Λ (q := q) (LabelledMacroPlaneInput.rightLabel input w))⁻¹ := by
          rw [← ofFn_castLabels _ input.property.2, List.prod_ofFn, Finset.prod_inv_distrib]
          rfl
        rw [hf]
        have lfac (i : Fin a) : slotFactor cls φ Λ ρ t i ≠ 0 := by
          unfold slotFactor
          refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hρ0) (pow_ne_zero _ hn0)) ?_
          split_ifs
          · exact one_ne_zero
          · exact ht0
        have A : (∏ v, slotFactor cls φ Λ ρ t (LabelledMacroPlaneInput.leftLabel input v)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun v _ => lfac _
        have B : (∏ w, rootFactor cls φ Λ (q := q) (LabelledMacroPlaneInput.rightLabel input w)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ hq0
        have hfinal : ∀ (L R : List fld.K) (A B V : fld.K), L.prod = A⁻¹ → R.prod = B⁻¹ → A ≠ 0 →
            B ≠ 0 → (L ++ R).prod * (A * B * V) = V := by
          intro L R A B V hL hR hA hB
          rw [List.prod_append, hL, hR]
          field_simp
        exact hfinal _ _ _ _ _ hl hr A B }
  exact (reduction.toStructuredFiniteQuery 0).fp_of_targetFP bare

end SymPlGH.Evaluation.Parity
