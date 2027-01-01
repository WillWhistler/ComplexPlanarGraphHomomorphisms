module

public import SymPlGH.Even.Direct.Replay.ReplayFits
public import SymPlGH.Even.Direct.Seed.SeedDesign
public import SymPlGH.Even.Direct.Seed.SeedClockZero
public import SymPlGH.Even.Direct.Core.CoreFuseCaps

/-!
# The inputs of the size bound of the replay are polynomial

See Section 14. The size bound of the
replay states (`polynomiallyBounded_replaySizeBound`) reads four quantities of an input: the measure of the seed
state and the bits of its name bound, the length of the schedule and the darts of the input. Each is at most the
length of the output of a program on the input, hence polynomial in the size of the input: the measure
and the name bits of a state are at most its encoded length (`stateMeasure_le_size`, `natSize_nameBound_le_size`), the
schedule is the output of the trace program (`polynomiallyBounded_traceLength`), and the darts of the input are the
length of the rotation table that the seed reader writes (`polynomiallyBounded_inputDarts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record

/-- The token count of a list encoding bounds its length and the sizes of its entries. -/
theorem listEncodingTokenCount_ge {α : Type} (enc : BitEncoding α) :
    ∀ l : List α, l.length + (l.map enc.size).sum + 1 ≤ listEncodingTokenCount enc l
  | [] => by simp [listEncodingTokenCount]
  | a :: l => by
    have := listEncodingTokenCount_ge enc l
    simp only [listEncodingTokenCount, List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- A list and the sizes of its entries are at most its encoded length. -/
theorem length_add_sum_le_size {α : Type} (enc : BitEncoding α) (l : List α) :
    l.length + (l.map enc.size).sum ≤ (listBitEncoding enc).size l := by
  rw [listBitEncoding_size]
  have := listEncodingTokenCount_ge enc l
  omega

/-- Pointwise bounded values give bounded sums. -/
theorem sum_le_of_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := List.sum_le_sum h

/-- The constructors of a recipe are at most its encoded length. -/
alias nodeCount_le_size := SymPlGH.Record.Direct.CoreProg.nodeCount_le_exprSize

/-- **The objects of a replay state are at most its encoded length.** -/
theorem objectCount_le_size (m : MacroState) : m.objectCount ≤ macroStateBits.size m := by
  have hw := length_add_sum_le_size wordNodeBits m.1.1
  have hr := length_add_sum_le_size (prodBitEncoding natBitEncoding natBitEncoding) m.1.2.1
  have hv := length_add_sum_le_size macroVertexBits m.1.2.2
  have hv' : (m.1.2.2.map MacroVertex.recipeCount).sum + (m.1.2.2.map fun v => v.2.length).sum ≤
      (m.1.2.2.map macroVertexBits.size).sum := by
    rw [← List.sum_map_add]
    refine List.sum_le_sum fun v _ => ?_
    simp only [macroVertexBits, prodBitEncoding_size]
    have hp := length_add_sum_le_size (prodBitEncoding natBitEncoding boolBitEncoding) v.2
    have hs : v.recipeCount ≤ (sumBitEncoding natBitEncoding exprBits).size v.1 := by
      unfold MacroVertex.recipeCount
      rcases v.1 with l | e
      · simp
      · rw [sumBitEncoding_size_inr]; have := nodeCount_le_size e; simp only; omega
    omega
  have he := length_add_sum_le_size wiringEventBits m.wiring
  have he' : (m.wiring.map fun ev => ev.2.length).sum ≤ (m.wiring.map wiringEventBits.size).sum := by
    refine List.sum_le_sum fun ev _ => ?_
    simp only [wiringEventBits, prodBitEncoding_size]
    have := length_add_sum_le_size (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)) ev.2
    omega
  have hs := length_add_sum_le_size (prodBitEncoding natBitEncoding natBitEncoding) m.strands
  have hp := length_add_sum_le_size exprBits m.probes
  have hp' : (m.probes.map Expr.nodeCount).sum ≤ (m.probes.map exprBits.size).sum :=
    List.sum_le_sum fun e _ => nodeCount_le_size e
  have hn := length_add_sum_le_size (prodBitEncoding natBitEncoding
    (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))) m.nesting
  have total : macroStateBits.size m =
      2 * (2 * (listBitEncoding wordNodeBits).size m.1.1 + 1 +
        (2 * (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size m.1.2.1 + 1 +
          (listBitEncoding macroVertexBits).size m.1.2.2)) + 1 +
      (2 * (listBitEncoding wiringEventBits).size m.wiring + 1 +
        (2 * (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size m.strands + 1 +
          (2 * (listBitEncoding exprBits).size m.probes + 1 +
            (listBitEncoding (prodBitEncoding natBitEncoding
              (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)))).size m.nesting))) := by
    simp only [macroStateBits, macroBits, prodBitEncoding_size]
  rw [total]
  unfold MacroState.objectCount
  omega

/-- **The measure of a state is at most its encoded length.** -/
theorem stateMeasure_le_size {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
    (s : DirectState MacroState G k) : stateMeasure s ≤ (directStateBits macroStateBits G k).size s := by
  have := objectCount_le_size s.1
  unfold stateMeasure
  show _ ≤ (prodBitEncoding macroStateBits (scalarLedgerBits G k)).size s
  rw [prodBitEncoding_size]
  omega

/-- The size of a member is at most the size of the list. -/
theorem natSize_le_of_mem_size {α : Type} (enc : BitEncoding α) (l : List α) (a : α) (h : a ∈ l) :
    enc.size a ≤ (listBitEncoding enc).size l :=
  SymPlGH.elementSize_le_listBitEncodingSize enc h

/-- The size of the maximum of a list is bounded when all sizes are. -/
theorem natSize_foldr_max_le (l : List ℕ) (B : ℕ) (h : ∀ a ∈ l, Nat.size a ≤ B) : Nat.size (l.foldr max 0) ≤ B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases le_total a (l.foldr max 0) with hl | hl
    · rw [max_eq_right hl]; exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    · rw [max_eq_left hl]; exact h a List.mem_cons_self

/-- **The bits of the name bound of a state are at most its encoded length.** -/
theorem natSize_nameBound_le_size (m : MacroState) : Nat.size m.nameBound ≤ macroStateBits.size m := by
  unfold MacroState.nameBound
  apply natSize_foldr_max_le
  intro a ha
  have total : macroStateBits.size m =
      2 * (2 * (listBitEncoding wordNodeBits).size m.1.1 + 1 +
        (2 * (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size m.1.2.1 + 1 +
          (listBitEncoding macroVertexBits).size m.1.2.2)) + 1 +
      (2 * (listBitEncoding wiringEventBits).size m.wiring + 1 +
        (2 * (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size m.strands + 1 +
          (2 * (listBitEncoding exprBits).size m.probes + 1 +
            (listBitEncoding (prodBitEncoding natBitEncoding
              (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)))).size m.nesting))) := by
    simp only [macroStateBits, macroBits, prodBitEncoding_size]
  rw [total, ← natBitEncoding_size_eq_natSize]
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    have := natSize_le_of_mem_size (prodBitEncoding natBitEncoding natBitEncoding) _ r hr
    simp only [prodBitEncoding_size] at this
    omega
  · obtain ⟨ev, hev, hiv⟩ := List.mem_flatMap.mp ha
    obtain ⟨iv, hiv2, rfl⟩ := List.mem_map.mp hiv
    have h1 : wiringEventBits.size ev ≤ (listBitEncoding wiringEventBits).size m.wiring :=
      natSize_le_of_mem_size _ _ ev hev
    have h2 := natSize_le_of_mem_size (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
      _ iv hiv2
    have h3 : (listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))).size
        ev.2 ≤ wiringEventBits.size ev := by simp only [wiringEventBits, prodBitEncoding_size]; omega
    simp only [prodBitEncoding_size] at h2
    simp only [wiringEventBits] at total h1 h3 ⊢
    omega

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The length of the schedule is polynomial** in the size of the input (the trace program, Theorem 42.1). -/
theorem polynomiallyBounded_traceLength :
    PolynomiallyBoundedBy (fun x : Input D => (trace D x).length) (InputBits D).size := by
  obtain ⟨C, e, h⟩ := (fieldedEvenCheckerboardTraceProgram D.residuePalette).outputSize
  refine ⟨C, e, fun x => ?_⟩
  have := length_add_sum_le_size fieldedCheckerboardStepBits (trace D x)
  have h' : (listBitEncoding fieldedCheckerboardStepBits).size (trace D x) ≤ C * ((InputBits D).size x + 1) ^ e :=
    h x.val.val
  show (trace D x).length ≤ _
  omega

/-- **The darts of the input are polynomial** in its size: they are the length of the rotation table of the seed
reader. -/
theorem polynomiallyBounded_inputDarts (shoreBit : Input D → ℕ → Bool) :
    PolynomiallyBoundedBy (fun x : Input D => (liveMapAt shoreBit x 0).count) (InputBits D).size := by
  obtain ⟨C, e, h⟩ := (seedInputProgram (D := D)).outputSize
  refine ⟨C, e, fun x => ?_⟩
  show (liveMapAt shoreBit x 0).count ≤ _
  refine (le_of_eq (liveMapAt_zero_count shoreBit x)).trans (le_trans ?_ (h x))
  show (board D x).dartCount ≤ boardInBits.size ((seedInputProgram (D := D)).run x)
  have hc : ((seedInputProgram (D := D)).run x).2.1.1 =
      SymPlGH.Algorithm.Pfaffian.numericSuccessorTable (board D x).rotation := by
    simp only [seedInputProgram_run]
  have hl : ((seedInputProgram (D := D)).run x).2.1.1.length = (board D x).dartCount := by
    rw [hc]; simp
  have hsz : ∀ v : (List (List ℕ) × (List (List ℕ) × List (List ℕ))) × ((List ℕ × List ℕ) × List Bool),
      v.2.1.1.length ≤ boardInBits.size v := by
    intro v
    have := length_add_sum_le_size natBitEncoding v.2.1.1
    simp only [boardInBits, rowBits, prodBitEncoding_size]
    omega
  exact hl ▸ hsz _

/-- **The measure and the name bits of the seed state are polynomial** in the size of the input, for any seed
program. -/
theorem polynomiallyBounded_seed {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
    (seed : Program (Input D) (DirectState MacroState G k) (InputBits D) (directStateBits macroStateBits G k)) :
    PolynomiallyBoundedBy (fun x => stateMeasure (seed.run x)) (InputBits D).size ∧
      PolynomiallyBoundedBy (fun x => Nat.size (seed.run x).1.nameBound) (InputBits D).size := by
  obtain ⟨C, e, h⟩ := seed.outputSize
  refine ⟨⟨C, e, fun x => (stateMeasure_le_size _).trans (h x)⟩, ⟨C, e, fun x => ?_⟩⟩
  refine le_trans ?_ (h x)
  have := natSize_nameBound_le_size (seed.run x).1
  show Nat.size (seed.run x).1.nameBound ≤ (prodBitEncoding macroStateBits (scalarLedgerBits G k)).size (seed.run x)
  rw [prodBitEncoding_size]
  omega

end SymPlGH.Record.Direct
