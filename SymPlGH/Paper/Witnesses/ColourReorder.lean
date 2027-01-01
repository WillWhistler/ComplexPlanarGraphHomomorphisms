module

public import SymPlGH.Paper.Witnesses.ColourWitnesses
public import SymPlGH.Paper.Witnesses.PairingTransport

/-!
# Reading a colouring in a reading order, in polynomial time

The programs between native colour witnesses and the leaves of the choice tree
(Section 48: the reading order may differ from the order of the public
code), the depth of the tree, and the direct pairing of the native colour
witnesses from polynomial-time prefix sums in a reading order.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.GraphMatrix

/-! ### Blocks in polynomial time -/

/-- The block of a natural number, of fixed width. -/
noncomputable def colourCodeProgram : (b : ℕ) → Program ℕ (List Bool) natBitEncoding pathBits
  | 0 => constant natBitEncoding pathBits []
  | b + 1 => snocProgram ((colourCodeProgram b).comp divTwo) parity

theorem colourCodeProgram_run (b c : ℕ) : (colourCodeProgram b).run c = colourCode b c := by
  induction b generalizing c with
  | zero => rfl
  | succ b ih =>
      rw [colourCode_succ, colourCodeProgram, snocProgram_run, Program.comp_run, divTwo_run, ih,
        parity_run, Nat.testBit_zero]

/-- The value of the first `k` digits of a list, most significant first. -/
noncomputable def hornerProgram : (k : ℕ) → Program (List Bool) ℕ pathBits natBitEncoding
  | 0 => constant pathBits natBitEncoding 0
  | k + 1 =>
      add.comp ((add.comp ((hornerProgram k).fanout (hornerProgram k))).fanout
        ((ofFiniteDomain boolBitEncoding natBitEncoding (fun x : Bool => if x then 1 else 0)).comp
          ((selectFramedListGetD boolBitEncoding false).comp
            ((constant pathBits natBitEncoding k).fanout (Program.identity pathBits)))))

theorem hornerProgram_run (k : ℕ) (l : List Bool) (hk : k ≤ l.length) :
    (hornerProgram k).run l = bitsValue (l.take k) := by
  induction k with
  | zero => simp [hornerProgram, bitsValue]
  | succ k ih =>
      simp only [hornerProgram, Program.comp_run, Program.fanout_run, add_run, ofFiniteDomain_run,
        selectFramedListGetD_run, constant_run, Program.identity_run]
      rw [ih (by omega), List.take_succ_eq_append_getElem (by omega), bitsValue_append_singleton,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
      ring

/-- Multiplication by a fixed natural number. -/
noncomputable def mulConstProgram : (b : ℕ) → Program ℕ ℕ natBitEncoding natBitEncoding
  | 0 => constant natBitEncoding natBitEncoding 0
  | b + 1 => add.comp ((mulConstProgram b).fanout (Program.identity natBitEncoding))

theorem mulConstProgram_run (b k : ℕ) : (mulConstProgram b).run k = k * b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [mulConstProgram, ih, Nat.mul_succ]

/-! ### The vertex count and the depth -/

/-- The number of vertices of a plane graph, in unary. -/
noncomputable def vertexCountProgram : Program PlaneGraphInput ℕ graphBits unaryNatBitEncoding :=
  threeStateMarkerVertexCountUnaryProgram.comp publicLocalGraphCodeProgram

theorem vertexCountProgram_run (G : PlaneGraphInput) : vertexCountProgram.run G =
    G.val.vertices := by
  show threeStateMarkerVertexCountUnaryProgram.run (publicLocalGraphCodeProgram.run G) = _
  rw [threeStateMarkerVertexCountUnaryProgram_run, publicLocalGraphCodeProgram_run,
    PlaneGraphInput.toLocalGraphCode_vertexCount]

/-- The depth of the choice tree, one marker per bit of the block word. -/
noncomputable def depthProgram (q : ℕ) : Program PlaneGraphInput (List Unit) graphBits levelBits :=
  unaryMarkers.comp (mulUnary.comp (vertexCountProgram.fanout
    (constant graphBits unaryNatBitEncoding (colourBits q))))

theorem depthProgram_length (q : ℕ) (G : PlaneGraphInput) :
    ((depthProgram q).run G).length = G.val.vertices * colourBits q := by
  simp [depthProgram, unaryMarkers, vertexCountProgram_run]

/-! ### Encoding and decoding colourings -/

variable {q : ℕ} {P : Presentation q} {j : Fin P.field.dimension} (C : ColourPrefixProgram P j)

/-- From a plane graph and a native colour witness, the block word in the
reading order with the same rank. -/
noncomputable def encodeWitnessProgram :
    Program (PlaneGraphInput × (List ℕ × ℕ)) (List Bool × ℕ)
      (prodBitEncoding graphBits colourWitnessBits) witnessBits := by
  let G := projectFirst graphBits colourWitnessBits
  let cols := (projectFirst (listBitEncoding natBitEncoding) natBitEncoding).comp
    (projectSecond graphBits colourWitnessBits)
  let r := (projectSecond (listBitEncoding natBitEncoding) natBitEncoding).comp
    (projectSecond graphBits colourWitnessBits)
  let pairs := (attachRetainedToFramedList natBitEncoding (listBitEncoding natBitEncoding)).comp
    ((C.order.comp G).fanout cols)
  let client := (colourCodeProgram (colourBits q)).comp (selectFramedListGetD natBitEncoding 0)
  let code := (flattenFramedList boolBitEncoding).comp ((mapFramedList client).comp pairs)
  exact code.fanout r

theorem encodeWitnessProgram_run (G : PlaneGraphInput) (cols : List ℕ) (r : ℕ) :
    (encodeWitnessProgram C).run (G, (cols, r)) =
      (encodeColours q G.val.vertices (C.order.run G) cols, r) := by
  simp only [encodeWitnessProgram, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, flattenFramedList_run, mapFramedList_run, attachRetainedToFramedList_run,
    encodeColours, List.flatMap]
  rw [List.map_map]
  refine Prod.ext (congrArg List.flatten (List.map_congr_left fun v _ => ?_)) rfl
  simp [colourCodeProgram_run, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-- From a plane graph and a leaf with a rank, the colours it decodes to, in
vertex order, with the same rank. -/
noncomputable def decodeWitnessProgram :
    Program (PlaneGraphInput × (List Bool × ℕ)) (List ℕ × ℕ)
      (prodBitEncoding graphBits witnessBits) colourWitnessBits := by
  let G := projectFirst graphBits witnessBits
  let u := (projectFirst pathBits natBitEncoding).comp (projectSecond graphBits witnessBits)
  let r := (projectSecond pathBits natBitEncoding).comp (projectSecond graphBits witnessBits)
  let vs := unaryRange.comp (vertexCountProgram.comp G)
  let ctxBits := prodBitEncoding pathBits (listBitEncoding natBitEncoding)
  let pairs := (attachRetainedToFramedList natBitEncoding ctxBits).comp
      (vs.fanout (u.fanout (C.order.comp G)))
  let I := prodBitEncoding natBitEncoding ctxBits
  let v := projectFirst natBitEncoding ctxBits
  let uu := (projectFirst pathBits (listBitEncoding natBitEncoding)).comp
      (projectSecond natBitEncoding ctxBits)
  let ord := (projectSecond pathBits (listBitEncoding natBitEncoding)).comp
      (projectSecond natBitEncoding ctxBits)
  let idx := (firstIndexFramedList natBitEncoding).comp (v.fanout ord)
  let off := (mulConstProgram (colourBits q)).comp idx
  let blk := (takeFramedList boolBitEncoding).comp
      ((constant I natBitEncoding (colourBits q)).fanout
    ((dropVariableFramedList boolBitEncoding).comp (off.fanout uu)))
  let client := (hornerProgram (colourBits q)).comp blk
  exact ((mapFramedList client).comp pairs).fanout r

theorem decodeWitnessProgram_run (G : PlaneGraphInput) (u : List Bool) (r : ℕ)
    (hu : u.length = G.val.vertices * colourBits q) :
    (decodeWitnessProgram C).run (G, (u, r)) =
        (decodeColours q G.val.vertices (C.order.run G) u, r) := by
  simp only [decodeWitnessProgram, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, mapFramedList_run, attachRetainedToFramedList_run, unaryRange_run,
    vertexCountProgram_run]
  refine Prod.ext ?_ rfl
  simp only [decodeColours]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
        firstIndexFramedList_run,
    mulConstProgram_run, takeFramedList_run, dropVariableFramedList_run, constant_run]
  have hi : i < G.val.vertices := by simpa using h1
  have hk : (C.order.run G).idxOf i < G.val.vertices := by
    have hmem : i ∈ C.order.run G := (C.order_isReadingOrder G).mem_iff.mpr (List.mem_range.mpr hi)
    have := List.idxOf_lt_length_of_mem hmem
    rwa [(C.order_isReadingOrder G).length_eq, List.length_range] at this
  have hle : (C.order.run G).idxOf i * colourBits q + colourBits q ≤
      G.val.vertices * colourBits q := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
  have hlen : colourBits q ≤ (List.take (colourBits q)
      (List.drop ((C.order.run G).idxOf i * colourBits q) u)).length := by
    rw [List.length_take, List.length_drop, hu]; omega
  rw [hornerProgram_run _ _ hlen, List.take_take, min_self]

/-! ### The direct pairing of the native colour witnesses -/

/-- The empty plane graph. -/
noncomputable instance : Inhabited PlaneGraphInput :=
  ⟨⟨⟨0, []⟩, fun e => e.elim0, ⟨{
    point := Fin.elim0
    point_injective := fun a => a.elim0
    curve := fun e => e.elim0
    curve_zero := fun e => e.elim0
    curve_one := fun e => e.elim0
    interior_injective := fun e => e.elim0
    interior_avoids := fun e => e.elim0 }⟩⟩⟩

/-- The prefix sum read at a plane graph is additive. -/
theorem prefixSum_additive (G : PlaneGraphInput) :
    Additive (readAt C.prefixSum G) ((depthProgram q).run G).length := by
  rw [depthProgram_length]
  intro u hu
  simp only [readAt]
  rw [C.prefixSum_spec G u hu.le, C.prefixSum_spec G _ (by simp; omega),
    C.prefixSum_spec G _ (by simp; omega)]
  exact condSum_additive P j G (C.order_isReadingOrder G) u hu

theorem prefixWitnesses_leaf (pos : Bool) (G : PlaneGraphInput) (w : List Bool × ℕ) :
    w ∈ prefixWitnesses C.prefixSum (depthProgram q) pos G ↔
      ∃ σ : Fin G.val.vertices → Fin q, w = (readCode G.val.vertices (C.order.run G) σ, w.2) ∧
        (if pos then 0 < colourWeight P j G σ else colourWeight P j G σ < 0) ∧
        w.2 < (colourWeight P j G σ).natAbs := by
  have ho := C.order_isReadingOrder G
  rw [prefixWitnesses, mem_leafWitnesses, depthProgram_length]
  constructor
  · rintro ⟨⟨hl, hr⟩, hs⟩
    simp only [readAt] at hr hs
    rw [C.prefixSum_spec G _ hl.le] at hr hs
    by_cases hex : ∃ σ : Fin G.val.vertices → Fin q, w.1 = readCode G.val.vertices (C.order.run G) σ
    · obtain ⟨σ, hσ⟩ := hex
      rw [hσ, condSum_readCode P j G ho] at hr hs
      exact ⟨σ, by rw [← hσ], hs, hr⟩
    · simp only [not_exists] at hex
      rw [condSum_leaf_eq_zero P j G ho _ hl hex] at hr
      simp at hr
  · rintro ⟨σ, hw, hs, hr⟩
    have hl : w.1.length = G.val.vertices * colourBits q := by rw [hw]; exact readCode_length ho σ
    refine ⟨⟨hl, ?_⟩, ?_⟩
    · simp only [readAt]; rw [C.prefixSum_spec G _ hl.le, hw, condSum_readCode P j G ho]; exact hr
    · simp only [readAt]; rw [C.prefixSum_spec G _ hl.le, hw, condSum_readCode P j G ho]; exact hs

theorem colour_signed_bijection :
    SignedBijection (prefixWitnesses C.prefixSum (depthProgram q) true)
      (prefixWitnesses C.prefixSum (depthProgram q) false)
      (colourWitnesses P j true) (colourWitnesses P j false)
      (decodeWitnessProgram C).run (encodeWitnessProgram C).run := by
  have back : ∀ pos G (w : List ℕ × ℕ), w ∈ colourWitnesses P j pos G →
      (encodeWitnessProgram C).run (G, w) ∈ prefixWitnesses C.prefixSum (depthProgram q) pos G := by
    intro pos G w hw
    obtain ⟨σ, hσ, hs, hr⟩ := (mem_colourWitnesses P j pos G w).mp hw
    rw [prefixWitnesses_leaf]
    refine ⟨σ, ?_, hs, ?_⟩
    · rw [hσ, encodeWitnessProgram_run, colourList, encodeColours_ofFn (C.order_isReadingOrder G)]
    · rw [hσ, encodeWitnessProgram_run]; exact hr
  have fwd : ∀ pos G (w : List Bool × ℕ), w ∈ prefixWitnesses C.prefixSum (depthProgram q) pos G →
      ∃ σ : Fin G.val.vertices → Fin q, w = (readCode G.val.vertices (C.order.run G) σ, w.2) ∧
        (decodeWitnessProgram C).run (G, w) = (colourList σ, w.2) ∧
        (if pos then 0 < colourWeight P j G σ else colourWeight P j G σ < 0) ∧
        w.2 < (colourWeight P j G σ).natAbs := by
    intro pos G w hw
    obtain ⟨σ, hσ, hs, hr⟩ := (prefixWitnesses_leaf C pos G w).mp hw
    have ho := C.order_isReadingOrder G
    refine ⟨σ, hσ, ?_, hs, hr⟩
    rw [hσ, decodeWitnessProgram_run C G _ _ (readCode_length ho σ), decodeColours_readCode ho]
    rfl
  have mapAny : ∀ pos G (w : List Bool × ℕ), w ∈ prefixWitnesses C.prefixSum
      (depthProgram q) pos G →
      (decodeWitnessProgram C).run (G, w) ∈ colourWitnesses P j pos G := by
    intro pos G w hw
    obtain ⟨σ, -, hd, hs, hr⟩ := fwd pos G w hw
    rw [hd, mem_colourWitnesses]
    exact ⟨σ, rfl, hs, hr⟩
  refine ⟨mapAny true, mapAny false, back true, back false, ?_, ?_⟩
  · intro G w hw
    have hw' : ∃ pos, w ∈ prefixWitnesses C.prefixSum (depthProgram q) pos G := by
      rcases Finset.mem_union.mp hw with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    obtain ⟨pos, hp⟩ := hw'
    obtain ⟨σ, hσ, hd, -, -⟩ := fwd pos G w hp
    rw [hd, encodeWitnessProgram_run, colourList, encodeColours_ofFn (C.order_isReadingOrder G)]
    exact hσ.symm
  · intro G w hw
    have hw' : ∃ pos, w ∈ colourWitnesses P j pos G := by
      rcases Finset.mem_union.mp hw with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    obtain ⟨pos, hp⟩ := hw'
    obtain ⟨σ, hσ, -, -⟩ := (mem_colourWitnesses P j pos G w).mp hp
    have ho := C.order_isReadingOrder G
    rw [hσ, encodeWitnessProgram_run, colourList, encodeColours_ofFn ho,
      decodeWitnessProgram_run C G _ _ (readCode_length ho σ), decodeColours_readCode ho]

/-- **The native colour witnesses of a coordinate have a direct pairing**,
given polynomial-time prefix sums in a reading order. -/
noncomputable def colourDirectPairing :
    DirectPairing graphBits colourWitnessBits (colourWitnesses P j true)
        (colourWitnesses P j false) :=
  (prefixDirectPairing C.prefixSum (depthProgram q) (prefixSum_additive C)).transport
    (decodeWitnessProgram C).run (encodeWitnessProgram C).run
    (decodeWitnessProgram C).polytime (encodeWitnessProgram C).polytime (colour_signed_bijection C)

end SymPlGH.Paper.Witnesses
