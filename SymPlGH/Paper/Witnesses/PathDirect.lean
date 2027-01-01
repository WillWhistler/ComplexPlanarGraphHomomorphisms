module

public import SymPlGH.Paper.Witnesses.PathTransport

/-!
# The direct pairing of the native path witnesses

The prefix lemma on the tree of the path convention, transported to the native
path witnesses.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.GraphMatrix

variable {q : ℕ} {P : Presentation q} {j : Fin P.field.dimension} (C : ColourPrefixProgram P j)

/-- The number of edges of a plane graph, in unary. -/
noncomputable def edgeCountProgram : Program PlaneGraphInput ℕ graphBits unaryNatBitEncoding :=
  (framedListLengthUnary natBitEncoding).comp
      ((endpointRowProgram 0).comp publicLocalGraphCodeProgram)

theorem edgeCountProgram_run (G : PlaneGraphInput) : edgeCountProgram.run G =
    G.val.edges.length := by
  show (framedListLengthUnary natBitEncoding).run
      ((endpointRowProgram 0).run (publicLocalGraphCodeProgram.run G)) = _
  rw [publicLocalGraphCodeProgram_run, endpointRow_zero_local, framedListLengthUnary_run,
      List.length_ofFn]

/-- The depth of the tree of the path convention, one marker per bit. -/
noncomputable def pathDepthProgram (q d : ℕ) : Program PlaneGraphInput
    (List Unit) graphBits levelBits :=
  unaryMarkers.comp (addUnary.comp ((mulUnary.comp (vertexCountProgram.fanout
    (constant graphBits unaryNatBitEncoding (colourBits q)))).fanout
      (mulUnary.comp (edgeCountProgram.fanout (constant graphBits unaryNatBitEncoding
          (Nat.size d))))))

theorem pathDepthProgram_length (G : PlaneGraphInput) :
    ((pathDepthProgram q P.field.dimension).run G).length = pathDepth P G := by
  simp [pathDepthProgram, unaryMarkers, vertexCountProgram_run, edgeCountProgram_run, pathDepth]

/-- The bits of a path witness: the colours, the indices and the residues. -/
abbrev pathWitnessBits : BitEncoding ((List ℕ × List ℕ) × List ℕ) :=
  prodBitEncoding colIdxBits (listBitEncoding natBitEncoding)

/-- From a leaf with a rank, the colours, the indices and the residues. -/
noncomputable def decodePathProgram :
    Program (PlaneGraphInput × (List Bool × ℕ)) ((List ℕ × List ℕ) × List ℕ)
      (prodBitEncoding graphBits witnessBits) pathWitnessBits := by
  let I := prodBitEncoding graphBits witnessBits
  let G := projectFirst graphBits witnessBits
  let u := (projectFirst pathBits natBitEncoding).comp (projectSecond graphBits witnessBits)
  let r := (projectSecond pathBits natBitEncoding).comp (projectSecond graphBits witnessBits)
  let nb := (mulConstProgram (colourBits q)).comp (unaryToBinary.comp (vertexCountProgram.comp G))
  let R := (takeFramedList boolBitEncoding).comp (nb.fanout u)
  let v := (dropVariableFramedList boolBitEncoding).comp (nb.fanout u)
  let cols := (projectFirst (listBitEncoding natBitEncoding) natBitEncoding).comp
    ((decodeWitnessProgram C).comp (G.fanout (R.fanout (constant I natBitEncoding 0))))
  let idx := (decodeIndicesProgram P.field.dimension).comp ((edgeCountProgram.comp G).fanout v)
  let fa := natAbsListProgram.comp ((factorsProgram P j).comp (G.fanout (cols.fanout idx)))
  exact (cols.fanout idx).fanout (mixedDigitsProgram.comp (fa.fanout r))

/-- From colours, indices and residues, the leaf and the rank. -/
noncomputable def encodePathProgram :
    Program (PlaneGraphInput × ((List ℕ × List ℕ) × List ℕ)) (List Bool × ℕ)
      (prodBitEncoding graphBits pathWitnessBits) witnessBits := by
  let I := prodBitEncoding graphBits pathWitnessBits
  let G := projectFirst graphBits pathWitnessBits
  let ci := (projectFirst colIdxBits (listBitEncoding natBitEncoding)).comp
      (projectSecond graphBits pathWitnessBits)
  let res := (projectSecond colIdxBits (listBitEncoding natBitEncoding)).comp
      (projectSecond graphBits pathWitnessBits)
  let cols := (projectFirst (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)).comp
      ci
  let idx := (projectSecond (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)).comp
      ci
  let enc := (projectFirst pathBits natBitEncoding).comp
    ((encodeWitnessProgram C).comp (G.fanout (cols.fanout (constant I natBitEncoding 0))))
  let leaf := (appendFramedList boolBitEncoding).comp
      (enc.fanout ((indexCodeProgram P.field.dimension).comp idx))
  let fa := natAbsListProgram.comp ((factorsProgram P j).comp (G.fanout ci))
  exact leaf.fanout (mixedValueProgram.comp (fa.fanout res))

theorem decodePathProgram_leaf (G : PlaneGraphInput) (σ : Fin G.val.vertices → Fin q)
    (p : Fin G.val.edges.length → Fin P.field.dimension) (r : ℕ) :
    (decodePathProgram C).run (G, (pathLeaf P G (C.order.run G) σ p, r)) =
      ((colourList σ, indexList p), mixedDigits ((pathFactors P j G σ p).map Int.natAbs) r) := by
  have ho := C.order_isReadingOrder G
  have hR := readCode_length ho σ
  simp only [decodePathProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    mulConstProgram_run, unaryToBinary_run, vertexCountProgram_run, takeFramedList_run,
    dropVariableFramedList_run, constant_run, edgeCountProgram_run, pathLeaf]
  rw [List.take_left' hR, List.drop_left' hR, decodeWitnessProgram_run C G _ _ hR,
      decodeColours_readCode ho,
    decodeIndicesProgram_run _ _ _ (by rw [length_indexCode, indexList, List.length_ofFn]),
    decodeIndices_indexCode]
  rw [factorsProgram_run P j G (List.ofFn fun v => (σ v : ℕ)) (indexList p) (by simp [indexList]),
    natAbsListProgram_run, mixedDigitsProgram_run,
    show (List.ofFn fun v => (σ v : ℕ)) = colourList σ from rfl, colTables_colourList]
  rfl

theorem encodePathProgram_run (G : PlaneGraphInput) (σ : Fin G.val.vertices → Fin q)
    (p : Fin G.val.edges.length → Fin P.field.dimension) (res : List ℕ)
    (hres : res.length = (pathFactors P j G σ p).length) :
    (encodePathProgram C).run (G, ((colourList σ, indexList p), res)) =
      (pathLeaf P G (C.order.run G) σ p, mixedValue
          ((pathFactors P j G σ p).map Int.natAbs) res) := by
  have ho := C.order_isReadingOrder G
  simp only [encodePathProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    constant_run, encodeWitnessProgram_run, appendFramedList_run, indexCodeProgram_run]
  rw [factorsProgram_run P j G (colourList σ) (indexList p) (by simp [indexList]),
      natAbsListProgram_run,
    colTables_colourList]
  rw [show encodeColours q G.val.vertices (C.order.run G) (colourList σ) =
      readCode G.val.vertices (C.order.run G) σ from encodeColours_ofFn ho σ]
  rw [mixedValueProgram_run _ _ (by rw [List.length_map]; exact hres)]
  rfl

theorem mem_residueTuples (Fs : List ℤ) (res : List ℕ) :
    res ∈ residueTuples Fs ↔ ∃ r < (Fs.map Int.natAbs).prod, res = mixedDigits
        (Fs.map Int.natAbs) r := by
  simp only [residueTuples, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩

theorem residue_length {Fs : List ℤ} {res : List ℕ} (h : res ∈ residueTuples Fs) : res.length =
    Fs.length := by
  obtain ⟨r, hr, rfl⟩ := (mem_residueTuples Fs res).mp h
  have := (mixedDigits_fit hr).length_eq
  simpa using this

theorem prefixSum_path_additive (G : PlaneGraphInput) :
    Additive (readAt (pathPrefixProgram C) G)
        ((pathDepthProgram q P.field.dimension).run G).length := by
  rw [pathDepthProgram_length]
  intro u hu
  simp only [readAt]
  rw [pathPrefixProgram_run C G u hu.le, pathPrefixProgram_run C G _ (by simp; omega),
    pathPrefixProgram_run C G _ (by simp; omega)]
  exact pathSum_additive P j G (C.order_isReadingOrder G) u hu

theorem prefixWitnesses_pathLeaf (pos : Bool) (G : PlaneGraphInput) (w : List Bool × ℕ) :
    w ∈ prefixWitnesses (pathPrefixProgram C) (pathDepthProgram q P.field.dimension) pos G ↔
      ∃ (σ : Fin G.val.vertices → Fin q) (p : Fin G.val.edges.length → Fin P.field.dimension),
        w = (pathLeaf P G (C.order.run G) σ p, w.2) ∧
        (if pos then 0 < pathWeightAt P j G (σ, p) else pathWeightAt P j G (σ, p) < 0) ∧
        w.2 < (pathWeightAt P j G (σ, p)).natAbs := by
  have ho := C.order_isReadingOrder G
  rw [prefixWitnesses, mem_leafWitnesses, pathDepthProgram_length]
  constructor
  · rintro ⟨⟨hl, hr⟩, hs⟩
    simp only [readAt] at hr hs
    rw [pathPrefixProgram_run C G _ hl.le] at hr hs
    by_cases hex : ∃ σ p, w.1 = pathLeaf P G (C.order.run G) σ p
    · obtain ⟨σ, p, hσ⟩ := hex
      rw [hσ, pathSum_leaf P j G ho] at hr hs
      exact ⟨σ, p, by rw [← hσ], hs, hr⟩
    · simp only [not_exists] at hex
      rw [pathSum_leaf_eq_zero P j G ho _ hl hex] at hr
      simp at hr
  · rintro ⟨σ, p, hw, hs, hr⟩
    have hl : w.1.length = pathDepth P G := by rw [hw]; exact pathLeaf_length P G ho σ p
    refine ⟨⟨hl, ?_⟩, ?_⟩
    · simp only [readAt]; rw [pathPrefixProgram_run C G _ hl.le, hw, pathSum_leaf P j G ho];
          exact hr
    · simp only [readAt]; rw [pathPrefixProgram_run C G _ hl.le, hw, pathSum_leaf P j G ho];
          exact hs

theorem prod_natAbs_pathFactors (G : PlaneGraphInput) (σ : Fin G.val.vertices → Fin q)
    (p : Fin G.val.edges.length → Fin P.field.dimension) :
    ((pathFactors P j G σ p).map Int.natAbs).prod = (pathWeightAt P j G (σ, p)).natAbs := by
  rw [← natAbs_list_prod, prod_pathFactors]; rfl

theorem path_signed_bijection :
    SignedBijection (prefixWitnesses (pathPrefixProgram C)
        (pathDepthProgram q P.field.dimension) true)
      (prefixWitnesses (pathPrefixProgram C) (pathDepthProgram q P.field.dimension) false)
      (pathWitnesses P j true) (pathWitnesses P j false)
      (decodePathProgram C).run (encodePathProgram C).run := by
  have fwd : ∀ pos G (w : List Bool × ℕ),
      w ∈ prefixWitnesses (pathPrefixProgram C) (pathDepthProgram q P.field.dimension) pos G →
      (decodePathProgram C).run (G, w) ∈ pathWitnesses P j pos G ∧
        (encodePathProgram C).run (G, (decodePathProgram C).run (G, w)) = w := by
    intro pos G w hw
    obtain ⟨σ, p, hw1, hs, hr⟩ := (prefixWitnesses_pathLeaf C pos G w).mp hw
    have hr' : w.2 < ((pathFactors P j G σ p).map Int.natAbs).prod := by
      rw [prod_natAbs_pathFactors]; exact hr
    rw [hw1, decodePathProgram_leaf]
    refine ⟨(mem_pathWitnesses P j pos G _).mpr
        ⟨σ, p, rfl, hs, (mem_residueTuples _ _).mpr ⟨w.2, hr', rfl⟩⟩, ?_⟩
    rw [encodePathProgram_run C G σ p _ (by simpa using (mixedDigits_fit hr').length_eq),
      mixedValue_mixedDigits hr']
  have bwd : ∀ pos G (w : (List ℕ × List ℕ) × List ℕ), w ∈ pathWitnesses P j pos G →
      (encodePathProgram C).run (G, w) ∈
          prefixWitnesses (pathPrefixProgram C) (pathDepthProgram q P.field.dimension) pos G ∧
        (decodePathProgram C).run (G, (encodePathProgram C).run (G, w)) = w := by
    intro pos G w hw
    obtain ⟨σ, p, hw1, hs, hres⟩ := (mem_pathWitnesses P j pos G w).mp hw
    obtain ⟨r, hr, hrd⟩ := (mem_residueTuples _ _).mp hres
    have hw' : w = ((colourList σ, indexList p), w.2) := by rw [← hw1]
    rw [hw', encodePathProgram_run C G σ p _ (residue_length hres), hrd, mixedValue_mixedDigits hr]
    refine ⟨(prefixWitnesses_pathLeaf C pos G _).mpr ⟨σ, p, rfl, hs, by
      rw [← prod_natAbs_pathFactors]; exact hr⟩, ?_⟩
    rw [decodePathProgram_leaf]
  refine ⟨fun G w hw => (fwd true G w hw).1, fun G w hw => (fwd false G w hw).1,
    fun G w hw => (bwd true G w hw).1, fun G w hw => (bwd false G w hw).1, ?_, ?_⟩
  · intro G w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact (fwd true G w h).2
    · exact (fwd false G w h).2
  · intro G w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact (bwd true G w h).2
    · exact (bwd false G w h).2

/-- **The native path witnesses of a coordinate have a direct pairing**, given
polynomial-time prefix sums of the colour weights in a reading order. -/
noncomputable def pathDirectPairing :
    DirectPairing graphBits pathWitnessBits (pathWitnesses P j true) (pathWitnesses P j false) :=
  (prefixDirectPairing (pathPrefixProgram C) (pathDepthProgram q P.field.dimension)
    (prefixSum_path_additive C)).transport
    (decodePathProgram C).run (encodePathProgram C).run
    (decodePathProgram C).polytime (encodePathProgram C).polytime (path_signed_bijection C)

end SymPlGH.Paper.Witnesses
