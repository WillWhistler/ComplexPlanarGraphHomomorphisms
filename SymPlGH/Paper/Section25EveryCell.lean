module

public import SymPlGH.Paper.Section25MatchedBitVectors
public import SymPlGH.Paper.Classification.ReductionTransfers

/-!
# Theorem 25.5 for every cell

Theorem 25.5 of the paper, last sentence: the problem of every cell `(s, s')` of a matrix `B̂`
without magnitudes, with a factorisation with the sign law in which no coupling is `±i`,
reduces to that of `B̂`; so the problem of the cell is in FP if that of `B̂` is, and the problem
of `B̂` is `#P`-hard if that of the cell is. The problems are the bipartite problems; for a
nonbipartite block the same holds for the problems `Pl-GH` of `B̂` and of its cells `(s, s)`.

The cell `(s, s')` is the block of `B̂` on the rows of bit vector `s` and the columns of bit
vector `s'`, read through enumerations `rows`, `cols` of these colours.

* `nonempty_matchedCellQuery`: the cell `(s, s + b_*)` is a component of the support of the
  masked block `B̂_*` (Step 2 of the proof, at the root of bit vector `s`).
* `translatedCellQuery`: Step 1 of the proof: on the rows of one bit vector `s`, the cell
  `(s, u)` reduces to the cell `(s, u')`, the two values differing by a factor computed from the
  degrees, by the sign law.
* `cellAtQuery_bipartite`, `theorem25_5_cell_bipartite`: the bipartite problems.
* `cellPresentation`, `cellAtQuery_ordinary`, `theorem25_5_cell_ordinary`: the problems `Pl-GH` of
  a nonbipartite block and its cells `(s, s)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open PlanarHom.RootedRestriction
open scoped Classical

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

set_option backward.isDefEq.respectTransparency false in
/-- The cell `(s, s + b)`, the block of `B` on the rows of bit vector `s` and the columns of bit
vector `s + b`, has an exact finite query to the masked block `B ⊙ [s' = s + b]`: it is one
component of its support. -/
theorem nonempty_matchedCellQuery (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation A) (x0 : Fin l) (s : G.Axis → Bool) (zeroFree : ∀ i j, B i j ≠ 0) (b : G.Axis → Bool)
    (dist : Fin l → Fin r → ℕ)
    (hdist : ∀ x y, dist x y = 0 ↔ G.rightWord y = fun j => xor (G.leftWord x j) (b j))
    (E : ExactFieldPresentation) (block : Fin l → Fin r → E.K)
    (read : ∀ i j, E.intoQbar (block i j) = if dist i j = 0 then F.intoQbar (B i j) else 0)
    {m n : ℕ} (rows : Fin m ≃ {x // G.leftWord x = s})
    (cols : Fin n ≃ {y // G.rightWord y = fun j => xor (s j) (b j)}) :
    Nonempty (PublicFiniteQuery
      (unmarkedPresentation F fun i j => B (rows i).val (cols j).val).symmetricBlockPresentation
      (unmarkedPresentation E block).symmetricBlockPresentation) := by
  let P := unmarkedPresentation E block
  let target := P.symmetricBlockPresentation
  let left : Fin l → G.Axis → Bool := G.leftWord
  let right : Fin r → G.Axis → Bool := fun y j => xor (G.rightWord y j) (b j)
  let site : G.Axis → Bool := s
  have matched (x : Fin l) (y : Fin r) :
      (G.rightWord y = fun j => xor (G.leftWord x j) (b j)) ↔ left x = right y := by
    constructor
    · intro h
      funext j
      simp only [left, right, h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · intro h
      funext j
      have := congrFun h j
      simp only [left, right] at this
      rw [this, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have support (x : Fin l) (y : Fin r) : P.block x y ≠ 0 ↔ left x = right y := by
    change block x y ≠ 0 ↔ _
    rw [← map_ne_zero E.intoQbar, read, ← matched, ← hdist]
    by_cases h : dist x y = 0
    · simp only [h, ite_true, iff_true]
      exact (map_ne_zero F.intoQbar).mpr (zeroFree x y)
    · simp [h]
  obtain ⟨a0, -, ha0⟩ := G.left_onto (G.leftCore x0) site
  obtain ⟨b0, -, hb0⟩ := G.right_onto (G.leftCore x0) (fun j => xor (s j) (b j))
  have atRight : right b0 = site := by
    funext j
    simp only [right, site, hb0, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  obtain ⟨c, hc⟩ := exists_crossSiteComponent P left right support site a0 b0 ha0 atRight
  let S := supportBlockFinset target c
  have members (v : Fin (l + r)) : v ∈ S ↔ jointCrossSite left right v = site :=
    (mem_supportBlockFinset target c v).trans (hc v)
  let child := target.restrictToFinset S
  have q1 := (supportBlockAllFiniteQuery target c).recodeValues (ghPublicAnswerReader E)
    (ghFieldAnswerToPublic E) (ghPublicAnswerReader_run E) (ghFieldAnswerToPublic_run E)
  have rightIff (y : Fin r) :
      (G.rightWord y = fun j => xor (s j) (b j)) ↔ right y = site := by
    constructor
    · intro h
      funext j
      simp only [right, site, h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · intro h
      funext j
      have := congrFun h j
      simp only [right, site] at this
      rw [← this, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  let fibres := jointCrossSiteFibreEquiv left right site S members
  let sides : Fin m ⊕ Fin n ≃ {i // left i = site} ⊕ {j // right j = site} :=
    (rows.trans (Equiv.subtypeEquivRight fun x => Iff.rfl)).sumCongr
      (cols.trans (Equiv.subtypeEquivRight rightIff))
  let rename := finSumFinEquiv.symm.trans (sides.trans (fibres.trans (subsetIndexEquiv S).symm))
  let physical (v : Fin m ⊕ Fin n) : Fin (l + r) :=
    finSumFinEquiv (v.map (fun i => (rows i).val) (fun j => (cols j).val))
  have colour (v : Fin m ⊕ Fin n) :
      subsetColourEmbedding S (rename (finSumFinEquiv v)) = physical v := by
    change (subsetIndexEquiv S ((subsetIndexEquiv S).symm
      (fibres (sides (finSumFinEquiv.symm (finSumFinEquiv v)))))).val = _
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    change (jointCrossSiteFibreEquiv left right site S members (sides v)).val = _
    rw [jointCrossSiteFibreEquiv_val]
    cases v <;> rfl
  let B0 : Fin m → Fin n → F.K := fun i j => B (rows i).val (cols j).val
  have cross (i : Fin m) (j : Fin n) :
      F.intoQbar (B0 i j) = E.intoQbar (block (rows i).val (cols j).val) := by
    rw [read]
    have zero : dist (rows i).val (cols j).val = 0 :=
      (hdist _ _).mpr (by rw [(cols j).property, (rows i).property])
    simp only [zero, ↓reduceIte]
    rfl
  let Q := (unmarkedPresentation F B0).symmetricBlockPresentation
  have table (i j : Fin (m + n)) :
      Q.field.intoQbar (Q.interaction.table i j) =
        child.field.intoQbar (child.interaction.table (rename i) (rename j)) := by
    obtain ⟨u, rfl⟩ := (finSumFinEquiv : _ ≃ _).surjective i
    obtain ⟨v, rfl⟩ := (finSumFinEquiv : _ ≃ _).surjective j
    change _ = E.intoQbar ((target.restrictToFinset S).interaction.table _ _)
    rw [Presentation.restrictToFinset_table, colour, colour]
    change F.intoQbar (symmetricBlock B0 (finSumFinEquiv u) (finSumFinEquiv v)) =
      E.intoQbar (symmetricBlock block (physical u) (physical v))
    rcases u with i | j <;> rcases v with i' | j' <;>
      simp only [physical, Sum.map_inl, Sum.map_inr, symmetricBlock, Equiv.symm_apply_apply,
        map_zero]
    · exact cross i j'
    · exact cross i' j
  obtain ⟨relabel⟩ := Presentation.nonempty_fieldRelabelFiniteQuery Q child rename table
  exact ⟨q1.comp relabel⟩


end SymPlGH.Structure

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.SheetSelector
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.Assembly (EdgeProblem)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (leftDomainEquiv)
open scoped Classical BigOperators

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

set_option backward.isDefEq.respectTransparency false in
/-- Step 1 of the proof of Theorem 25.5, as a reduction: on the rows of one bit vector `s`, the
cell `(s, u)` reduces to the cell `(s, u')`; the two values of a graph differ by a factor computed
from the degrees. -/
theorem translatedCellQuery (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation A) (readA : ∀ x y, A x y = F.complexEmbedding (B x y)) (x0 : Fin l)
    (s u u' : G.Axis → Bool) {m n0 nb : ℕ} (rows : Fin m ≃ {x // G.leftWord x = s})
    (cols0 : Fin n0 ≃ {y // G.rightWord y = u})
    (colsb : Fin nb ≃ {y // G.rightWord y = u'}) :
    Nonempty (PublicFiniteQuery
      (unmarkedPresentation F fun i j => B (rows i).val (cols0 j).val).symmetricBlockPresentation
      (unmarkedPresentation F fun i j => B (rows i).val (colsb j).val).symmetricBlockPresentation) := by
  obtain ⟨E⟩ := G.exists_exact F B readA x0
  obtain ⟨N, Npos, -, right, -, rp, -, rl⟩ := E.exists_periodic_laws
  let ι := E.ι
  let κu : E.L.K := ∏ j, if s j = u j then 1 else E.axis j
  let κu' : E.L.K := ∏ j, if s j = u' j then 1 else E.axis j
  have axisne (j : G.Axis) : E.axis j ≠ 0 := by
    intro h
    apply G.axis_ne_zero j
    rw [← E.axis_read j, h, map_zero]
  have prodne (v : G.Axis → Bool) : (∏ j, if s j = v j then (1 : E.L.K) else E.axis j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by
      split_ifs
      · exact one_ne_zero
      · exact axisne j
  have κune : κu ≠ 0 := prodne u
  let κ : E.L.K := κu' / κu
  have κne : κ ≠ 0 := div_ne_zero (prodne u') κune
  have hκ : E.scale * κu * κ = E.scale * κu' := by
    simp only [κ]; rw [mul_assoc, mul_div_cancel₀ _ κune]
  let ε (d : ℕ) : E.L.K := exactSign (right d) u' * exactSign (right d) u
  have εsq (d : ℕ) : ε d * ε d = 1 := by
    have h1 := exactSign_mul_self (K := E.L.K) (right d) u'
    have h2 := exactSign_mul_self (K := E.L.K) (right d) u
    simp only [ε]
    linear_combination (exactSign (right d) u * exactSign (right d) u : E.L.K) * h1 + h2
  let eq := Fintype.equivFin G.Core
  let core' (a c : Fin (Fintype.card G.Core)) : E.L.K := E.core (eq.symm a) (eq.symm c)
  let P00 := unmarkedPresentation E.L fun i j => ι (B (rows i).val (cols0 j).val)
  let P0b := unmarkedPresentation E.L fun i j => ι (B (rows i).val (colsb j).val)
  have entry0b : (fun i j => ι (B (rows i).val (colsb j).val)) = fun i j =>
      E.scale * κu * κ * E.leftPhase (rows i).val * E.rightPhase (colsb j).val *
        core' (eq (G.leftCore (rows i).val)) (eq (G.rightCore (colsb j).val)) := by
    funext i j
    rw [E.entry B readA, (rows i).property, (colsb j).property, hκ]
    simp only [core', Equiv.symm_apply_apply, κu']
    ring
  have entry00 : (fun i j => ι (B (rows i).val (cols0 j).val)) = fun i j =>
      E.scale * κu * E.leftPhase (rows i).val * E.rightPhase (cols0 j).val *
        core' (eq (G.leftCore (rows i).val)) (eq (G.rightCore (cols0 j).val)) := by
    funext i j
    rw [E.entry B readA, (rows i).property, (cols0 j).property]
    simp only [core', Equiv.symm_apply_apply, κu]
    ring
  have identity (input : PlaneInput) : (show E.L.K from bareValue P0b input) =
      leftDegreeProduct (fun d => κ ^ d) input * rightDegreeProduct ε input *
        (show E.L.K from bareValue P00 input) := by
    change Grid.sortedSum input (fun i j => ι (B (rows i).val (colsb j).val)) = _ *
      Grid.sortedSum input (fun i j => ι (B (rows i).val (cols0 j).val))
    rw [entry0b, entry00]
    refine sortedSum_translate input (fun i => eq (G.leftCore (rows i).val))
      (fun j => eq (G.rightCore (cols0 j).val)) (fun j => eq (G.rightCore (colsb j).val))
      (fun i => E.leftPhase (rows i).val) (fun j => E.rightPhase (cols0 j).val)
      (fun j => E.rightPhase (colsb j).val) (E.scale * κu) κ core' ε fun a d => ?_
    have label (y : Fin r) : eq (G.rightCore y) = a ↔ G.rightCore y = eq.symm a :=
      ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
    simp only [label]
    rw [sum_enumeration_eq_exactMoment G.rightCore G.rightWord E.rightPhase u' colsb,
      sum_enumeration_eq_exactMoment G.rightCore G.rightWord E.rightPhase _ cols0,
      rl d (eq.symm a) u', rl d (eq.symm a) u]
    have h2 := exactSign_mul_self (K := E.L.K) (right d) u
    simp only [ε]
    linear_combination (-(exactMoment G.rightCore G.rightWord E.rightPhase (eq.symm a)
      (fun _ => false) d * exactSign (right d) u')) * h2
  have hvalue (input : PlaneInput) : (show E.L.K from bareValue P00 input) =
      leftDegreeProduct (fun d => κ⁻¹ ^ d) input * rightDegreeProduct ε input *
        (show E.L.K from bareValue P0b input) := by
    rw [identity]
    have left : leftDegreeProduct (fun d => κ⁻¹ ^ d) input *
        leftDegreeProduct (fun d => κ ^ d) input = 1 := by
      unfold leftDegreeProduct
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun v _ => by
        show κ⁻¹ ^ _ * κ ^ _ = 1
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ κne)]
    have rightSq : rightDegreeProduct ε input * rightDegreeProduct ε input = 1 := by
      unfold rightDegreeProduct
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun w _ => εsq _
    linear_combination (-((show E.L.K from bareValue P00 input) * rightDegreeProduct ε input *
      rightDegreeProduct ε input)) * left - (show E.L.K from bareValue P00 input) * rightSq
  have hs : FP BitEncoding.unaryNat (numberFieldEncoding E.L.planarHomBasis) (fun d => κ⁻¹ ^ d) :=
    (residueProfileScalar_polytime E.L.planarHomBasis 1 Nat.one_pos (fun _ : Fin 1 => κ⁻¹)
      (fun _ _ => 1)).congr fun d => by
        simp [residueProfileScalar, PlanarHom.RankOneEvaluationMachine.factor]
  have hu : FP BitEncoding.unaryNat (numberFieldEncoding E.L.planarHomBasis) ε :=
    (residueProfileScalar_polytime E.L.planarHomBasis N Npos (fun _ : Fin 1 => (1 : E.L.K))
      (fun r _ => exactSign (right r.val) u' * exactSign (right r.val) u)).congr fun d => by
        simp only [residueProfileScalar, PlanarHom.RankOneEvaluationMachine.factor,
          Finset.univ_unique, Finset.sum_singleton, one_pow, mul_one, ε]
        rw [← rp d]
  let query := twoShoreDegreeFactorFiniteQuery E.L _ _ hs hu (bareValue P00) (bareValue P0b) hvalue
  let pub : PublicFiniteQuery P00.symmetricBlockPresentation P0b.symmetricBlockPresentation :=
    ((publicBlockForwardFiniteQuery P0b).comp (query.comp (publicBlockReverseFiniteQuery P00))).recodeValues
      (ghPublicAnswerReader E.L) (ghFieldAnswerToPublic E.L)
      (ghPublicAnswerReader_run E.L) (ghFieldAnswerToPublic_run E.L)
  -- the field changes
  let S00 := (unmarkedPresentation F fun i j => B (rows i).val (cols0 j).val).symmetricBlockPresentation
  let S0b := (unmarkedPresentation F fun i j => B (rows i).val (colsb j).val).symmetricBlockPresentation
  obtain ⟨ret, hleft, hret⟩ :=
    PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
      S00.field.planarHomBasis E.L.planarHomBasis ι.toLinearMap ι.injective
  have up : PublicFiniteQuery S00 (S00.mapField E.L ι) :=
    Presentation.originalToMapFieldFiniteQuery S00 E.L ι ret hleft hret
  have down : PublicFiniteQuery (S0b.mapField E.L ι) S0b :=
    Presentation.mapFieldToOriginalFiniteQuery S0b E.L ι
  have e00 : S00.mapField E.L ι = P00.symmetricBlockPresentation :=
    symmetricBlockPresentation_mapField F E.L ι _
  have e0b : S0b.mapField E.L ι = P0b.symmetricBlockPresentation :=
    symmetricBlockPresentation_mapField F E.L ι _
  have up' : PublicFiniteQuery S00 P00.symmetricBlockPresentation := e00 ▸ up
  have down' : PublicFiniteQuery P0b.symmetricBlockPresentation S0b := e0b ▸ down
  exact ⟨down'.comp (pub.comp up')⟩


end SymPlGH.Structure

namespace SymPlGH.Paper.EveryCell

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.SheetSelector
open SymPlGH SymPlGH.Structure SymPlGH.Assembly SymPlGH.Paper.MatchedBitVectors
open PlanarHom.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical

variable {l r : ℕ}

/-- **Theorem 25.5 for the cell `(s, s')`, the bipartite problems, as a reduction.** -/
theorem cellAtQuery_bipartite (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (lifted : (EdgeProblem.sorted F B).Lifted) (reduced : G.Reduced)
    (s s' : G.Axis → Bool) {m n : ℕ} (rows : Fin m ≃ {x // G.leftWord x = s})
    (cols : Fin n ≃ {y // G.rightWord y = s'}) :
    Nonempty (PublicFiniteQuery
      (unmarkedPresentation F fun i j => B (rows i).val (cols j).val).symmetricBlockPresentation
      (unmarkedPresentation F B).symmetricBlockPresentation) := by
  obtain ⟨b, k, hk, -, -, -, E, block, read, ⟨masked⟩⟩ :=
    lemma25_3_4_bipartite F B G lifted reduced
  have hl := lifted.1
  have live := lifted.2.2.1
  let x0 : Fin l := ⟨0, hl⟩
  have zeroFree (i : Fin l) (j : Fin r) : B i j ≠ 0 := fun h =>
    live i j (by simp [EdgeProblem.entry, h])
  have hdist : ∀ x y, k x y = 0 ↔ G.rightWord y = fun j => xor (G.leftWord x j) (b j) :=
    fun x y => hk x y
  have read' : ∀ i j, E.intoQbar (block i j) = if k i j = 0 then F.intoQbar (B i j) else 0 :=
    fun i j => by rw [read]; exact if_congr (hk i j).symm rfl rfl
  let colsM : Fin (Fintype.card {y // G.rightWord y = fun j => xor (s j) (b j)}) ≃
      {y // G.rightWord y = fun j => xor (s j) (b j)} := (Fintype.equivFin _).symm
  obtain ⟨component⟩ := nonempty_matchedCellQuery F B G x0 s zeroFree b k hdist E block read'
    rows colsM
  obtain ⟨translated⟩ := translatedCellQuery F B G (fun _ _ => rfl) x0 s s'
    (fun j => xor (s j) (b j)) rows cols colsM
  exact ⟨masked.comp (component.comp translated)⟩

/-- **Theorem 25.5 for every cell, the bipartite problems.** For every cell `(s, s')` of `B̂`,
the bipartite problem of the cell reduces to that of `B̂`: it is in FP if that of `B̂` is, and
the problem of `B̂` is `#P`-hard if that of the cell is. -/
theorem theorem25_5_cell_bipartite (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (lifted : (EdgeProblem.sorted F B).Lifted) (reduced : G.Reduced)
    (s s' : G.Axis → Bool) {m n : ℕ} (rows : Fin m ≃ {x // G.leftWord x = s})
    (cols : Fin n ≃ {y // G.rightWord y = s'}) :
    Classification.Reduces
        (unmarkedPresentation F fun i j => B (rows i).val (cols j).val).symmetricBlockPresentation
        (unmarkedPresentation F B).symmetricBlockPresentation ∧
      (HasPolynomialTimeAlgorithm (unmarkedPresentation F B).symmetricBlockPresentation →
        HasPolynomialTimeAlgorithm
          (unmarkedPresentation F fun i j => B (rows i).val (cols j).val).symmetricBlockPresentation) ∧
      (IsTuringHard
          (unmarkedPresentation F fun i j => B (rows i).val (cols j).val).symmetricBlockPresentation →
        IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation) := by
  have h := Classification.reduces_of_nonempty
    (cellAtQuery_bipartite F B G lifted reduced s s' rows cols)
  exact ⟨h, h.hasPolynomialTimeAlgorithm, h.isTuringHard⟩

/-- The cell `(s, s)` of a symmetric matrix, a symmetric matrix on the colours of bit vector
`s`. -/
def cellPresentation {q : ℕ} (P : Presentation q) {E : Type} (word : Fin q → E → Bool)
    (s : E → Bool) {m : ℕ} (rows : Fin m ≃ {x // word x = s}) : Presentation m :=
  ⟨P.field, ⟨fun i j => P.interaction.table (rows i).val (rows j).val,
    fun _ _ => P.interaction.symmetric _ _⟩⟩

/-- **Theorem 25.5 for the cell `(s, s)`, the problems `Pl-GH` of a nonbipartite block, as a
reduction.** -/
theorem cellAtQuery_ordinary {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P)))
    (lifted : (EdgeProblem.ordinary P).Lifted) (ordinary : G.IsOrdinary) (reduced : G.Reduced)
    (s : G.Axis → Bool) {m : ℕ} (rows : Fin m ≃ {x // G.leftWord x = s}) :
    Nonempty (PublicFiniteQuery (cellPresentation P G.leftWord s rows) P) := by
  obtain ⟨base, positive, active, distance, zero, member⟩ :=
    SymPlGH.Assembly.ordinaryWordProbe P G lifted ordinary reduced
  have live : ∀ i j, P.interaction.table i j ≠ 0 := fun i j h =>
    lifted.2.2.1 i j (by simp [EdgeProblem.entry, h])
  obtain ⟨x, -, hx⟩ := G.left_onto (G.leftCore ⟨0, lifted.1⟩) s
  let root := x
  let S := sheetColours P G.leftWord root
  have mem (y : Fin q) : y ∈ S ↔ G.leftWord y = s := by
    rw [mem_sheetColours P G.leftWord root live y, hx]
  obtain ⟨query⟩ := nonempty_selectedSheetQuery_of_sheetProbeClosure P G.leftWord live root
    distance zero base positive active member
  let e : Fin m ≃ Fin (Fintype.card (SubsetColour q S)) :=
    (rows.trans (Equiv.subtypeEquivRight fun y => (mem y).symm)).trans (subsetIndexEquiv S).symm
  have embed (i : Fin m) : subsetColourEmbedding S (e i) = (rows i).val := by
    exact congrArg Subtype.val ((subsetIndexEquiv S).apply_symm_apply _)
  have hsame : ∀ input, SymPlGH.GHStatement.value (selectedSheet P G.leftWord root) input =
      SymPlGH.GHStatement.value (cellPresentation P G.leftWord s rows) input := by
    intro input
    let g := input.val.toGraph (Classical.choose input.property)
    change Grid.homSum g (fun a b => P.interaction.table (subsetColourEmbedding S a)
        (subsetColourEmbedding S b)) =
      Grid.homSum g (fun i j => P.interaction.table (rows i).val (rows j).val)
    rw [← Grid.homSum_equiv g e]
    simp only [embed]
  obtain ⟨same⟩ := valueQuery (selectedSheet P G.leftWord root)
    (cellPresentation P G.leftWord s rows) rfl
    (fun input => (heq_of_eq (hsame input)).symm)
  exact ⟨query.comp same⟩

/-- **Theorem 25.5 for every cell, the problems `Pl-GH` of a nonbipartite block.** For every bit
vector `s`, `Pl-GH` of the cell `(s, s)` reduces to `Pl-GH(B̂)`: it is in FP if `Pl-GH(B̂)` is,
and `Pl-GH(B̂)` is `#P`-hard if `Pl-GH` of the cell is. -/
theorem theorem25_5_cell_ordinary {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P)))
    (lifted : (EdgeProblem.ordinary P).Lifted) (ordinary : G.IsOrdinary) (reduced : G.Reduced)
    (s : G.Axis → Bool) {m : ℕ} (rows : Fin m ≃ {x // G.leftWord x = s}) :
    Classification.Reduces (cellPresentation P G.leftWord s rows) P ∧
      (HasPolynomialTimeAlgorithm P →
        HasPolynomialTimeAlgorithm (cellPresentation P G.leftWord s rows)) ∧
      (IsTuringHard (cellPresentation P G.leftWord s rows) → IsTuringHard P) := by
  have h := Classification.reduces_of_nonempty
    (cellAtQuery_ordinary P G lifted ordinary reduced s rows)
  exact ⟨h, h.hasPolynomialTimeAlgorithm, h.isTuringHard⟩

end SymPlGH.Paper.EveryCell
