module

public import SymPlGH.Paper.RealHadamard.PrefixSumsStageEval

/-!
# The prefix sums of the label stage

For Lemma 49.4: the label stage. Outside the zero case, the zero sheet with classes read at
the first `j + 1` vertices of the reverse elimination order (the `j`-th one with class `d`) is
the product of the class ratios times the pinned value of the representatives, which the scalar
split computes from the core prefix sum at the boundary of position `j` (`sheetSum_label`).
With all word bits read, the Ising sums are explicit (`isingSums_allPinned`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses SymPlGH.Paper.Example
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted.TwoPrimaryMarkLift
open scoped BigOperators

variable {F : ExactFieldPresentation} {l' r' q m n : ℕ} {D : TwinPhaseCompletionData F l' r' q q}
  {row column : Fin q ≃ Fin m × Fin n} {H : Matrix (Fin n) (Fin n) ℤ}
  (SP : ScalarSplit D row column H) (hH : IsRealHadamard H) (g : PlaneInput)

/-- The core prefix sum of the flat graph at step `k` of its greedy run, with the two-power labels
`βl` and the unread vertices `Ul`. -/
def corePrefix (k : ℕ) (βl Ul : List ℕ) : ℤ :=
  (prefixSumProgram hH).run (((flatCode g.val).edges, List.ofFn (flatSide g.val)),
    (greedyRun (flatCode g.val).vertices (flatCode g.val).edges, (k, (βl, Ul))))

/-- **The pinned value of the zero sheet from the scalar split**: the reference divisors of the
free vertices, the odd quadratic sum, the vertex scalars and the core prefix sum. -/
def sheetFormula (pL : Fin g.val.leftVertices → Option (Fin l')) (pR : Fin g.val.rightVertices → Option (Fin r'))
    (k : ℕ) (βl Ul : List ℕ) : F.K :=
  pinnedFactor D (pinInput D g pL pR) *
    Mul.mul (α := F.K) (oddGraphValue SP.fields (pinnedResidueInput D (pinInput D g pL pR)).val)
      (((∏ i, leftScalar D SP.lift.period.power SP.sL (pinInput D g pL pR) i) *
          ∏ j, rightScalar D SP.lift.period.power SP.sR (pinInput D g pL pR) j) *
        ((corePrefix hH g k βl Ul : ℤ) : F.K))

/-- **The pinned value at a boundary of the run.** If the pins are exactly at the present
vertices after `k` steps of the full greedy run other than the unread `U`, and `β` gives the
two-power labels of their classes, the pinned value is `sheetFormula`. -/
theorem pinnedPhysicalValue_eq_sheetFormula
    {ss : List (EulerStep (Fin (flatCode g.val).vertices) (Fin (flatCode g.val).edges.length))}
    (hcode : greedyRun (flatCode g.val).vertices (flatCode g.val).edges = ss.map EulerStep.code)
    (hss : FlatState.LegalRun ((flatCode g.val).toGraph (flatCode_valid (Classical.choose g.property)))
      FlatState.initial ss)
    (pL : Fin g.val.leftVertices → Option (Fin l')) (pR : Fin g.val.rightVertices → Option (Fin r'))
    (β : Fin (flatCode g.val).vertices → Fin n) (k : ℕ) (U : List (Fin (flatCode g.val).vertices))
    (hU : U.Nodup) (hUA : ∀ u ∈ U, u ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive)
    (hlen : U.length ≤ 2)
    (pinsL : ∀ i, Fin.castAdd _ i ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive \ U.toFinset ↔
      (pL i).isSome)
    (pinsR : ∀ j, Fin.natAdd _ j ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive \ U.toFinset ↔
      (pR j).isSome)
    (labelL : ∀ i x, pL i = some x → β (Fin.castAdd _ i) = (row (D.leftClass x)).2)
    (labelR : ∀ j x, pR j = some x → β (Fin.natAdd _ j) = (column (D.rightClass x)).2) :
    pinnedPhysicalValue D (pinInput D g pL pR) =
      sheetFormula SP hH g pL pR k (List.ofFn fun y => (β y).val) (U.map Fin.val) := by
  have h := SP.prefix_sum hH (pinInput D g pL pR) β k U hss hU hUA hlen
    (fun i => (pinsL i).trans (iff_of_eq (congrArg (fun o => o.isSome = true)
      (leftPin_pinInput D g pL pR i).symm)))
    (fun j => (pinsR j).trans (iff_of_eq (congrArg (fun o => o.isSome = true)
      (rightPin_pinInput D g pL pR j).symm)))
    (fun i x hx => labelL i x (by rw [← leftPin_pinInput D g pL pR i]; exact hx))
    (fun j x hx => labelR j x (by rw [← rightPin_pinInput D g pL pR j]; exact hx))
  rw [h]
  unfold sheetFormula corePrefix
  rw [hcode]
  rfl

/-! ### The label stage at a boundary -/

theorem mem_take_iff_idxOf {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) {a : α} (ha : a ∈ l)
    (k : ℕ) : a ∈ l.take k ↔ l.idxOf a < k := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp h
    rw [hl.idxOf_getElem]
    omega
  · intro h
    exact List.mem_take_iff_getElem.mpr ⟨l.idxOf a, by
      have := List.idxOf_lt_length_of_mem ha; omega, List.getElem_idxOf _⟩

theorem idxOf_map_val_eq {N : ℕ} {ord : List (Fin N)} (hnd : ord.Nodup) (v : Fin N) (hv : v ∈ ord) :
    (ord.map Fin.val).idxOf v.val = ord.idxOf v := by
  have hi := List.idxOf_lt_length_of_mem hv
  have := idxOf_map_val hnd (ord.idxOf v) hi
  rwa [List.getElem_idxOf] at this

theorem isSome_bind_iff {α β : Type} (o : Option α) (f : α → Option β)
    (h : ∀ c, o = some c → (f c).isSome) : (o.bind f).isSome ↔ o.isSome := by
  cases o with
  | none => simp
  | some c => simpa using h c rfl

theorem bind_classRep_eq {n : ℕ} {cls : Fin n → Fin q} {o : Option (Fin q)} {y : Fin n}
    (h : o.bind (classRep cls) = some y) : ∃ c, o = some c ∧ cls y = c := by
  cases o with
  | none => simp at h
  | some c => exact ⟨c, rfl, classRep_class (by simpa using h)⟩

/-- The two-power labels of the classes read by a node of the label stage. -/
def labelBeta (c₀ : Fin q) (orderC : List ℕ) (x : List Bool) (d : Fin q) (nL N : ℕ) : List ℕ :=
  List.ofFn fun y : Fin N =>
    if y.val < nL then ((row ((labelPin orderC (q + 1) x d y.val).getD c₀)).2 : ℕ)
    else ((column ((labelPin orderC (q + 1) x d y.val).getD c₀)).2 : ℕ)

/-- **The zero sheet at a node of the label stage** (for Lemma 49.4, the label stage): with the
classes read at the first `j + 1` vertices of the reverse elimination order (class `d` at the
last), the class ratios times the sheet pinned at representatives are the class ratios times
`sheetFormula` at the boundary of position `j` of the greedy run. -/
theorem ratio_sheet_label (c₀ : Fin q)
    {ss : List (EulerStep (Fin (flatCode g.val).vertices) (Fin (flatCode g.val).edges.length))}
    (hcode : greedyRun (flatCode g.val).vertices (flatCode g.val).edges = ss.map EulerStep.code)
    (hss : FlatState.LegalRun ((flatCode g.val).toGraph (flatCode_valid (Classical.choose g.property)))
      FlatState.initial ss)
    (hfull : (FlatState.initial.run ss : FlatState _ _).alive = ∅)
    (x : List Bool) (hval : LabelsValid (q + 1) q x)
    (hj : x.length / (q + 1) < g.val.leftVertices + g.val.rightVertices) (d : Fin q) (ρ : F.K)
    (hρ : (∃ (a : Fin g.val.leftVertices) (c₁ : Fin q), labelPin (orderC g) (q + 1) x d (Fin.castAdd g.val.rightVertices a).val = some c₁ ∧
          classRep D.leftClass c₁ = none) ∨
        (∃ (b : Fin g.val.rightVertices) (c₁ : Fin q), labelPin (orderC g) (q + 1) x d (Fin.natAdd g.val.leftVertices b).val = some c₁ ∧
          classRep D.rightClass c₁ = none) → ρ = 0) :
    ρ * sheetPhys D (edgeLeft g) (edgeRight g)
        (fun a => RepRestrict D.leftClass (labelPin (orderC g) (q + 1) x d (Fin.castAdd g.val.rightVertices a).val))
        (fun b => RepRestrict D.rightClass (labelPin (orderC g) (q + 1) x d (Fin.natAdd g.val.leftVertices b).val)) =
      ρ * sheetFormula SP hH g
        (repPins D.leftClass fun a => labelPin (orderC g) (q + 1) x d (Fin.castAdd g.val.rightVertices a).val)
        (repPins D.rightClass fun b => labelPin (orderC g) (q + 1) x d (Fin.natAdd g.val.leftVertices b).val)
        (codeBoundary (greedyRun (flatCode g.val).vertices (flatCode g.val).edges) (x.length / (q + 1)))
        (labelBeta (row := row) (column := column) c₀ (orderC g) x d g.val.leftVertices
          (g.val.leftVertices + g.val.rightVertices))
        (codeUnread (greedyRun (flatCode g.val).vertices (flatCode g.val).edges) (x.length / (q + 1))) := by
  rw [ratio_sheetPhys_eq_pinned D g _ _ ρ hρ]
  by_cases hall : (∀ (a : Fin g.val.leftVertices) c₁, labelPin (orderC g) (q + 1) x d (Fin.castAdd g.val.rightVertices a).val = some c₁ →
        (classRep D.leftClass c₁).isSome) ∧
      (∀ (b : Fin g.val.rightVertices) c₁, labelPin (orderC g) (q + 1) x d (Fin.natAdd g.val.leftVertices b).val = some c₁ →
        (classRep D.rightClass c₁).isSome)
  swap
  · rw [hρ ?_, zero_mul, zero_mul]
    by_contra hc
    push Not at hc
    apply hall
    refine ⟨fun a c₁ h => ?_, fun b c₁ h => ?_⟩
    · cases hr : classRep D.leftClass c₁ with
      | none => exact absurd hr (hc.1 a c₁ h)
      | some _ => rfl
    · cases hr : classRep D.rightClass c₁ with
      | none => exact absurd hr (hc.2 b c₁ h)
      | some _ => rfl
  congr 1
  set ord := readingOrder ss with hord
  set j := x.length / (q + 1) with hjdef
  have hnd := readingOrder_nodup hss
  have hlen := readingOrder_length hss hfull
  have hall' := mem_readingOrder hss hfull
  have hoC : orderC g = ord.map Fin.val := orderC_eq_of_full g hcode hss hfull
  have hjo : j < ord.length := by rw [hlen]; exact hj
  have hT := take_append_unreadAt ss hjo
  have hndT : (ord.take (j + 1) ++ unreadAt ss j).Nodup := by
    rw [hT]
    exact List.nodup_reverse.mpr (List.Nodup.sublist (flatMap_sublist_drop _ ss _) hss.alive_split.2.2)
  set k := boundaryOf ss j with hk
  set U := unreadAt ss j with hU
  have hAk : (FlatState.initial.run (ss.take k) : FlatState _ _).alive = (ord.take (j + 1) ++ U).toFinset := by
    rw [hss.alive_take hfull k, hT, List.toFinset_reverse]
  have hsd : (FlatState.initial.run (ss.take k) : FlatState _ _).alive \ U.toFinset =
      (ord.take (j + 1)).toFinset := by
    rw [hAk]
    exact toFinset_sdiff_of_nodup hndT
  have hUnd : U.Nodup := (List.nodup_append.mp hndT).2.1
  have hUA : ∀ y ∈ U, y ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive := by
    intro y hy
    rw [hAk]
    simp [hy]
  have hUlen : U.length ≤ 2 := unreadAt_length_le ss hjo
  -- the read vertices
  have hidx : ∀ v : Fin (flatCode g.val).vertices, (orderC g).idxOf v.val = ord.idxOf v := fun v => by
    rw [hoC, idxOf_map_val_eq hnd v (hall' v)]
  have hread : ∀ v : Fin (flatCode g.val).vertices,
      v ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive \ U.toFinset ↔
        (labelPin (orderC g) (q + 1) x d v.val).isSome := by
    intro v
    rw [hsd, List.mem_toFinset, mem_take_iff_idxOf hnd (hall' v), ← hidx]
    unfold labelPin
    by_cases h1 : (orderC g).idxOf v.val < j
    · rw [ite_eq_left h1, dite_eq_left (hval _ h1).2]
      simp only [Option.isSome_some]
      exact iff_of_true (by omega) trivial
    · by_cases h2 : (orderC g).idxOf v.val = j
      · rw [ite_eq_right h1, ite_eq_left h2]
        simp only [Option.isSome_some]
        exact iff_of_true (by omega) trivial
      · rw [ite_eq_right h1, ite_eq_right h2]
        simp only [Option.isSome_none, Bool.false_eq_true]
        exact iff_of_false (by omega) id
  have hβ := pinnedPhysicalValue_eq_sheetFormula SP hH g hcode hss
    (repPins D.leftClass fun a => labelPin (orderC g) (q + 1) x d (Fin.castAdd g.val.rightVertices a).val)
    (repPins D.rightClass fun b => labelPin (orderC g) (q + 1) x d (Fin.natAdd g.val.leftVertices b).val)
    (fun y => if y.val < g.val.leftVertices then (row ((labelPin (orderC g) (q + 1) x d y.val).getD c₀)).2
      else (column ((labelPin (orderC g) (q + 1) x d y.val).getD c₀)).2) k U hUnd hUA hUlen
    (fun i => by
      rw [hread]
      exact (isSome_bind_iff _ _ (hall.1 i)).symm)
    (fun j' => by
      rw [hread]
      exact (isSome_bind_iff _ _ (hall.2 j')).symm)
    (fun i y hy => by
      obtain ⟨c, hc, hyc⟩ := bind_classRep_eq hy
      simp only [Fin.val_castAdd] at hc ⊢
      rw [ite_eq_left i.2, hc, Option.getD_some, hyc])
    (fun j' y hy => by
      obtain ⟨c, hc, hyc⟩ := bind_classRep_eq hy
      simp only [Fin.val_natAdd] at hc ⊢
      rw [ite_eq_right (by omega), hc, Option.getD_some, hyc])
  rw [hβ, hcode, codeBoundary_map, codeUnread_map]
  congr 1
  unfold labelBeta
  congr 1
  funext y
  split_ifs <;> rfl

end SymPlGH.Paper.RealHadamard
