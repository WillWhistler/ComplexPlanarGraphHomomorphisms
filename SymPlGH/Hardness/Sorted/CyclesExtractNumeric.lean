module

public import SymPlGH.Hardness.Sorted.CyclesExtractQuery
public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPlanarCSPRawGeometry
public import SymPlGH.Bridge.Challenge.ChallengeComponentRowOrder

/-!
# The query codes as numeric words

See Lemma 27.12. The query code of chain length `J` is written
from the numeric incidence code by list operations on edge numbers
(`numericQuery`). The only change of order is in the ring edges: the
numeric writer lists them row by row along the variable rotations
(`strandRowsR`), the code of `extractionCode` edge by edge. The two lists
are permutations of each other (`strandRowsR_perm`), so the reordered code
`queryCodeR` is well formed, plane and of the same value
(`queryCodeR_wellFormed`, `queryCodeR_isPlane`, `holant_queryCodeR`), and its
numeric form is the word of the writer (`queryCodeR_toNumeric`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open SymPlGH SymPlGH.Statement SymPlGH.Bridge

/-! ### The numeric writer -/

/-- Ring rows. -/
def nRing (B M E : ℕ) : List NumericRow :=
  (List.range E).map fun e => (B, [e * M + 2, e * M + 1, e * M])

/-- Constraint rows, from the labelled numeric constraint rows. -/
def nCon (B M J : ℕ) (rows : List NumericRow) : List NumericRow :=
  rows.map fun r => (conLab B r.1, r.2.map fun e => e * M + (2 * J + 3))

/-- Seed rows. -/
def nSeed (B M J E : ℕ) : List NumericRow :=
  (List.range E).flatMap fun e =>
    (List.range J).map fun i => (B + 1, [e * M + (2 * i + 3), e * M + (2 * i + 4)])

/-- Nullary rows of the isolated variables. -/
def nIso (B : ℕ) (L : List NumericRow) : List NumericRow :=
  (L.filter fun r => r.2.isEmpty).map fun _ => (B + 4, [])

/-- Ring edges, row by row along the variable rotations. -/
def nStrand (M : ℕ) (L : List NumericRow) : List NumericRow :=
  L.flatMap fun r => (List.range r.2.length).map fun i =>
    (0, [r.2.getD i 0 * M, r.2.getD ((i + r.2.length - 1) % r.2.length) 0 * M + 1])

/-- Chain edges. -/
def nChain (M J E : ℕ) : List NumericRow :=
  (List.range E).flatMap fun e =>
    (List.range (J + 1)).map fun t => (0, [e * M + (2 * t + 2), e * M + (2 * t + 3)])

/-- **The numeric query word** of chain length `J`, from the labelled
numeric constraint rows, the edge count and the numeric variable rows. -/
def numericQuery (B J : ℕ) (rows : List NumericRow) (E : ℕ) (L : List NumericRow) : NumericCode :=
  (E * (2 * J + 4),
    (nRing B (2 * J + 4) E ++ nCon B (2 * J + 4) J rows ++ nSeed B (2 * J + 4) J E ++ nIso B L,
      nStrand (2 * J + 4) L ++ nChain (2 * J + 4) J E))

/-! ### The reordered query code -/

variable (B : ℕ) (Ω : RawCode) (hL : ∀ edge : Fin Ω.edgeCount, (sidePorts Ω.left).count edge = 1)
  (hR : ∀ edge : Fin Ω.edgeCount, (sidePorts Ω.right).count edge = 1) (J : ℕ)

/-- The ring edge at an edge: its tail and the head of the previous edge. -/
def strandOf (e : Fin Ω.edgeCount) : Row (Ω.edgeCount * (2 * J + 4)) :=
  ⟨0, [flagEdge (.inl e), flagEdge (.inr ((nL Ω hL).symm e, none))]⟩

/-- Ring edges listed row by row. -/
def strandRowsR : List (Row (Ω.edgeCount * (2 * J + 4))) :=
  (List.finRange Ω.left.length).flatMap fun v =>
    List.ofFn fun i : Fin (Ω.left.get v).ports.length =>
      ⟨0, [flagEdge (.inl ((Ω.left.get v).ports.get i)),
        flagEdge (.inr ((Ω.left.get v).ports.get ((finRotate _).symm i), none))]⟩

/-- The inverse left rotation moves each port of a variable row back by one. -/
theorem nL_symm_get (v : Fin Ω.left.length) (i : Fin (Ω.left.get v).ports.length) :
    (nL Ω hL).symm ((Ω.left.get v).ports.get i) = (Ω.left.get v).ports.get ((finRotate _).symm i) := by
  rw [Equiv.symm_apply_eq]
  have h := nL_edgeAt Ω hL ⟨v, (finRotate _).symm i⟩
  change _ = edgeAt Ω.left (rotateRowPorts Ω.left ⟨v, (finRotate _).symm i⟩) at h
  rw [show (Ω.left.get v).ports.get ((finRotate _).symm i) = edgeAt Ω.left ⟨v, (finRotate _).symm i⟩
    from rfl, h]
  change _ = (Ω.left.get v).ports.get (finRotate _ ((finRotate _).symm i))
  rw [Equiv.apply_symm_apply]

/-- A flat map over the indices of a list is the flat map over the list. -/
theorem finRange_flatMap_get {α β : Type} (l : List α) (f : α → List β) :
    (List.finRange l.length).flatMap (fun v => f (l.get v)) = l.flatMap f := by
  conv_rhs => rw [← List.map_get_finRange l]
  rw [List.flatMap_map]

/-- The reordered strand rows are the strands of the left side ports. -/
theorem strandRowsR_eq : strandRowsR Ω J = (sidePorts Ω.left).map (strandOf Ω hL J) := by
  have h : ∀ v : Fin Ω.left.length,
      (List.ofFn fun i : Fin (Ω.left.get v).ports.length =>
        (⟨0, [flagEdge (.inl ((Ω.left.get v).ports.get i)),
          flagEdge (.inr ((Ω.left.get v).ports.get ((finRotate _).symm i), none))]⟩ :
            Row (Ω.edgeCount * (2 * J + 4)))) =
        (Ω.left.get v).ports.map (strandOf Ω hL J) := by
    intro v
    conv_rhs => rw [← List.ofFn_get (Ω.left.get v).ports, List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply, strandOf, nL_symm_get]
  unfold strandRowsR sidePorts
  simp only [h]
  rw [finRange_flatMap_get Ω.left (fun r => r.ports.map (strandOf Ω hL J)), List.map_flatMap]

/-- The strand rows are the strands of the edges in order. -/
theorem strandRows_eq : strandRows Ω hL J = (List.finRange Ω.edgeCount).map (strandOf Ω hL J) := by
  unfold strandRows
  rw [List.ofFn_eq_map]
  rfl

/-- The two orders of the ring edges. -/
theorem strandRowsR_perm : (strandRowsR Ω J).Perm (strandRows Ω hL J) := by
  rw [strandRowsR_eq Ω hL J, strandRows_eq Ω hL J]
  refine List.Perm.map _ (List.perm_iff_count.mpr fun a => ?_)
  rw [hL a]
  exact (List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange a)).symm

/-- **The reordered query code.** -/
def queryCodeR : RawCode :=
  { queryCode B Ω hL J with right := strandRowsR Ω J ++ chainRows Ω J }

/-- The right rows of the reordered query code are a permutation of those of the query code. -/
theorem queryCodeR_right_perm : (queryCodeR B Ω hL J).right.Perm (queryCode B Ω hL J).right :=
  (strandRowsR_perm Ω hL J).append_right _

include hR in
/-- The reordered query code of a plane incidence code is plane. -/
theorem queryCodeR_isPlane (hplane : Ω.IsPlane) : (queryCodeR B Ω hL J).IsPlane :=
  isPlane_withRightRows_of_perm (queryCode B Ω hL J) _ (queryCodeR_right_perm B Ω hL J)
    (extractionCode_isPlane Ω hL hR J _ _ _ _ hplane)

/-- The reordered query code is well formed whenever the query code is. -/
theorem queryCodeR_wellFormed {K : Type} {d : ℕ} (P : Palette K d)
    (h : (queryCode B Ω hL J).WellFormed P) : (queryCodeR B Ω hL J).WellFormed P := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hp := queryCodeR_right_perm B Ω hL J
  refine ⟨h1, fun row hrow => h2 row (hp.mem_iff.mp hrow), h3, fun x => ?_⟩
  rw [← h4 x]
  exact (hp.flatMap_right Row.ports).count_eq x

/-- The reordered query code has the same Holant value as the query code. -/
theorem holant_queryCodeR {K : Type} [CommSemiring K] {d : ℕ} (P : Palette K d) :
    holant P (queryCodeR B Ω hL J) = holant P (queryCode B Ω hL J) :=
  holant_rowPerm P _ _ _ _ (List.Perm.refl _) (queryCodeR_right_perm B Ω hL J)


/-! ### The numeric form of the reordered code -/

/-- The list of `g i` over `i < n` is the map of `g` over `range n`. -/
theorem ofFn_val_eq_range_map {α : Type} {n : ℕ} (g : ℕ → α) :
    List.ofFn (fun i : Fin n => g i.val) = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp

/-- The inverse rotation of `Fin n` sends `i` to `(i + n - 1) mod n`. -/
theorem finRotate_symm_val {n : ℕ} (i : Fin n) :
    ((finRotate n).symm i).val = (i.val + n - 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  set k := (finRotate (n + 1)).symm i with hk
  have h : finRotate (n + 1) k = i := by simp [hk]
  have hv := congrArg Fin.val h
  rw [coe_finRotate] at hv
  have hklt := k.isLt
  split_ifs at hv with hl
  · rw [← hv, hl]
    simp only [Fin.val_last, Nat.zero_add, Nat.add_sub_cancel]
    exact (Nat.mod_eq_of_lt (Nat.lt_succ_self n)).symm
  · rw [← hv, show k.val + 1 + (n + 1) - 1 = k.val + (n + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hklt]

/-- The marked flag of an edge `e` is numbered `e (2 j + 4)`. -/
theorem flagEdge_val_inl {E j : ℕ} (e : Fin E) : (flagEdge (j := j) (.inl e)).val = e.val * (2 * j + 4) := rfl

/-- The head flag of an edge `e` is numbered `e (2 j + 4) + 1`. -/
theorem flagEdge_val_none {E j : ℕ} (e : Fin E) :
    (flagEdge (j := j) (.inr (e, none))).val = e.val * (2 * j + 4) + 1 := rfl

/-- The chain flag at position `p` of an edge `e` is numbered `e (2 j + 4) + 2 + p`. -/
theorem flagEdge_val_some {E j : ℕ} (e : Fin E) (p : Fin (2 * j + 2)) :
    (flagEdge (j := j) (.inr (e, some p))).val = e.val * (2 * j + 4) + 2 + p.val := rfl

/-- A flat map of tuple lists over `Fin E` is the corresponding flat map over ranges. -/
theorem flatMap_finRange_ofFn {α : Type} {E m : ℕ} (g : ℕ → ℕ → α) :
    (List.finRange E).flatMap (fun e => List.ofFn fun i : Fin m => g e.val i.val) =
      (List.range E).flatMap fun e => (List.range m).map (g e) := by
  rw [← List.map_coe_finRange_eq_range (n := E), List.flatMap_map]
  congr 1
  funext e
  exact ofFn_val_eq_range_map (g e.val)

/-- The numeric ring edges of one variable row. -/
def strandRowNum (J : ℕ) {E : ℕ} (r : Row E) : List NumericRow :=
  (List.ofFn fun i : Fin r.ports.length =>
    (⟨0, [flagEdge (j := J) (.inl (r.ports.get i)),
      flagEdge (j := J) (.inr (r.ports.get ((finRotate _).symm i), none))]⟩ :
        Row (E * (2 * J + 4)))).map Row.toNumeric

/-- The numeric strand row of a row with ports `p₀, …, p_{k-1}` has, for each `i`, an entry with
    label zero and ports `p_i (2 J + 4)` and `p_{i-1} (2 J + 4) + 1`, the index `i - 1` taken
    cyclically. -/
theorem strandRowNum_eq (J : ℕ) {E : ℕ} (r : Row E) :
    strandRowNum J r = (List.range (r.ports.map Fin.val).length).map fun i =>
      (0, [(r.ports.map Fin.val).getD i 0 * (2 * J + 4),
        (r.ports.map Fin.val).getD ((i + (r.ports.map Fin.val).length - 1) %
          (r.ports.map Fin.val).length) 0 * (2 * J + 4) + 1]) := by
  unfold strandRowNum
  rw [List.map_ofFn, List.length_map, ← ofFn_val_eq_range_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Row.toNumeric, List.map_cons, List.map_nil, flagEdge_val_inl,
    flagEdge_val_none, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [← finRotate_symm_val i]
  simp

/-- The numeric reordered strand rows are the numeric strands of the left rows. -/
theorem strandRowsR_toNumeric :
    (strandRowsR Ω J).map Row.toNumeric = nStrand (2 * J + 4) (Ω.left.map Row.toNumeric) := by
  have h1 : (strandRowsR Ω J).map Row.toNumeric =
      (List.finRange Ω.left.length).flatMap fun v => strandRowNum J (Ω.left.get v) := by
    unfold strandRowsR
    rw [List.map_flatMap]
    rfl
  rw [h1, finRange_flatMap_get Ω.left (strandRowNum J), nStrand, List.flatMap_map]
  exact List.flatMap_congr fun r _ => strandRowNum_eq J r

/-- **The numeric form** of the reordered query code is the word of the writer. -/
theorem queryCodeR_toNumeric :
    (queryCodeR B Ω hL J).toNumeric =
      numericQuery B J (Ω.right.map Row.toNumeric) Ω.edgeCount (Ω.left.map Row.toNumeric) := by
  simp only [queryCodeR, queryCode, extractionCode, RawCode.toNumeric, numericQuery, List.map_append]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only
    congr 1
    congr 1
    congr 1
    · unfold ringRows nRing
      rw [List.map_ofFn]
      exact ofFn_val_eq_range_map (fun e => (B, [e * (2 * J + 4) + 2, e * (2 * J + 4) + 1, e * (2 * J + 4)]))
    · unfold conRows nCon
      simp only [List.map_map]
      congr 1
      funext r
      simp only [Function.comp_apply, Row.toNumeric, List.map_map]
      congr 1
      congr 1
      funext e
      simp only [Function.comp_apply, flagEdge_val_some, qPos]
      ring
    · unfold seedRows nSeed
      rw [List.map_flatMap]
      simp only [List.map_ofFn]
      have hs : ∀ a : Fin Ω.edgeCount, List.ofFn (Row.toNumeric ∘ seedRow Ω J (B + 1) a) =
          List.ofFn fun i : Fin J => ((B + 1 : ℕ), [a.val * (2 * J + 4) + (2 * i.val + 3),
            a.val * (2 * J + 4) + (2 * i.val + 4)]) := by
        intro a
        congr 1
        funext i
        simp only [Function.comp_apply, seedRow, Row.toNumeric, List.map_cons, List.map_nil,
          flagEdge_val_some]
        refine Prod.ext rfl ?_
        simp only [List.cons.injEq, and_true]
        constructor <;> ring
      simp only [hs]
      exact flatMap_finRange_ofFn (fun e i => (B + 1, [e * (2 * J + 4) + (2 * i + 3),
        e * (2 * J + 4) + (2 * i + 4)]))
    · unfold isoRows nIso
      rw [List.filter_map, List.map_map, List.map_map]
      congr 1
      congr 1
      funext r
      simp [Row.toNumeric]
  · simp only
    congr 1
    · exact strandRowsR_toNumeric Ω J
    · unfold chainRows nChain
      rw [List.map_flatMap]
      simp only [List.map_ofFn]
      have hc : ∀ a : Fin Ω.edgeCount, List.ofFn (Row.toNumeric ∘ chainRow Ω J a) =
          List.ofFn fun t : Fin (J + 1) => ((0 : ℕ), [a.val * (2 * J + 4) + (2 * t.val + 2),
            a.val * (2 * J + 4) + (2 * t.val + 3)]) := by
        intro a
        congr 1
        funext t
        simp only [Function.comp_apply, chainRow, Row.toNumeric, List.map_cons, List.map_nil,
          flagEdge_val_some]
        refine Prod.ext rfl ?_
        simp only [List.cons.injEq, and_true]
        constructor <;> ring
      simp only [hc]
      exact flatMap_finRange_ofFn (fun e t => (0, [e * (2 * J + 4) + (2 * t + 2),
        e * (2 * J + 4) + (2 * t + 3)]))


end SymPlGH.Hardness.Sorted.Cycles.Extract
