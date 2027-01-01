module

public import SymPlGH.Geometry.PermutationCable
public import SymPlGH.Bridge.Challenge.ChallengeRawIncidenceRotationRows
public import SymPlGH.Bridge.Challenge.ChallengeVertexIncidencePlane

/-!
# The cable of a code

Every edge `x` of a code becomes the `w` edges `x * w + t`. A left row reads
the strands of each of its edges in increasing order, a right row in
decreasing order (`cableCode`). Every edge still occurs once on each side,
and the raw incidence system of the cable is the cable of the raw incidence
system (`cableIso`), so the cable of a plane code is plane
(`cableCode_isPlane`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Cable

open SymPlGH.Statement SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Bridge
open PlanarHom.PlanarityLRRealization

variable {w : ℕ}

/-- The strand `t` of the edge `x`. -/
def cableEdge {e : ℕ} (x : Fin e) (t : Fin w) : Fin (e * w) :=
  ⟨x.val * w + t.val, by
    have := x.isLt; have := t.isLt
    calc x.val * w + t.val < x.val * w + w := by omega
      _ = (x.val + 1) * w := by ring
      _ ≤ e * w := Nat.mul_le_mul_right _ (by omega)⟩

/-- The strand read at position `t` from the side `rev`. -/
def strand (rev : Bool) (t : Fin w) : Fin w := if rev then Fin.rev t else t

/-- The strand map `strand rev` is an involution. -/
theorem strand_strand (rev : Bool) (t : Fin w) : strand rev (strand rev t) = t := by
  cases rev <;> simp [strand]

/-- The strands of a list of edges. -/
def cablePorts {e : ℕ} (w : ℕ) (rev : Bool) (ports : List (Fin e)) : List (Fin (e * w)) :=
  ports.flatMap fun x => List.ofFn fun t => cableEdge x (strand rev t)

/-- The cable of a row. -/
def cableRow {e : ℕ} (w : ℕ) (rev : Bool) (row : Row e) : Row (e * w) :=
  ⟨row.label, cablePorts w rev row.ports⟩

/-- **The cable of a code.** -/
def cableCode (w : ℕ) (code : RawCode) : RawCode :=
  ⟨code.edgeCount * w, code.left.map (cableRow w false), code.right.map (cableRow w true)⟩

/-- The strand `t` of edge `x` in the cable, divided by the width, gives `x`. -/
theorem cableEdge_val_div {e : ℕ} (x : Fin e) (t : Fin w) : (cableEdge x t).val / w = x.val := by
  simp only [cableEdge]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := t.isLt; omega), Nat.div_eq_of_lt t.isLt, zero_add]

/-- The strand of a cable edge is its index modulo the width. -/
theorem cableEdge_val_mod {e : ℕ} (x : Fin e) (t : Fin w) : (cableEdge x t).val % w = t.val := by
  simp only [cableEdge]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]

/-- Equal cable edges have equal edges and equal strands. -/
theorem cableEdge_injective {e : ℕ} {x x' : Fin e} {t t' : Fin w} (h : cableEdge x t = cableEdge x' t') :
    x = x' ∧ t = t' := by
  have h1 := cableEdge_val_div x t
  have h2 := cableEdge_val_mod x t
  rw [h] at h1 h2
  rw [cableEdge_val_div] at h1
  rw [cableEdge_val_mod] at h2
  exact ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩

/-- The edge of a strand. -/
def strandEdge {e : ℕ} (q : Fin (e * w)) : Fin e :=
  ⟨q.val / w, by
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq q.isLt (Nat.mul_comm e w))⟩

/-- The position of a strand. -/
def strandIndex {e : ℕ} (q : Fin (e * w)) : Fin w :=
  ⟨q.val % w, Nat.mod_lt _ (by
    have := q.isLt
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at this
    · exact h)⟩

/-- Every cable edge is the strand of its edge at its strand index. -/
theorem cableEdge_strand {e : ℕ} (q : Fin (e * w)) : cableEdge (strandEdge q) (strandIndex q) = q :=
  Fin.ext (by simp only [cableEdge, strandEdge, strandIndex]; exact Nat.div_add_mod' q.val w)

/-- The underlying edge of the cable edge of `x` at strand `t` is `x`. -/
theorem strandEdge_cableEdge {e : ℕ} (x : Fin e) (t : Fin w) : strandEdge (cableEdge x t) = x :=
  Fin.ext (cableEdge_val_div x t)

/-- The strand index of the cable edge of `x` at strand `t` is `t`. -/
theorem strandIndex_cableEdge {e : ℕ} (x : Fin e) (t : Fin w) : strandIndex (cableEdge x t) = t :=
  Fin.ext (cableEdge_val_mod x t)

/-- The cabled port list has `w` times as many ports. -/
theorem length_cablePorts {e : ℕ} (rev : Bool) (ports : List (Fin e)) :
    (cablePorts w rev ports).length = ports.length * w := by
  induction ports with
  | nil => simp [cablePorts]
  | cons x xs ih =>
    simp only [cablePorts, List.flatMap_cons, List.length_append, List.length_ofFn] at ih ⊢
    rw [ih, List.length_cons]; ring

/-- The entry at position `k` of the cabled port list is strand `k mod w` (in the orientation
    `rev`) of the port at position `k / w` of the original list. -/
theorem getElem_cablePorts {e : ℕ} (rev : Bool) (ports : List (Fin e)) (k : ℕ)
    (hk : k < (cablePorts w rev ports).length) :
    (cablePorts w rev ports)[k] =
      cableEdge (ports[k / w]'(by
        rw [length_cablePorts] at hk
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk)))
        (strand rev ⟨k % w, Nat.mod_lt _ (by
          rw [length_cablePorts] at hk
          rcases Nat.eq_zero_or_pos w with h | h
          · subst h; simp at hk
          · exact h)⟩) := by
  induction ports generalizing k with
  | nil => simp [cablePorts] at hk
  | cons x xs ih =>
    have hpos : 0 < w := by
      rw [length_cablePorts] at hk
      rcases Nat.eq_zero_or_pos w with h | h
      · subst h; simp at hk
      · exact h
    simp only [cablePorts, List.flatMap_cons] at hk ⊢
    by_cases hkw : k < w
    · rw [List.getElem_append_left (by simpa using hkw)]
      simp only [List.getElem_ofFn]
      have h1 : k / w = 0 := Nat.div_eq_of_lt hkw
      have h2 : k % w = k := Nat.mod_eq_of_lt hkw
      simp only [h1, List.getElem_cons_zero, h2]
    · rw [List.getElem_append_right (by simp; omega)]
      have hk' : k - w < (cablePorts w rev xs).length := by
        simp only [List.length_append, List.length_ofFn] at hk
        unfold cablePorts; omega
      have := ih (k - w) hk'
      simp only [List.length_ofFn]
      unfold cablePorts at this
      refine this.trans ?_
      have h1 : k / w = (k - w) / w + 1 := by
        rw [← Nat.sub_add_cancel (show w ≤ k by omega)]
        rw [Nat.add_div_right _ hpos]; simp
      have h2 : k % w = (k - w) % w := by
        rw [← Nat.sub_add_cancel (show w ≤ k by omega)]
        simp
      congr 1
      · simp only [h1, List.getElem_cons_succ]
      · exact congrArg _ (Fin.ext (show (k - w) % w = k % w from h2.symm))

/-- Edge `y`, strand `t` occurs once among the strands of the cable block of `x` if `x = y`, and
    not at all otherwise. -/
theorem count_block {e : ℕ} (rev : Bool) (x y : Fin e) (t : Fin w) :
    (List.ofFn fun t' : Fin w => cableEdge x (strand rev t')).count (cableEdge y t) = if x = y then 1 else 0 := by
  have nd : (List.ofFn fun t' : Fin w => cableEdge x (strand rev t')).Nodup := by
    rw [List.nodup_ofFn]
    intro a b h
    have := (cableEdge_injective h).2
    rw [← strand_strand rev a, this, strand_strand]
  rw [nd.count]
  congr 1
  apply propext
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨t', h⟩
    exact (cableEdge_injective h).1
  · rintro rfl
    exact ⟨strand rev t, by rw [strand_strand]⟩

/-- A cable edge occurs in the cable ports as often as its original edge occurs in the ports. -/
theorem count_cablePorts {e : ℕ} (rev : Bool) (ports : List (Fin e)) (y : Fin e) (t : Fin w) :
    (cablePorts w rev ports).count (cableEdge y t) = ports.count y := by
  induction ports with
  | nil => simp [cablePorts]
  | cons x xs ih =>
    simp only [cablePorts, List.flatMap_cons, List.count_append] at ih ⊢
    rw [ih, count_block, List.count_cons]
    by_cases h : x = y
    · subst h; simp; omega
    · simp [h]

/-- The side ports of cabled rows are the cable ports of the side ports. -/
theorem sidePorts_cable {e : ℕ} (rev : Bool) (rows : List (Row e)) :
    sidePorts (rows.map (cableRow w rev)) = cablePorts w rev (sidePorts rows) := by
  simp only [sidePorts, cablePorts, cableRow, List.flatMap_map, List.flatMap_assoc]

/-- Every port occurs exactly once among the side ports of the cabled rows. -/
theorem cable_count {e : ℕ} (rev : Bool) (rows : List (Row e))
    (count : ∀ x : Fin e, (sidePorts rows).count x = 1) (q : Fin (e * w)) :
    (sidePorts (rows.map (cableRow w rev))).count q = 1 := by
  rw [sidePorts_cable, ← cableEdge_strand q, count_cablePorts, count]

/-- The cable index is in range. -/
theorem index_lt {n i s : ℕ} (hi : i < n) (hs : s < w) : i * w + s < n * w :=
  calc i * w + s < i * w + w := by omega
    _ = (i + 1) * w := by ring
    _ ≤ n * w := Nat.mul_le_mul_right _ (by omega)

/-- The port of a cable row at position `i * w + s` is the cable edge of the `i`-th original port
    at strand `strand b s`. -/
theorem get_cableRow {e : ℕ} (b : Bool) (row : Row e) (i : Fin row.ports.length) (s : Fin w) :
    (cableRow w b row).ports.get ⟨i.val * w + s.val, by
      simp only [cableRow, length_cablePorts]; exact index_lt i.isLt s.isLt⟩ =
      cableEdge (row.ports.get i) (strand b s) := by
  simp only [cableRow, List.get_eq_getElem]
  rw [getElem_cablePorts]
  have h1 : (i.val * w + s.val) / w = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := s.isLt; omega), Nat.div_eq_of_lt s.isLt, zero_add]
  have h2 : (i.val * w + s.val) % w = s.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
  simp only [h1, h2]

/-- The next port in a cabled row is the next strand of the same edge, or the first strand of the
    next edge. -/
theorem nextPort_cableRow {e : ℕ} (b : Bool) (row : Row e) (i : Fin row.ports.length) (s : Fin w) :
    (cableRow w b row).nextPort ⟨i.val * w + s.val, by
      simp only [cableRow, length_cablePorts]; exact index_lt i.isLt s.isLt⟩ =
      if h : s.val + 1 < w then cableEdge (row.ports.get i) (strand b ⟨s.val + 1, h⟩)
      else cableEdge (row.nextPort i) (strand b ⟨0, by have := s.isLt; omega⟩) := by
  have hw : 0 < w := by have := s.isLt; omega
  have hn : 0 < row.ports.length := by have := i.isLt; omega
  have hlen : (cablePorts w b row.ports).length = row.ports.length * w := length_cablePorts _ _
  unfold Row.nextPort
  change (cablePorts w b row.ports).get ⟨(i.val * w + s.val + 1) % (cablePorts w b row.ports).length,
    Nat.mod_lt _ (by rw [length_cablePorts]; exact Nat.mul_pos hn hw)⟩ = _
  rw [List.get_eq_getElem, getElem_cablePorts]
  split_ifs with h
  · have hk : (i.val * w + s.val + 1) % (cablePorts w b row.ports).length = i.val * w + (s.val + 1) := by
      rw [hlen, Nat.mod_eq_of_lt (by have := index_lt (w := w) i.isLt h; omega)]; ring
    have h1 : (i.val * w + (s.val + 1)) / w = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt h, zero_add]
    have h2 : (i.val * w + (s.val + 1)) % w = s.val + 1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
    simp only [hk, h1, h2, List.get_eq_getElem]
  · have hs : s.val + 1 = w := by have := s.isLt; omega
    have hk : (i.val * w + s.val + 1) % (cablePorts w b row.ports).length =
        ((i.val + 1) % row.ports.length) * w := by
      have e1 : i.val * w + s.val + 1 = (i.val + 1) * w := by rw [add_mul, one_mul]; omega
      rw [hlen, e1, Nat.mul_mod_mul_right]
    have h1 : ((i.val + 1) % row.ports.length) * w / w = (i.val + 1) % row.ports.length :=
      Nat.mul_div_cancel _ hw
    have h2 : ((i.val + 1) % row.ports.length) * w % w = 0 := Nat.mul_mod_left _ _
    simp only [hk, h1, h2, List.get_eq_getElem]

/-- The darts of the cable: a strand dart is a copy of the dart of its edge,
numbered from the side of the dart. -/
def cableDartEquiv (code : RawCode) : Dart (cableCode w code) ≃ Dart code × Fin w where
  toFun d := ((strandEdge d.1, d.2), strand d.2 (strandIndex d.1))
  invFun p := (cableEdge p.1.1 (strand p.1.2 p.2), p.1.2)
  left_inv d := by
    rcases d with ⟨q, b⟩
    simp only [strand_strand]
    exact Prod.ext (cableEdge_strand (e := code.edgeCount) q) rfl
  right_inv p := by
    rcases p with ⟨⟨x, b⟩, s⟩
    simp only [strandEdge_cableEdge, strandIndex_cableEdge, strand_strand]

/-- The cable dart equivalence sends a strand of a cable edge to the original dart and the strand. -/
theorem cableDartEquiv_apply (code : RawCode) (x : Fin code.edgeCount) (b : Bool) (s : Fin w) :
    cableDartEquiv code (cableEdge x (strand b s), b) = ((x, b), s) := by
  simp [cableDartEquiv, strandEdge_cableEdge, strandIndex_cableEdge, strand_strand]

variable (code : RawCode)
variable (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1)
variable (rightCount : ∀ x : Fin code.edgeCount, (sidePorts code.right).count x = 1)

include leftCount in
/-- Every edge of the cable code occurs once on the left. -/
theorem cable_leftCount : ∀ q : Fin (cableCode w code).edgeCount, (sidePorts (cableCode w code).left).count q = 1 :=
  cable_count false code.left leftCount

include rightCount in
/-- Every edge of the cable code occurs once on the right. -/
theorem cable_rightCount : ∀ q : Fin (cableCode w code).edgeCount,
    (sidePorts (cableCode w code).right).count q = 1 :=
  cable_count true code.right rightCount

/-- If every edge occurs once among the side ports of the rows, every edge occurs as a port of some
    row. -/
theorem exists_port {e : ℕ} (rows : List (Row e)) (count : ∀ x : Fin e, (sidePorts rows).count x = 1)
    (x : Fin e) : ∃ row ∈ rows, ∃ i : Fin row.ports.length, row.ports.get i = x := by
  have hx : x ∈ sidePorts rows := List.count_pos_iff.mp (by rw [count x]; omega)
  obtain ⟨row, hrow, hmem⟩ := List.mem_flatMap.mp hx
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  exact ⟨row, hrow, i, hi⟩

include leftCount rightCount in
/-- **The raw incidence system of the cable is the cable of the raw incidence system.** -/
def cableIso (hw : 0 < w) :
    (rawIncidencePermutationSystem (cableCode w code) (cable_leftCount code leftCount)
      (cable_rightCount code rightCount)).Isomorphism
      (cable hw (rawIncidencePermutationSystem code leftCount rightCount)) where
  pointEquiv := cableDartEquiv code
  left_commutes d := by
    rcases d with ⟨q, b⟩
    change cableDartEquiv code ((rawIncidenceRotationRows (cableCode w code) _ _).rotation (q, b)) =
      tower hw (rawIncidenceRotationRows code leftCount rightCount).rotation (cableDartEquiv code (q, b))
    rw [rawIncidenceRotationRows_rotation, rawIncidenceRotationRows_rotation]
    have mC := canonicalRotation_matches (cableCode w code) (cable_leftCount code leftCount)
      (cable_rightCount code rightCount)
    have mO := canonicalRotation_matches code leftCount rightCount
    obtain ⟨x, t, rfl⟩ : ∃ (x : Fin code.edgeCount) (t : Fin w), q = cableEdge x (strand b t) :=
      ⟨strandEdge q, strand b (strandIndex q), by rw [strand_strand]; exact (cableEdge_strand q).symm⟩
    rw [cableDartEquiv_apply]
    cases b
    · obtain ⟨row, hrow, i, hi⟩ := exists_port code.left leftCount x
      have hrow' : cableRow w false row ∈ (cableCode w code).left := List.mem_map.mpr ⟨row, hrow, rfl⟩
      have hget := get_cableRow false row i t
      rw [hi] at hget
      have step := mC.1 _ hrow' ⟨i.val * w + t.val, by
        exact lt_of_lt_of_eq (index_lt i.isLt t.isLt) (length_cablePorts _ _).symm⟩
      have key : canonicalRotation (cableCode w code) (cable_leftCount code leftCount)
          (cable_rightCount code rightCount) (cableEdge x (strand false t), false) =
          ((cableRow w false row).nextPort ⟨i.val * w + t.val,
            lt_of_lt_of_eq (index_lt i.isLt t.isLt) (length_cablePorts _ _).symm⟩, false) := by
        rw [← hget]; exact step
      rw [key, nextPort_cableRow]
      have old := mO.1 row hrow i
      rw [hi] at old
      by_cases h : t.val + 1 < w
      · rw [dite_eq_left_of_eq_true (eq_true h), hi]
        refine (cableDartEquiv_apply code x false _).trans ?_
        exact (tower_apply_lt hw _ (x, false) t.val h).symm
      · rw [dite_eq_right_of_eq_false (eq_false h)]
        refine (cableDartEquiv_apply code _ false _).trans ?_
        have ht : t = ⟨w - 1, Nat.sub_lt hw Nat.one_pos⟩ := Fin.ext (by have := t.isLt; simp; omega)
        have last := tower_apply_last hw (canonicalRotation code leftCount rightCount) (x, false)
        rw [← ht, old] at last
        exact last.symm
    · obtain ⟨row, hrow, i, hi⟩ := exists_port code.right rightCount x
      have hrow' : cableRow w true row ∈ (cableCode w code).right := List.mem_map.mpr ⟨row, hrow, rfl⟩
      have hget := get_cableRow true row i t
      rw [hi] at hget
      have step := mC.2 _ hrow' ⟨i.val * w + t.val, by
        exact lt_of_lt_of_eq (index_lt i.isLt t.isLt) (length_cablePorts _ _).symm⟩
      have key : canonicalRotation (cableCode w code) (cable_leftCount code leftCount)
          (cable_rightCount code rightCount) (cableEdge x (strand true t), true) =
          ((cableRow w true row).nextPort ⟨i.val * w + t.val,
            lt_of_lt_of_eq (index_lt i.isLt t.isLt) (length_cablePorts _ _).symm⟩, true) := by
        rw [← hget]; exact step
      rw [key, nextPort_cableRow]
      have old := mO.2 row hrow i
      rw [hi] at old
      by_cases h : t.val + 1 < w
      · rw [dite_eq_left_of_eq_true (eq_true h), hi]
        refine (cableDartEquiv_apply code x true _).trans ?_
        exact (tower_apply_lt hw _ (x, true) t.val h).symm
      · rw [dite_eq_right_of_eq_false (eq_false h)]
        refine (cableDartEquiv_apply code _ true _).trans ?_
        have ht : t = ⟨w - 1, Nat.sub_lt hw Nat.one_pos⟩ := Fin.ext (by have := t.isLt; simp; omega)
        have last := tower_apply_last hw (canonicalRotation code leftCount rightCount) (x, true)
        rw [← ht, old] at last
        exact last.symm
  right_commutes d := by
    rcases d with ⟨q, b⟩
    obtain ⟨x, t, rfl⟩ : ∃ (x : Fin code.edgeCount) (t : Fin w), q = cableEdge x (strand b t) :=
      ⟨strandEdge q, strand b (strandIndex q), by rw [strand_strand]; exact (cableEdge_strand q).symm⟩
    change cableDartEquiv code (cableEdge x (strand b t), !b) =
      Equiv.prodCongr (reversePerm (Fin code.edgeCount)) Fin.revPerm (cableDartEquiv code (cableEdge x (strand b t), b))
    rw [cableDartEquiv_apply]
    have : cableEdge x (strand b t) = cableEdge x (strand (!b) (Fin.rev t)) := by
      cases b <;> simp [strand]
    rw [this, cableDartEquiv_apply]
    rfl

include leftCount rightCount in
/-- **The cable of a plane code is plane.** -/
theorem cableCode_isPlane (hw : 0 < w) (plane : code.IsPlane) : (cableCode w code).IsPlane := by
  have raw := rawIncidencePermutationSystem_planarEulerMeasure_eq_zero code leftCount rightCount plane
  have craw : (rawIncidencePermutationSystem (cableCode w code) (cable_leftCount code leftCount)
      (cable_rightCount code rightCount)).planarEulerMeasure = 0 := by
    rw [(cableIso (w := w) code leftCount rightCount hw).planarEulerMeasure_eq, cable_planarEulerMeasure hw _
      (fun d => by rcases d with ⟨x, b⟩; cases b <;> rfl) (fun d => by rcases d with ⟨x, b⟩; cases b <;> simp [rawIncidencePermutationSystem, reversePerm]), raw]
  have iso := rawIncidencePermutationSystemIsomorphism (cableCode w code) (cable_leftCount code leftCount)
      (cable_rightCount code rightCount)
  rw [iso.planarEulerMeasure_eq] at craw
  apply (isPlane_iff_canonicalMapIsPlanar_of_incidence _ (cable_leftCount code leftCount)
    (cable_rightCount code rightCount)).mpr
  rw [MapCode.isPlanar_iff_componentEulerMeasure_eq_zero _ (toMapCode_wellFormed _ _),
    ← MapCode.componentPermutationSystem_planarEulerMeasure]
  exact craw

end SymPlGH.Cable
