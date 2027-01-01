module

public import SymPlGH.Hardness.Sorted.CyclesExtractCode

/-!
# Incidence counts of the extraction codes

Every code edge of `extractionCode` occurs exactly once among the left
ports and exactly once among the right ports
(`extractionCode_left_count`, `extractionCode_right_count`): the left rows
list every flag once (ring vertices, constraint ends, seeds), the right
rows pair every flag with its mate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open SymPlGH.Statement SymPlGH.Bridge

/-- A list of `Fin N` of length `N` containing every element contains
each exactly once. -/
theorem count_eq_one_of_mem_of_length {N : ℕ} (l : List (Fin N)) (hmem : ∀ x, x ∈ l)
    (hlen : l.length = N) (x : Fin N) : l.count x = 1 := by
  classical
  have hdedup : l.dedup.length = N := by
    rw [← List.card_toFinset]
    have : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun y => by simp [hmem y]
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hnodup : l.Nodup := by
    rw [← List.dedup_eq_self]
    exact (List.dedup_sublist l).eq_of_length (by rw [hdedup, hlen])
  exact List.count_eq_one_of_mem hnodup (hmem x)

/-- A list of `Fin N` with each element exactly once has length `N`. -/
theorem length_of_count_eq_one {N : ℕ} (l : List (Fin N)) (h : ∀ x, l.count x = 1) :
    l.length = N := by
  classical
  have hnodup : l.Nodup := List.nodup_iff_count_le_one.mpr fun x => (h x).le
  have hmem : ∀ x, x ∈ l := fun x => List.count_pos_iff.mp (by rw [h x]; omega)
  rw [← List.toFinset_card_of_nodup hnodup]
  have : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun y => by simp [hmem y]
  rw [this, Finset.card_univ, Fintype.card_fin]

variable (Ω : RawCode) (hleft : ∀ edge : Fin Ω.edgeCount, (sidePorts Ω.left).count edge = 1)
  (hright : ∀ edge : Fin Ω.edgeCount, (sidePorts Ω.right).count edge = 1)
  (j eqL isoL seedL : ℕ) (conL : ℕ → ℕ)

/-- Every code edge of the extraction code is the edge of some flag. -/
theorem flagEdge_surjective (x : Fin (Ω.edgeCount * (2 * j + 4))) :
    ∃ f : Flag Ω.edgeCount j, flagEdge f = x :=
  (flagEdge_bijective _ j).2 x

/-- A port of a row among the rows lies among the side ports. -/
theorem mem_sidePorts {n : ℕ} {rows : List (Row n)} {row : Row n} (hrow : row ∈ rows)
    {x : Fin n} (hx : x ∈ row.ports) : x ∈ sidePorts rows :=
  List.mem_flatMap.mpr ⟨row, hrow, hx⟩

/-- The side ports of concatenated rows are counted additively. -/
theorem sidePorts_append_length {n : ℕ} (a b : List (Row n)) :
    (sidePorts (a ++ b)).length = (sidePorts a).length + (sidePorts b).length := by
  simp [sidePorts]

/-- `m` rows of `k` ports have `m k` side ports. -/
theorem sidePorts_ofFn_length {n m : ℕ} (g : Fin m → Row n) (k : ℕ)
    (hk : ∀ i, (g i).ports.length = k) : (sidePorts (List.ofFn g)).length = m * k := by
  simp only [sidePorts, List.length_flatMap, List.map_ofFn, List.sum_ofFn, Function.comp_def, hk,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- A flat map of `m` row lists of `k` side ports each has `m k` side ports. -/
theorem sidePorts_flatMap_length {n m : ℕ} (g : Fin m → List (Row n)) (k : ℕ)
    (hk : ∀ i, (sidePorts (g i)).length = k) :
    (sidePorts ((List.finRange m).flatMap g)).length = m * k := by
  have : sidePorts ((List.finRange m).flatMap g) = (List.finRange m).flatMap (fun i => sidePorts (g i)) := by
    simp [sidePorts, List.flatMap_assoc]
  rw [this, List.length_flatMap, List.map_congr_left (fun i _ => hk i)]
  simp

/-- The ring rows have `3 E` side ports. -/
theorem ringRows_ports_length : (sidePorts (ringRows Ω j eqL)).length = Ω.edgeCount * 3 :=
  sidePorts_ofFn_length _ 3 (fun _ => rfl)

/-- The seed rows have `2 j E` side ports. -/
theorem seedRows_ports_length : (sidePorts (seedRows Ω j seedL)).length = Ω.edgeCount * (j * 2) :=
  sidePorts_flatMap_length _ _ (fun _ => sidePorts_ofFn_length _ 2 (fun _ => rfl))

/-- The strand rows have `2 E` side ports. -/
theorem strandRows_ports_length : (sidePorts (strandRows Ω hleft j)).length = Ω.edgeCount * 2 :=
  sidePorts_ofFn_length _ 2 (fun _ => rfl)

/-- The chain rows have `2 (j + 1) E` side ports. -/
theorem chainRows_ports_length : (sidePorts (chainRows Ω j)).length = Ω.edgeCount * ((j + 1) * 2) :=
  sidePorts_flatMap_length _ _ (fun _ => sidePorts_ofFn_length _ 2 (fun _ => rfl))

/-- **Every code edge occurs once among the right ports.** -/
theorem extractionCode_right_count (x : Fin (Ω.edgeCount * (2 * j + 4))) :
    (sidePorts (extractionCode Ω hleft j eqL isoL seedL conL).right).count x = 1 := by
  apply count_eq_one_of_mem_of_length
  · intro y
    obtain ⟨f, rfl⟩ := flagEdge_surjective Ω j y
    change flagEdge f ∈ sidePorts (strandRows Ω hleft j ++ chainRows Ω j)
    rcases f with e | ⟨e, _ | p⟩
    · refine mem_sidePorts (row := ⟨0, [flagEdge (.inl e),
        flagEdge (.inr ((nL Ω hleft).symm e, none))]⟩) (List.mem_append_left _ ?_) (by simp)
      exact List.mem_ofFn.mpr ⟨e, rfl⟩
    · refine mem_sidePorts (row := ⟨0, [flagEdge (.inl (nL Ω hleft e)),
        flagEdge (.inr ((nL Ω hleft).symm (nL Ω hleft e), none))]⟩) (List.mem_append_left _ ?_) ?_
      · exact List.mem_ofFn.mpr ⟨nL Ω hleft e, rfl⟩
      · simp
    · have hp := p.isLt
      refine mem_sidePorts (row := chainRow Ω j e ⟨p.val / 2, by omega⟩)
        (List.mem_append_right _ ?_) ?_
      · exact List.mem_flatMap.mpr ⟨e, List.mem_finRange e, List.mem_ofFn.mpr ⟨_, rfl⟩⟩
      · simp only [chainRow, List.mem_cons, List.not_mem_nil, or_false]
        rcases Nat.mod_two_eq_zero_or_one p.val with h | h
        · left; congr 4; exact Fin.ext (by dsimp only; omega)
        · right; congr 4; exact Fin.ext (by dsimp only; omega)
  · change (sidePorts (strandRows Ω hleft j ++ chainRows Ω j)).length = _
    rw [sidePorts_append_length, strandRows_ports_length, chainRows_ports_length]
    ring

include hright in
/-- **Every code edge occurs once among the left ports.** -/
theorem extractionCode_left_count (x : Fin (Ω.edgeCount * (2 * j + 4))) :
    (sidePorts (extractionCode Ω hleft j eqL isoL seedL conL).left).count x = 1 := by
  have hRlen : (sidePorts Ω.right).length = Ω.edgeCount := length_of_count_eq_one _ hright
  apply count_eq_one_of_mem_of_length
  · intro y
    obtain ⟨f, rfl⟩ := flagEdge_surjective Ω j y
    change flagEdge f ∈ sidePorts (ringRows Ω j eqL ++ conRows Ω j conL ++ seedRows Ω j seedL ++
      isoRows Ω j isoL)
    have hring : ∀ (e : Fin Ω.edgeCount) (g : Flag Ω.edgeCount j),
        g = .inr (e, some (iPos j)) ∨ g = .inr (e, none) ∨ g = .inl e →
        flagEdge g ∈ sidePorts (ringRows Ω j eqL ++ conRows Ω j conL ++ seedRows Ω j seedL ++
          isoRows Ω j isoL) := by
      intro e g hg
      refine mem_sidePorts (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_ofFn.mpr ⟨e, rfl⟩)))) ?_
      rcases hg with rfl | rfl | rfl <;> simp
    rcases f with e | ⟨e, _ | p⟩
    · exact hring e _ (Or.inr (Or.inr rfl))
    · exact hring e _ (Or.inr (Or.inl rfl))
    · have hp := p.isLt
      by_cases h0 : p.val = 0
      · exact hring e _ (Or.inl (by congr; exact Fin.ext (by simp [iPos, h0])))
      · by_cases hq : p.val = 2 * j + 1
        · -- the constraint end: the row of `e` on the right of `Ω`
          have he : e ∈ sidePorts Ω.right := List.count_pos_iff.mp (by rw [hright e]; omega)
          obtain ⟨r, hr, her⟩ := List.mem_flatMap.mp he
          refine mem_sidePorts (row := ⟨conL r.label, r.ports.map
            fun e => flagEdge (.inr (e, some (qPos j)))⟩)
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))) ?_
          · exact List.mem_map.mpr ⟨r, hr, rfl⟩
          · refine List.mem_map.mpr ⟨e, her, ?_⟩
            have hpq : p = qPos j := Fin.ext (by simp [qPos, hq])
            rw [hpq]
        · -- a seed port
          refine mem_sidePorts (row := seedRow Ω j seedL e ⟨(p.val - 1) / 2, by omega⟩)
            (List.mem_append_left _ (List.mem_append_right _ ?_)) ?_
          · exact List.mem_flatMap.mpr ⟨e, List.mem_finRange e, List.mem_ofFn.mpr ⟨_, rfl⟩⟩
          · simp only [seedRow, List.mem_cons, List.not_mem_nil, or_false]
            rcases Nat.mod_two_eq_zero_or_one p.val with h | h
            · right; congr 4; exact Fin.ext (by dsimp only; omega)
            · left; congr 4; exact Fin.ext (by dsimp only; omega)
  · change (sidePorts (ringRows Ω j eqL ++ conRows Ω j conL ++ seedRows Ω j seedL ++
      isoRows Ω j isoL)).length = _
    have hcon : (sidePorts (conRows Ω j conL)).length = (sidePorts Ω.right).length := by
      simp [sidePorts, conRows, List.length_flatMap, Function.comp_def]
    have hiso : (sidePorts (isoRows Ω j isoL)).length = 0 := by
      simp [sidePorts, isoRows, List.length_flatMap]
    rw [sidePorts_append_length, sidePorts_append_length, sidePorts_append_length, hcon, hiso,
      hRlen, ringRows_ports_length, seedRows_ports_length]
    ring

end SymPlGH.Hardness.Sorted.Cycles.Extract
