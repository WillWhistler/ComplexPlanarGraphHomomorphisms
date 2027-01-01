module

public import SymPlGH.Even.Direct.Cut.CutGraphCarriedIn

/-!
# The carried positions of the final node read ends of the state

See Lemmas 14.34 and 14.36.

The member reads of the carried positions of the tracking elimination read ends of the state (`carried_ends_finalKt`),
by the induction along the elimination (`carriedIn_finalKt`) over the ports of the state: the runs of a port of a
terminal state are read at ends of the state, as many at both ends of a ribbon (`runsIn_terminal`), and the carried
positions of the starting nodes read the exposed ends of their ports, the letters of the words of their recipes at their
places, and the letters of the strand starts of their read layers (`nodeCarriedReads_ends`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Runs

variable (p : MacroState) {L' : ExactFieldPresentation} {R' : RecordDatum L'} {NT : NodeTables R'.signature}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}

/-- The runs of a port of the state are read at ends of the state. -/
theorem runMember_mem_endsOf (hF : SegFacts listOne tsrc p) (hPF : PortFacts listOne tsrc p) {q : ℕ × Bool}
    (hq : ∃ vk, portVertex p q = some vk) {j : ℕ}
    (hj : j < ((termDeco NT listOne tsrc rail p).portSegs p q).length) (P : AccTerm) :
    ∀ e ∈ (runMember (termDeco NT listOne tsrc rail p) p q j P).ends, e ∈ endsOf (fun _ => false) p := by
  obtain ⟨⟨u, k⟩, hq⟩ := hq
  obtain ⟨hu, hk, hqe⟩ := portVertex_spec hq
  intro e he
  simp only [runMember, hq, MemberRead.ends, List.mem_singleton] at he
  subst he
  rw [runStart_of_unit _ p (len_portSegs_terminal q) hj.le]
  have hlen := length_portSegs_terminal' (NT := NT) (rail := rail) hF (port_mem_ribbons hF hu hk)
  rw [hqe] at hlen
  exact exposedEnd_mem hPF (railFacts_false listOne tsrc p) hu hk (by rw [hqe, ← hlen]; exact hj) rfl


/-- **The runs of the ports of a terminal state are read at ends of the state**: the other end of a port is a port, the
two ends of a ribbon have as many runs, and the member of a run is read at an end of the state. -/
theorem runsIn_terminal (hF : SegFacts listOne tsrc p) (hPF : PortFacts listOne tsrc p) :
    RunsIn (termDeco NT listOne tsrc rail p) p (p.1.2.2.flatMap (·.2)) (endsOf (fun _ => false) p) := by
  refine ⟨fun q hq => ?_, fun q _ => ?_, fun q hq j hj P => runMember_mem_endsOf p hF hPF ?_ hj P⟩
  · obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hq
    exact hPF.dual v hv q hqv
  · rw [ReplayDeco.length_portSegs, ReplayDeco.length_portSegs]
  · obtain ⟨v₀, hv₀, hqv⟩ := List.mem_flatMap.mp hq
    obtain ⟨v, hv, rfl⟩ := exists_index_of_mem p hv₀
    obtain ⟨k, hk, rfl⟩ := exists_port_index p hqv
    exact ⟨_, portVertex_eq hPF.ports hv hk⟩

end Runs

/-! ## The member reads of the starting nodes -/

section Base

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (p : MacroState)

/-- **The member reads of the carried positions of a recipe read letters of its words**, at their places. -/
theorem passCarriedReads_mem : ∀ (r : Recipe),
    (∀ a ∈ r.addresses, ∀ c ∈ Dd.cutsAt p a, c.1 < (Dd.segsAt p (Dd.raOf p a)).length) →
    ∀ m ∈ passCarriedReads NT Dd p r, ∃ a j b, m = .at (.own (a, j) b) .one ∧ a ∈ r.addresses ∧
      j < (Dd.segsAt p (Dd.raOf p a)).length
  | .coupon l s t, _, m, hm => by
      simp only [passCarriedReads] at hm
      split_ifs at hm
      · rcases List.mem_append.mp hm with hm | hm
        · split at hm
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
            exact ⟨s, j, false, rfl, by simp [Expr.addresses],
              List.mem_range.mp (List.mem_filter.mp hj).1⟩
          · simp at hm
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
          exact ⟨t, j, true, rfl, by simp [Expr.addresses],
            List.mem_range.mp (List.mem_filter.mp hj).1⟩
      · split at hm
        · rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨j, -, hj, rfl⟩ := mem_layerReads hm
            exact ⟨s, j, false, rfl, by simp [Expr.addresses], hj⟩
          · split at hm
            · obtain ⟨j, -, hj, rfl⟩ := mem_layerReads hm
              exact ⟨t, j, true, rfl, by simp [Expr.addresses], hj⟩
            · obtain ⟨j, -, hj, rfl⟩ := mem_layerReads hm
              exact ⟨t, j, true, rfl, by simp [Expr.addresses], hj⟩
        · simp at hm
  | .identity _, _, m, hm => by simp [passCarriedReads] at hm
  | .cup _, _, m, hm => by simp [passCarriedReads] at hm
  | .cap w, hcuts, m, hm => by
      simp only [passCarriedReads, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
      obtain ⟨c, hc, rfl | rfl⟩ := hm
      · exact ⟨w, c.1, false, rfl, by simp [Expr.addresses], hcuts w (by simp [Expr.addresses]) c hc⟩
      · exact ⟨w, c.1, true, rfl, by simp [Expr.addresses], hcuts w (by simp [Expr.addresses]) c hc⟩
  | .comp f g, hcuts, m, hm => by
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨a, j, b, h1, h2, h3⟩ := passCarriedReads_mem f (fun a ha => hcuts a (by simp [Expr.addresses, ha]))
          m hm
        exact ⟨a, j, b, h1, by simp [Expr.addresses, h2], h3⟩
      · obtain ⟨a, j, b, h1, h2, h3⟩ := passCarriedReads_mem g (fun a ha => hcuts a (by simp [Expr.addresses, ha]))
          m hm
        exact ⟨a, j, b, h1, by simp [Expr.addresses, h2], h3⟩
  | .tensor f g, hcuts, m, hm => by
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨a, j, b, h1, h2, h3⟩ := passCarriedReads_mem f (fun a ha => hcuts a (by simp [Expr.addresses, ha]))
          m hm
        exact ⟨a, j, b, h1, by simp [Expr.addresses, h2], h3⟩
      · obtain ⟨a, j, b, h1, h2, h3⟩ := passCarriedReads_mem g (fun a ha => hcuts a (by simp [Expr.addresses, ha]))
          m hm
        exact ⟨a, j, b, h1, by simp [Expr.addresses, h2], h3⟩

end Base

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

/-- **The member reads of the carried positions of a starting node read ends of the state** (Lemmas 14.34 and 14.36). -/
theorem nodeCarriedReads_ends
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) {v : ℕ}
    (hv : v < p.1.2.2.length) :
    ∀ m ∈ nodeCarriedReads NT (termDeco NT listOne tsrc rail p) p v, ∀ e ∈ m.ends,
      e ∈ endsOf (fun _ => false) p := by
  have hF := hB.segs
  have hPF := portFacts_terminal hF hB.opp hB.ports hB.once
  intro m hm e he
  simp only [nodeCarriedReads, List.mem_append] at hm
  rcases hm with hm | hm
  · split at hm
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hm
      obtain ⟨k, hk, i, hi, rfl⟩ := hm
      simp only [MemberRead.ends, List.mem_singleton] at he
      subst he
      exact exposedEnd_mem hPF (railFacts_false listOne tsrc p) hv hk hi rfl
    · rename_i r hr
      obtain ⟨a, j, b, rfl, ha, hj⟩ := passCarriedReads_mem NT _ p r
        (cutsAt_lt_terminal hF (vertexAt_mem p hv) hr) m hm
      simp only [MemberRead.ends, List.mem_singleton] at he
      subst he
      exact own_mem_endsOf X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hr ha hj b
  · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hst, hrow⟩ := List.mem_filter.mp hst
    rw [decide_eq_true_eq] at hrow
    simp only [MemberRead.ends, List.mem_singleton] at he
    subst he
    have hk := List.idxOf_lt_length_of_mem hrow
    have hq := List.getElem_idxOf hk
    have hport : portOf p v ((vertexAt p v).2.idxOf
        (readPort (readEnd ((termDeco NT listOne tsrc rail p).prog p)) st)) =
        readPort (readEnd ((termDeco NT listOne tsrc rail p).prog p)) st := by
      rw [portOf_eq p hk, hq]
    exact exposedEnd_mem hPF (railFacts_false listOne tsrc p) hv hk
      (by rw [hport]; exact readPos_lt_terminal (NT := NT) (rail := rail) hF hst _) rfl

/-- **The member reads of the carried positions of the final node read ends of the state** (Lemmas 14.34 and 14.36). -/
theorem carried_ends_finalKt
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) :
    ∀ c ∈ (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.2.1,
      ∀ e ∈ c.1.ends, e ∈ endsOf (fun _ => false) p :=
  carriedIn_finalKt X NT T hpos transportLabel coreOf rail
    (runsIn_terminal p hB.segs (portFacts_terminal hB.segs hB.opp hB.ports hB.once))
    (fun _ hv _ hq => List.mem_flatMap.mpr ⟨_, vertexAt_mem p hv, hq⟩)
    (fun _ hv => nodeCarriedReads_ends X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB
      hv)

end Terminal

end CutGraph

end SymPlGH.Record.Direct
