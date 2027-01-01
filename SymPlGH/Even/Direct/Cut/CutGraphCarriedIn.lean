module

public import SymPlGH.Even.Direct.Cut.CutGraphEnds

/-!
# The ends read by the carried positions of the tracking elimination

See Lemmas 14.34 and 14.36.

The member reads of the carried positions of a tracked node read ends of a set `E` (`CarriedIn`); a tracked node lies
over ports `A` when its row stays among them and its carried positions read ends of `E` (`NodeIn`). When the ports `A`
come with their other ends, as many runs at both ends of a ribbon, and the member of every run of a port of `A` is read
at an end of `E` (`RunsIn`), the tracked rotations, tensor products and closure keep the nodes over the ports, and a cap
adds read entries, a carried entry times the members of the runs of its two ports (`carriedIn_capNodeKt`); so the
carried positions of the tracking elimination read ends of `E` when those of the nodes of the state do
(`carriedIn_finalKt`). A member of a carried reader layer is the value at the end of a letter of the layer
(`mem_layerReads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

namespace CutGraph

section Carried

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (Dd : ReplayDeco)
  (p : MacroState) (A : List (ℕ × Bool)) (E : List CEnd)

/-- **The member reads of the carried positions of a tracked node read ends of `E`.** -/
def CarriedIn (x : NodeKt R) : Prop := ∀ c ∈ x.2.2.2.1, ∀ e ∈ c.1.ends, e ∈ E

/-- **A tracked node over the ports `A`**: its row within `A`, its carried positions reading ends of `E`. -/
def NodeIn (x : List (ℕ × Bool) × NodeKt R) : Prop := (∀ q ∈ x.1, q ∈ A) ∧ CarriedIn E x.2

/-- **The runs of the ports `A` read ends of `E`**: with every port its other end, as many runs at both ends, and the
member of every run read at an end of `E`. -/
structure RunsIn : Prop where
  dual : ∀ q ∈ A, (q.1, !q.2) ∈ A
  len : ∀ q ∈ A, (Dd.portSegs p (q.1, !q.2)).length = (Dd.portSegs p q).length
  run : ∀ q ∈ A, ∀ j < (Dd.portSegs p q).length, ∀ P, ∀ e ∈ (runMember Dd p q j P).ends, e ∈ E

variable {NT Dd p A E} {e0 : ℕ} {addr : ℕ → ℕ}

/-- **The tracked rotations keep the ports and the carried positions.** -/
theorem nodeIn_rotKKt : ∀ (k : ℕ) (x : List (ℕ × Bool) × NodeKt R), NodeIn A E x →
    NodeIn A E (rotKKt e0 addr k x)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (q :: row, c), h => by
      rw [rotKKt]
      refine nodeIn_rotKKt k _ ⟨fun q' hq' => ?_, h.2⟩
      rcases List.mem_append.mp hq' with hq' | hq'
      · exact h.1 q' (List.mem_cons_of_mem _ hq')
      · rw [List.mem_singleton.mp hq']
        exact h.1 q List.mem_cons_self

/-- **The tracked tensor product reads the ends of its two factors.** -/
theorem carriedIn_tensorKt {x y : NodeKt R} (hx : CarriedIn E x) (hy : CarriedIn E y) :
    CarriedIn E (tensorKt x y) := by
  intro c hc e he
  simp only [tensorKt] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hx c hc e he
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    rw [memberRead_ends_shift] at he
    exact hy c' hc' e he

/-- **The tracked cap reads the ends of its node and the members of the runs of its two ports**: a read entry of the
cap is a carried entry of the node times the members of the entering and the leaving run. -/
theorem carriedIn_capNodeKt (hR : RunsIn Dd p A E) {p' : ℕ × Bool} (hp : p' ∈ A) {row : List (ℕ × Bool)}
    {x : NodeKt R} (hx : CarriedIn E x) : CarriedIn E (capNodeKt NT Dd p e0 addr p' row x) := by
  intro c hc e he
  simp only [capNodeKt] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hx c hc e he
  · obtain ⟨i, hi, hci⟩ := List.mem_filterMap.mp hc
    have hi' : i < (Dd.portSegs p (p'.1, !p'.2)).length := List.mem_range.mp hi
    have hj : (Dd.portSegs p p').length - 1 - i < (Dd.portSegs p p').length := by
      have := hR.len p' hp
      omega
    have hmF := hR.run _ (hR.dual p' hp) i hi'
    have hmP := hR.run p' hp _ hj
    unfold readEntryKt at hci
    dsimp only at hci
    split_ifs at hci <;>
      first
      | cases hci
      | (obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hci
         have htx := hx t (List.mem_of_find?_eq_some ht)
         simp only [MemberRead.ends, List.mem_append] at he
         rcases he with (he | he) | he <;> first | exact htx e he | exact hmF _ e he | exact hmP _ e he)

/-- **The tracked fusion of two nodes over the ports keeps them over the ports.** -/
theorem nodeIn_fuseNodesKt (hR : RunsIn Dd p A E) {e : ℕ} {b : Bool} {x y : List (ℕ × Bool) × NodeKt R}
    (hx : NodeIn A E x) (hy : NodeIn A E y) (hm : (e, !b) ∈ A) :
    NodeIn A E (fuseNodesKt NT Dd p e0 addr e b x y) := by
  have hx' := nodeIn_rotKKt (e0 := e0) (addr := addr) (x.1.idxOf (e, b) + 1) x hx
  have hy' := nodeIn_rotKKt (e0 := e0) (addr := addr) (y.1.idxOf (e, !b)) y hy
  have ht := nodeIn_rotKKt (e0 := e0) (addr := addr)
    ((rotKKt e0 addr (x.1.idxOf (e, b) + 1) x).1.length - 1)
    ((rotKKt e0 addr (x.1.idxOf (e, b) + 1) x).1 ++ (rotKKt e0 addr (y.1.idxOf (e, !b)) y).1,
      tensorKt (rotKKt e0 addr (x.1.idxOf (e, b) + 1) x).2 (rotKKt e0 addr (y.1.idxOf (e, !b)) y).2)
    ⟨fun q hq => (List.mem_append.mp hq).elim (hx'.1 q) (hy'.1 q), carriedIn_tensorKt hx'.2 hy'.2⟩
  exact ⟨fun q hq => ht.1 q (List.mem_of_mem_drop hq), carriedIn_capNodeKt hR hm ht.2⟩

/-- **The tracked cap of a loop of a node over the ports keeps it over the ports.** -/
theorem nodeIn_capLoopKt (hR : RunsIn Dd p A E) {e : ℕ} {b : Bool} {x : List (ℕ × Bool) × NodeKt R}
    (hx : NodeIn A E x) (hq : (e, b) ∈ x.1) : NodeIn A E (capLoopKt NT Dd p e0 addr e b x) := by
  have hx' := nodeIn_rotKKt (e0 := e0) (addr := addr) (x.1.idxOf (e, b)) x hx
  exact ⟨fun q hq' => hx'.1 q (List.mem_of_mem_drop hq'),
    carriedIn_capNodeKt hR (hR.dual _ (hx.1 _ hq)) hx'.2⟩

/-- **A tracked step of the elimination keeps the nodes over the ports.** -/
theorem nodeIn_elimStepKt (hR : RunsIn Dd p A E) {nodes : List (List (ℕ × Bool) × NodeKt R)}
    (h : ∀ x ∈ nodes, NodeIn A E x) : ∀ x ∈ elimStepKt NT Dd p e0 addr nodes, NodeIn A E x := by
  unfold elimStepKt
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨q, x, y, rest⟩ := q
    obtain ⟨perm, hq, hmate⟩ := fuseSplit_spec hf
    have hxm : x ∈ nodes := perm.symm.subset List.mem_cons_self
    have hym : y ∈ nodes := perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact nodeIn_fuseNodesKt hR (h x hxm) (h y hym) ((h y hym).1 _ hmate)
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨q, x, rest⟩ := q
      obtain ⟨perm, hq, -⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact nodeIn_capLoopKt hR (h x (perm.symm.subset List.mem_cons_self)) hq
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

/-- **The tracked elimination keeps the nodes over the ports.** -/
theorem nodeIn_eliminateKt (hR : RunsIn Dd p A E) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeKt R)), (∀ x ∈ nodes, NodeIn A E x) →
      ∀ x ∈ eliminateKt NT Dd p e0 addr k nodes, NodeIn A E x
  | 0, _, h => h
  | k + 1, _, h => nodeIn_eliminateKt hR k _ (nodeIn_elimStepKt hR h)

/-- **The tracked closure reads the ends of its nodes.** -/
theorem carriedIn_closeNodesKt : ∀ nodes : List (List (ℕ × Bool) × NodeKt R), (∀ x ∈ nodes, NodeIn A E x) →
    CarriedIn E (closeNodesKt e0 nodes)
  | [], _ => fun c hc => by simp [closeNodesKt] at hc
  | x :: rest, h => carriedIn_tensorKt (h x List.mem_cons_self).2
      (carriedIn_closeNodesKt rest fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The carried positions of the tracking elimination read ends of `E`** when the runs of the ports of the state
do and the carried positions of every node of the state do. -/
theorem carriedIn_finalKt {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature)
    (NT : NodeTables R.signature) (T : ReplayTable K) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
    (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool) (hR : RunsIn Dd p A E)
    (hA : ∀ v < p.1.2.2.length, ∀ q ∈ (vertexAt p v).2, q ∈ A)
    (hbase : ∀ v < p.1.2.2.length, ∀ m ∈ nodeCarriedReads NT Dd p v, ∀ e ∈ m.ends, e ∈ E) :
    CarriedIn E (finalKt X NT T Dd hpos transportLabel coreOf rail p) := by
  unfold finalKt
  refine carriedIn_closeNodesKt _ (nodeIn_eliminateKt hR _ _ fun x hx => ?_)
  unfold trackNodes at hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  refine ⟨hA v (List.mem_range.mp hv), fun c hc e he => ?_⟩
  obtain ⟨cm, hcm, rfl⟩ := List.mem_map.mp hc
  exact hbase v (List.mem_range.mp hv) cm.2 (List.of_mem_zip hcm).2 e he

/-- **A member of a carried reader layer is the value at the end of a letter of the layer.** -/
theorem mem_layerReads {Dd' : ReplayDeco} {p' : MacroState} {w a : ℕ} {b : Bool} {n : ℕ} {m : MemberRead}
    (hm : m ∈ layerReads Dd' p' w a b n) :
    ∃ j, j < n ∧ j < (Dd'.segsAt p' a).length ∧ m = .at (.own (w, j) b) .one := by
  simp only [layerReads, List.mem_flatten, List.mem_map] at hm
  obtain ⟨_, ⟨sj, hsj, rfl⟩, hm⟩ := hm
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hm
  have hlt := List.snd_lt_of_mem_zipIdx hsj
  rw [List.length_take] at hlt
  exact ⟨sj.2, by omega, by omega, rfl⟩

end Carried

end CutGraph

end SymPlGH.Record.Direct
