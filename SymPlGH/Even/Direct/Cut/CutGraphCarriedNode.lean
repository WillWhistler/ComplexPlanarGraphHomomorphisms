module

public import SymPlGH.Even.Direct.Cut.CutGraphCarriedRead

/-!
# The carried positions of a starting node read the values

See Section 12.

The carried positions of the starting node of a vertex have, entry by entry, the members their member reads take off
the values (`carried_nodeAt`): at a coupon node the members of its runs at the exposed ends of its ports
(`carriedAt_ports`); at an owner those of its recipe (`carriedRead`); at the read layer of a strand start at a port of
the node the member of the run at the letter of the start, at its place in the port (`readsCarried_read`). The place
is inside the port (`readPos_lt_terminal`): the piece before the letter is shorter than the word of the ribbon.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## Lists -/

/-- Pointwise related lists map to pointwise related lists of the zip. -/
theorem forall₂_zip_map {α β γ δ : Type} {Rel : α → β → Prop} {Rel' : γ → δ → Prop} (f : α → γ) (g : α × β → δ) :
    ∀ {A : List α} {B : List β}, (∀ a, ∀ b ∈ B, Rel a b → Rel' (f a) (g (a, b))) → List.Forall₂ Rel A B →
      List.Forall₂ Rel' (A.map f) ((A.zip B).map g)
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, hR, .cons hab t => by
      rw [List.map_cons, List.zip_cons_cons, List.map_cons]
      exact .cons (hR _ _ List.mem_cons_self hab)
        (forall₂_zip_map f g (fun a b hb h => hR a b (List.mem_cons_of_mem _ hb) h) t)

/-- A pointwise relation on the second components lifts to the zip. -/
theorem forall₂_zipWith_snd {α β γ δ : Type} {Rel : β → δ → Prop} (g : α → γ) {ms : List β} {K : List δ}
    (h : List.Forall₂ Rel ms K) : ∀ {l : List α}, l.length = ms.length →
      List.Forall₂ (fun (e : β × γ) m => Rel e.1 m) (List.zipWith (fun s m => (m, g s)) l ms) K := by
  induction h with
  | nil =>
      intro l _
      rw [List.zipWith_nil_right]
      exact .nil
  | cons hab _ ih =>
      intro l hl
      cases l with
      | nil => simp at hl
      | cons s l =>
          rw [List.zipWith_cons_cons]
          exact .cons hab (ih (by simpa using hl))

/-- Indexed maps preserve a pointwise relation that ignores the index. -/
theorem forall₂_mapIdx_left {α β γ : Type} {Rel : α → β → Prop} {Rel' : γ → β → Prop} (g : ℕ → α → γ)
    (hR : ∀ k a b, Rel a b → Rel' (g k a) b) :
    ∀ {A : List α} {B : List β}, List.Forall₂ Rel A B → List.Forall₂ Rel' (A.mapIdx g) B
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hab t => by
      rw [List.mapIdx_cons]
      exact .cons (hR 0 _ _ hab) (forall₂_mapIdx_left (fun i => g (i + 1)) (fun k a b hr => hR (k + 1) a b hr) t)

/-- Lists with equal mapped forms have the lengths given by the relation. -/
theorem forall₂_lens_of_map_eq {α β Q : Type} (f : α → β) (g : Q → ℕ) {row : List Q} {B : List (List α)}
    (hB : List.Forall₂ (fun q ms => ms.length = g q) row B) :
    ∀ {A : List (List α)}, A.map (List.map f) = B.map (List.map f) →
      List.Forall₂ (fun q ms => ms.length = g q) row A := by
  induction hB with
  | nil =>
      intro A h
      rw [List.map_nil, List.map_eq_nil_iff] at h
      subst h
      exact .nil
  | cons hb _ ih =>
      intro A h
      cases A with
      | nil => simp at h
      | cons a A =>
          rw [List.map_cons, List.map_cons, List.cons.injEq] at h
          refine .cons ?_ (ih h.2)
          have e := congrArg List.length h.1
          simp only [List.length_map] at e
          rw [e]
          exact hb

/-! ## The read layers -/

section Layers

variable (P : DecoProgram) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ))

/-- The carried layer of a row without the start port is empty. -/
theorem layerCarried_of_not_mem (q0 : ℕ × Bool) (n : ℕ) :
    ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)), q0 ∉ row →
      layerCarried P segsQ q0 n base row mss = []
  | _, [], _, _ => by simp [layerCarried]
  | _, _ :: _, [], _ => by simp [layerCarried]
  | base, q :: row, _ :: mss, h => by
      have hq : q ≠ q0 := fun e => h (by rw [← e]; exact List.mem_cons_self)
      simp only [layerCarried, hq, ↓reduceIte, List.nil_append, Nat.add_zero]
      exact layerCarried_of_not_mem q0 n base row mss fun h' => h (List.mem_cons_of_mem _ h')

/-- **A read layer carries one entry**, at the run of its port, when the ports of the row are distinct. -/
theorem layerCarried_single (q0 : ℕ × Bool) (n : ℕ) :
    ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)), row.Nodup → q0 ∈ row →
      mss.length = row.length →
      layerCarried P segsQ q0 n base row mss =
        [((readRef P (segsQ q0) (mss.getD (row.idxOf q0) []) n).1,
          (readRef P (segsQ q0) (mss.getD (row.idxOf q0) []) n).2, base)]
  | _, [], _, _, h, _ => absurd h List.not_mem_nil
  | _, _ :: _, [], _, _, h => absurd h (by simp)
  | base, q :: row, ms :: mss, hnd, h, hl => by
      rw [List.nodup_cons] at hnd
      by_cases hq : q = q0
      · subst hq
        simp only [layerCarried, ↓reduceIte, List.idxOf_cons_self, List.getD_cons_zero]
        rw [layerCarried_of_not_mem P segsQ _ n _ row mss hnd.1, List.append_nil]
      · have h' : q0 ∈ row := (List.mem_cons.mp h).resolve_left (Ne.symm hq)
        simp only [layerCarried, hq, ↓reduceIte, List.nil_append, Nat.add_zero]
        rw [layerCarried_single q0 n base row mss hnd.2 h' (by simpa using hl)]
        simp [hq]

/-- With segments of one letter, the member read at a place of a port is the member of the run there. -/
theorem readRef_unit_fst {l : List (ℕ × Bool × Bool × ℕ)} {ms : List AccTerm} (hu : ∀ s ∈ l, P.len s.1 = 1)
    (hl : l.length = ms.length) (n : ℕ) : (readRef P l ms n).1 = ms.getD n .one := by
  unfold readRef
  rw [letterRefs_unit P hu]
  by_cases hn : n < ms.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hn, List.getElem_zipWith]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

end Layers

section Reads

variable {L : ExactFieldPresentation} {R : RecordDatum L} (P : DecoProgram)
  (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (ws : WordProgram) {G : Type} [Group G]
  (leaf : ℕ → G) (w : CEnd → CutValG G)
  (leaf' fr' : ℕ → G)

/-- **The read layers of a node carry the members of the runs at the letters of their strand starts**, one entry for
every strand start at a port of the node. -/
theorem readsCarried_read (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    {row : List (ℕ × Bool)} {mss : List (List AccTerm)} (hnd : row.Nodup) (hl : mss.length = row.length)
    (E : ℕ → ℕ → CEnd) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      (∀ st ∈ pieces, readPort endOf st ∈ row →
        ((readRef P (segsQ (readPort endOf st)) (mss.getD (row.idxOf (readPort endOf st)) [])
          (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length).1).eval leaf' fr' =
          (w (E (row.idxOf (readPort endOf st)) (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length)).2.2) →
      List.Forall₂ (CarRead leaf w leaf' fr') (readsCarried P segsQ ws letter endOf e0 addr row mss pieces c)
        ((pieces.filter fun st => decide (readPort endOf st ∈ row)).map fun st =>
          MemberRead.at (E (row.idxOf (readPort endOf st)) (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length)
            .one)
  | [], _, _ => .nil
  | st :: rest, c, h => by
      by_cases hr : readPort endOf st ∈ row
      · simp only [readsCarried, hr, ↓reduceIte, List.filter_cons, decide_true, List.map_cons]
        rw [layerCarried_single P segsQ _ _ _ row mss hnd hr hl, List.singleton_append]
        refine .cons ?_ (readsCarried_read letter endOf e0 addr hnd hl E rest _
          fun st' hst' => h st' (List.mem_cons_of_mem _ hst'))
        show _ = memberEval leaf w (.at _ .one)
        rw [h st List.mem_cons_self hr]
        simp [memberEval, AccTerm.eval]
      · simp only [readsCarried, hr, ↓reduceIte, List.filter_cons, decide_false, Bool.false_eq_true]
        exact readsCarried_read letter endOf e0 addr hnd hl E rest c
          fun st' hst' => h st' (List.mem_cons_of_mem _ hst')

/-- **The positions of the ports of a coupon node carry the members of their runs**, read at the exposed ends. -/
theorem carriedAt_ports {row : List (ℕ × Bool)} {mss : List (List AccTerm)} (base : ℕ) (Ln : ℕ × Bool → ℕ)
    (E : ℕ → ℕ → CEnd) (hu : ∀ q ∈ row, ∀ s ∈ segsQ q, P.len s.1 = 1)
    (hlen : List.Forall₂ (fun q ms => ms.length = (segsQ q).length) row mss)
    (hL : ∀ q ∈ row, (segsQ q).length = Ln q)
    (hv : ∀ k (hk : k < row.length), ∀ j < Ln row[k],
      ((mss.getD k []).getD j .one).eval leaf' fr' = (w (E k j)).2.2) :
    List.Forall₂ (CarRead leaf w leaf' fr') (carriedAt P base (row.flatMap segsQ) mss.flatten)
      ((List.range row.length).flatMap fun k =>
        (List.range (Ln (row.getD k (0, false)))).map fun j => MemberRead.at (E k j) .one) := by
  have hu' : ∀ s ∈ row.flatMap segsQ, P.len s.1 = 1 := by
    intro s hs
    obtain ⟨q, hq, hs⟩ := List.mem_flatMap.mp hs
    exact hu q hq s hs
  have hml : mss.length = row.length := hlen.length_eq.symm
  have hsum : (row.flatMap segsQ).length = mss.flatten.length := by
    rw [List.length_flatMap, List.length_flatten]
    congr 1
    exact (map_eq_of_forall₂ _ _ (fun q ms h => h.symm) hlen)
  -- the members, port by port
  have hK : List.Forall₂ (fun (a : AccTerm) m => a.eval leaf' fr' = memberEval leaf w m) mss.flatten
      ((List.range row.length).flatMap fun k =>
        (List.range (Ln (row.getD k (0, false)))).map fun j => MemberRead.at (E k j) .one) := by
    rw [List.flatMap_def]
    refine List.rel_flatten (forall₂_of_getElem (by simp [hml]) fun k h1 h2 => ?_)
    have hk : k < row.length := by omega
    have hlk : (mss[k]).length = Ln row[k] := by
      have e := hlen.get hk h1
      simp only [List.get_eq_getElem] at e
      rw [e]
      exact hL _ (List.getElem_mem hk)
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ hk]
    refine forall₂_of_getElem (by simp [hlk]) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    have e := hv k hk j (by omega)
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ hj1] at e
    rw [e]
    simp [memberEval, AccTerm.eval]
  unfold carriedAt
  rw [letterRefs_unit P hu']
  exact forall₂_mapIdx_left (Rel' := CarRead leaf w leaf' fr')
    (fun j (e : AccTerm × ℕ × ℕ × Bool) => (e.1, e.2, base + j)) (fun _ _ _ h => h)
    (forall₂_zipWith_snd (fun s : ℕ × Bool × Bool × ℕ => (s.1, 0, s.2.1)) hK hsum)

end Reads

/-! ## The member reads of the carried positions -/

section MemberReads

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (p : MacroState)

/-- Every layer read is a member read at an end with the unit term. -/
theorem layerReads_at (a ra : ℕ) (b : Bool) (n : ℕ) :
    ∀ m ∈ layerReads Dd p a ra b n, ∃ e, m = MemberRead.at e .one := by
  intro m hm
  simp only [layerReads, List.mem_flatten, List.mem_map] at hm
  obtain ⟨_, ⟨_, -, rfl⟩, hm⟩ := hm
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hm
  exact ⟨_, rfl⟩

/-- **The member reads of the carried positions of a recipe read one end each**, without a group term. -/
theorem passCarriedReads_at : ∀ (r : Recipe), ∀ m ∈ passCarriedReads NT Dd p r, ∃ e, m = MemberRead.at e .one
  | .coupon l s t, m, hm => by
      simp only [passCarriedReads] at hm
      split_ifs at hm
      · rcases List.mem_append.mp hm with hm | hm
        · split at hm
          · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hm
            exact ⟨_, rfl⟩
          · simp at hm
        · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hm
          exact ⟨_, rfl⟩
      · split at hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact layerReads_at Dd p _ _ _ _ m hm
          · split at hm
            · exact layerReads_at Dd p _ _ _ _ m hm
            · exact layerReads_at Dd p _ _ _ _ m hm
        · simp at hm
  | .identity _, m, hm => by simp [passCarriedReads] at hm
  | .cup _, m, hm => by simp [passCarriedReads] at hm
  | .cap _, m, hm => by
      simp only [passCarriedReads, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
      obtain ⟨_, -, rfl | rfl⟩ := hm <;> exact ⟨_, rfl⟩
  | .comp f g, m, hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact passCarriedReads_at f m hm
      · exact passCarriedReads_at g m hm
  | .tensor f g, m, hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact passCarriedReads_at f m hm
      · exact passCarriedReads_at g m hm

/-- **The member reads of the carried positions of a node read one end each**, without a group term. -/
theorem nodeCarriedReads_at (i : ℕ) : ∀ m ∈ nodeCarriedReads NT Dd p i, ∃ e, m = MemberRead.at e .one := by
  intro m hm
  simp only [nodeCarriedReads] at hm
  rcases List.mem_append.mp hm with hm | hm
  · split at hm
    · simp only [List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, _, _, _, rfl⟩ := hm
      exact ⟨_, rfl⟩
    · exact passCarriedReads_at NT Dd p _ m hm
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨_, rfl⟩

end MemberReads

/-! ## The carried positions of a starting node -/

section Node

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G) (w : CEnd → CutValG G) (leaf' fr' : ℕ → G)

/-- **The carried positions of the starting node of a vertex have the members their member reads take off the
values** (Section 12), when the runs of its ports read the values at its exposed ends, the strand starts
at its ports are inside their ports and the carried positions of its recipe read the values. -/
theorem carried_nodeAt {i : ℕ}
    (hu : ∀ q, ∀ s ∈ Dd.portSegs p q, (Dd.prog p).len s.1 = 1)
    (hlen : ∀ q ∈ (vertexAt p i).2, (Dd.portSegs p q).length = portLen p q)
    (hnd : (vertexAt p i).2.Nodup)
    (heq : (nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p (vertexAt p i)).map
          (List.map (AccTerm.eval leaf' fr')) =
      (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) p (vertexAt p i)).map
        (List.map (AccTerm.eval leaf' fr')))
    (hports : ∀ m < (vertexAt p i).2.length, ∀ j < portLen p (portOf p i m),
      (((nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) p (vertexAt p i)).getD m []).getD j .one).eval
        leaf' fr' = (w (exposedEnd p i m j)).2.2)
    (hn : ∀ st ∈ startPieces Dd.progOf Dd.addrOf p, readPort (readEnd (Dd.prog p)) st ∈ (vertexAt p i).2 →
      (portWordAt (Dd.words p) (readPorts st.2 (readEnd (Dd.prog p) st.2.2.1)).1).length <
        portLen p (readPort (readEnd (Dd.prog p)) st))
    (hown : ∀ r, (vertexAt p i).1 = .inr r → List.Forall₂ (CarRead leaf w leaf' fr')
      (passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (vertexAt p i))
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (vertexAt p i)) (Dd.prog p) r 0 0 [])
      (passCarriedReads NT Dd p r)) :
    List.Forall₂ (CarRead leaf w leaf' fr') (decoCarriedOf X NT T Dd p (vertexAt p i))
      (nodeCarriedReads NT Dd p i) := by
  have hlO := forall₂_lens_of_map_eq (AccTerm.eval leaf' fr') (fun q => (Dd.portSegs p q).length)
    (lens_portsDeco NT Dd p (vertexAt p i)) heq
  have hml := hlO.length_eq.symm
  -- the members of the runs at the exposed ends
  have hval : ∀ k (hk : k < (vertexAt p i).2.length), ∀ j < portLen p (vertexAt p i).2[k],
      (((nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p
          (vertexAt p i)).getD k []).getD j .one).eval leaf' fr' = (w (exposedEnd p i k j)).2.2 := by
    intro k hk j hj
    rw [eval_getD_getD leaf' fr' heq k j]
    exact hports k hk j (by rw [portOf_eq p hk]; exact hj)
  simp only [decoCarriedOf, nodeCarriedOf, nodeCarriedReads]
  refine List.rel_append ?_ ?_
  · rcases hv : (vertexAt p i).1 with l | r
    · exact carriedAt_ports (Dd.prog p) (Dd.portSegs p) leaf w leaf' fr' 1 (portLen p) (exposedEnd p i)
        (fun q _ => hu q) hlO hlen hval
    · exact hown r hv
  · refine readsCarried_read (Dd.prog p) (Dd.portSegs p) (Dd.words p) leaf w leaf' fr' _ _ _ _ hnd hml
      (exposedEnd p i) _ _ fun st hst hr => ?_
    have hk := List.idxOf_lt_length_of_mem hr
    have hq := List.getElem_idxOf hk
    have hlk : (Dd.portSegs p (readPort (readEnd (Dd.prog p)) st)).length =
        ((nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
          (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p
            (vertexAt p i)).getD ((vertexAt p i).2.idxOf (readPort (readEnd (Dd.prog p)) st)) []).length := by
      rw [List.getD_eq_getElem _ _ (by rw [hml]; exact hk)]
      have e := hlO.get hk (by rw [hml]; exact hk)
      simp only [List.get_eq_getElem] at e
      rw [e, hq]
    rw [readRef_unit_fst (Dd.prog p) (hu _) hlk]
    refine hval _ hk _ ?_
    rw [hq]
    exact hn st hst hr

/-- **The carried positions of a starting node read the values**, in the form of the invariant: the entries placed
after the frame base of the vertex, the member reads placed after its variable offset. -/
theorem hcar_nodeAt (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
    (rail : Letter → Bool) {i : ℕ} (Z : ℕ → G)
    (hA : List.Forall₂ (CarRead leaf w (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i))
        (fun f => Z (f + frameBase NT Dd p i)))
      (decoCarriedOf X NT T Dd p (vertexAt p i)) (nodeCarriedReads NT Dd p i)) :
    List.Forall₂ (fun (cW : AccTerm × (ℕ × ℕ × Bool) × ℕ) (cK : MemberRead × (ℕ × ℕ × Bool) × ℕ) =>
        cW.2 = cK.2 ∧ cW.1.eval (lo leaf (varOffset X NT T Dd hpos transportLabel coreOf rail p i)) Z =
          memberEval leaf w (cK.1.shift (varOffset X NT T Dd hpos transportLabel coreOf rail p i)))
      (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).2.1.2.2.2
      (nodeAt X NT T Dd hpos transportLabel coreOf rail p i).2.2.2.2.2.2.1 := by
  simp only [nodeAt, wNodeOf, kNodeOf]
  refine forall₂_zip_map _ _ (fun a b hb h => ⟨rfl, ?_⟩) hA
  obtain ⟨e, rfl⟩ := nodeCarriedReads_at NT Dd p i b hb
  rw [AccTerm.eval_shiftFrame]
  exact h

end Node

/-! ## The places of the strand starts -/

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p : MacroState}

/-- **The letter of a strand start is inside the word of its ribbon** at either end: the piece before it is shorter
than the word. -/
theorem readPos_lt_terminal (hF : SegFacts listOne tsrc p) {st : StrandStart × (ℕ × ℕ × ℕ)}
    (hst : st ∈ startPieces (termDeco NT listOne tsrc rail p).progOf (termDeco NT listOne tsrc rail p).addrOf p)
    (c : Bool) :
    (portWordAt ((termDeco NT listOne tsrc rail p).words p) (readPorts st.2 c).1).length <
      (macroWord p.1 st.1.1).length := by
  set dd : MacroState → RecipeDatum := fun _ => terminalDatum listOne tsrc rail NT p with hdd
  set P := compressDeco (derivedProg dd) wrapperAddr p with hP
  have hstarts : ∀ s ∈ labelStarts p, wrapperAddr p s.1 < (derivedProg dd p).length :=
    fun s _ => wrapperAddr_lt_derivedProg dd p s.1
  obtain ⟨hext, hcut⟩ := compressDeco_spec (derivedProg dd) wrapperAddr p hstarts
  have hs : st.1 ∈ labelStarts p := (List.of_mem_zip hst).1
  obtain ⟨hrib, hk⟩ := mem_drawingStarts.mp (labelStarts_mem hs)
  obtain ⟨-, -, -, w1, -, w3⟩ := forall₂_zip_mem hcut st hst
  rw [← hP] at w1 w3
  have hW0 : (derivedProg dd p ++ [DecoNode.empty]).word (wrapperAddr p st.1.1) = P.word (wrapperAddr p st.1.1) := by
    refine (word_extends hext ?_).symm
    have := wrapperAddr_lt_derivedProg dd p st.1.1
    simp only [List.length_append, List.length_singleton]
    omega
  have hlenW : (P.word (wrapperAddr p st.1.1)).length = (macroWord p.1 st.1.1).length := by
    rw [← DecoProgram.length_occs]
    exact ribbonLen_terminal hF dd hrib
  have hws : ∀ a, (compressWords (derivedProg dd) wrapperAddr p).word a = (P.word a).map Prod.fst :=
    fun a => (word_eraseDecorated P a).symm
  show (portWordAt (compressWords (derivedProg dd) wrapperAddr p) (readPorts st.2 c).1).length < _
  cases c
  · simp only [readPorts, Bool.false_eq_true, ↓reduceIte, portWordAt, hws, List.length_map, w1, hW0,
      List.length_take]
    omega
  · simp only [readPorts, ↓reduceIte, portWordAt, length_dualWord, hws, List.length_map, w3, hW0,
      List.length_drop]
    omega

end Terminal

end CutGraph

end SymPlGH.Record.Direct
