module

public import SymPlGH.Even.Direct.Cut.CutGraphInit

/-!
# The final node of the three runs reads the values

See Section 12.

When the starting nodes of a state read one value function at their own frames (`SimNodes`), the closure of the run
reads it at the unit frames and the variables of the compiled expression (`simAt_final`): every oracle value of
`decoFinalW` selects the letters its origin in `finalKt` reads off the values (`keys_final`), every carried position
has the member its member read takes off the values (`carried_final`), every input of a transport selects the source
letters of the transport (`inputs_final`), and the two ends of every unread ribbon letter carry one member under the
prefixes of the cap of the ribbon (`ribs_final`). The oracle and the tracking elimination have one key list and one
carried list (`keys_fst_final`, `carried_snd_final`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-! ## Lists -/

/-- In a table with distinct keys, a member is found by lookup. -/
theorem lookup_of_mem_nodup {β : Type} : ∀ {l : List (ℕ × β)}, (l.map Prod.fst).Nodup → ∀ {u : ℕ} {b : β},
    (u, b) ∈ l → l.lookup u = some b
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (a, c) :: l, hnd, u, b, h => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h with e | h
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact List.lookup_cons_self
      · have hm : u ∈ l.map Prod.fst := List.mem_map.mpr ⟨(u, b), h, rfl⟩
        have hu : u ≠ a := fun e => hnd.1 (e ▸ hm)
        have hb : (u == a) = false := by simp [hu]
        simp only [List.lookup_cons, hb]
        exact lookup_of_mem_nodup hnd.2 h

/-- A successful lookup comes from an entry of the table. -/
theorem mem_of_lookup_eq {β : Type} : ∀ {l : List (ℕ × β)} {u : ℕ} {b : β}, l.lookup u = some b → (u, b) ∈ l
  | [], _, _, h => by simp at h
  | (a, c) :: l, u, b, h => by
      by_cases hu : u = a
      · subst hu
        rw [List.lookup_cons_self, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · have hb : (u == a) = false := by simp [hu]
        simp only [List.lookup_cons, hb] at h
        exact List.mem_cons_of_mem _ (mem_of_lookup_eq h)

/-- **Lists related pointwise with the same keys have related first entries at every key.** -/
theorem lookup_rel {α β : Type} {Rel : ℕ × α → ℕ × β → Prop} (hR : ∀ a b, Rel a b → a.1 = b.1) :
    ∀ {l₁ : List (ℕ × α)} {l₂ : List (ℕ × β)}, List.Forall₂ Rel l₁ l₂ → ∀ (k : ℕ) (σ : α),
      l₁.lookup k = some σ → ∃ o, l₂.lookup k = some o ∧ Rel (k, σ) (k, o)
  | [], [], .nil, _, _, h => by simp at h
  | (a1, a2) :: _, (b1, b2) :: _, .cons hab t, k, σ, h => by
      have e : a1 = b1 := hR _ _ hab
      subst e
      by_cases hk : k = a1
      · subst hk
        rw [List.lookup_cons_self, Option.some.injEq] at h
        subst h
        exact ⟨b2, List.lookup_cons_self, hab⟩
      · have hb : (k == a1) = false := by simp [hk]
        simp only [List.lookup_cons, hb] at h ⊢
        exact lookup_rel hR t k σ h

/-- Pointwise related lists with related images have equal images. -/
theorem map_eq_of_forall₂ {α β γ : Type} {Rel : α → β → Prop} (f : α → γ) (g : β → γ)
    (h : ∀ a b, Rel a b → f a = g b) : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rel l₁ l₂ → l₁.map f = l₂.map g
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hab t => by rw [List.map_cons, List.map_cons, h _ _ hab, map_eq_of_forall₂ f g h t]

/-- Shifting a key origin by zero leaves it unchanged. -/
theorem KeyOrigin.shift_zero (o : KeyOrigin) : o.shift 0 = o := by
  cases o <;> simp [KeyOrigin.shift, AccTerm.shift_zero]

/-- Shifting a member read by zero leaves it unchanged. -/
theorem MemberRead.shift_zero : ∀ m : MemberRead, m.shift 0 = m
  | .at e g => by simp [MemberRead.shift, AccTerm.shift_zero]
  | .ratio t a b => by simp only [MemberRead.shift, MemberRead.shift_zero t, MemberRead.shift_zero a,
      MemberRead.shift_zero b]

/-- The leaf function at offset zero is the leaf function. -/
theorem lo_zero {G : Type} (leaf : ℕ → G) : lo leaf 0 = leaf := by
  funext i
  simp [lo]

/-! ## The readings of the final node -/

section Final

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G) (w : CEnd → CutValG G)

variable {X NT Dd hpos transportLabel coreOf rail p leaf w} in
/-- **Every oracle value selects the letters its origin reads off the values.** -/
theorem keys_final {rows : List (ℕ × Bool)} {xW xI : NodeW R} {xK : NodeKt R}
    (h : SimAt X NT Dd hpos transportLabel coreOf rail p leaf w rows xW xI xK 0 (fun _ => 1)) :
    ∀ off σ, xW.2.2.1.lookup off = some σ → ∀ dv : ℕ → G,
      DecoSel.slots (Dd.prog p) dv (σ.map (AccTerm.eval leaf (fun _ => 1))) =
        (((xK.2.2.1.lookup off).map (originRead X NT Dd hpos transportLabel coreOf rail p)).getD []).flatMap
          (readSlot leaf w) := by
  intro off σ hσ dv
  obtain ⟨o, ho, -, hD⟩ := lookup_rel (fun a b hab => hab.1) h.turns off σ hσ
  rw [ho, Option.map_some, Option.getD_some, ← KeyOrigin.shift_zero o, ← hD dv, lo_zero]

variable {X NT Dd hpos transportLabel coreOf rail p leaf w} in
/-- **The oracle and the tracking elimination have one key list.** -/
theorem keys_fst_final {rows : List (ℕ × Bool)} {xW xI : NodeW R} {xK : NodeKt R} {o : ℕ} {Z : ℕ → G}
    (h : SimAt X NT Dd hpos transportLabel coreOf rail p leaf w rows xW xI xK o Z) :
    xW.2.2.1.map Prod.fst = xK.2.2.1.map Prod.fst :=
  map_eq_of_forall₂ Prod.fst Prod.fst (fun _ _ hab => hab.1) h.turns

variable {X NT Dd hpos transportLabel coreOf rail p leaf w} in
/-- **The oracle and the tracking elimination have one list of carried positions.** -/
theorem carried_snd_final {rows : List (ℕ × Bool)} {xW xI : NodeW R} {xK : NodeKt R} {o : ℕ} {Z : ℕ → G}
    (h : SimAt X NT Dd hpos transportLabel coreOf rail p leaf w rows xW xI xK o Z) :
    xW.2.2.2.map Prod.snd = xK.2.2.2.1.map Prod.snd :=
  map_eq_of_forall₂ Prod.snd Prod.snd (fun _ _ hab => hab.1) h.carried

variable {X NT Dd hpos transportLabel coreOf rail p leaf w} in
/-- **Every carried position has the member its member read takes off the values.** -/
theorem carried_final {rows : List (ℕ × Bool)} {xW xI : NodeW R} {xK : NodeKt R}
    (h : SimAt X NT Dd hpos transportLabel coreOf rail p leaf w rows xW xI xK 0 (fun _ => 1)) :
    xW.2.2.2.map (fun c => c.1.eval leaf (fun _ => 1)) = xK.2.2.2.1.map fun c => memberEval leaf w c.1 :=
  map_eq_of_forall₂ _ _ (fun a b hab => by rw [← MemberRead.shift_zero b.1, ← hab.2, lo_zero]) h.carried

variable {X NT Dd hpos transportLabel coreOf rail p leaf w} in
/-- **The two ends of every unread letter of a capped ribbon carry one member under the prefixes of the cap.** -/
theorem ribs_final {rows : List (ℕ × Bool)} {xW xI : NodeW R} {xK : NodeKt R}
    (h : SimAt X NT Dd hpos transportLabel coreOf rail p leaf w rows xW xI xK 0 (fun _ => 1)) :
    ∀ t ∈ xK.2.2.1, ∀ q0 P0 q1 P1, t.2 = .ribCap q0 P0 q1 P1 → RibbonEq NT Dd p leaf w q0 P0 q1 P1 := by
  intro t ht q0 P0 q1 P1 heq
  have := h.ribs t ht q0 P0 q1 P1 heq
  rwa [AccTerm.shift_zero, AccTerm.shift_zero] at this

variable {X NT Dd hpos transportLabel coreOf rail p leaf w} in
/-- **Every input of a transport selects the source letters of the transport**, the keys of the tracking elimination
distinct. -/
theorem inputs_final {rows : List (ℕ × Bool)} {xW xI : NodeW R} {xK : NodeKt R}
    (h : SimAt X NT Dd hpos transportLabel coreOf rail p leaf w rows xW xI xK 0 (fun _ => 1))
    (hnd : (xK.2.2.1.map Prod.fst).Nodup) :
    ∀ off σ, (xK.2.2.1.filterMap fun t => if inputOrigin NT Dd transportLabel p t.2 then
        (xI.2.2.1.lookup t.1).map fun σ => (t.1, σ) else none).lookup off = some σ → ∀ dv : ℕ → G,
      DecoSel.slots (Dd.prog p) dv (σ.map (AccTerm.eval leaf (fun _ => 1))) =
        (((xK.2.2.1.lookup off).bind fun o => match o with
          | .word v k =>
              match (vertexAt p v).1 with
              | .inr r => (passInputReads NT Dd transportLabel p r 0).lookup k
              | .inl _ => none
          | _ => none).getD []).flatMap (readSlot leaf w) := by
  intro off σ hσ dv
  have hmem := mem_of_lookup_eq hσ
  obtain ⟨t, ht, hte⟩ := List.mem_filterMap.mp hmem
  by_cases hin : inputOrigin NT Dd transportLabel p t.2 = true
  · simp only [hin, ↓reduceIte] at hte
    obtain ⟨σ', hσ', e⟩ := Option.map_eq_some_iff.mp hte
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hlk : xK.2.2.1.lookup t.1 = some t.2 := lookup_of_mem_nodup hnd ht
    rw [hlk]
    obtain ⟨u, k, hw⟩ : ∃ u k, t.2 = .word u k := by
      cases ht2 : t.2 with
      | word u k => exact ⟨u, k, rfl⟩
      | rotCup _ _ => rw [ht2] at hin; simp [inputOrigin] at hin
      | rotCap _ _ => rw [ht2] at hin; simp [inputOrigin] at hin
      | ribCap _ _ _ _ => rw [ht2] at hin; simp [inputOrigin] at hin
    have := h.inputs (t.1, σ') (mem_of_lookup_eq hσ') t ht rfl u k hw (hw ▸ hin) dv
    rw [lo_zero] at this
    rw [this, hw]
    simp only [Option.bind_some, inputItems]
    cases (vertexAt p u).1 <;> rfl
  · simp [hin] at hte

end Final

/-! ## The run of a state -/

section Run

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G)

/-- Closing nodes with admissible keys gives admissible keys. -/
theorem keysOK_closeNodesKt (e0 : ℕ) : ∀ nodes : List (List (ℕ × Bool) × NodeC R),
    (∀ n ∈ nodes, KeysOK n.2.2.2) → KeysOK (closeNodesKt e0 (nodes.map projK))
  | [], _ => ⟨by simp [closeNodesKt], by simp [closeNodesKt]⟩
  | n :: rest, h => keysOK_tensorKt (h n List.mem_cons_self)
      (keysOK_closeNodesKt e0 rest fun m hm => h m (List.mem_cons_of_mem _ hm))

/-- **The final node of the run reads the values of the starting nodes**, at the unit frames and the variables of the
compiled expression. -/
theorem simAt_final (Q : (CEnd → CutValG G) → Prop) (hQ : ∀ w, Q w → PortLetters Dd p w) (hOK : PortsOK NT Dd p)
    (hN : NodesOK p (initC X NT T Dd hpos transportLabel coreOf rail p))
    (hag : AgreeAllR (Dd.segsOf p) (Dd.progOf p).length (Dd.addrOf p) (Dd.entOf p) (Dd.resetFlags NT p)
      p.1.ribbonNames.length ((initC X NT T Dd hpos transportLabel coreOf rail p).map projW) G)
    (h : SimNodes X NT T Dd hpos transportLabel coreOf rail p leaf Q
      (initC X NT T Dd hpos transportLabel coreOf rail p)) :
    ∃ w, Q w ∧ SimAt X NT Dd hpos transportLabel coreOf rail p leaf w
      ((runC X NT T Dd hpos transportLabel coreOf rail p).flatMap Prod.fst)
      (decoFinalW X NT T Dd hpos transportLabel coreOf rail p) (inputsW X NT T Dd transportLabel p)
      (finalKt X NT T Dd hpos transportLabel coreOf rail p) 0 (fun _ => 1) ∧
      KeysOK (finalKt X NT T Dd hpos transportLabel coreOf rail p) := by
  obtain ⟨hS, hN'⟩ := simNodes_eliminateC X NT T Dd hpos transportLabel coreOf rail p leaf Q hQ hOK
    (Dd.progOf p).length (Dd.addrOf p) p.1.ribbonNames.length _ hN hag h
  obtain ⟨w, hQw, hw⟩ := hS fun _ _ _ => 1
  have hkeys := keys_closeNodesKt (Dd.progOf p).length (runC X NT T Dd hpos transportLabel coreOf rail p)
  have hoff : ∀ ul ∈ (closeNodesKt (Dd.progOf p).length
      ((runC X NT T Dd hpos transportLabel coreOf rail p).map projK)).2.2.2.2,
      varOffset X NT T Dd hpos transportLabel coreOf rail p ul.1 = 0 + ul.2 := by
    intro ul hul
    have hnd : ((closeNodesKt (Dd.progOf p).length
        ((runC X NT T Dd hpos transportLabel coreOf rail p).map projK)).2.2.2.2.map Prod.fst).Nodup := by
      rw [hkeys]
      exact hN'.verts
    unfold varOffset
    rw [finalKt_eq X NT T Dd hpos transportLabel coreOf rail p, lookup_of_mem_nodup hnd (b := ul.2) hul]
    simp
  have hc := simAt_closeC X NT T Dd hpos transportLabel coreOf rail p leaf w (fun _ => 1) (Dd.progOf p).length
    (runC X NT T Dd hpos transportLabel coreOf rail p) 0 hN'.expr hoff fun n hn o' ho' => hw n hn o' ho'
  rw [← decoFinalW_eq, ← inputsW_eq X NT T Dd hpos transportLabel coreOf rail p,
    ← finalKt_eq] at hc
  refine ⟨w, hQw, hc, ?_⟩
  rw [finalKt_eq]
  exact keysOK_closeNodesKt (Dd.progOf p).length _ hN'.keys

end Run

end CutGraph

end SymPlGH.Record.Direct
