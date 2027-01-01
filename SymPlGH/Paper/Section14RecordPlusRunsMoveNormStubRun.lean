module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormTrace

/-!
# The steps of the normal form with the removed crossings (proof of Lemma 14.23, `Trees`)

The normal form of a tree removes each crossing over a tree without leaves: the step `TStep.stub` (a leg that ends
nowhere). On the state of the trees (`NState`) the removal takes the crossing out of the crossings and its two
sides, which stand next to each other in the contour, out of the contour (`TStep.applyD`); it applies where the
crossing is present with its two sides together (`TStep.PreD`). The mergings and the absorptions act and apply as
before. `NRunD` is a sequence of such steps, and the normal form of every tree, with or without crossings on legs
that end nowhere, is one (`RTree.norm_runD`, `normList_runD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The steps with the removals -/

/-- **Where a step applies**, a removal where its crossing is present with its two sides together in the contour,
no other item of the contour being a side of it. -/
def TStep.PreD : TStep → NState → Prop
  | .merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws, σ => (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).Pre σ
  | .absorb key kc kr pc inv z d ws, σ => (TStep.absorb key kc kr pc inv z d ws).Pre σ
  | .stub key p inv, σ => (key, p, inv) ∈ σ.cross ∧ ∃ A B : List (RItem ⊕ ℕ),
      σ.cits = A ++ [.inl ⟨key, some false, p⟩, .inl ⟨key, some true, p⟩] ++ B ∧
      ∀ it, Sum.inl it ∈ A ++ B → it.key ≠ key

/-- **A step on the state**, a removal taking its crossing and its sides out. -/
def TStep.applyD : TStep → NState → NState
  | .merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws, σ => (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ
  | .absorb key kc kr pc inv z d ws, σ => (TStep.absorb key kc kr pc inv z d ws).apply σ
  | .stub key p inv, σ => ⟨σ.cross.filter (fun c => c.1 ≠ key), σ.reads,
      σ.cits.flatMap (liftSteps [NormStep.stub key p inv]), σ.ws, σ.b⟩

theorem TStep.preD_eqv {x : TStep} {σ σ' : NState} (h : σ.Eqv σ') (hp : x.PreD σ) : x.PreD σ' := by
  cases x with
  | merge => simp only [TStep.PreD] at hp ⊢; exact TStep.pre_eqv h hp
  | absorb => simp only [TStep.PreD] at hp ⊢; exact TStep.pre_eqv h hp
  | stub key p inv =>
    obtain ⟨h₁, -, h₃, -, -⟩ := h
    obtain ⟨hm, A, B, hc, hk⟩ := hp
    exact ⟨(h₁ _).mp hm, A, B, h₃ ▸ hc, hk⟩

theorem TStep.applyD_eqv (x : TStep) {σ σ' : NState} (h : σ.Eqv σ') : (x.applyD σ).Eqv (x.applyD σ') := by
  cases x with
  | merge => exact TStep.apply_eqv _ h
  | absorb => exact TStep.apply_eqv _ h
  | stub key p inv =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
    refine ⟨fun c => ?_, h₂, by simp only [TStep.applyD, h₃], h₄, h₅⟩
    simp only [TStep.applyD, List.mem_filter, h₁]

/-- **A run of steps with the removals**, from one state to another. -/
def NRunD : List TStep → NState → NState → Prop
  | [], σ, σ' => σ.Eqv σ'
  | x :: tr, σ, σ' => x.PreD σ ∧ NRunD tr (x.applyD σ) σ'

theorem NRunD.eqv_left : ∀ {tr : List TStep} {σ₀ σ σ' : NState}, σ₀.Eqv σ → NRunD tr σ σ' → NRunD tr σ₀ σ'
  | [], _, _, _, h₀, h => h₀.trans h
  | x :: tr, _, _, _, h₀, ⟨hp, h⟩ =>
    ⟨TStep.preD_eqv (by obtain ⟨a, b, c, d, e⟩ := h₀; exact ⟨fun c => (a c).symm, fun c => (b c).symm, c.symm,
      d.symm, e.symm⟩) hp, NRunD.eqv_left (x.applyD_eqv h₀) h⟩

theorem NRunD.eqv_right : ∀ {tr : List TStep} {σ σ' σ'' : NState}, NRunD tr σ σ' → σ'.Eqv σ'' → NRunD tr σ σ''
  | [], _, _, _, h, h' => h.trans h'
  | _ :: _, _, _, _, ⟨hp, h⟩, h' => ⟨hp, NRunD.eqv_right h h'⟩

theorem NRunD.append : ∀ {l₁ l₂ : List TStep} {σ σ' σ'' : NState}, NRunD l₁ σ σ' → NRunD l₂ σ' σ'' →
    NRunD (l₁ ++ l₂) σ σ''
  | [], _, _, _, _, h₁, h₂ => NRunD.eqv_left h₁ h₂
  | _ :: _, _, _, _, _, ⟨hp, h₁⟩, h₂ => ⟨hp, NRunD.append h₁ h₂⟩

/-- A run without removals is a run with them. -/
theorem NRun.nrunD : ∀ {tr : List TStep} {σ σ' : NState}, NRun tr σ σ' → NRunD tr σ σ'
  | [], _, _, h => h
  | x :: _, _, _, ⟨hp, h⟩ => by
    cases x with
    | merge => exact ⟨hp, NRun.nrunD h⟩
    | absorb => exact ⟨hp, NRun.nrunD h⟩
    | stub => exact hp.elim

theorem liftSteps_stub_free {key p : ℕ} {inv : Bool} {it : RItem} (h : it.key ≠ key) :
    liftSteps [NormStep.stub key p inv] (.inl it) = [.inl it] := by
  simp [liftSteps, NormStep.applyAll, NormStep.applyItems, h]

theorem flatMap_lift_stub_free {key p : ℕ} {inv : Bool} {L : List (RItem ⊕ ℕ)}
    (h : ∀ it, Sum.inl it ∈ L → it.key ≠ key) : L.flatMap (liftSteps [NormStep.stub key p inv]) = L := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    rw [List.flatMap_cons, ih fun it hit => h it (List.mem_cons_of_mem _ hit)]
    cases y with
    | inl it => rw [liftSteps_stub_free (h it List.mem_cons_self)]; rfl
    | inr c => rfl

/-! ## The normal form is a run of steps -/

mutual
theorem RTree.norm_runD : ∀ (t : RTree) (s : WordProgram × ℕ), t.keys.Nodup → (∀ κ ∈ t.keys, κ < s.2) →
    ∀ (X : List (ℕ × ℕ × Bool)) (Y : List (ℕ × ℕ × ℕ)) (A B : List (RItem ⊕ ℕ)),
    NCtx X Y A B t.keys s.2 →
    NRunD (t.normT s) ⟨X ++ t.crossT, Y ++ t.readoutsKND, A ++ t.citems ++ B, s.1, s.2⟩
      ⟨X ++ (t.norm s).1.crossT, Y ++ (t.norm s).1.readoutsKND, A ++ (t.norm s).1.citems ++ B,
        (t.norm s).2.1.1, (t.norm s).2.1.2⟩ ∧
    KeysOut t.keys (t.norm s).1.keys s.2 (t.norm s).2.1.2
  | .equality cs, s, hnd, hlt, X, Y, A, B, hc => by
    obtain ⟨h₁, h₂⟩ := RForest.norm_runD cs s hnd hlt X Y A B hc
    have eC := collapse_flatMap RTree.crossT RForest.crossT (fun _ => rfl) RForest.crossT_flat
      (RForest.norm cs s).1
    have eR := collapse_flatMap RTree.readoutsKND RForest.readoutsKND (fun _ => rfl) RForest.readouts_flat
      (RForest.norm cs s).1
    have eI := collapse_flatMap RTree.citems RForest.citems (fun _ => rfl) RForest.citems_flat (RForest.norm cs s).1
    have eK := collapse_flatMap RTree.keys RForest.keys (fun _ => rfl) RForest.keys_flat (RForest.norm cs s).1
    simp only [RTree.normT, RTree.norm, RTree.crossT, RTree.readoutsKND, RTree.citems, RTree.keys, eC, eR, eI, eK]
    exact ⟨h₁, h₂⟩
  | .readout key k p d, s, _, _, X, Y, A, B, _ =>
    ⟨NState.Eqv.refl _, by simp [KeysOut, RTree.keys, RTree.norm]⟩
  | .corner c, s, _, _, X, Y, A, B, _ => ⟨NState.Eqv.refl _, by simp [KeysOut, RTree.keys, RTree.norm]⟩
  | .crossing key p inv c, s, hnd, hlt, X, Y, A, B, hc => by
    rw [keys_crossing] at hnd hlt
    have hkc : key ∉ c.keys := (List.nodup_cons.mp hnd).1
    have hcnd : c.keys.Nodup := (List.nodup_cons.mp hnd).2
    have hkey : key < s.2 := hlt key List.mem_cons_self
    obtain ⟨hcX, hcY, hcA⟩ := hc
    have hc' : NCtx (X ++ [(key, p, inv)]) Y (A ++ [.inl ⟨key, some false, p⟩]) (.inl ⟨key, some true, p⟩ :: B)
        c.keys s.2 := by
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun it hit => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨a, b⟩ := hcX x hx; exact ⟨fun h => a (List.mem_cons_of_mem _ h), b⟩
        · rw [List.mem_singleton] at hx; subst hx; exact ⟨hkc, hkey⟩
      · obtain ⟨a, b⟩ := hcY x hx; exact ⟨fun h => a (List.mem_cons_of_mem _ h), b⟩
      · rcases List.mem_append.mp hit with hit | hit
        · rcases List.mem_append.mp hit with hit | hit
          · obtain ⟨a, b⟩ := hcA it (List.mem_append_left _ hit); exact ⟨fun h => a (List.mem_cons_of_mem _ h), b⟩
          · rw [List.mem_singleton, Sum.inl.injEq] at hit; rw [hit]; exact ⟨hkc, hkey⟩
        · rcases List.mem_cons.mp hit with hit | hit
          · rw [Sum.inl.injEq] at hit; rw [hit]; exact ⟨hkc, hkey⟩
          · obtain ⟨a, b⟩ := hcA it (List.mem_append_right _ hit); exact ⟨fun h => a (List.mem_cons_of_mem _ h), b⟩
    obtain ⟨hr, hko, hkf, hb⟩ := RTree.norm_runD c s hcnd (fun κ h => hlt κ (List.mem_cons_of_mem _ h)) 
      (X ++ [(key, p, inv)]) Y (A ++ [.inl ⟨key, some false, p⟩]) (.inl ⟨key, some true, p⟩ :: B) hc'
    have hst : (X ++ (RTree.crossing key p inv c).crossT) = (X ++ [(key, p, inv)]) ++ c.crossT := by
      simp [RTree.crossT]
    have hsi : A ++ (RTree.crossing key p inv c).citems ++ B =
        (A ++ [.inl ⟨key, some false, p⟩]) ++ c.citems ++ (.inl ⟨key, some true, p⟩ :: B) := by
      simp [RTree.citems]
    -- the keys of the normal form of `c`
    set c' := (c.norm s).1 with hc'def
    set s' := (c.norm s).2.1 with hs'def
    have hkc' : key ∉ c'.keys := fun h => by
      rcases hkf key h with h | ⟨h, -⟩
      · exact hkc h
      · omega
    have hoff : ∀ κ ∈ c'.keys, κ ∉ (key :: c.keys) → s.2 ≤ κ := fun κ h hn => by
      rcases hkf κ h with h' | ⟨h', -⟩
      · exact absurd (List.mem_cons_of_mem _ h') hn
      · exact h'
    simp only [RTree.normT, RTree.norm]
    rw [← hc'def, ← hs'def]
    refine ⟨NRunD.append (NRunD.eqv_left (by rw [hst, hsi]; exact NState.Eqv.refl _) hr) ?_, ?_⟩
    · clear_value c' s'
      cases c' with
      | equality cs₀ =>
        cases cs₀ with
        | nil =>
          simp only [RTree.crossOnT, RTree.crossOn, NRunD, TStep.PreD, TStep.applyD]
          have hAk : ∀ it, Sum.inl it ∈ A ++ B → it.key ≠ key := fun it hit e =>
            (hcA it hit).1 (e ▸ List.mem_cons_self)
          refine ⟨⟨by simp [RTree.crossT, RForest.crossT], A, B, by simp [RTree.citems, RForest.citems], hAk⟩, ?_⟩
          refine NState.eqv_mk (fun x => ?_) (fun x => by simp [RTree.readoutsKND, RForest.readoutsKND]) ?_ rfl rfl
          · simp only [RTree.crossT, RForest.crossT, List.append_nil, List.mem_filter, List.mem_append,
              List.mem_singleton, decide_eq_true_eq]
            constructor
            · rintro ⟨hx | rfl, hn⟩
              · exact hx
              · exact absurd rfl hn
            · intro hx; exact ⟨.inl hx, fun e => (hcX x hx).1 (e ▸ List.mem_cons_self)⟩
          · simp only [RTree.citems, RForest.citems, List.append_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
            rw [flatMap_lift_stub_free (fun it hit => hAk it (List.mem_append_left _ hit)),
              flatMap_lift_stub_free (fun it hit => hAk it (List.mem_append_right _ hit))]
            simp [liftSteps, NormStep.applyAll, NormStep.applyItems]
        | cons u us =>
          simp only [RTree.crossOnT, RTree.crossOn]
          exact NState.eqv_mk (fun x => by simp [RTree.crossT]) (fun x => by simp [RTree.readoutsKND])
            (by simp [RTree.citems]) rfl rfl
      | corner cc =>
        simp only [RTree.crossOnT, RTree.crossOn]
        exact NState.eqv_mk (fun x => by simp [RTree.crossT]) (fun x => by simp [RTree.readoutsKND])
          (by simp [RTree.citems]) rfl rfl
      | crossing k₂ p₂ inv₂ c₂ =>
        rw [keys_crossing] at hko hkc' hoff
        have hk₂c₂ : k₂ ∉ c₂.keys := (List.nodup_cons.mp hko).1
        have hkk₂ : key ≠ k₂ := fun e => hkc' (e ▸ List.mem_cons_self)
        have hkc₂ : key ∉ c₂.keys := fun h => hkc' (List.mem_cons_of_mem _ h)
        -- items of the context are free
        have hAfree : ∀ it, Sum.inl it ∈ A ++ B → it.key ≠ key ∧ it.key ≠ k₂ := by
          intro it hit
          obtain ⟨a, b⟩ := hcA it hit
          refine ⟨fun e => a (e ▸ List.mem_cons_self), fun e => ?_⟩
          have := hoff k₂ List.mem_cons_self (fun h => a (e ▸ h))
          omega
        have hc₂free : ∀ it, Sum.inl it ∈ c₂.citems → it.key ≠ key ∧ it.key ≠ k₂ := by
          intro it hit
          have hk := RTree.citems_keys c₂ it hit
          exact ⟨fun e => hkc₂ (e ▸ hk), fun e => hk₂c₂ (e ▸ hk)⟩
        have hXfree : ∀ x ∈ X, x.1 ≠ key ∧ x.1 ≠ k₂ := by
          intro x hx
          obtain ⟨a, b⟩ := hcX x hx
          refine ⟨fun e => a (e ▸ List.mem_cons_self), fun e => ?_⟩
          have := hoff k₂ List.mem_cons_self (fun h => a (e ▸ h))
          omega
        have hc₂cross : ∀ x ∈ c₂.crossT, x.1 ≠ key ∧ x.1 ≠ k₂ := by
          intro x hx
          have hk := RTree.crossT_keys c₂ x hx
          exact ⟨fun e => hkc₂ (e ▸ hk), fun e => hk₂c₂ (e ▸ hk)⟩
        have mfree : ∀ it, (it.key ≠ key ∧ it.key ≠ k₂) → ¬ MergeTouch key k₂ it := by
          rintro it ⟨h₁, h₂⟩ ⟨h | h, -⟩ <;> contradiction
        simp only [RTree.crossOnT, RTree.crossOn, NRunD, TStep.PreD, TStep.applyD]
        refine ⟨⟨rfl, rfl, hkk₂, by simp, by simp [RTree.crossT], ?_⟩, ?_⟩
        · refine ⟨[A, [.inl ⟨key, some false, p⟩, .inl ⟨k₂, some false, p₂⟩], c₂.citems,
            [.inl ⟨k₂, some true, p₂⟩, .inl ⟨key, some true, p⟩], B], by simp [RTree.citems], ?_⟩
          intro g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl
          · exact .inl fun it hit => mfree it (hAfree it (List.mem_append_left _ hit))
          · exact .inr (.inl rfl)
          · exact .inl fun it hit => mfree it (hc₂free it hit)
          · exact .inr (.inr rfl)
          · exact .inl fun it hit => mfree it (hAfree it (List.mem_append_right _ hit))
        · refine NState.eqv_mk (fun x => ?_) (fun x => by simp [RTree.readoutsKND]) ?_ rfl rfl
          · simp only [TStep.apply, RTree.crossT, List.mem_cons, List.mem_filter, List.mem_append,
              List.mem_singleton, decide_eq_true_eq, List.not_mem_nil, or_false]
            constructor
            · rintro (rfl | ⟨(hx | rfl) | rfl | hx, hn⟩)
              · exact .inr (.inl rfl)
              · exact .inl hx
              · exact absurd rfl hn.1
              · exact absurd rfl hn.2
              · exact .inr (.inr hx)
            · rintro (hx | rfl | hx)
              · exact .inr ⟨.inl (.inl hx), hXfree x hx⟩
              · exact .inl rfl
              · exact .inr ⟨.inr (.inr hx), hc₂cross x hx⟩
          · simp only [TStep.apply, TStep.step, RTree.citems, List.flatMap_append, List.flatMap_cons,
              List.flatMap_nil, List.append_nil]
            rw [flatMap_lift_merge_free (fun it hit => mfree it (hAfree it (List.mem_append_left _ hit))),
              flatMap_lift_merge_free (fun it hit => mfree it (hc₂free it hit)),
              flatMap_lift_merge_free (fun it hit => mfree it (hAfree it (List.mem_append_right _ hit)))]
            simp [liftSteps, NormStep.applyAll, NormStep.applyItems, TStep.step, hkk₂, Ne.symm hkk₂]
      | readout kr kk z d =>
        rw [show (RTree.readout kr kk z d).keys = [kr] from rfl] at hko hkc' hoff
        have hkkr : key ≠ kr := fun e => hkc' (e ▸ List.mem_singleton_self _)
        have hAfree : ∀ it, Sum.inl it ∈ A ++ B → it.key ≠ key ∧ it.key ≠ kr := by
          intro it hit
          obtain ⟨a, b⟩ := hcA it hit
          refine ⟨fun e => a (e ▸ List.mem_cons_self), fun e => ?_⟩
          have := hoff kr (List.mem_singleton_self _) (fun h => a (e ▸ h))
          omega
        have hYfree : ∀ x ∈ Y, x.1 ≠ kr := by
          intro x hx
          obtain ⟨a, b⟩ := hcY x hx
          intro e
          have := hoff kr (List.mem_singleton_self _) (fun h => a (e ▸ h))
          omega
        have hXfree : ∀ x ∈ X, x.1 ≠ key := by
          intro x hx e
          exact (hcX x hx).1 (e ▸ List.mem_cons_self)
        have afree : ∀ it, (it.key ≠ key ∧ it.key ≠ kr) → ¬ AbsorbTouch key kr it := by
          rintro it ⟨h₁, h₂⟩ (⟨h, -⟩ | ⟨h, -⟩) <;> contradiction
        simp only [RTree.crossOnT, RTree.crossOn, NRunD, TStep.PreD, TStep.applyD]
        refine ⟨⟨rfl, rfl, by simp, by simp [RTree.readoutsKND], ?_⟩, ?_⟩
        · refine ⟨[A, [.inl ⟨key, some false, p⟩, .inl ⟨kr, none, z⟩, .inl ⟨key, some true, p⟩], B],
            by simp [RTree.citems], ?_⟩
          intro g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact .inl fun it hit => afree it (hAfree it (List.mem_append_left _ hit))
          · exact .inr rfl
          · exact .inl fun it hit => afree it (hAfree it (List.mem_append_right _ hit))
        · refine NState.eqv_mk (fun x => ?_) (fun x => ?_) ?_ rfl rfl
          · simp only [TStep.apply, RTree.crossT, List.append_nil, List.mem_filter, List.mem_append,
              List.mem_singleton, decide_eq_true_eq, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨hx | rfl, hn⟩
              · exact hx
              · exact absurd rfl hn
            · intro hx; exact ⟨.inl hx, hXfree x hx⟩
          · simp only [TStep.apply, RTree.readoutsKND, List.mem_cons, List.mem_filter, List.mem_append,
              List.mem_singleton, decide_eq_true_eq, List.not_mem_nil, or_false]
            constructor
            · rintro (rfl | ⟨hx | rfl, hn⟩)
              · exact .inr rfl
              · exact .inl hx
              · exact absurd rfl hn
            · rintro (hx | rfl)
              · exact .inr ⟨.inl hx, hYfree x hx⟩
              · exact .inl rfl
          · simp only [TStep.apply, TStep.step, RTree.citems, List.flatMap_append, List.flatMap_cons,
              List.flatMap_nil, List.append_nil]
            rw [flatMap_lift_absorb_free (fun it hit => afree it (hAfree it (List.mem_append_left _ hit))),
              flatMap_lift_absorb_free (fun it hit => afree it (hAfree it (List.mem_append_right _ hit)))]
            simp [liftSteps, NormStep.applyAll, NormStep.applyItems, TStep.step, hkkr, Ne.symm hkkr]
    · clear_value c' s'
      have hlt' : ∀ κ ∈ c'.keys, κ < s'.2 := fun κ h => by
        rcases hkf κ h with h' | ⟨-, h'⟩
        · have := hlt κ (List.mem_cons_of_mem _ h'); omega
        · exact h'
      have hsame : KeysOut (key :: c.keys) (key :: c'.keys) s.2 s'.2 := by
        refine ⟨List.nodup_cons.mpr ⟨hkc', hko⟩, fun κ hκ => ?_, hb⟩
        rcases List.mem_cons.mp hκ with rfl | hκ
        · exact .inl List.mem_cons_self
        · rcases hkf κ hκ with h' | h'
          · exact .inl (List.mem_cons_of_mem _ h')
          · exact .inr h'
      cases c' with
      | equality cs₀ =>
        cases cs₀ with
        | nil =>
          simp only [RTree.crossOn]
          exact ⟨by simp [RTree.keys, RForest.keys], fun κ hκ => by simp [RTree.keys, RForest.keys] at hκ, hb⟩
        | cons u us => simp only [RTree.crossOn]; exact hsame
      | corner cc => simp only [RTree.crossOn]; exact hsame
      | crossing k₂ p₂ inv₂ c₂ =>
        simp only [RTree.crossOn, keys_crossing]
        rw [keys_crossing] at hko hkf hlt'
        refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, (List.nodup_cons.mp hko).2⟩, fun κ hκ => ?_, by omega⟩
        · have := hlt' s'.2 (List.mem_cons_of_mem _ h); omega
        · rcases List.mem_cons.mp hκ with rfl | hκ
          · exact .inr ⟨hb, by omega⟩
          · rcases hkf κ (List.mem_cons_of_mem _ hκ) with h' | ⟨h₁, h₂⟩
            · exact .inl (List.mem_cons_of_mem _ h')
            · exact .inr ⟨h₁, by omega⟩
      | readout kr kk z d =>
        simp only [RTree.crossOn]
        refine ⟨by simp [RTree.keys], fun κ hκ => ?_, by omega⟩
        simp only [RTree.keys, List.mem_singleton] at hκ
        subst hκ
        exact .inr ⟨hb, by omega⟩

theorem RForest.norm_runD : ∀ (cs : RForest) (s : WordProgram × ℕ), cs.keys.Nodup → (∀ κ ∈ cs.keys, κ < s.2) →
    ∀ (X : List (ℕ × ℕ × Bool)) (Y : List (ℕ × ℕ × ℕ)) (A B : List (RItem ⊕ ℕ)),
    NCtx X Y A B cs.keys s.2 →
    NRunD (cs.normT s) ⟨X ++ cs.crossT, Y ++ cs.readoutsKND, A ++ cs.citems ++ B, s.1, s.2⟩
      ⟨X ++ (cs.norm s).1.flatMap RTree.crossT, Y ++ (cs.norm s).1.flatMap RTree.readoutsKND,
        A ++ (cs.norm s).1.flatMap RTree.citems ++ B, (cs.norm s).2.1.1, (cs.norm s).2.1.2⟩ ∧
    KeysOut cs.keys ((cs.norm s).1.flatMap RTree.keys) s.2 (cs.norm s).2.1.2
  | .nil, s, _, _, X, Y, A, B, _ => ⟨by simp only [RForest.normT, RForest.norm]; exact NState.Eqv.refl _,
      by simp [KeysOut, RForest.norm]⟩
  | .cons t rest, s, hnd, hlt, X, Y, A, B, hc => by
    have hkeys : (RForest.cons t rest).keys = t.keys ++ rest.keys := rfl
    rw [hkeys] at hnd hlt
    obtain ⟨hcX, hcY, hcA⟩ := hc
    rw [hkeys] at hcX hcY hcA
    have htnd := (List.nodup_append.mp hnd).1
    have hrnd := (List.nodup_append.mp hnd).2.1
    have hdis : ∀ κ ∈ t.keys, κ ∉ rest.keys := fun κ h₁ h₂ => (List.nodup_append.mp hnd).2.2 κ h₁ κ h₂ rfl
    -- the first tree, in the context of the others
    have hct : NCtx (X ++ rest.crossT) (Y ++ rest.readoutsKND) A (rest.citems ++ B) t.keys s.2 := by
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun it hit => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨a, b⟩ := hcX x hx; exact ⟨fun h => a (List.mem_append_left _ h), b⟩
        · have hk := RForest.crossT_keys rest x hx
          exact ⟨fun h => hdis _ h hk, hlt _ (List.mem_append_right _ hk)⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨a, b⟩ := hcY x hx; exact ⟨fun h => a (List.mem_append_left _ h), b⟩
        · have hk := RForest.readouts_keys rest x hx
          exact ⟨fun h => hdis _ h hk, hlt _ (List.mem_append_right _ hk)⟩
      · simp only [List.mem_append] at hit
        rcases hit with hit | hit | hit
        · obtain ⟨a, b⟩ := hcA it (List.mem_append_left _ hit); exact ⟨fun h => a (List.mem_append_left _ h), b⟩
        · have hk := RForest.citems_keys rest it hit
          exact ⟨fun h => hdis _ h hk, hlt _ (List.mem_append_right _ hk)⟩
        · obtain ⟨a, b⟩ := hcA it (List.mem_append_right _ hit); exact ⟨fun h => a (List.mem_append_left _ h), b⟩
    obtain ⟨hr₁, hko₁, hkf₁, hb₁⟩ := RTree.norm_runD t s htnd (fun κ h => hlt κ (List.mem_append_left _ h)) 
      (X ++ rest.crossT) (Y ++ rest.readoutsKND) A (rest.citems ++ B) hct
    set t' := (t.norm s).1 with ht'
    set s₁ := (t.norm s).2.1 with hs₁
    -- the other trees, after the first
    have hlt₁ : ∀ κ ∈ t'.keys, κ < s₁.2 := fun κ h => by
      rcases hkf₁ κ h with h' | ⟨-, h'⟩
      · have := hlt κ (List.mem_append_left _ h'); omega
      · exact h'
    have hcr : NCtx (X ++ t'.crossT) (Y ++ t'.readoutsKND) (A ++ t'.citems) B rest.keys s₁.2 := by
      have hfresh : ∀ κ ∈ t'.keys, κ ∉ rest.keys := fun κ h h' => by
        rcases hkf₁ κ h with h₁ | ⟨h₁, -⟩
        · exact hdis κ h₁ h'
        · have := hlt κ (List.mem_append_right _ h'); omega
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun it hit => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨a, b⟩ := hcX x hx; exact ⟨fun h => a (List.mem_append_right _ h), by omega⟩
        · have hk := RTree.crossT_keys t' x hx
          exact ⟨hfresh _ hk, hlt₁ _ hk⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨a, b⟩ := hcY x hx; exact ⟨fun h => a (List.mem_append_right _ h), by omega⟩
        · have hk := RTree.readouts_keys t' x hx
          exact ⟨hfresh _ hk, hlt₁ _ hk⟩
      · simp only [List.mem_append] at hit
        rcases hit with (hit | hit) | hit
        · obtain ⟨a, b⟩ := hcA it (List.mem_append_left _ hit); exact ⟨fun h => a (List.mem_append_right _ h), by omega⟩
        · have hk := RTree.citems_keys t' it hit
          exact ⟨hfresh _ hk, hlt₁ _ hk⟩
        · obtain ⟨a, b⟩ := hcA it (List.mem_append_right _ hit); exact ⟨fun h => a (List.mem_append_right _ h), by omega⟩
    obtain ⟨hr₂, hko₂, hkf₂, hb₂⟩ := RForest.norm_runD rest s₁ hrnd
      (fun κ h => by have := hlt κ (List.mem_append_right _ h); omega)
      (X ++ t'.crossT) (Y ++ t'.readoutsKND) (A ++ t'.citems) B hcr
    have eC := spliceOne_flatMap RTree.crossT RForest.crossT (fun _ => rfl) RForest.crossT_flat t'
    have eR := spliceOne_flatMap RTree.readoutsKND RForest.readoutsKND (fun _ => rfl) RForest.readouts_flat t'
    have eI := spliceOne_flatMap RTree.citems RForest.citems (fun _ => rfl) RForest.citems_flat t'
    have eK := spliceOne_flatMap RTree.keys RForest.keys (fun _ => rfl) RForest.keys_flat t'
    simp only [RForest.normT, RForest.norm, List.flatMap_append, eC, eR, eI, eK]
    rw [← ht', ← hs₁]
    simp only [eC, eR, eI, eK]
    refine ⟨NRunD.append (NRunD.eqv_right (NRunD.eqv_left ?_ hr₁) ?_) (NRunD.eqv_right hr₂ ?_), ?_⟩
    · refine NState.eqv_mk (fun x => ?_) (fun x => ?_) (by simp [RForest.citems]) rfl rfl
      · simp only [RForest.crossT, List.mem_append]; tauto
      · simp only [RForest.readoutsKND, List.mem_append]; tauto
    · refine NState.eqv_mk (fun x => ?_) (fun x => ?_) (by simp) rfl rfl
      · simp only [List.mem_append]; tauto
      · simp only [List.mem_append]; tauto
    · refine NState.eqv_mk (fun x => ?_) (fun x => ?_) (by simp) rfl rfl
      · simp only [List.mem_append]; tauto
      · simp only [List.mem_append]; tauto
    · refine ⟨List.nodup_append.mpr ⟨hko₁, hko₂, fun a ha b hb e => ?_⟩, fun κ hκ => ?_, by omega⟩
      · subst e
        rcases hkf₁ a ha with h₁ | ⟨h₁, h₂⟩ <;> rcases hkf₂ a hb with h₃ | ⟨h₃, h₄⟩
        · exact hdis a h₁ h₃
        · have := hlt a (List.mem_append_left _ h₁); omega
        · have := hlt a (List.mem_append_right _ h₃); omega
        · omega
      · rcases List.mem_append.mp hκ with h | h
        · rcases hkf₁ κ h with h' | ⟨h₁, h₂⟩
          · exact .inl (List.mem_append_left _ h')
          · exact .inr ⟨h₁, by omega⟩
        · rcases hkf₂ κ h with h' | ⟨h₁, h₂⟩
          · exact .inl (List.mem_append_right _ h')
          · exact .inr ⟨by omega, h₂⟩
end


/-! ## The normal forms of a list of trees -/

/-- **The normal forms of a list of trees are a run of steps with the removals.** -/
theorem normList_runD (ts : List RTree) (s : WordProgram × ℕ) (hnd : (ts.flatMap RTree.keys).Nodup)
    (hlt : ∀ κ ∈ ts.flatMap RTree.keys, κ < s.2) :
    NRunD (normListT ts s) ⟨ts.flatMap RTree.crossT, ts.flatMap RTree.readoutsKND, ts.flatMap RTree.citems, s.1, s.2⟩
      ⟨(normList ts s).1.flatMap RTree.crossT, (normList ts s).1.flatMap RTree.readoutsKND,
        (normList ts s).1.flatMap RTree.citems, (normList ts s).2.1.1, (normList ts s).2.1.2⟩ ∧
    KeysOut (ts.flatMap RTree.keys) ((normList ts s).1.flatMap RTree.keys) s.2 (normList ts s).2.1.2 := by
  have eK := ofTrees_flat RForest.keys RTree.keys RForest.keys_flat ts
  have eC := ofTrees_flat RForest.crossT RTree.crossT RForest.crossT_flat ts
  have eR := ofTrees_flat RForest.readoutsKND RTree.readoutsKND RForest.readouts_flat ts
  have eI := ofTrees_flat RForest.citems RTree.citems RForest.citems_flat ts
  obtain ⟨h₁, h₂⟩ := RForest.norm_runD (RForest.ofTrees ts) s (by rw [eK]; exact hnd) (by rw [eK]; exact hlt)
    [] [] [] [] ⟨by simp, by simp, by simp⟩
  rw [eC, eR, eI] at h₁
  rw [eK] at h₂
  simp only [List.nil_append, List.append_nil] at h₁
  rw [normListT_forest, normList_forest_flat RTree.crossT RForest.crossT (fun _ => rfl) RForest.crossT_flat,
    normList_forest_flat RTree.readoutsKND RForest.readoutsKND (fun _ => rfl) RForest.readouts_flat,
    normList_forest_flat RTree.citems RForest.citems (fun _ => rfl) RForest.citems_flat,
    normList_forest_flat RTree.keys RForest.keys (fun _ => rfl) RForest.keys_flat, normList_forest_state]
  exact ⟨h₁, h₂⟩

end SymPlGH.Paper.Section14Record
