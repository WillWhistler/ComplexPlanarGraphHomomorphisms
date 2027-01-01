module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormStubRun

/-!
# A run of steps with its removals taken out first (Lemma 14.40)

Take out of a state the crossings of a set `S` of keys and the sides of their items (`NState.dropKeys`). A run of
steps with removals whose removals are of keys of `S`, and whose other steps touch no key of `S`, is, on the states
with the keys of `S` taken out, a run of its other steps (`NRunD.dropStubs`): a removal changes nothing there, and
the other steps commute with taking the keys out.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- Whether an item or a corner stays when the sides of the keys `S` are taken out. -/
def keepCit (S : List ℕ) : RItem ⊕ ℕ → Bool
  | .inl it => !(decide (it.key ∈ S) && it.side.isSome)
  | .inr _ => true

/-- **A state with the crossings of the keys `S` and the sides of their items taken out.** -/
def NState.dropKeys (S : List ℕ) (σ : NState) : NState :=
  ⟨σ.cross.filter (fun c => decide (c.1 ∉ S)), σ.reads, σ.cits.filter (keepCit S), σ.ws, σ.b⟩

/-- The keys a step reads or writes. -/
def TStep.keysOf : TStep → List ℕ
  | .merge key k₁ k₂ _ _ _ _ _ => [key, k₁, k₂]
  | .absorb key kc kr _ _ _ _ _ => [key, kc, kr]
  | .stub _ _ _ => []

/-- Whether a step is a removal. -/
def TStep.isStub : TStep → Bool
  | .stub _ _ _ => true
  | _ => false

theorem NState.Eqv.dropKeys {σ σ' : NState} (S : List ℕ) (h : σ.Eqv σ') : (σ.dropKeys S).Eqv (σ'.dropKeys S) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨fun c => ?_, h₂, by simp only [NState.dropKeys, h₃], h₄, h₅⟩
  simp only [NState.dropKeys, List.mem_filter, h₁]

theorem filter_flatMap_eq {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).filter p = l.flatMap fun x => (f x).filter p := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.filter_append, ih]

theorem flatMap_filter_keep {α β : Type} (l : List α) (f : α → List β) (q : α → Bool) :
    (l.filter q).flatMap f = l.flatMap fun x => if q x then f x else [] := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : q a <;> simp [h, ih]

theorem lift_keep_stub {S : List ℕ} {key p : ℕ} {inv : Bool} (hk : key ∈ S) (x : RItem ⊕ ℕ) :
    (liftSteps [NormStep.stub key p inv] x).filter (keepCit S) = if keepCit S x then [x] else [] := by
  cases x with
  | inr c => simp [liftSteps, keepCit]
  | inl it =>
    obtain ⟨κ, sd, q⟩ := it
    by_cases h1 : κ = key
    · subst h1; cases sd <;> simp_all [liftSteps, NormStep.applyAll, NormStep.applyItems, keepCit]
    · cases sd <;> simp_all [liftSteps, NormStep.applyAll, NormStep.applyItems, keepCit]
      all_goals (by_cases hS : κ ∈ S <;> simp [keepCit, hS])

theorem lift_keep_merge {S : List ℕ} {key k₁ k₂ n₁ n₂ P : ℕ} (hk : key ∉ S) (hk₁ : k₁ ∉ S) (hk₂ : k₂ ∉ S)
    (x : RItem ⊕ ℕ) :
    (liftSteps [NormStep.merge key k₁ k₂ n₁ n₂ P] x).filter (keepCit S) =
      if keepCit S x then liftSteps [NormStep.merge key k₁ k₂ n₁ n₂ P] x else [] := by
  cases x with
  | inr c => simp [liftSteps, keepCit]
  | inl it =>
    obtain ⟨κ, sd, q⟩ := it
    by_cases e₁ : κ = k₁
    · subst e₁; cases sd <;> simp_all [liftSteps, NormStep.applyAll, NormStep.applyItems, keepCit]
    · by_cases e₂ : κ = k₂
      · subst e₂; cases sd <;> simp_all [liftSteps, NormStep.applyAll, NormStep.applyItems, keepCit]
      · cases sd <;> simp_all [liftSteps, NormStep.applyAll, NormStep.applyItems, keepCit]
        all_goals (by_cases hS : κ ∈ S <;> simp [keepCit, hS])

theorem lift_keep_absorb {S : List ℕ} {key kc kr n m P : ℕ} (hk : key ∉ S) (hkc : kc ∉ S) (hkr : kr ∉ S)
    (x : RItem ⊕ ℕ) :
    (liftSteps [NormStep.absorb key kc kr n m P] x).filter (keepCit S) =
      if keepCit S x then liftSteps [NormStep.absorb key kc kr n m P] x else [] := by
  cases x with
  | inr c => simp [liftSteps, keepCit]
  | inl it =>
    obtain ⟨κ, sd, q⟩ := it
    by_cases e₁ : κ = kc
    · subst e₁; rcases sd with _ | _ | _ <;> simp_all [liftSteps, NormStep.applyAll, NormStep.applyItems, keepCit]
    · by_cases e₂ : κ = kr
      · subst e₂; rcases sd with _ | _ | _ <;> simp_all [liftSteps, NormStep.applyAll, NormStep.applyItems, keepCit]
      · rcases sd with _ | _ | _ <;> simp_all [liftSteps, NormStep.applyAll, NormStep.applyItems, keepCit]
        all_goals (by_cases hS : κ ∈ S <;> simp [keepCit, hS])

theorem mergeSegs_filter {S : List ℕ} {k₁ k₂ p₁ p₂ : ℕ} (hk₁ : k₁ ∉ S) (hk₂ : k₂ ∉ S) {L : List (RItem ⊕ ℕ)}
    (h : MergeSegsC k₁ k₂ p₁ p₂ L) : MergeSegsC k₁ k₂ p₁ p₂ (L.filter (keepCit S)) := by
  obtain ⟨segs, rfl, hs⟩ := h
  refine ⟨segs.map (List.filter (keepCit S)), ?_, fun g hg => ?_⟩
  · rw [List.filter_flatten]
  · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    rcases hs g₀ hg₀ with h' | rfl | rfl
    · exact .inl fun it hit => h' it (List.mem_filter.mp hit).1
    · exact .inr (.inl (by simp [keepCit, hk₁, hk₂]))
    · exact .inr (.inr (by simp [keepCit, hk₁, hk₂]))

theorem absorbSegs_filter {S : List ℕ} {kc kr pc z : ℕ} (hkc : kc ∉ S) (hkr : kr ∉ S) {L : List (RItem ⊕ ℕ)}
    (h : AbsorbSegsC kc kr pc z L) : AbsorbSegsC kc kr pc z (L.filter (keepCit S)) := by
  obtain ⟨segs, rfl, hs⟩ := h
  refine ⟨segs.map (List.filter (keepCit S)), ?_, fun g hg => ?_⟩
  · rw [List.filter_flatten]
  · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    rcases hs g₀ hg₀ with h' | rfl
    · exact .inl fun it hit => h' it (List.mem_filter.mp hit).1
    · exact .inr (by simp [keepCit, hkc, hkr])

/-- **A crossing removed later in a run, of a key below the fresh key, stands in the state now.** -/
theorem NRunD.stub_mem : ∀ (tr : List TStep) (σ σe : NState), NRunD tr σ σe →
    ∀ key p inv, TStep.stub key p inv ∈ tr → key < σ.b → ∃ q, q ∈ σ.cross ∧ q.1 = key
  | [], _, _, _, _, _, _, hm, _ => absurd hm List.not_mem_nil
  | x :: tr, σ, σe, ⟨hp, h⟩, key, p, inv, hm, hk => by
    rcases List.mem_cons.mp hm with e | hm'
    · subst e; exact ⟨_, hp.1, rfl⟩
    · cases x with
      | stub k' p' i' =>
        obtain ⟨q, hq, hqk⟩ := NRunD.stub_mem tr _ σe h key p inv hm' hk
        exact ⟨q, (List.mem_filter.mp hq).1, hqk⟩
      | merge k k₁ k₂ p₁ i₁ p₂ i₂ ws =>
        obtain ⟨q, hq, hqk⟩ := NRunD.stub_mem tr _ σe h key p inv hm' (by
          show key < σ.b + 1; omega)
        rcases List.mem_cons.mp hq with rfl | hq
        · exfalso; have := hp.2.1; simp only at hqk; omega
        · exact ⟨q, (List.mem_filter.mp hq).1, hqk⟩
      | absorb k kc kr pc i z dd ws =>
        obtain ⟨q, hq, hqk⟩ := NRunD.stub_mem tr _ σe h key p inv hm' (by show key < σ.b + 1; omega)
        exact ⟨q, (List.mem_filter.mp hq).1, hqk⟩

/-- **A run with removals of keys of `S` is, with these keys taken out, a run of its other steps.** -/
theorem NRunD.dropStubs (S : List ℕ) : ∀ (tr : List TStep) (σ σe : NState), NRunD tr σ σe →
    (∀ c ∈ σ.cross, c.1 < σ.b) → (∀ κ ∈ S, κ < σ.b) → (∀ c ∈ σ.reads, c.1 ∉ S) →
    (∀ κ ∈ S, (∃ p inv, TStep.stub κ p inv ∈ tr) ∨ ∀ c ∈ σ.cross, c.1 ≠ κ) →
    (∀ key p inv, TStep.stub key p inv ∈ tr → key ∈ S) →
    NRun (tr.filter fun x => !x.isStub) (σ.dropKeys S) (σe.dropKeys S) ∧ ∀ x ∈ tr, ∀ κ ∈ x.keysOf, κ ∉ S
  | [], σ, σe, h, _, _, _, _, _ => ⟨h.dropKeys S, fun x hx => absurd hx List.not_mem_nil⟩
  | x :: tr, σ, σe, ⟨hp, h⟩, hcb, hSb, hSr, hSt, hs => by
    have hs' : ∀ key p inv, TStep.stub key p inv ∈ tr → key ∈ S := fun key p inv hm =>
      hs key p inv (List.mem_cons_of_mem _ hm)
    -- a key of `S` crossed in the state and gone after the head step is never removed later
    have hnot : ∀ κ ∈ S, (∀ c ∈ (x.applyD σ).cross, c.1 ≠ κ) → (∃ p inv, TStep.stub κ p inv ∈ tr) → False := by
      intro κ hκ hgone ⟨p, inv, hm⟩
      have hb : κ < (x.applyD σ).b := by
        have := hSb κ hκ
        cases x <;> simp only [TStep.applyD, TStep.apply] <;> omega
      obtain ⟨q, hq, hqκ⟩ := NRunD.stub_mem tr _ σe h κ p inv hm hb
      exact hgone q hq hqκ
    cases x with
    | stub key p inv =>
      have hkS : key ∈ S := hs key p inv List.mem_cons_self
      have ih := NRunD.dropStubs S tr _ σe h
        (fun c hc => hcb c (List.mem_filter.mp hc).1) hSb hSr
        (fun κ hκ => by
          rcases hSt κ hκ with ⟨p', inv', hm⟩ | hall
          · rcases List.mem_cons.mp hm with e | hm
            · cases e
              exact .inr fun c hc => by simpa using (List.mem_filter.mp hc).2
            · exact .inl ⟨p', inv', hm⟩
          · exact .inr fun c hc => hall c (List.mem_filter.mp hc).1) hs'
      simp only [List.filter_cons, TStep.isStub, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨NRun.eqv_left ?_ ih.1, fun y hy => ?_⟩
      swap
      · rcases List.mem_cons.mp hy with rfl | hy
        · simp [TStep.keysOf]
        · exact ih.2 y hy
      refine ⟨fun c => ?_, fun _ => Iff.rfl, ?_, rfl, rfl⟩
      · simp only [NState.dropKeys, TStep.applyD, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨hc, hcS⟩; exact ⟨⟨hc, fun e : c.1 = key => hcS (e ▸ hkS)⟩, hcS⟩
        · rintro ⟨⟨hc, -⟩, hcS⟩; exact ⟨hc, hcS⟩
      · simp only [NState.dropKeys, TStep.applyD]
        rw [filter_flatMap_eq]
        simp only [lift_keep_stub hkS]
        generalize σ.cits = l
        induction l with
        | nil => rfl
        | cons a l ihl => by_cases ha : keepCit S a <;> simp [ha, ihl]
    | merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws =>
      obtain ⟨a, b, c, d, e, f⟩ := hp
      have hb₁ := hcb _ d
      have hb₂ := hcb _ e
      simp only at hb₁ hb₂
      have hgone : ∀ κ, κ = k₁ ∨ κ = k₂ → ∀ c' ∈ ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).applyD σ).cross,
          c'.1 ≠ κ := by
        intro κ hκ c' hc'
        simp only [TStep.applyD, TStep.apply, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hc'
        rcases hc' with rfl | ⟨-, h1, h2⟩
        · simp only; rcases hκ with rfl | rfl <;> omega
        · rcases hκ with rfl | rfl <;> assumption
      have hk₁ : k₁ ∉ S := fun hm => by
        rcases hSt k₁ hm with ⟨p', inv', hm'⟩ | hall
        · rcases List.mem_cons.mp hm' with e' | hm'
          · cases e'
          · exact hnot k₁ hm (hgone k₁ (.inl rfl)) ⟨p', inv', hm'⟩
        · exact hall _ d rfl
      have hk₂ : k₂ ∉ S := fun hm => by
        rcases hSt k₂ hm with ⟨p', inv', hm'⟩ | hall
        · rcases List.mem_cons.mp hm' with e' | hm'
          · cases e'
          · exact hnot k₂ hm (hgone k₂ (.inr rfl)) ⟨p', inv', hm'⟩
        · exact hall _ e rfl
      have hkey : key ∉ S := fun hm => by have := hSb key hm; omega
      have ih := NRunD.dropStubs S tr _ σe h
        (fun c' hc' => by
          simp only [TStep.applyD, TStep.apply, List.mem_cons, List.mem_filter] at hc' ⊢
          rcases hc' with rfl | ⟨hc', -⟩
          · simp only; omega
          · have := hcb c' hc'; omega)
        (fun κ hκ => by have := hSb κ hκ; simp only [TStep.applyD, TStep.apply]; omega) hSr
        (fun κ hκ => by
          rcases hSt κ hκ with ⟨p', inv', hm⟩ | hall
          · rcases List.mem_cons.mp hm with e' | hm
            · cases e'
            · exact .inl ⟨p', inv', hm⟩
          · refine .inr fun c' hc' => ?_
            simp only [TStep.applyD, TStep.apply, List.mem_cons, List.mem_filter] at hc'
            rcases hc' with rfl | ⟨hc', -⟩
            · simp only; have := hSb κ hκ; omega
            · exact hall c' hc') hs'
      simp only [List.filter_cons, TStep.isStub, Bool.not_false, ↓reduceIte]
      refine ⟨⟨⟨a, b, c, List.mem_filter.mpr ⟨d, by simpa using hk₁⟩, List.mem_filter.mpr ⟨e, by simpa using hk₂⟩,
        mergeSegs_filter hk₁ hk₂ f⟩, NRun.eqv_left ?_ ih.1⟩, fun y hy => ?_⟩
      swap
      · rcases List.mem_cons.mp hy with rfl | hy
        · intro κ hκ; simp only [TStep.keysOf, List.mem_cons, List.not_mem_nil, or_false] at hκ
          rcases hκ with rfl | rfl | rfl <;> assumption
        · exact ih.2 y hy
      refine ⟨fun c => ?_, fun _ => Iff.rfl, ?_, rfl, rfl⟩
      · simp only [NState.dropKeys, TStep.apply, TStep.applyD, List.mem_filter, List.mem_cons, decide_eq_true_eq]
        constructor
        · rintro (rfl | ⟨⟨hc, hS⟩, hne⟩)
          · exact ⟨.inl rfl, hkey⟩
          · exact ⟨.inr ⟨hc, hne⟩, hS⟩
        · rintro ⟨rfl | ⟨hc, hne⟩, hS⟩
          · exact .inl rfl
          · exact .inr ⟨⟨hc, hS⟩, hne⟩
      · simp only [NState.dropKeys, TStep.apply, TStep.applyD, TStep.step]
        rw [filter_flatMap_eq, flatMap_filter_keep]
        exact List.flatMap_congr fun y _ => (lift_keep_merge hkey hk₁ hk₂ y).symm
    | absorb key kc kr pc inv z d ws =>
      obtain ⟨a, b, c, e, f⟩ := hp
      have hbc := hcb _ c
      simp only at hbc
      have hkc : kc ∉ S := fun hm => by
        rcases hSt kc hm with ⟨p', inv', hm'⟩ | hall
        · rcases List.mem_cons.mp hm' with e' | hm'
          · cases e'
          · refine hnot kc hm (fun c' hc' => ?_) ⟨p', inv', hm'⟩
            simp only [TStep.applyD, TStep.apply, List.mem_filter, decide_eq_true_eq] at hc'
            exact hc'.2
        · exact hall _ c rfl
      have hkr : kr ∉ S := hSr _ e
      have hkey : key ∉ S := fun hm => by have := hSb key hm; omega
      have ih := NRunD.dropStubs S tr _ σe h
        (fun c' hc' => by
          simp only [TStep.applyD, TStep.apply, List.mem_filter] at hc' ⊢
          have := hcb c' hc'.1; omega)
        (fun κ hκ => by have := hSb κ hκ; simp only [TStep.applyD, TStep.apply]; omega)
        (fun c' hc' => by
          simp only [TStep.applyD, TStep.apply, List.mem_cons, List.mem_filter] at hc'
          rcases hc' with rfl | ⟨hc', -⟩
          · exact hkey
          · exact hSr c' hc')
        (fun κ hκ => by
          rcases hSt κ hκ with ⟨p', inv', hm⟩ | hall
          · rcases List.mem_cons.mp hm with e' | hm
            · cases e'
            · exact .inl ⟨p', inv', hm⟩
          · exact .inr fun c' hc' => hall c' (by
              simp only [TStep.applyD, TStep.apply, List.mem_filter] at hc'; exact hc'.1)) hs'
      simp only [List.filter_cons, TStep.isStub, Bool.not_false, ↓reduceIte]
      refine ⟨⟨⟨a, b, List.mem_filter.mpr ⟨c, by simpa using hkc⟩, e, absorbSegs_filter hkc hkr f⟩,
        NRun.eqv_left ?_ ih.1⟩, fun y hy => ?_⟩
      swap
      · rcases List.mem_cons.mp hy with rfl | hy
        · intro κ hκ; simp only [TStep.keysOf, List.mem_cons, List.not_mem_nil, or_false] at hκ
          rcases hκ with rfl | rfl | rfl <;> assumption
        · exact ih.2 y hy
      refine ⟨fun c => ?_, fun _ => Iff.rfl, ?_, rfl, rfl⟩
      · simp only [NState.dropKeys, TStep.apply, TStep.applyD, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hc, hS⟩, hne⟩; exact ⟨⟨hc, hne⟩, hS⟩
        · rintro ⟨⟨hc, hne⟩, hS⟩; exact ⟨⟨hc, hS⟩, hne⟩
      · simp only [NState.dropKeys, TStep.apply, TStep.applyD, TStep.step]
        rw [filter_flatMap_eq, flatMap_filter_keep]
        exact List.flatMap_congr fun y _ => (lift_keep_absorb hkey hkc hkr y).symm

/-- **A crossing absent from the state, of a key below the fresh key, stays absent along a run.** -/
theorem NRunD.absent_stays {κ : ℕ} : ∀ (tr : List TStep) (σ σe : NState), NRunD tr σ σe → κ < σ.b →
    (∀ c ∈ σ.cross, c.1 ≠ κ) → ∀ c ∈ σe.cross, c.1 ≠ κ
  | [], σ, σe, h, _, ha => fun c hc => ha c ((h.1 c).mpr hc)
  | x :: tr, σ, σe, ⟨hp, h⟩, hb, ha => by
    refine NRunD.absent_stays tr _ σe h ?_ ?_
    · cases x <;> simp only [TStep.applyD, TStep.apply] <;> omega
    · intro c hc
      cases x with
      | stub => exact ha c (List.mem_filter.mp hc).1
      | merge k k₁ k₂ p₁ i₁ p₂ i₂ ws =>
        simp only [TStep.applyD, TStep.apply, List.mem_cons] at hc
        rcases hc with rfl | hc
        · have := hp.2.1; simp only; omega
        · exact ha c (List.mem_filter.mp hc).1
      | absorb => exact ha c (List.mem_filter.mp hc).1

/-- **A crossing removed along a run is absent at its end.** -/
theorem NRunD.stub_gone : ∀ (tr : List TStep) (σ σe : NState), NRunD tr σ σe →
    ∀ key p inv, TStep.stub key p inv ∈ tr → key < σ.b → ∀ c ∈ σe.cross, c.1 ≠ key
  | [], _, _, _, _, _, _, hm, _ => absurd hm List.not_mem_nil
  | x :: tr, σ, σe, ⟨hp, h⟩, key, p, inv, hm, hk => by
    have hb : key < (x.applyD σ).b := by cases x <;> simp only [TStep.applyD, TStep.apply] <;> omega
    rcases List.mem_cons.mp hm with e | hm'
    · subst e
      refine NRunD.absent_stays tr _ σe h hb ?_
      intro c hc
      simpa using (List.mem_filter.mp hc).2
    · exact NRunD.stub_gone tr _ σe h key p inv hm' hb

end SymPlGH.Paper.Section14Record
