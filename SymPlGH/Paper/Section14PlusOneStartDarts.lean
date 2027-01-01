module

public import SymPlGH.Paper.Section14RecordPlusEntryPubWalkDegree

/-!
# A letter of one dart (Lemma 14.36)

In an expression whose tables pass the travelling letters `j ≥ 1` of their targets (`plusPasses`), with no share step
(`pub_no_share`), a dart of a letter to another letter goes along a band, through a crossing, or through a reader. Two
darts of a letter along bands, when the letter has at most one place at the composites, are one dart
(`oneStart_band_eq`: they have one band, side and place, `chainDartTag`); two darts through readers are one dart
(`oneStart_read_eq`). So a letter with at most one place at the composites, no dart through a crossing, and not both a
dart along a band and one through a reader, has at most one dart to another letter (`oneStart_strict`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram} {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {c : CExpr R₀.signature}

set_option quotPrecheck false
set_option hygiene false

/-- The darts of the chains of letters. -/
local notation "𝐨𝐤" => chainDartOK (fun _ => true) X ws letterCup (plusPasses ws) tabTurns c

/-- **Two darts of one letter along one band, side and place are one dart.** -/
theorem oneStart_eq_of_tag {dt dt' : ChainDart} (h : 𝐨𝐤 dt) (h' : 𝐨𝐤 dt') (hv : dt.1 = dt'.1) {t : ℕ × Bool × ℕ}
    (ht : chainDartTag dt = some t) (ht' : chainDartTag dt' = some t) : dt = dt' := by
  obtain ⟨x, ⟨st, b⟩, z⟩ := dt
  obtain ⟨x', ⟨st', b'⟩, z'⟩ := dt'
  simp only at hv
  subst hv
  rcases st with _ | ⟨i, k⟩ | ⟨o, j⟩ | o <;> simp [chainDartTag] at ht
  rcases st' with _ | ⟨i', k'⟩ | ⟨o', j'⟩ | o' <;> simp [chainDartTag] at ht'
  have e := ht.trans ht'.symm
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  have hz : z = z' := by
    cases b with
    | true =>
        obtain ⟨Tl, Sr, hi, hT, hS⟩ := h
        obtain ⟨Tl', Sr', hi', hT', hS'⟩ := h'
        rw [hi] at hi'
        simp only [Option.some.injEq, Prod.mk.injEq] at hi'
        obtain ⟨rfl, rfl⟩ := hi'
        rw [hS] at hS'
        exact Option.some.inj hS'
    | false =>
        obtain ⟨Tl, Sr, hi, hT, hS⟩ := h
        obtain ⟨Tl', Sr', hi', hT', hS'⟩ := h'
        rw [hi] at hi'
        simp only [Option.some.injEq, Prod.mk.injEq] at hi'
        obtain ⟨rfl, rfl⟩ := hi'
        rw [hT] at hT'
        exact Option.some.inj hT'
  rw [hz]

/-- **Two darts along bands of a letter with at most one place at the composites are one dart.** -/
theorem oneStart_band_eq {v : ℕ × ℕ} (hle : (bandPortList ws c 0).count v ≤ 1) {d₁ d₂ : ChainDart} (h₁ : 𝐨𝐤 d₁)
    (h₂ : 𝐨𝐤 d₂) (s₁ : d₁.1 = v) (s₂ : d₂.1 = v) (b₁ : chainDartBand d₁ = true) (b₂ : chainDartBand d₂ = true) :
    d₁ = d₂ := by
  have hF : ((compPairs ws c 0).flatMap fun p => p.1 ++ p.2).count v ≤ (bandPortList ws c 0).count v := by
    simp only [bandPortList, List.count_append]; omega
  obtain ⟨u₁, hu₁, e₁⟩ := chainDartTag_mem h₁ s₁ b₁
  obtain ⟨u₂, hu₂, e₂⟩ := chainDartTag_mem h₂ s₂ b₂
  have hlen : (bandTags v (compPairs ws c 0) 0).length ≤ 1 := by rw [length_bandTags]; omega
  have : u₁ = u₂ := by
    match hl : bandTags v (compPairs ws c 0) 0, hlen with
    | [], _ => rw [hl] at hu₁; simp at hu₁
    | [w], _ =>
        rw [hl, List.mem_singleton] at hu₁ hu₂
        rw [hu₁, hu₂]
  subst this
  exact oneStart_eq_of_tag h₁ h₂ (s₁.trans s₂.symm) e₁ e₂

/-- **Two darts through readers of one letter are one dart.** -/
theorem oneStart_read_eq {x z x' z' : ℕ × ℕ} {o o' : ℕ} {b b' : Bool}
    (h : 𝐨𝐤 (x, (some (.read o), b), z)) (h' : 𝐨𝐤 (x', (some (.read o'), b'), z')) (hx : x = x') :
    (x, (some (FlowStep.read o), b), z) = (x', (some (FlowStep.read o'), b'), z') := by
  obtain ⟨-, H1, H2⟩ := pubReadDart_spec h
  obtain ⟨-, H1', H2'⟩ := pubReadDart_spec h'
  subst hx
  cases b <;> cases b'
  · obtain ⟨rfl, rfl⟩ := H2 rfl
    obtain ⟨e1, rfl⟩ := H2' rfl
    simp only [Prod.mk.injEq] at e1
    rw [e1.1]
  · obtain ⟨rfl, rfl⟩ := H2 rfl
    obtain ⟨e1, rfl⟩ := H1' rfl
    simp at e1
  · obtain ⟨rfl, rfl⟩ := H1 rfl
    obtain ⟨e1, rfl⟩ := H2' rfl
    simp at e1
  · obtain ⟨rfl, rfl⟩ := H1 rfl
    obtain ⟨e1, rfl⟩ := H1' rfl
    simp only [Prod.mk.injEq] at e1
    rw [e1.1]

/-- **A letter of one dart**: with at most one place at the composites, no dart through a crossing, and not both a
dart along a band and one through a reader, a letter has at most one dart to another letter. -/
theorem oneStart_strict {v : ℕ × ℕ} (hle : (bandPortList ws c 0).count v ≤ 1)
    (hcross : ∀ z o j b, 𝐨𝐤 (v, (some (.cross o j), b), z) → z ≠ v → False)
    (hmix : ∀ d d', 𝐨𝐤 d → 𝐨𝐤 d' → d.1 = v → d'.1 = v → d.2.2 ≠ v → d'.2.2 ≠ v → chainDartBand d = true →
      chainDartBand d' = false → False) :
    ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = v → d₂.1 = v → d₁.2.2 ≠ v → d₂.2.2 ≠ v → d₁ = d₂ := by
  intro d₁ d₂ h₁ h₂ s₁ s₂ t₁ t₂
  -- a dart that is no band goes through a reader
  have inner : ∀ d, 𝐨𝐤 d → d.1 = v → d.2.2 ≠ v → chainDartBand d = false →
      ∃ o b, d.2.1 = (some (.read o), b) := by
    rintro ⟨x, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, b⟩, z⟩ h hv ht hb
    · exact (pub_no_share h).elim
    · simp [chainDartBand] at hb
    · simp only at hv; subst hv; exact (hcross z o j b h ht).elim
    · exact ⟨o, b, rfl⟩
  cases hb₁ : chainDartBand d₁ <;> cases hb₂ : chainDartBand d₂
  · obtain ⟨o, b, e⟩ := inner d₁ h₁ s₁ t₁ hb₁
    obtain ⟨o', b', e'⟩ := inner d₂ h₂ s₂ t₂ hb₂
    obtain ⟨x, st, z⟩ := d₁
    obtain ⟨x', st', z'⟩ := d₂
    simp only at e e' s₁ s₂
    subst e e'
    exact oneStart_read_eq h₁ h₂ (s₁.trans s₂.symm)
  · exact (hmix d₂ d₁ h₂ h₁ s₂ s₁ t₂ t₁ hb₂ hb₁).elim
  · exact (hmix d₁ d₂ h₁ h₂ s₁ s₂ t₁ t₂ hb₁ hb₂).elim
  · exact oneStart_band_eq hle h₁ h₂ s₁ s₂ hb₁ hb₂

end SymPlGH.Paper.Section14Record
