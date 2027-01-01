module

public import SymPlGH.Paper.Section14PlusDiscNodeWrap

/-!
# The disc of a node after the cups placed later (Section 14.10, Lemma 14.47)

A cup placed at an end of the front of a disc goes around it (`EndWrap`), a cup placed inside the front goes into the
disc. So after any cups placed in allowed places, the disc is its inner image `G` with cups around it, the inner image
given by a property `Q` of the construction that is kept by the cups placed inside the front (`WrapDec`,
`EndWrap.insertCup`, `DiscInsAt.wrapDec`). For a construction (C1), the inner image is the same construction with cups
placed in its discs and legs (`DiscInsAt.local_wrapDec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} {K : Kinds W A}

/-- **The disc `F` after cups placed in a disc with `N` letters in its front**, with the map `σ` of the places: cups
around an inner image `G` at the path `Wp` with the map `s`, the inner image having the property `Q` with the map `σG`,
which sends the places of the front into the front of `G`. -/
def WrapDec (K : Kinds W A) (Q : Disc W A → (ℕ → ℕ) → Prop) (N : ℕ) (F : Disc W A) (σ : ℕ → ℕ) : Prop :=
  ∃ G Wp s σG, EndWrap K G F Wp s ∧ Q G σG ∧ (∀ j < N, σ j = s (σG j)) ∧ (∀ j < N, σG j < (G.front K).length)

theorem EndWrap.s_lt {G F : Disc W A} {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap K G F Wp s) :
    ∀ v < (G.front K).length, s v < (F.front K).length := by
  induction hw with
  | refl => exact fun v hv => hv
  | left p C _ _ ih => intro v hv; have := ih v hv; simp [Disc.front, Body.front]; omega
  | right p C _ _ ih => intro v hv; have := ih v hv; simp [Disc.front, Body.front]; omega

theorem CupImg.insertCup {C : Disc W A} (hC : CupImg K C) {n : ℕ} {X : List W} (hp : C.Placeable K n)
    (hn : n ≤ (C.front K).length) (hX : ∀ w ∈ X, ¬ K.colour w) : CupImg K (C.insertCup K n X) := by
  obtain ⟨Y, τ, h⟩ := hC
  exact ⟨Y, _, .cup n X h hp hn hX⟩

theorem CupImg.bend (X : List W) : CupImg K (.bend X) := ⟨X, id, .refl _⟩

theorem insertCup_zero' (d : Disc W A) (X : List W) :
    d.insertCup K 0 X = .local d.port none (.disc (.bend X) (.disc d .nil)) := by
  cases d <;> simp [Disc.insertCup, Disc.port]

theorem insertCup_end' (d : Disc W A) (n : ℕ) (X : List W) (h0 : n ≠ 0) (h : (d.front K).length ≤ n) :
    d.insertCup K n X = .local d.port none (.disc d (.disc (.bend X) .nil)) := by
  cases d <;> simp_all [Disc.insertCup, Disc.port]

variable {Q : Disc W A → (ℕ → ℕ) → Prop} {N : ℕ}

/-- A cup placed at an end of the front goes around the whole. -/
theorem EndWrap.outer {G F : Disc W A} {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap K G F Wp s)
    {σG : ℕ → ℕ} {n : ℕ} {X : List W} (hq : Q G σG) (hr : ∀ j < N, σG j < (G.front K).length)
    (h01 : n = 0 ∨ (n ≠ 0 ∧ (F.front K).length ≤ n)) :
    WrapDec K Q N (F.insertCup K n X) (insShift n (2 * X.length) ∘ s ∘ σG) := by
  rcases h01 with h0 | ⟨h0, h1⟩
  · subst h0
    rw [insertCup_zero']
    refine ⟨G, _, _, σG, EndWrap.left _ (.bend X) hw (CupImg.bend X), hq, fun j _ => ?_, hr⟩
    simp [insShift, Disc.front, len_dualStr]; omega
  · rw [insertCup_end' _ _ _ h0 h1]
    refine ⟨G, _, _, σG, EndWrap.right _ (.bend X) hw (CupImg.bend X), hq, fun j hj => ?_, hr⟩
    have := hw.s_lt _ (hr j hj)
    simp [insShift]; omega

/-- **A cup placed in the disc `F` with cups around the inner image `G`**: around `F` at an end of its front, into a cup
around `G`, or into `G` (around it at an end of its front, inside it by `hQ`). -/
theorem EndWrap.insertCup
    (hQ : ∀ (G : Disc W A) (σG : ℕ → ℕ) (n : ℕ) (X : List W), Q G σG → (∀ j < N, σG j < (G.front K).length) →
      G.Placeable K n → n ≠ 0 → n < (G.front K).length → (∀ w ∈ X, ¬ K.colour w) →
      Q (G.insertCup K n X) (insShift n (2 * X.length) ∘ σG))
    {G F : Disc W A} {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap K G F Wp s) :
    ∀ (σG : ℕ → ℕ) (n : ℕ) (X : List W), Q G σG → (∀ j < N, σG j < (G.front K).length) →
      F.Placeable K n → n ≤ (F.front K).length → (∀ w ∈ X, ¬ K.colour w) →
      WrapDec K Q N (F.insertCup K n X) (insShift n (2 * X.length) ∘ s ∘ σG) := by
  induction hw with
  | refl =>
    intro σG n X hq hr hp hn hX
    by_cases h01 : n = 0 ∨ (n ≠ 0 ∧ (G.front K).length ≤ n)
    · exact EndWrap.refl.outer hq hr h01
    have h0 : n ≠ 0 := fun h => h01 (Or.inl h)
    have h1 : n < (G.front K).length := by omega
    refine ⟨_, [], id, _, .refl, hQ G σG n X hq hr hp h0 h1 hX, fun j _ => rfl, fun j hj => ?_⟩
    have := hr j hj
    rw [len_front_insertCup _ _ _ hp (by omega)]
    simp only [Function.comp, insShift]; split_ifs <;> omega
  | @left F Wp s p C hw hC ih =>
    intro σG n X hq hr hp hn hX
    by_cases h01 : n = 0 ∨ (n ≠ 0 ∧ (Disc.front K (.local p none (.disc C (.disc F .nil)))).length ≤ n)
    · exact (EndWrap.left p C hw hC).outer hq hr h01
    have h0 : n ≠ 0 := fun h => h01 (Or.inl h)
    have hfr : (Disc.front K (.local p none (.disc C (.disc F .nil)))).length =
        (C.front K).length + (F.front K).length := by simp [Disc.front, Body.front]
    have h1 : n < (C.front K).length + (F.front K).length := by omega
    have hb : Body.Placeable K (.disc C (.disc F .nil)) n := by
      simp only [Disc.Placeable] at hp; rcases hp with h | h | h
      · exact absurd h h0
      · omega
      · exact h
    have hins : (Disc.local p none (.disc C (.disc F .nil))).insertCup K n X =
        .local p none (Body.insertCup K (.disc C (.disc F .nil)) n X) := by
      simp only [Disc.insertCup, h0, ite_false, hfr]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    rw [hins]
    by_cases hc : n ≤ (C.front K).length
    · have hpc : C.Placeable K n := by
        simp only [Body.Placeable] at hb; rcases hb with h | h
        · exact h.2
        · omega
      simp only [Body.insertCup, hc, ite_true]
      refine ⟨G, _, _, σG, EndWrap.left p _ hw (hC.insertCup hpc hc hX), hq, fun j hj => ?_, hr⟩
      have := hw.s_lt _ (hr j hj)
      rw [len_front_insertCup _ _ _ hpc hc]
      simp only [Function.comp, insShift]; split_ifs <;> omega
    · have hpf : F.Placeable K (n - (C.front K).length) := by
        simp only [Body.Placeable] at hb; rcases hb with h | ⟨-, h⟩
        · omega
        · rcases h with h | h
          · exact h.2
          · exact absurd h.1 (by omega)
      have hfn : n - (C.front K).length ≤ (F.front K).length := by omega
      simp only [Body.insertCup, hc, ite_false, hfn, ite_true]
      obtain ⟨G', Wp', s', σG', hw', hq', hag, hr'⟩ := ih σG (n - (C.front K).length) X hq hr hpf hfn hX
      refine ⟨G', _, _, σG', EndWrap.left p C hw' hC, hq', fun j hj => ?_, hr'⟩
      have h2 := hag j hj
      have := hw.s_lt _ (hr j hj)
      simp only [Function.comp] at h2 ⊢
      rw [← h2]; simp only [insShift]; split_ifs <;> omega
  | @right F Wp s p C hw hC ih =>
    intro σG n X hq hr hp hn hX
    by_cases h01 : n = 0 ∨ (n ≠ 0 ∧ (Disc.front K (.local p none (.disc F (.disc C .nil)))).length ≤ n)
    · exact (EndWrap.right p C hw hC).outer hq hr h01
    have h0 : n ≠ 0 := fun h => h01 (Or.inl h)
    have hfr : (Disc.front K (.local p none (.disc F (.disc C .nil)))).length =
        (F.front K).length + (C.front K).length := by simp [Disc.front, Body.front]
    have h1 : n < (F.front K).length + (C.front K).length := by omega
    have hb : Body.Placeable K (.disc F (.disc C .nil)) n := by
      simp only [Disc.Placeable] at hp; rcases hp with h | h | h
      · exact absurd h h0
      · omega
      · exact h
    have hins : (Disc.local p none (.disc F (.disc C .nil))).insertCup K n X =
        .local p none (Body.insertCup K (.disc F (.disc C .nil)) n X) := by
      simp only [Disc.insertCup, h0, ite_false, hfr]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    rw [hins]
    by_cases hc : n ≤ (F.front K).length
    · have hpf : F.Placeable K n := by
        simp only [Body.Placeable] at hb; rcases hb with h | h
        · exact h.2
        · omega
      simp only [Body.insertCup, hc, ite_true]
      obtain ⟨G', Wp', s', σG', hw', hq', hag, hr'⟩ := ih σG n X hq hr hpf hc hX
      exact ⟨G', _, _, σG', EndWrap.right p C hw' hC, hq', hag, hr'⟩
    · have hpc : C.Placeable K (n - (F.front K).length) := by
        simp only [Body.Placeable] at hb; rcases hb with h | ⟨-, h⟩
        · omega
        · rcases h with h | h
          · exact h.2
          · exact absurd h.1 (by omega)
      have hcn : n - (F.front K).length ≤ (C.front K).length := by omega
      simp only [Body.insertCup, hc, ite_false, hcn, ite_true]
      refine ⟨G, _, _, σG, EndWrap.right p _ hw (hC.insertCup hpc hcn hX), hq, fun j hj => ?_, hr⟩
      have := hw.s_lt _ (hr j hj)
      simp only [Function.comp, insShift]; split_ifs <;> omega

/-- **The disc after cups placed in allowed places of the front of `d`**: cups around an inner image with the property
`Q`, given `Q` of `d` itself and `Q` kept by the cups placed inside the front. -/
theorem DiscInsAt.wrapDec
    (hQ : ∀ (G : Disc W A) (σG : ℕ → ℕ) (n : ℕ) (X : List W), Q G σG → (∀ j < N, σG j < (G.front K).length) →
      G.Placeable K n → n ≠ 0 → n < (G.front K).length → (∀ w ∈ X, ¬ K.colour w) →
      Q (G.insertCup K n X) (insShift n (2 * X.length) ∘ σG))
    {d F : Disc W A} {σ : ℕ → ℕ} (h : DiscInsAt K d F σ) (hd : Q d id) (hN : N ≤ (d.front K).length) :
    WrapDec K Q N F σ := by
  induction h with
  | refl => exact ⟨d, [], id, id, .refl, hd, fun _ _ => rfl, fun j hj => by simp; omega⟩
  | @cup F σ n X _ hp hn hX ih =>
    obtain ⟨G, Wp, s, σG, hw, hq, hag, hr⟩ := ih
    obtain ⟨G', Wp', s', σG', hw', hq', hag', hr'⟩ := hw.insertCup hQ σG n X hq hr hp hn hX
    refine ⟨G', Wp', s', σG', hw', hq', fun j hj => ?_, hr'⟩
    rw [← hag' j hj]
    simp only [Function.comp, hag j hj]

/-- **The inner image of a construction (C1)**: the same port and local tensor, cups placed in its discs and legs. -/
def LocalImg (K : Kinds W A) (p : List W) (lam : Option (Term W A)) (b : Body W A) (G : Disc W A) (σG : ℕ → ℕ) :
    Prop :=
  ∃ B, G = .local p lam B ∧ BodyInsAt K b B σG

/-- **A construction (C1) after cups placed in allowed places of its front.** -/
theorem DiscInsAt.local_wrapDec {p : List W} {lam : Option (Term W A)} {b : Body W A} {F : Disc W A} {σ : ℕ → ℕ}
    (h : DiscInsAt K (.local p lam b) F σ) :
    WrapDec K (LocalImg K p lam b) (b.front K).length F σ := by
  refine h.wrapDec (fun G σG n X hq hr hp h0 h1 hX => ?_) ⟨b, rfl, .refl _⟩ (by simp [Disc.front])
  obtain ⟨B, rfl, hB⟩ := hq
  have hfr : (Disc.front K (.local p lam B)).length = (B.front K).length := by simp [Disc.front]
  have hpB : B.Placeable K n := by
    simp only [Disc.Placeable] at hp; rcases hp with h | h | h
    · exact absurd h h0
    · omega
    · exact h
  refine ⟨B.insertCup K n X, ?_, .cup n X hB hpB (by omega) hX⟩
  simp only [Disc.insertCup, h0, ite_false, hfr]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

end SymPlGH.Paper.Section14Composite
