module

public import SymPlGH.Paper.Section14RecordPlusRunsStarts
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStrands

/-!
# A content replaced by a content with one more target (Lemma 14.39(d): an addition)

`LocalAdd W X X' β φ NewL GoneL u CE`: the content `X'` corresponds to `X`. Its letters away from the new letters
`NewL` go back by `β` to letters of `X` away from the removed letters `GoneL`; the joins of either go into runs of the
other (by `β` and `φ`); the targets of `X` stand at the same places of `X'`, which has one more target, the new letter
`u`, at the end; the markers away from new and removed letters correspond, with codes related by `CE`. The runs follow
(`LocalAdd.linkedBack`, `LocalAdd.linkedFwd`), and so do the targets at a reading with one more side
(`LocalAdd.tgt_slot`, `LocalAdd.tgt_fwd`) and the properties of the codes of the markers (`LocalAdd.marker_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData}

/-- **A content replaced by a content with one more target** (see the head of the file): `β` takes letters back, `φ`
forward; `NewL` are the new letters, `GoneL` the removed ones, `u` the new last target. -/
structure LocalAdd (W : WordProgram) (X X' : CExpr P.R.signature) (β φ : ℕ × ℕ → ℕ × ℕ)
    (NewL GoneL : ℕ × ℕ → Prop) (u : ℕ × ℕ) (CE : ℕ → ℕ → Prop) : Prop where
  tgtLen : (runTgt W X' 0).length = (runTgt W X 0).length + 1
  tgtOld : ∀ (j : ℕ) (y' : ℕ × ℕ) (b' : Bool), j < (runTgt W X 0).length → (runTgt W X' 0)[j]? = some (y', b') →
    ¬ NewL y' ∧ ∃ b, (runTgt W X 0)[j]? = some (β y', b)
  tgtFwd : ∀ (j : ℕ) (y : ℕ × ℕ) (b : Bool), (runTgt W X 0)[j]? = some (y, b) →
    ¬ GoneL y ∧ ∃ y' b', (runTgt W X' 0)[j]? = some (y', b') ∧ LinkedAt W X' 0 y' (φ y)
  tgtNew : ∃ b, (runTgt W X' 0)[(runTgt W X 0).length]? = some (u, b)
  newU : NewL u
  newJoin : ∀ a b, JoinsAt W X' 0 a b → (NewL a ↔ NewL b)
  goneJoin : ∀ a b, JoinsAt W X 0 a b → (GoneL a ↔ GoneL b)
  letter : ∀ x, LetterAt W X' 0 x → ¬ NewL x → LetterAt W X 0 (β x) ∧ ¬ GoneL (β x)
  joinBack : ∀ a b, JoinsAt W X' 0 a b → ¬ NewL a → LinkedAt W X 0 (β a) (β b)
  joinFwd : ∀ a b, JoinsAt W X 0 a b → ¬ GoneL a → LinkedAt W X' 0 (φ a) (φ b)
  bf : ∀ x, LetterAt W X' 0 x → ¬ NewL x → LinkedAt W X' 0 x (φ (β x))
  marker : ∀ e ∈ markers X', ¬ NewL (e.1, 0) →
    ∃ e₀ ∈ markers X, β (e.1, 0) = (e₀.1, 0) ∧ φ (e₀.1, 0) = (e.1, 0) ∧ CE e.2.1 e₀.2.1
  marker' : ∀ e₀ ∈ markers X, ¬ GoneL (e₀.1, 0) →
    ∃ e ∈ markers X', ¬ NewL (e.1, 0) ∧ β (e.1, 0) = (e₀.1, 0) ∧ φ (e₀.1, 0) = (e.1, 0)

namespace LocalAdd

variable {W : WordProgram} {X X' : CExpr P.R.signature} {β φ : ℕ × ℕ → ℕ × ℕ} {NewL GoneL : ℕ × ℕ → Prop}
  {u : ℕ × ℕ} {CE : ℕ → ℕ → Prop} (h : LocalAdd W X X' β φ NewL GoneL u CE)
include h

theorem newLinked {a b : ℕ × ℕ} (hab : LinkedAt W X' 0 a b) : NewL a ↔ NewL b := by
  induction hab with
  | rel a b hj => exact h.newJoin a b hj
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem goneLinked {a b : ℕ × ℕ} (hab : LinkedAt W X 0 a b) : GoneL a ↔ GoneL b := by
  induction hab with
  | rel a b hj => exact h.goneJoin a b hj
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem linkedBack {a b : ℕ × ℕ} (hab : LinkedAt W X' 0 a b) (ha : ¬ NewL a) : LinkedAt W X 0 (β a) (β b) := by
  revert ha
  induction hab with
  | rel a b hj => exact fun ha => h.joinBack a b hj ha
  | refl => exact fun _ => Relation.EqvGen.refl _
  | symm a b hab ih =>
    intro hb
    have ha : ¬ NewL a := fun ha => hb ((h.newLinked hab).mp ha)
    exact Relation.EqvGen.symm _ _ (ih ha)
  | trans a b c hab hbc ih₁ ih₂ =>
    intro ha
    have hb : ¬ NewL b := fun hb => ha ((h.newLinked hab).mpr hb)
    exact Relation.EqvGen.trans _ _ _ (ih₁ ha) (ih₂ hb)

theorem linkedFwd {a b : ℕ × ℕ} (hab : LinkedAt W X 0 a b) (ha : ¬ GoneL a) : LinkedAt W X' 0 (φ a) (φ b) := by
  revert ha
  induction hab with
  | rel a b hj => exact fun ha => h.joinFwd a b hj ha
  | refl => exact fun _ => Relation.EqvGen.refl _
  | symm a b hab ih =>
    intro hb
    have ha : ¬ GoneL a := fun ha => hb ((h.goneLinked hab).mp ha)
    exact Relation.EqvGen.symm _ _ (ih ha)
  | trans a b c hab hbc ih₁ ih₂ =>
    intro ha
    have hb : ¬ GoneL b := fun hb => ha ((h.goneLinked hab).mpr hb)
    exact Relation.EqvGen.trans _ _ _ (ih₁ ha) (ih₂ hb)

end LocalAdd

/-! ## The targets at the readings -/

section Slots

variable {W : WordProgram} {X X' : CExpr P.R.signature} {β φ : ℕ × ℕ → ℕ × ℕ} {NewL GoneL : ℕ × ℕ → Prop}
  {u : ℕ × ℕ} {CE : ℕ → ℕ → Prop} (L : LocalAdd W X X' β φ NewL GoneL u CE)
include L

/-- **A target of the new content at its reading**: the new last target at the side `t₀`, or an old target at an old
side. -/
theorem LocalAdd.tgt_slot {S S' : List (ℕ × ℕ × ℕ)} {t₀ : ℕ × ℕ × ℕ} (hS' : S' = S ++ [t₀])
    (hlen : (runTgt W X 0).length = S.length) (hfresh : ∀ t ∈ S, t.1 ≠ t₀.1) {j : ℕ} {x : ℕ × ℕ} {b : Bool}
    {t : ℕ × ℕ × ℕ} (hj : (runTgt W X' 0)[j]? = some (x, b)) (hs : S'[j]? = some t) :
    (t = t₀ ∧ x = u) ∨ (j < S.length ∧ t.1 ≠ t₀.1 ∧ S[j]? = some t ∧ ¬ NewL x ∧
      ∃ b₀, (runTgt W X 0)[j]? = some (β x, b₀)) := by
  subst hS'
  by_cases hjl : j < S.length
  · rw [List.getElem?_append_left hjl] at hs
    obtain ⟨hn, hb⟩ := L.tgtOld j x b (by omega) hj
    exact .inr ⟨hjl, hfresh t (List.mem_of_getElem? hs), hs, hn, hb⟩
  · have hlt : j < S.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hs).1; simpa using this
    have hj' : j = S.length := by omega
    subst hj'
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hs
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
    obtain ⟨b', hb'⟩ := L.tgtNew
    rw [hlen, hj] at hb'
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    exact .inl ⟨hs.symm, hb'.1⟩

/-- **An old target at its reading stands at the same place of the new content**, on the run of its image. -/
theorem LocalAdd.tgt_fwd {S S' : List (ℕ × ℕ × ℕ)} {t₀ : ℕ × ℕ × ℕ} (hS' : S' = S ++ [t₀])
    (hlen : (runTgt W X 0).length = S.length) {j : ℕ} {y : ℕ × ℕ} {b : Bool} {t : ℕ × ℕ × ℕ}
    (hj : (runTgt W X 0)[j]? = some (y, b)) (hs : S[j]? = some t) :
    ¬ GoneL y ∧ ∃ y' b', (runTgt W X' 0)[j]? = some (y', b') ∧ S'[j]? = some t ∧ LinkedAt W X' 0 y' (φ y) := by
  obtain ⟨hg, y', b', h1, h2⟩ := L.tgtFwd j y b hj
  refine ⟨hg, y', b', h1, ?_, h2⟩
  subst hS'
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hs).1]; exact hs

/-- **A property of the code of the marker at a new end** is the property of the code of the marker at its image. -/
theorem LocalAdd.marker_iff (Q : ℕ → Bool) (hQ : ∀ c c', CE c c' → Q c = Q c') {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers X') (hn : ¬ NewL (e.1, 0)) :
    (∃ e' ∈ markers X', (e.1, 0) = (e'.1, 0) ∧ Q e'.2.1 = true) ↔
      (∃ e₀ ∈ markers X, β (e.1, 0) = (e₀.1, 0) ∧ Q e₀.2.1 = true) := by
  obtain ⟨e₀, he₀, hb, -, hc⟩ := L.marker e he hn
  constructor
  · rintro ⟨e', he', hy, hq⟩
    have := markers_eq_of_fst he he' (Prod.mk.inj hy).1
    subst this
    exact ⟨e₀, he₀, hb, by rw [← hQ _ _ hc]; exact hq⟩
  · rintro ⟨e₁, he₁, hy, hq⟩
    have : e₁ = e₀ := markers_eq_of_fst he₁ he₀ (by rw [hb] at hy; exact (Prod.mk.inj hy).1.symm)
    subst this
    exact ⟨e, he, rfl, by rw [hQ _ _ hc]; exact hq⟩

end Slots

end SymPlGH.Paper.Section14Record
