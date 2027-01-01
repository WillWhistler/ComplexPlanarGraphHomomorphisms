module

public import SymPlGH.Paper.Section14RecordMoveM2FacesRec

/-!
# Items that a step of the normal form leaves (Lemma 14.8)

A step of the normal form acts item by item (`NormStep.fuse_app`). A list whose items the step leaves one by one
(`NormStep.Keeps`) is left as it is (`NormStep.fuse_keeps`): for a merge, no side of the two merged crossings; for an
absorption, no side of the absorbed crossing and not the readout leaf; for a removed crossing, none of its sides. A
group that the step replaces in the middle of such items keeps the legs of the whole list when it keeps its own
(`readingLegs_fuse_mid`). The removal of the new crossing of an interval without a piece drops its two sides
(`fuse_stub_ra`, `fuse_stub_Lb`, `fuse_stub_raLb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- A step leaves every item of a list. -/
def NormStep.Keeps (x : NormStep) (l : List RItem) : Prop := ∀ it ∈ l, x.fuse [it] = [it]

theorem NormStep.fuse_nil (x : NormStep) : x.fuse [] = [] := by cases x <;> rfl

theorem NormStep.fuse_keeps {x : NormStep} : ∀ {l : List RItem}, x.Keeps l → x.fuse l = l
  | [], _ => x.fuse_nil
  | it :: l, h => by
    rw [show it :: l = [it] ++ l from rfl, x.fuse_app, h it List.mem_cons_self,
      NormStep.fuse_keeps (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem NormStep.Keeps.append {x : NormStep} {l l' : List RItem} (h : x.Keeps l) (h' : x.Keeps l') :
    x.Keeps (l ++ l') := fun it hit => (List.mem_append.mp hit).elim (h it) (h' it)

theorem NormStep.Keeps.sub {x : NormStep} {l l' : List RItem} (h : x.Keeps l) (h' : ∀ it ∈ l', it ∈ l) :
    x.Keeps l' := fun it hit => h it (h' it hit)

theorem NormStep.keeps_merge {key k₁ k₂ n₁ n₂ P : ℕ} {l : List RItem}
    (h : ∀ it ∈ l, it.side.isSome → it.key ≠ k₁ ∧ it.key ≠ k₂) : (NormStep.merge key k₁ k₂ n₁ n₂ P).Keeps l := by
  intro it hit
  have := h it hit
  simp only [NormStep.fuse, List.filterMap_cons, List.filterMap_nil]
  by_cases hs : it.side.isSome = true
  · obtain ⟨h₁, h₂⟩ := this hs
    simp [h₁, h₂]
  · simp [hs]

theorem NormStep.keeps_absorb {key kc kr n m P : ℕ} {l : List RItem}
    (h : ∀ it ∈ l, (it.side.isSome → it.key ≠ kc) ∧ (it.side = none → it.key ≠ kr)) :
    (NormStep.absorb key kc kr n m P).Keeps l := by
  intro it hit
  obtain ⟨h₁, h₂⟩ := h it hit
  simp only [NormStep.fuse, List.filterMap_cons, List.filterMap_nil]
  rcases hs : it.side with _ | s
  · have := h₂ hs
    simp [this]
  · have := h₁ (by simp [hs])
    simp [this]

theorem NormStep.keeps_stub {key p : ℕ} {inv : Bool} {l : List RItem}
    (h : ∀ it ∈ l, it.side.isSome → it.key ≠ key) : (NormStep.stub key p inv).Keeps l := by
  intro it hit
  have := h it hit
  simp only [NormStep.fuse, List.filter_cons, List.filter_nil]
  by_cases hs : it.side.isSome = true
  · simp [this hs]
  · simp [hs]

/-- **A group replaced among items that a step leaves keeps the legs**, when the group keeps its own. -/
theorem readingLegs_fuse_mid (ws : WordProgram) (nm : Naming) (x : NormStep) {A G B : List RItem}
    (hA : x.Keeps A) (hB : x.Keeps B) (hG : readingLegs ws nm (x.fuse G) = readingLegs ws nm G) :
    readingLegs ws nm (x.fuse (A ++ G ++ B)) = readingLegs ws nm (A ++ G ++ B) := by
  rw [x.fuse_app, x.fuse_app, NormStep.fuse_keeps hA, NormStep.fuse_keeps hB]
  simp only [readingLegs_app_fuse, hG]

/-- **Two groups replaced among items that a step leaves keep the legs.** -/
theorem readingLegs_fuse_mid₂ (ws : WordProgram) (nm : Naming) (x : NormStep) {A G M G' B : List RItem}
    (hA : x.Keeps A) (hM : x.Keeps M) (hB : x.Keeps B)
    (hG : readingLegs ws nm (x.fuse G) = readingLegs ws nm G)
    (hG' : readingLegs ws nm (x.fuse G') = readingLegs ws nm G') :
    readingLegs ws nm (x.fuse (A ++ G ++ M ++ G' ++ B)) = readingLegs ws nm (A ++ G ++ M ++ G' ++ B) := by
  rw [x.fuse_app, x.fuse_app, x.fuse_app, x.fuse_app, NormStep.fuse_keeps hA, NormStep.fuse_keeps hM,
    NormStep.fuse_keeps hB]
  simp only [readingLegs_app_fuse, hG, hG']

theorem readingLegs_group_merge_near (ws : WordProgram) (nm : Naming) {key k₁ k₂ n₁ n₂ P b : ℕ}
    (hx : (NormStep.merge key k₁ k₂ n₁ n₂ P).Legs ws nm b) (hk : k₁ ≠ k₂) {p₁ p₂ : ℕ}
    (h₁ : (ws.word p₁).length = n₁) (h₂ : (ws.word p₂).length = n₂) :
    readingLegs ws nm ((NormStep.merge key k₁ k₂ n₁ n₂ P).fuse [⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩]) =
      readingLegs ws nm [⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩] := by
  have := readingLegs_fuse_merge_near ws nm hx hk (A := []) (B := []) (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) h₁ h₂
  simpa using this

theorem readingLegs_group_merge_far (ws : WordProgram) (nm : Naming) {key k₁ k₂ n₁ n₂ P b : ℕ}
    (hx : (NormStep.merge key k₁ k₂ n₁ n₂ P).Legs ws nm b) (hk : k₁ ≠ k₂) {p₁ p₂ : ℕ}
    (h₁ : (ws.word p₁).length = n₁) (h₂ : (ws.word p₂).length = n₂) :
    readingLegs ws nm ((NormStep.merge key k₁ k₂ n₁ n₂ P).fuse [⟨k₂, some true, p₂⟩, ⟨k₁, some true, p₁⟩]) =
      readingLegs ws nm [⟨k₂, some true, p₂⟩, ⟨k₁, some true, p₁⟩] := by
  have := readingLegs_fuse_merge_far ws nm hx hk (A := []) (B := []) (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) h₁ h₂
  simpa using this

theorem readingLegs_group_absorb (ws : WordProgram) (nm : Naming) {key kc kr n m P b : ℕ}
    (hx : (NormStep.absorb key kc kr n m P).Legs ws nm b) (hk : kc ≠ kr) {p p' z : ℕ}
    (h₁ : (ws.word p).length = n) (h₁' : (ws.word p').length = n) (h₂ : (ws.word z).length = m) :
    readingLegs ws nm ((NormStep.absorb key kc kr n m P).fuse
        [⟨kc, some false, p⟩, ⟨kr, none, z⟩, ⟨kc, some true, p'⟩]) =
      readingLegs ws nm [⟨kc, some false, p⟩, ⟨kr, none, z⟩, ⟨kc, some true, p'⟩] := by
  have := readingLegs_fuse_absorb ws nm hx hk (A := []) (B := []) (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) h₁ h₁' h₂
  simpa using this

/-! ## The removal of the new crossing -/

section Stub

variable (K₀ Y p : ℕ) (inv : Bool)

theorem fuse_stub_near (A B : List RItem) (hA : (NormStep.stub K₀ p inv).Keeps A)
    (hB : (NormStep.stub K₀ p inv).Keeps B) :
    (NormStep.stub K₀ p inv).fuse (A ++ [⟨K₀, some false, Y⟩] ++ B) = A ++ B := by
  rw [NormStep.fuse_app, NormStep.fuse_app, NormStep.fuse_keeps hA, NormStep.fuse_keeps hB]
  simp [NormStep.fuse]

theorem fuse_stub_far (A B : List RItem) (hA : (NormStep.stub K₀ p inv).Keeps A)
    (hB : (NormStep.stub K₀ p inv).Keeps B) :
    (NormStep.stub K₀ p inv).fuse (A ++ [⟨K₀, some true, Y⟩] ++ B) = A ++ B := by
  rw [NormStep.fuse_app, NormStep.fuse_app, NormStep.fuse_keeps hA, NormStep.fuse_keeps hB]
  simp [NormStep.fuse]

theorem fuse_stub_both (A M B : List RItem) (hA : (NormStep.stub K₀ p inv).Keeps A)
    (hM : (NormStep.stub K₀ p inv).Keeps M) (hB : (NormStep.stub K₀ p inv).Keeps B) :
    (NormStep.stub K₀ p inv).fuse (A ++ [⟨K₀, some false, Y⟩] ++ (M ++ [⟨K₀, some true, Y⟩] ++ B)) =
      A ++ (M ++ B) := by
  rw [NormStep.fuse_app, NormStep.fuse_app, NormStep.fuse_app, NormStep.fuse_app, NormStep.fuse_keeps hA,
    NormStep.fuse_keeps hM, NormStep.fuse_keeps hB]
  simp [NormStep.fuse]

end Stub

end SymPlGH.Paper.Section14Record
