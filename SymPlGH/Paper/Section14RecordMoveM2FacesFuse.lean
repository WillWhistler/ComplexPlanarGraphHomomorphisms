module

public import SymPlGH.Paper.Section14RecordMoveM2FacesNaming

/-!
# The legs of the items after a step of the normal form (Lemma 14.23)

A step of the normal form acts on the items of the readings (`NormStep.fuse`): two merged crossings become one, an
absorbed crossing and its readout leaf become one readout leaf. Items of other keys are kept
(`NormStep.fuse_of_keys`) with their legs (`readingLegs_naming_of_keys`); the sides of merged crossings that follow
each other become the sides of the merged crossing (`NormStep.fuse_merge_near`, `NormStep.fuse_merge_far`), and the
near side, the readout leaf and the far side of an absorbed crossing that follow each other become the new readout
leaf (`NormStep.fuse_absorb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem readingLegs_app_fuse (ws : WordProgram) (nm : Naming) (a b : List RItem) :
    readingLegs ws nm (a ++ b) = readingLegs ws nm a ++ readingLegs ws nm b := by
  simp [readingLegs]

theorem NormStep.fuse_app (x : NormStep) (l₁ l₂ : List RItem) : x.fuse (l₁ ++ l₂) = x.fuse l₁ ++ x.fuse l₂ := by
  cases x <;> simp [NormStep.fuse, List.filterMap_append, List.filter_append]

/-- The keys that a step acts on. -/
def NormStep.acted : NormStep → List ℕ
  | .merge _ k₁ k₂ _ _ _ => [k₁, k₂]
  | .absorb _ kc kr _ _ _ => [kc, kr]
  | .stub key _ _ => [key]

/-- **Items of keys the step does not act on are kept.** -/
theorem NormStep.fuse_of_keys (x : NormStep) (l : List RItem) (h : ∀ it ∈ l, it.key ∉ x.acted) : x.fuse l = l := by
  induction l with
  | nil => cases x <;> rfl
  | cons it l ih =>
    have hl := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have hi := h it List.mem_cons_self
    rw [show it :: l = [it] ++ l from rfl, NormStep.fuse_app, hl]
    cases x with
    | merge key k₁ k₂ n₁ n₂ P =>
      simp only [NormStep.acted, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [NormStep.fuse, hi.1, hi.2]
    | absorb key kc kr n m P =>
      simp only [NormStep.acted, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [NormStep.fuse, hi.1, hi.2]
    | stub key p inv =>
      simp only [NormStep.acted, List.mem_cons, List.not_mem_nil, or_false] at hi
      simp [NormStep.fuse, hi]

/-- The key that a step writes. -/
def NormStep.written : NormStep → Option ℕ
  | .merge key _ _ _ _ _ => some key
  | .absorb key _ _ _ _ _ => some key
  | .stub _ _ _ => none

/-- **Items of other keys keep their legs** under the naming after a step. -/
theorem readingLegs_naming_of_keys (ws : WordProgram) (nm : Naming) (x : NormStep) (l : List RItem)
    (h : ∀ it ∈ l, x.written ≠ some it.key) : readingLegs ws (x.naming nm) l = readingLegs ws nm l := by
  unfold readingLegs
  refine List.flatMap_congr fun it hit => ?_
  have hk := h it hit
  unfold RItem.legs names
  refine List.map_congr_left fun i _ => ?_
  cases x with
  | merge key k₁ k₂ n₁ n₂ P =>
    have : it.key ≠ key := fun e => hk (by simp [NormStep.written, e])
    simp [NormStep.naming, mergeNaming, this]
  | absorb key kc kr n m P =>
    have : it.key ≠ key := fun e => hk (by simp [NormStep.written, e])
    simp [NormStep.naming, absorbNaming, this]
  | stub key p inv => rfl

/-- The two near sides of merged crossings become the near side of the merged crossing. -/
theorem NormStep.fuse_merge_near (key k₁ k₂ n₁ n₂ P p₁ p₂ : ℕ) (hk : k₁ ≠ k₂) :
    (NormStep.merge key k₁ k₂ n₁ n₂ P).fuse [⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩] = [⟨key, some false, P⟩] := by
  simp [NormStep.fuse, Ne.symm hk]

/-- The two far sides of merged crossings become the far side of the merged crossing. -/
theorem NormStep.fuse_merge_far (key k₁ k₂ n₁ n₂ P p₁ p₂ : ℕ) (hk : k₁ ≠ k₂) :
    (NormStep.merge key k₁ k₂ n₁ n₂ P).fuse [⟨k₂, some true, p₂⟩, ⟨k₁, some true, p₁⟩] = [⟨key, some true, P⟩] := by
  simp [NormStep.fuse, Ne.symm hk]

/-- The near side, the readout leaf and the far side of an absorbed crossing become the new readout leaf. -/
theorem NormStep.fuse_absorb (key kc kr n m P p z : ℕ) (hk : kc ≠ kr) :
    (NormStep.absorb key kc kr n m P).fuse [⟨kc, some false, p⟩, ⟨kr, none, z⟩, ⟨kc, some true, p⟩] =
      [⟨key, none, P⟩] := by
  simp [NormStep.fuse, Ne.symm hk]

/-- **An item after re-rooting keeps its legs**: the sides of a crossing on the path are read under the key `B + key`
with the exchanged sides, which the naming after the contraction names as the old sides of `key`. -/
theorem RItem.legs_relabel (ws more : WordProgram) (nm : Naming) (B : ℕ) (IK oldLegs yf ys newKeys : List ℕ)
    (hIK : ∀ κ ∈ IK, κ < B) (it : RItem) (hk : it.key < B) (hI : it.key ∉ IK) (hp : it.node < ws.length) :
    (relabel B newKeys it).legs (ws ++ more) (m2BaseNaming nm B IK oldLegs yf ys) = it.legs ws nm := by
  unfold relabel
  split_ifs with hn
  · have h₁ : B + it.key ≠ 2 * B := by omega
    have h₂ : B + it.key ∉ IK := fun h => by have := hIK _ h; omega
    simp only [RItem.legs, WordProgram.word_append ws more hp]
    unfold names
    refine List.map_congr_left fun i _ => ?_
    rw [m2BaseNaming_other nm B IK oldLegs yf ys h₁ h₂]
    rcases hs : it.side with _ | _ | _
    · simp [RItem.sideCode, hs, rerootNaming, readSide, nearSide, farSide]
    · simp [RItem.sideCode, hs, rerootNaming, readSide, nearSide, farSide]
    · simp [RItem.sideCode, hs, rerootNaming, readSide, nearSide, farSide]
  · refine RItem.legs_append ws more nm _ it hp fun s i => ?_
    rw [m2BaseNaming_lt nm IK oldLegs yf ys hk hI]

/-- **Items below the bound outside the moved interval keep their legs after re-rooting.** -/
theorem readingLegs_relabel (ws more : WordProgram) (nm : Naming) (B : ℕ) (IK oldLegs yf ys newKeys : List ℕ)
    (hIK : ∀ κ ∈ IK, κ < B) (l : List RItem) (h : ∀ it ∈ l, it.key < B ∧ it.key ∉ IK ∧ it.node < ws.length) :
    readingLegs (ws ++ more) (m2BaseNaming nm B IK oldLegs yf ys) (l.map (relabel B newKeys)) =
      readingLegs ws nm l := by
  unfold readingLegs
  rw [List.flatMap_map]
  refine List.flatMap_congr fun it hit => ?_
  obtain ⟨h₁, h₂, h₃⟩ := h it hit
  exact RItem.legs_relabel ws more nm B IK oldLegs yf ys newKeys hIK it h₁ h₂ h₃

/-- Items whose keys a step neither acts on nor writes. -/
def NormStep.Clear (x : NormStep) (l : List RItem) : Prop := ∀ it ∈ l, it.key ∉ x.acted ∧ x.written ≠ some it.key

theorem NormStep.fuse_clear {x : NormStep} {l : List RItem} (h : x.Clear l) : x.fuse l = l :=
  x.fuse_of_keys l fun it hit => (h it hit).1

/-- **Two merged near sides that follow each other keep the legs of the reading.** -/
theorem readingLegs_fuse_merge_near (ws : WordProgram) (nm : Naming) {key k₁ k₂ n₁ n₂ P b : ℕ}
    (hx : (NormStep.merge key k₁ k₂ n₁ n₂ P).Legs ws nm b) (hk : k₁ ≠ k₂) {A B : List RItem} {p₁ p₂ : ℕ}
    (hA : (NormStep.merge key k₁ k₂ n₁ n₂ P).Clear A) (hB : (NormStep.merge key k₁ k₂ n₁ n₂ P).Clear B)
    (h₁ : (ws.word p₁).length = n₁) (h₂ : (ws.word p₂).length = n₂) :
    readingLegs ws nm ((NormStep.merge key k₁ k₂ n₁ n₂ P).fuse
        (A ++ [⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩] ++ B)) =
      readingLegs ws nm (A ++ [⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩] ++ B) := by
  obtain ⟨-, -, -, -, hP, hnear, -⟩ := hx
  rw [NormStep.fuse_app, NormStep.fuse_app, NormStep.fuse_clear hA, NormStep.fuse_clear hB,
    NormStep.fuse_merge_near key k₁ k₂ n₁ n₂ P p₁ p₂ hk]
  simp only [readingLegs_app_fuse]
  congr 2
  simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, RItem.legs, RItem.sideCode, hP, h₁,
    h₂]
  rw [Nat.add_comm, hnear]

/-- **Two merged far sides that follow each other keep the legs of the reading.** -/
theorem readingLegs_fuse_merge_far (ws : WordProgram) (nm : Naming) {key k₁ k₂ n₁ n₂ P b : ℕ}
    (hx : (NormStep.merge key k₁ k₂ n₁ n₂ P).Legs ws nm b) (hk : k₁ ≠ k₂) {A B : List RItem} {p₁ p₂ : ℕ}
    (hA : (NormStep.merge key k₁ k₂ n₁ n₂ P).Clear A) (hB : (NormStep.merge key k₁ k₂ n₁ n₂ P).Clear B)
    (h₁ : (ws.word p₁).length = n₁) (h₂ : (ws.word p₂).length = n₂) :
    readingLegs ws nm ((NormStep.merge key k₁ k₂ n₁ n₂ P).fuse
        (A ++ [⟨k₂, some true, p₂⟩, ⟨k₁, some true, p₁⟩] ++ B)) =
      readingLegs ws nm (A ++ [⟨k₂, some true, p₂⟩, ⟨k₁, some true, p₁⟩] ++ B) := by
  obtain ⟨-, -, -, -, hP, -, hfar⟩ := hx
  rw [NormStep.fuse_app, NormStep.fuse_app, NormStep.fuse_clear hA, NormStep.fuse_clear hB,
    NormStep.fuse_merge_far key k₁ k₂ n₁ n₂ P p₁ p₂ hk]
  simp only [readingLegs_app_fuse]
  congr 2
  simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, RItem.legs, RItem.sideCode, hP, h₁,
    h₂]
  rw [hfar]

/-- **An absorbed crossing beside its readout leaf keeps the legs of the reading.** -/
theorem readingLegs_fuse_absorb (ws : WordProgram) (nm : Naming) {key kc kr n m P b : ℕ}
    (hx : (NormStep.absorb key kc kr n m P).Legs ws nm b) (hk : kc ≠ kr) {A B : List RItem} {p p' z : ℕ}
    (hA : (NormStep.absorb key kc kr n m P).Clear A) (hB : (NormStep.absorb key kc kr n m P).Clear B)
    (h₁ : (ws.word p).length = n) (h₁' : (ws.word p').length = n) (h₂ : (ws.word z).length = m) :
    readingLegs ws nm ((NormStep.absorb key kc kr n m P).fuse
        (A ++ [⟨kc, some false, p⟩, ⟨kr, none, z⟩, ⟨kc, some true, p'⟩] ++ B)) =
      readingLegs ws nm (A ++ [⟨kc, some false, p⟩, ⟨kr, none, z⟩, ⟨kc, some true, p'⟩] ++ B) := by
  obtain ⟨-, -, -, -, hP, hread⟩ := hx
  have hf : (NormStep.absorb key kc kr n m P).fuse [⟨kc, some false, p⟩, ⟨kr, none, z⟩, ⟨kc, some true, p'⟩] =
      [⟨key, none, P⟩] := by simp [NormStep.fuse, Ne.symm hk]
  rw [NormStep.fuse_app, NormStep.fuse_app, NormStep.fuse_clear hA, NormStep.fuse_clear hB, hf]
  simp only [readingLegs_app_fuse]
  congr 2
  simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, RItem.legs, RItem.sideCode, hP, h₁,
    h₁', h₂, List.append_assoc]
  rw [hread, List.append_assoc]

/-- **Items untouched by the steps keep their legs** through re-rooting and the normal form: with no step, or one
step that neither acts on nor writes their keys. -/
theorem readingLegs_relabel_fuse (ws more : WordProgram) (nm : Naming) (B : ℕ) (IK oldLegs yf ys newKeys : List ℕ)
    (hIK : ∀ κ ∈ IK, κ < B) (l : List RItem) (h : ∀ it ∈ l, it.key < B ∧ it.key ∉ IK ∧ it.node < ws.length)
    (steps : List NormStep)
    (hsteps : steps = [] ∨ ∃ x, steps = [x] ∧ x.Clear (l.map (relabel B newKeys))) :
    readingLegs (ws ++ more) (normNaming steps (m2BaseNaming nm B IK oldLegs yf ys))
        (fuseSteps steps (l.map (relabel B newKeys))) = readingLegs ws nm l := by
  rcases hsteps with rfl | ⟨x, rfl, hx⟩
  · exact readingLegs_relabel ws more nm B IK oldLegs yf ys newKeys hIK l h
  · simp only [fuseSteps, List.foldl_cons, List.foldl_nil, normNaming]
    rw [NormStep.fuse_clear hx, readingLegs_naming_of_keys _ _ x _ fun it hit => (hx it hit).2]
    exact readingLegs_relabel ws more nm B IK oldLegs yf ys newKeys hIK l h

/-- **The legs after the normal form**: with no step, or one step that keeps the legs of the list under its naming
and writes none of its keys, the list reads under the final naming the legs it read before. -/
theorem readingLegs_fuseSteps_eq (ws : WordProgram) (nm₀ : Naming) (steps : List NormStep) (l : List RItem)
    (h : steps = [] ∨ ∃ x, steps = [x] ∧ (∀ it ∈ l, x.written ≠ some it.key) ∧
      readingLegs ws (x.naming nm₀) (x.fuse l) = readingLegs ws (x.naming nm₀) l) :
    readingLegs ws (normNaming steps nm₀) (fuseSteps steps l) = readingLegs ws nm₀ l := by
  rcases h with rfl | ⟨x, rfl, hw, hl⟩
  · rfl
  · simp only [fuseSteps, List.foldl_cons, List.foldl_nil, normNaming]
    rw [hl, readingLegs_naming_of_keys ws nm₀ x l hw]

/-- **Both sides of two merged crossings in one list keep its legs.** -/
theorem readingLegs_fuse_merge_both (ws : WordProgram) (nm : Naming) {key k₁ k₂ n₁ n₂ P b : ℕ}
    (hx : (NormStep.merge key k₁ k₂ n₁ n₂ P).Legs ws nm b) (hk : k₁ ≠ k₂) {A M B : List RItem} {p₁ p₂ q₁ q₂ : ℕ}
    (hA : (NormStep.merge key k₁ k₂ n₁ n₂ P).Clear A) (hM : (NormStep.merge key k₁ k₂ n₁ n₂ P).Clear M)
    (hB : (NormStep.merge key k₁ k₂ n₁ n₂ P).Clear B)
    (h₁ : (ws.word p₁).length = n₁) (h₂ : (ws.word p₂).length = n₂) (h₃ : (ws.word q₁).length = n₁)
    (h₄ : (ws.word q₂).length = n₂) :
    readingLegs ws nm ((NormStep.merge key k₁ k₂ n₁ n₂ P).fuse
        (A ++ [⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩] ++ M ++ [⟨k₂, some true, q₂⟩, ⟨k₁, some true, q₁⟩] ++ B)) =
      readingLegs ws nm
        (A ++ [⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩] ++ M ++ [⟨k₂, some true, q₂⟩, ⟨k₁, some true, q₁⟩] ++ B) := by
  obtain ⟨-, -, -, -, hP, hnear, hfar⟩ := hx
  have e₁ : readingLegs ws nm [⟨key, some false, P⟩] =
      readingLegs ws nm [⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩] := by
    simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, RItem.legs, RItem.sideCode, hP,
      h₁, h₂]
    rw [Nat.add_comm, hnear]
  have e₂ : readingLegs ws nm [⟨key, some true, P⟩] =
      readingLegs ws nm [⟨k₂, some true, q₂⟩, ⟨k₁, some true, q₁⟩] := by
    simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, RItem.legs, RItem.sideCode, hP,
      h₃, h₄]
    rw [hfar]
  rw [NormStep.fuse_app, NormStep.fuse_app, NormStep.fuse_app, NormStep.fuse_app, NormStep.fuse_clear hA,
    NormStep.fuse_clear hM, NormStep.fuse_clear hB, NormStep.fuse_merge_near key k₁ k₂ n₁ n₂ P p₁ p₂ hk,
    NormStep.fuse_merge_far key k₁ k₂ n₁ n₂ P q₁ q₂ hk]
  simp only [readingLegs_app_fuse, e₁, e₂]

end SymPlGH.Paper.Section14Record
