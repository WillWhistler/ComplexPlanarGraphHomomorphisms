module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacRest
public import SymPlGH.Paper.Section14RecordMoveM2FacesCycle
public import SymPlGH.Decision.Even.Open.StateWBVac

/-!
# The unshaded bigon on records: the legs of the items after the vacuum step (Theorem 14.10, `The content`)

After the vacuum of the letter `M` left the disk (`Record.vacTrees`), an item of an old key keeps its legs
(`vac_legs_old`). The two sides of the joined crossing `κQ` read the legs of the sides of the crossing just above the
leaf of the deleted `Q`, the near side followed by `a₁` and the far side preceded by `a₂` (`vac_legs_near`,
`vac_legs_far`); without such a crossing they read `[a₁]` and `[a₂]` (`vac_legs_near_none`, `vac_legs_far_none`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

section Legs

variable {r : Record} {nm : Naming} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ}

theorem vacTrees_program (r : Record) (i : ℕ) (M : Letter) :
    (r.vacTrees i M).program = r.program ++ vacNodes r.program.length M (r.vacCross i) := rfl

/-- **An item of an old key keeps its legs** after the vacuum step. -/
theorem vac_legs_old (it : RItem) (hk : it.key ≠ r.vacFreshKey) (hn : it.node < r.program.length) :
    it.legs (r.vacTrees i M).program (vacNm r nm i a₁ a₂) = it.legs r.program nm := by
  unfold RItem.legs
  rw [vacTrees_program, WordProgram.word_append _ _ hn]
  exact names_congr _ _ _ _ _ _ fun j => vacNaming_of_ne nm _ _ _ a₁ a₂ hk _ j

theorem vac_word_node_length (hcr : ∀ x ∈ r.vacCross i, x.2.1 < r.program.length) :
    ((r.vacTrees i M).program.word (vacNode r.program.length (r.vacCross i))).length =
      vacLen r.program (r.vacCross i) + 1 := by
  have h := word_vacNode r.program M (r.vacCross i) hcr
  have h' := congrArg List.length h
  rw [length_crossWord] at h'
  rw [vacTrees_program, h']
  cases hc : r.vacCross i with
  | none => simp [vacLen]
  | some x => simp [vacLen, Nat.add_comm]

/-- **The near side of the joined crossing** reads the near side of the old crossing, then `a₁`. -/
theorem vac_legs_near {κ p : ℕ} {inv : Bool} (hc : r.vacCross i = some (κ, p, inv)) (hp : p < r.program.length) :
    (⟨r.vacFreshKey, some false, vacNode r.program.length (r.vacCross i)⟩ : RItem).legs (r.vacTrees i M).program
      (vacNm r nm i a₁ a₂) = (⟨κ, some false, p⟩ : RItem).legs r.program nm ++ [a₁] := by
  have hl := vac_word_node_length (r := r) (i := i) (M := M) (by rw [hc]; intro x hx; cases hx; exact hp)
  unfold RItem.legs
  simp only [RItem.sideCode]
  rw [hl, hc]
  simp only [vacLen, Option.elim]
  rw [hc] at hl
  rw [show vacNm r nm i a₁ a₂ = vacNaming nm r.vacFreshKey κ (crossWord r.program p inv).length a₁ a₂ by
    simp [vacNm, hc, vacKey, vacLen], names_vacNaming_near, length_crossWord]

/-- **The far side of the joined crossing** reads `a₂`, then the far side of the old crossing. -/
theorem vac_legs_far {κ p : ℕ} {inv : Bool} (hc : r.vacCross i = some (κ, p, inv)) (hp : p < r.program.length) :
    (⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩ : RItem).legs (r.vacTrees i M).program
      (vacNm r nm i a₁ a₂) = [a₂] ++ (⟨κ, some true, p⟩ : RItem).legs r.program nm := by
  have hl := vac_word_node_length (r := r) (i := i) (M := M) (by rw [hc]; intro x hx; cases hx; exact hp)
  unfold RItem.legs
  simp only [RItem.sideCode]
  rw [hl, hc]
  simp only [vacLen, Option.elim]
  rw [show vacNm r nm i a₁ a₂ = vacNaming nm r.vacFreshKey κ (crossWord r.program p inv).length a₁ a₂ by
    simp [vacNm, hc, vacKey, vacLen], names_vacNaming_far, length_crossWord]

/-- Without a crossing above the leaf the near side of the new crossing reads `[a₁]`. -/
theorem vac_legs_near_none (hc : r.vacCross i = none) :
    (⟨r.vacFreshKey, some false, vacNode r.program.length (r.vacCross i)⟩ : RItem).legs (r.vacTrees i M).program
      (vacNm r nm i a₁ a₂) = [a₁] := by
  have hl := vac_word_node_length (r := r) (i := i) (M := M) (by rw [hc]; intro x hx; cases hx)
  unfold RItem.legs
  simp only [RItem.sideCode]
  rw [hl, hc]
  simp only [vacLen, Option.elim]
  rw [show vacNm r nm i a₁ a₂ = vacNaming nm r.vacFreshKey 0 0 a₁ a₂ by simp [vacNm, hc, vacKey, vacLen],
    names_vacNaming_near]
  simp [names]

/-- Without a crossing above the leaf the far side of the new crossing reads `[a₂]`. -/
theorem vac_legs_far_none (hc : r.vacCross i = none) :
    (⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩ : RItem).legs (r.vacTrees i M).program
      (vacNm r nm i a₁ a₂) = [a₂] := by
  have hl := vac_word_node_length (r := r) (i := i) (M := M) (by rw [hc]; intro x hx; cases hx)
  unfold RItem.legs
  simp only [RItem.sideCode]
  rw [hl, hc]
  simp only [vacLen, Option.elim]
  rw [show vacNm r nm i a₁ a₂ = vacNaming nm r.vacFreshKey 0 0 a₁ a₂ by simp [vacNm, hc, vacKey, vacLen],
    names_vacNaming_far]
  simp [names]

theorem vac_readingLegs_app (ws : WordProgram) (nm : Naming) (a b : List RItem) :
    readingLegs ws nm (a ++ b) = readingLegs ws nm a ++ readingLegs ws nm b := by
  simp [readingLegs]

/-- An item of an old key on an old node. -/
def VacOld (r : Record) (it : RItem) : Prop := it.key ≠ r.vacFreshKey ∧ it.node < r.program.length

/-- **A list of old items keeps its legs** after the vacuum step. -/
theorem vac_readingLegs_old {E : List RItem} (hE : ∀ it ∈ E, VacOld r it) :
    readingLegs (r.vacTrees i M).program (vacNm r nm i a₁ a₂) E = readingLegs r.program nm E := by
  unfold readingLegs
  exact List.flatMap_congr fun it hit => vac_legs_old it (hE it hit).1 (hE it hit).2

/-- **The near side of the new crossing at the end of a list of old items**. -/
theorem vac_readingLegs_snoc_near (hc : r.vacCross i = none) {E : List RItem} (hE : ∀ it ∈ E, VacOld r it) :
    readingLegs (r.vacTrees i M).program (vacNm r nm i a₁ a₂)
        (E ++ [⟨r.vacFreshKey, some false, vacNode r.program.length (r.vacCross i)⟩]) =
      readingLegs r.program nm E ++ [a₁] := by
  rw [vac_readingLegs_app, vac_readingLegs_old hE]
  simp [readingLegs, vac_legs_near_none hc]

/-- **The far side of the new crossing inserted in a list of old items**. -/
theorem vac_readingLegs_ins_far (hc : r.vacCross i = none) {E : List RItem} (hE : ∀ it ∈ E, VacOld r it) (m : ℕ) :
    readingLegs (r.vacTrees i M).program (vacNm r nm i a₁ a₂)
        (E.take m ++ ⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩ :: E.drop m) =
      readingLegs r.program nm (E.take m) ++ [a₂] ++ readingLegs r.program nm (E.drop m) := by
  rw [vac_readingLegs_app, vac_readingLegs_old (fun it h => hE it (List.mem_of_mem_take h))]
  rw [show (⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩ :: E.drop m : List RItem) =
    [⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩] ++ E.drop m from rfl,
    vac_readingLegs_app, vac_readingLegs_old (fun it h => hE it (List.mem_of_mem_drop h))]
  simp [readingLegs, vac_legs_far_none hc]

/-- The items of a list renamed after the vacuum step, with a crossing `κ` above the leaf. -/
theorem vac_readingLegs_rename {κ p : ℕ} {inv : Bool} (hc : r.vacCross i = some (κ, p, inv))
    (hp : p < r.program.length) {E : List RItem} (hE : ∀ it ∈ E, VacOld r it)
    (hκ : ∀ it ∈ E, it.key = κ → it = ⟨κ, some false, p⟩ ∨ it = ⟨κ, some true, p⟩) :
    readingLegs (r.vacTrees i M).program (vacNm r nm i a₁ a₂)
        (E.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i)))) =
      E.flatMap fun it => if it.key = κ then
        (if it.side = some false then it.legs r.program nm ++ [a₁] else [a₂] ++ it.legs r.program nm)
        else it.legs r.program nm := by
  unfold readingLegs
  rw [List.flatMap_map]
  refine List.flatMap_congr fun it hit => ?_
  unfold RItem.vacRename
  by_cases hk : it.key = κ
  · rcases hκ it hit hk with rfl | rfl
    · simp only [↓reduceIte]
      exact vac_legs_near hc hp
    · simp only [↓reduceIte, Option.some.injEq, Bool.true_eq_false]
      exact vac_legs_far hc hp
  · simp only [hk, ↓reduceIte]
    exact vac_legs_old it (hE it hit).1 (hE it hit).2

theorem flatMap_congr_not_mem {α β : Type} {f g : α → List β} {a : α} :
    ∀ {E : List α}, a ∉ E → (∀ x ∈ E, x ≠ a → f x = g x) → E.flatMap f = E.flatMap g
  | [], _, _ => rfl
  | x :: E, hn, h => by
    simp only [List.flatMap_cons]
    have hx : x ≠ a := fun e => hn (e ▸ List.mem_cons_self)
    rw [h x List.mem_cons_self hx, flatMap_congr_not_mem (fun hm => hn (List.mem_cons_of_mem _ hm))
      fun y hy => h y (List.mem_cons_of_mem _ hy)]

end Legs

/-! ## The entries after the vacuum step -/

section Entries

variable {r : Record} {nm : Naming} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ}
  {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {pre post : List (VRec Dt)} {v₀ : Dt} {ds : List Dt}
  {T₀ : CTree} {kb : Dt}

/-- **Where the sides of the crossing `κ` above the leaf of the deleted `Q` stand** in the entry `E` of the dart `w`:
the near side ends the entry of `W₁ = L (L kb)`, the far side follows the items of the stretch (with the legs `fr`) in
the entry of `kb`, and no other entry holds an item of `κ`; the items are old. -/
def VacLocC (r : Record) (nm : Naming) (κ p : ℕ) (W₁ kb : Dt) (fr : List ℕ) (w : Dt) (E : List RItem) : Prop :=
  (∀ it ∈ E, VacOld r it) ∧
  (w = W₁ → ∃ E₀, E = E₀ ++ [⟨κ, some false, p⟩] ∧ ∀ it ∈ E₀, it.key ≠ κ) ∧
  (w = kb → ∃ S B, E = S ++ ⟨κ, some true, p⟩ :: B ∧ (∀ it ∈ S ++ B, it.key ≠ κ) ∧ readingLegs r.program nm S = fr) ∧
  (w ≠ W₁ → w ≠ kb → ∀ it ∈ E, it.key ≠ κ)

/-- **Where the new crossing goes** in the entry `E` of `w`, with no crossing above the leaf: the items are old, and the
entry of `kb` starts with the items of the stretch (`m` of them, with the legs `fr`). -/
def VacLocN (r : Record) (nm : Naming) (m : ℕ) (kb : Dt) (fr : List ℕ) (w : Dt) (E : List RItem) : Prop :=
  (∀ it ∈ E, VacOld r it) ∧ (w = kb → readingLegs r.program nm (E.take m) = fr)

theorem vacExit₁_entry_W₁ (hbc : st.S.left kb ≠ st.S.left⁻¹ kb) {w' : Dt}
    (hw : facePerm st.S w' = st.S.left (st.S.left kb)) :
    (st.vacExit₁ pre post v₀ ds T₀ kb M a₁ a₂).deco.entry (st.S.left (st.S.left kb)) w' =
      st.deco.entry (st.S.left (st.S.left kb)) w' ++ [Sum.inl a₁] := by
  have hstep : st.S.left (st.S.right w') = st.S.left (st.S.left kb) := hw
  have hw' : st.S.right w' = st.S.left kb := st.S.left.injective hstep
  show (st.deco.fringeLegs (st.S.right (st.S.left (st.S.left kb)))).map Sum.inl ++
      (st.vacExit₁ pre post v₀ ds T₀ kb M a₁ a₂).seg (st.S.right w') =
    (st.deco.fringeLegs (st.S.right (st.S.left (st.S.left kb)))).map Sum.inl ++ st.seg (st.S.right w') ++
      [Sum.inl a₁]
  rw [OState.vacExit₁_seg, hw', ite_eq_right hbc, ite_eq_left rfl, List.append_assoc]

/-- **An entry after the vacuum step, with a crossing above the leaf.** -/
theorem vac_entry_cross {κ p : ℕ} {inv : Bool} (hc : r.vacCross i = some (κ, p, inv)) (hp : p < r.program.length)
    (hbc : st.S.left kb ≠ st.S.left⁻¹ kb) (hWk : st.S.left (st.S.left kb) ≠ kb) {w w' : Dt}
    (hw : facePerm st.S w' = w) {E : List RItem}
    (hold : st.deco.entry w w' = (readingLegs r.program nm E).map Sum.inl)
    (hloc : VacLocC r nm κ p (st.S.left (st.S.left kb)) kb (st.deco.fringeLegs (st.S.right kb)) w E) :
    (st.vacExit₁ pre post v₀ ds T₀ kb M a₁ a₂).deco.entry w w' =
      (readingLegs (r.vacTrees i M).program (vacNm r nm i a₁ a₂)
        (E.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i))))).map Sum.inl := by
  obtain ⟨hold', hW, hK, hO⟩ := hloc
  have hκ : ∀ it ∈ E, it.key = κ → it = ⟨κ, some false, p⟩ ∨ it = ⟨κ, some true, p⟩ := by
    intro it hit hk
    by_cases h₁ : w = st.S.left (st.S.left kb)
    · obtain ⟨E₀, rfl, hE₀⟩ := hW h₁
      rcases List.mem_append.mp hit with h | h
      · exact absurd hk (hE₀ it h)
      · exact Or.inl (List.mem_singleton.mp h)
    · by_cases h₂ : w = kb
      · obtain ⟨S, B, rfl, hSB, -⟩ := hK h₂
        rcases List.mem_append.mp hit with h | h
        · exact absurd hk (hSB it (List.mem_append_left _ h))
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inr h
          · exact absurd hk (hSB it (List.mem_append_right _ h))
      · exact absurd hk (hO h₁ h₂ it hit)
  rw [vac_readingLegs_rename hc hp hold' hκ]
  by_cases h₁ : w = st.S.left (st.S.left kb)
  · subst h₁
    obtain ⟨E₀, rfl, hE₀⟩ := hW rfl
    rw [vacExit₁_entry_W₁ hbc hw, hold, List.flatMap_append, flatMap_congr_not_mem (a := (⟨κ, some false, p⟩ : RItem))
      (g := fun it => it.legs r.program nm) (fun h => hE₀ _ h rfl) (fun x hx _ => by simp [hE₀ x hx])]
    simp [readingLegs]
  · by_cases h₂ : w = kb
    · subst h₂
      obtain ⟨S, B, rfl, hSB, hS⟩ := hK rfl
      obtain ⟨Y, h₁', h₂'⟩ := OState.vacExit₁_entry_r (pre := pre) (post := post) (v₀ := v₀) (ds := ds) (T₀ := T₀)
        (M := M) (a₁ := a₁) (a₂ := a₂) hw
      rw [h₂']
      rw [hold, readingLegs, List.flatMap_append, List.map_append, ← readingLegs, hS] at h₁'
      have hY := (List.append_cancel_left h₁').symm
      rw [hY]
      have cS : S.flatMap (fun it => if it.key = κ then
          (if it.side = some false then it.legs r.program nm ++ [a₁] else [a₂] ++ it.legs r.program nm)
          else it.legs r.program nm) = readingLegs r.program nm S :=
        List.flatMap_congr fun x hx => by simp [hSB x (List.mem_append_left _ hx)]
      have cB : B.flatMap (fun it => if it.key = κ then
          (if it.side = some false then it.legs r.program nm ++ [a₁] else [a₂] ++ it.legs r.program nm)
          else it.legs r.program nm) = readingLegs r.program nm B :=
        List.flatMap_congr fun x hx => by simp [hSB x (List.mem_append_right _ hx)]
      rw [List.flatMap_append, cS, hS]
      simp only [List.flatMap_cons, cB, ↓reduceIte, Option.some.injEq, Bool.true_eq_false]
      simp [readingLegs]
    · rw [OState.vacExit₁_entry_same hw h₂ h₁, hold]
      congr 1
      exact (List.flatMap_congr fun x hx => by simp [hO h₁ h₂ x hx]).symm

/-- **An entry after the vacuum step, without a crossing above the leaf**: the entry of `W₁` gains the near side of the
new crossing at its end, the entry of `kb` its far side after the items of the stretch. -/
theorem vac_entry_none (hc : r.vacCross i = none) (hbc : st.S.left kb ≠ st.S.left⁻¹ kb)
    (hWk : st.S.left (st.S.left kb) ≠ kb) {w w' : Dt} (hw : facePerm st.S w' = w) {E : List RItem} {m : ℕ}
    (hold : st.deco.entry w w' = (readingLegs r.program nm E).map Sum.inl)
    (hloc : VacLocN r nm m kb (st.deco.fringeLegs (st.S.right kb)) w E) :
    (st.vacExit₁ pre post v₀ ds T₀ kb M a₁ a₂).deco.entry w w' =
      (readingLegs (r.vacTrees i M).program (vacNm r nm i a₁ a₂)
        (if w = st.S.left (st.S.left kb) then E ++ [⟨r.vacFreshKey, some false, vacNode r.program.length (r.vacCross i)⟩]
          else if w = kb then E.take m ++ ⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩ :: E.drop m
          else E)).map Sum.inl := by
  obtain ⟨hold', hK⟩ := hloc
  by_cases h₁ : w = st.S.left (st.S.left kb)
  · subst h₁
    rw [ite_eq_left rfl, vac_readingLegs_snoc_near hc hold', vacExit₁_entry_W₁ hbc hw, hold]
    simp
  · rw [ite_eq_right h₁]
    by_cases h₂ : w = kb
    · subst h₂
      rw [ite_eq_left rfl, vac_readingLegs_ins_far hc hold']
      obtain ⟨Y, e₁, e₂⟩ := OState.vacExit₁_entry_r (pre := pre) (post := post) (v₀ := v₀) (ds := ds) (T₀ := T₀)
        (M := M) (a₁ := a₁) (a₂ := a₂) hw
      rw [e₂]
      rw [hold, ← List.take_append_drop m E, vac_readingLegs_app, List.map_append, hK rfl] at e₁
      rw [(List.append_cancel_left e₁).symm, hK rfl]
      simp
    · rw [ite_eq_right h₂, OState.vacExit₁_entry_same hw h₂ h₁, hold, vac_readingLegs_old hold']

/-- **The entries of a face after the vacuum step, with a crossing above the leaf**: listed as a cycle of the walk,
each entry is the renamed entry. -/
theorem vac_face_entries_cross {κ p : ℕ} {inv : Bool} (hc : r.vacCross i = some (κ, p, inv))
    (hp : p < r.program.length) (hbc : st.S.left kb ≠ st.S.left⁻¹ kb) (hWk : st.S.left (st.S.left kb) ≠ kb)
    {L : List Dt} (hL : IsCycleList (facePerm st.S) L) {its : List (List RItem)}
    (h : List.Forall₂ (fun (ww : Dt × Dt) (E : List RItem) =>
      st.deco.entry ww.1 ww.2 = (readingLegs r.program nm E).map Sum.inl ∧
        VacLocC r nm κ p (st.S.left (st.S.left kb)) kb (st.deco.fringeLegs (st.S.right kb)) ww.1 E)
      (L.zip (L.rotate (L.length - 1))) its) :
    List.Forall₂ (fun (ww : Dt × Dt) (E : List RItem) =>
      (st.vacExit₁ pre post v₀ ds T₀ kb M a₁ a₂).deco.entry ww.1 ww.2 =
        (readingLegs (r.vacTrees i M).program (vacNm r nm i a₁ a₂) E).map Sum.inl)
      (L.zip (L.rotate (L.length - 1)))
      (its.map (List.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i))))) := by
  rw [forall₂_entries_iff hL] at h ⊢
  obtain ⟨hlen, hk⟩ := h
  refine ⟨by rw [List.length_map, hlen], fun k hk₁ hk₂ => ?_⟩
  rw [List.getElem_map]
  obtain ⟨h₁, h₂⟩ := hk k hk₁ (by simpa using hk₂)
  exact vac_entry_cross hc hp hbc hWk (by simp) h₁ h₂

/-- The new entries of a face without a crossing above the leaf, dart by dart. -/
def vacNoneEntries (r : Record) (i : ℕ) (W₁ kb : Dt) (m : ℕ) (L : List Dt) (its : List (List RItem)) :
    List (List RItem) :=
  List.zipWith (fun w E => if w = W₁ then E ++ [⟨r.vacFreshKey, some false, vacNode r.program.length (r.vacCross i)⟩]
    else if w = kb then E.take m ++ ⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩ :: E.drop m
    else E) L its

/-- **The entries of a face after the vacuum step, without a crossing above the leaf.** -/
theorem vac_face_entries_none (hc : r.vacCross i = none) (hbc : st.S.left kb ≠ st.S.left⁻¹ kb)
    (hWk : st.S.left (st.S.left kb) ≠ kb) {m : ℕ} {L : List Dt} (hL : IsCycleList (facePerm st.S) L)
    {its : List (List RItem)}
    (h : List.Forall₂ (fun (ww : Dt × Dt) (E : List RItem) =>
      st.deco.entry ww.1 ww.2 = (readingLegs r.program nm E).map Sum.inl ∧
        VacLocN r nm m kb (st.deco.fringeLegs (st.S.right kb)) ww.1 E)
      (L.zip (L.rotate (L.length - 1))) its) :
    List.Forall₂ (fun (ww : Dt × Dt) (E : List RItem) =>
      (st.vacExit₁ pre post v₀ ds T₀ kb M a₁ a₂).deco.entry ww.1 ww.2 =
        (readingLegs (r.vacTrees i M).program (vacNm r nm i a₁ a₂) E).map Sum.inl)
      (L.zip (L.rotate (L.length - 1))) (vacNoneEntries r i (st.S.left (st.S.left kb)) kb m L its) := by
  rw [forall₂_entries_iff hL] at h ⊢
  obtain ⟨hlen, hk⟩ := h
  have hl : (vacNoneEntries r i (st.S.left (st.S.left kb)) kb m L its).length = L.length := by
    simp [vacNoneEntries, hlen]
  refine ⟨hl, fun k hk₁ hk₂ => ?_⟩
  have hk₃ : k < its.length := by omega
  obtain ⟨h₁, h₂⟩ := hk k hk₁ hk₃
  rw [show (vacNoneEntries r i (st.S.left (st.S.left kb)) kb m L its)[k] = _ from List.getElem_zipWith ..]
  exact vac_entry_none hc hbc hWk (by simp) h₁ h₂

end Entries

end SymPlGH.Paper.Section14Record
