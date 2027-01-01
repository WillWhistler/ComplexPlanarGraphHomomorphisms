module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFold
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormAbsorbRuns

/-!
# One step of the normal form on records with given crossings (Lemma 14.40)

Along the normal form the record is `R.withState σ L`: the program after all steps, the crossings and readout leaves
of the state `σ`, the readings `L` after the steps so far. `Record.StepInv` collects what the steps keep: the keys of
the crossings and readout leaves distinct and below the fresh key, their nodes on the program of the state, which
the program after all steps extends, the nodes written later occurring nowhere. A merging step where it applies, with
its sides in groups in every entry, is then a merging of `Record.MergeItems` (`mergeItems_of_step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-! ## Lookups -/

theorem lookup_of_mem_cross {l : List (ℕ × ℕ × Bool)} (hnd : (l.map Prod.fst).Nodup) {k p : ℕ} {v : Bool}
    (h : (k, p, v) ∈ l) : (l.map fun c => (c.1, c.2.2)).lookup k = some v := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.lookup]
    · have hne : c.1 ≠ k := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨_, h, rfl⟩)
      simp only [List.map_cons, List.lookup]
      rw [show (k == c.1) = false by simpa using Ne.symm hne]
      exact ih hnd.2 h

theorem lookup_filter {l : List (ℕ × ℕ × Bool)} {P : ℕ × ℕ × Bool → Bool} {k : ℕ}
    (h : ∀ c ∈ l, c.1 = k → P c = true) :
    ((l.filter P).map fun c => (c.1, c.2.2)).lookup k = (l.map fun c => (c.1, c.2.2)).lookup k := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have ih' := ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    by_cases hk : k = c.1
    · have hp := h c List.mem_cons_self hk.symm
      simp [List.filter_cons, hp, List.lookup, hk]
    · by_cases hp : P c = true
      · simp only [List.filter_cons, hp, if_true, List.map_cons, List.lookup]
        rw [show (k == c.1) = false by simpa using hk, ih']
      · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false, List.map_cons, List.lookup]
        rw [show (k == c.1) = false by simpa using hk, ih']

/-! ## What the steps keep -/

/-- **What the steps of the normal form keep**, on the record `R.withState σ L`, the nodes of the program from the
nodes of the state up to `B` occurring nowhere. -/
structure Record.StepInvB (R : Record) (σ : NState) (L : List (List ℕ × List (List RItem) × ℕ)) (B : ℕ) : Prop where
  pre : ∃ more, R.program = σ.ws ++ more
  backward : Backward R.program
  keysNd : (σ.cross.map Prod.fst ++ σ.reads.map Prod.fst).Nodup
  crossLt : ∀ c ∈ σ.cross, c.1 < σ.b ∧ c.2.1 < σ.ws.length
  readLt : ∀ c ∈ σ.reads, c.1 < σ.b ∧ c.2.1 < σ.ws.length
  itemsLt : ∀ f ∈ L, ∀ its ∈ f.2.1, ∀ it ∈ its, it.key < σ.b
  absentNew : ∀ q, σ.ws.length ≤ q → q < B →
    (∀ p x, ¬ Record.WOcc Cat K (R.withState σ L) q p x) ∧ ∀ X, ¬ Record.WBlockAt Cat K (R.withState σ L) q X

/-- **What the steps of the normal form keep**, every node of the program beyond the nodes of the state occurring
nowhere. -/
abbrev Record.StepInv (R : Record) (σ : NState) (L : List (List ℕ × List (List RItem) × ℕ)) : Prop :=
  Record.StepInvB Cat K R σ L R.program.length

/-- The readings after one step. -/
def stepFaces (x : NormStep) (L : List (List ℕ × List (List RItem) × ℕ)) : List (List ℕ × List (List RItem) × ℕ) :=
  L.map fun f => (f.1, f.2.1.map x.applyItems, f.2.2)

section Bridge

variable {Cat K} {R : Record} {σ : NState} {L : List (List ℕ × List (List RItem) × ℕ)}
  {B : ℕ} (hI : Record.StepInvB Cat K R σ L B)
include hI

theorem Record.StepInvB.crossNd : (σ.cross.map Prod.fst).Nodup := (List.nodup_append.mp hI.keysNd).1

theorem Record.StepInvB.readNd : (σ.reads.map Prod.fst).Nodup := (List.nodup_append.mp hI.keysNd).2.1

theorem Record.StepInvB.crossRead {c : ℕ × ℕ × Bool} {e : ℕ × ℕ × ℕ} (hc : c ∈ σ.cross) (he : e ∈ σ.reads) :
    c.1 ≠ e.1 := fun h => (List.nodup_append.mp hI.keysNd).2.2 c.1 (List.mem_map.mpr ⟨c, hc, rfl⟩) e.1
      (List.mem_map.mpr ⟨e, he, rfl⟩) h

theorem Record.StepInvB.crossUniq {k p p' : ℕ} {v v' : Bool} (h : (k, p, v) ∈ σ.cross) (h' : (k, p', v') ∈ σ.cross) :
    p = p' ∧ v = v' := by
  have hnd := hI.crossNd
  have := List.inj_on_of_nodup_map hnd h h' rfl
  simp only [Prod.mk.injEq] at this
  exact ⟨this.2.1, this.2.2⟩

theorem Record.StepInvB.itemKey {it : RItem} (h : it ∈ (R.withState σ L).allItems) : it.key < σ.b := by
  simp only [Record.allItems, Record.withState, List.mem_flatMap, List.mem_flatten] at h
  obtain ⟨f, hf, its, hits, hit⟩ := h
  exact hI.itemsLt f hf its hits it hit

theorem Record.StepInvB.crossLookup {k p : ℕ} {v : Bool} (h : (k, p, v) ∈ σ.cross) :
    (Record.crossingInvs (R.withState σ L)).lookup k = some v := by
  rw [Record.withState_invs]; exact lookup_of_mem_cross hI.crossNd h

theorem Record.StepInvB.getD_of_pre {A : WordProgram} (hA : ∃ more, R.program = A ++ more) {i : ℕ}
    (hi : i < A.length) : R.program.getD i .empty = A.getD i .empty := by
  obtain ⟨more, hm⟩ := hA; rw [hm]; exact getD_prefix hi

end Bridge

/-! ## A merging step on records with given crossings -/

section MergeStep

variable {Cat K} {R : Record} {σ : NState} {L : List (List ℕ × List (List RItem) × ℕ)}

theorem len_le_of_pre {A : WordProgram} (hA : ∃ more, R.program = A ++ more) : A.length ≤ R.program.length := by
  obtain ⟨more, hm⟩ := hA; rw [hm, List.length_append]; omega

/-- **A merging step of the normal form, where it applies and its sides stand in groups in every entry, is a merging
on the records with the crossings of the states.** -/
theorem mergeItems_of_stepB (hF : Cat.FlatCat) {B : ℕ} (hI : Record.StepInvB Cat K R σ L B)
    {key k₁ k₂ p₁ : ℕ} {inv₁ : Bool} {p₂ : ℕ} {inv₂ : Bool} {ws : WordProgram}
    (hp : (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).Pre σ)
    (hpre : ∃ more, R.program = (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2 ++ more)
    (hBd : (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2.length ≤ B)
    (hseg : ∀ f ∈ L, ∀ its ∈ f.2.1, MergeSegs k₁ k₂ p₁ p₂ its) :
    Record.MergeItems Cat K (R.withState σ L)
      (R.withState ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ)
        (stepFaces (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).step L))
      key k₁ k₂ (crossWord ws p₁ inv₁).length (crossWord ws p₂ inv₂).length p₁ p₂ (mergeNodes ws p₁ inv₁ p₂ inv₂).1
      ws.length := by
  obtain ⟨hws, hkey, hne, h₁, h₂, -⟩ := hp
  subst hws hkey
  set R' := R.withState ((TStep.merge σ.b k₁ k₂ p₁ inv₁ p₂ inv₂ σ.ws).apply σ)
    (stepFaces (TStep.merge σ.b k₁ k₂ p₁ inv₁ p₂ inv₂ σ.ws).step L) with hR'
  have hl₁ : p₁ < σ.ws.length := (hI.crossLt _ h₁).2
  have hl₂ : p₂ < σ.ws.length := (hI.crossLt _ h₂).2
  have hk₁ : k₁ < σ.b := (hI.crossLt _ h₁).1
  have hk₂ : k₂ < σ.b := (hI.crossLt _ h₂).1
  have hlen := len_le_of_pre hpre
  have hwp : (R.withState σ L).program.length = R.program.length := rfl
  have hB := hI.backward
  -- the merged crossing in the new record
  have hkey' : (Record.crossingInvs R').lookup σ.b = some (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).2.1 := by
    rw [hR', Record.withState_invs]; simp [TStep.apply, List.lookup]
  have hc₁ := hI.crossLookup h₁
  have hc₂ := hI.crossLookup h₂
  -- the occurrence facts, by the shape of the new nodes
  have hO : Record.MergeOcc Cat (R.withState σ L) R' σ.b k₁ k₂ p₁ p₂ (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).1
      σ.ws.length ∧ (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).1 < R.program.length ∧ σ.ws.length < R.program.length ∧
      σ.ws.length ≤ (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).1 ∧
      (∃ a b, R.program.getD (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).1 .empty = .cat a b) ∧
      (σ.ws.length = (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).1 ∨ ∃ a, R.program.getD σ.ws.length .empty = .dual a) ∧
      (∀ q, q ≠ (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).1 → q ≠ σ.ws.length →
        (ProgReach R.program (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).1 q ↔
          ProgReach R.program p₁ q ∨ ProgReach R.program p₂ q)) := by
    by_cases he : inv₁ = inv₂
    · subst he
      have hm : mergeNodes σ.ws p₁ inv₁ p₂ inv₁ = (σ.ws.length, inv₁, σ.ws ++ [mergeNode p₁ p₂ inv₁]) := by
        simp [mergeNodes]
      rw [hm] at hpre hkey' hlen ⊢
      simp only [List.length_append, List.length_singleton] at hlen
      have hg : R.program.getD σ.ws.length .empty = mergeNode p₁ p₂ inv₁ := by
        rw [hI.getD_of_pre hpre (by simp)]; simp
      refine ⟨mergeOcc_same (r := R.withState σ L) hF hB inv₁ ⟨hl₁, hl₂, by show σ.ws.length < R.program.length; omega⟩
        (by show R.program.getD σ.ws.length .empty = _; rw [hg]; rfl) hc₁ hc₂ hkey', by omega, by omega,
        le_refl _, ?_, .inl rfl, ?_⟩
      · rw [hg]; cases inv₁ <;> exact ⟨_, _, rfl⟩
      · intro q hP _
        cases inv₁
        · rw [progReach_cat_iff (show R.program.getD σ.ws.length .empty = .cat p₂ p₁ from hg)]
          simp only [hP, false_or]
          exact or_comm
        · rw [progReach_cat_iff (show R.program.getD σ.ws.length .empty = .cat p₁ p₂ from hg)]
          simp only [hP, false_or]
    · by_cases hi : inv₁ = true
      · have hi₂ : inv₂ = false := by cases inv₂ <;> simp_all
        subst hi hi₂
        have hm : mergeNodes σ.ws p₁ true p₂ false =
            (σ.ws.length + 1, false, σ.ws ++ [.dual p₁, .cat p₂ σ.ws.length]) := by simp [mergeNodes]
        rw [hm] at hpre hkey' hlen ⊢
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hgD : R.program.getD σ.ws.length .empty = .dual p₁ := by
          rw [hI.getD_of_pre hpre (by simp)]; simp
        have hgP : R.program.getD (σ.ws.length + 1) .empty = .cat p₂ σ.ws.length := by
          rw [hI.getD_of_pre hpre (by simp)]; simp
        exact ⟨mergeOcc_tf (r := R.withState σ L) hF hB ⟨hl₁, hl₂, by omega, by show σ.ws.length + 1 < R.program.length; omega⟩ hgD hgP hc₁ hc₂ hkey', by omega, by omega, by omega,
          ⟨_, _, hgP⟩, .inr ⟨_, hgD⟩, fun q hP hD => by
            rw [progReach_cat_iff hgP, progReach_dual_iff hgD]
            simp only [hP, hD, false_or]
            exact or_comm⟩
      · have hi₁ : inv₁ = false := by simpa using hi
        have hi₂ : inv₂ = true := by cases inv₂ <;> simp_all
        subst hi₁ hi₂
        have hm : mergeNodes σ.ws p₁ false p₂ true =
            (σ.ws.length + 1, false, σ.ws ++ [.dual p₂, .cat σ.ws.length p₁]) := by simp [mergeNodes]
        rw [hm] at hpre hkey' hlen ⊢
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hgD : R.program.getD σ.ws.length .empty = .dual p₂ := by
          rw [hI.getD_of_pre hpre (by simp)]; simp
        have hgP : R.program.getD (σ.ws.length + 1) .empty = .cat σ.ws.length p₁ := by
          rw [hI.getD_of_pre hpre (by simp)]; simp
        exact ⟨mergeOcc_ft (r := R.withState σ L) hF hB ⟨hl₁, hl₂, by omega, by show σ.ws.length + 1 < R.program.length; omega⟩ hgD hgP hc₁ hc₂ hkey', by omega, by omega, by omega,
          ⟨_, _, hgP⟩, .inr ⟨_, hgD⟩, fun q hP hD => by
            rw [progReach_cat_iff hgP, progReach_dual_iff hgD]
            simp only [hP, hD, false_or]
            exact or_comm⟩
  obtain ⟨hO, hPl, hDl, hDP, hnodeP, hnodeD, hreach⟩ := hO
  have hwl : σ.ws.length ≤ R.program.length := by omega
  have hPB : (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).1 < B ∧ σ.ws.length < B := by
    unfold mergeNodes at hBd ⊢
    split_ifs at hBd ⊢ <;> simp at hBd <;> omega
  refine
    { program := rfl
      exprs := rfl
      forms := rfl
      faces := rfl
      segs := hseg
      ne₁ := by omega
      ne₂ := by omega
      ne₁₂ := hne
      itemFresh := fun it hit => by have := hI.itemKey hit; omega
      crossFresh := fun p hp => by
        rw [Record.withState_cross] at hp
        obtain ⟨c, hc, he⟩ := List.mem_map.mp hp
        have := (hI.crossLt c hc).1
        simp only [Prod.mk.injEq] at he
        omega
      readFresh := fun κ p d h => by
        rw [Record.withState_reads] at h
        have hb : κ < σ.b := (hI.readLt _ h).1
        exact ⟨by omega, fun e => hI.crossRead h₁ h e.symm, fun e => hI.crossRead h₂ h e.symm⟩
      cross₁ := by rw [Record.withState_cross]; exact List.mem_map.mpr ⟨_, h₁, rfl⟩
      cross₂ := by rw [Record.withState_cross]; exact List.mem_map.mpr ⟨_, h₂, rfl⟩
      uniq₁ := fun p hp => by
        rw [Record.withState_cross] at hp
        obtain ⟨c, hc, he⟩ := List.mem_map.mp hp
        obtain ⟨k, q, v⟩ := c
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact (hI.crossUniq hc h₁).1
      uniq₂ := fun p hp => by
        rw [Record.withState_cross] at hp
        obtain ⟨c, hc, he⟩ := List.mem_map.mp hp
        obtain ⟨k, q, v⟩ := c
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact (hI.crossUniq hc h₂).1
      crossings := fun x => by
        rw [hR', Record.withState_cross, Record.withState_cross]
        simp only [TStep.apply, List.map_cons, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro (rfl | ⟨c, ⟨hc, hn₁, hn₂⟩, rfl⟩)
          · exact .inl rfl
          · exact .inr ⟨⟨c, hc, rfl⟩, hn₁, hn₂⟩
        · rintro (rfl | ⟨⟨c, hc, rfl⟩, hn₁, hn₂⟩)
          · exact .inl rfl
          · exact .inr ⟨c, ⟨hc, hn₁, hn₂⟩, rfl⟩
      readouts := fun x => by rw [hR', Record.withState_reads, Record.withState_reads]; rfl
      invs := fun κ hκ hκ₁ hκ₂ => by
        rw [hR', Record.withState_invs, Record.withState_invs]
        simp only [TStep.apply, List.map_cons, List.lookup]
        rw [show (κ == σ.b) = false by simpa using hκ]
        exact lookup_filter fun c _ hc => by simp [hc, hκ₁, hκ₂]
      inProg := ⟨by omega, by omega, hPl, hDl⟩
      lenP := hO.lenP
      nodeP := hnodeP
      nodeD := hnodeD
      reachP := hreach
      occNear := hO.occNear
      occFar := hO.occFar
      newAbsent := fun q hq => hI.absentNew q (by rcases hq with rfl | rfl <;> omega)
        (by rcases hq with rfl | rfl <;> omega)
      newKey := hO.newKey }

theorem mergeItems_of_step (hF : Cat.FlatCat) (hI : Record.StepInv Cat K R σ L)
    {key k₁ k₂ p₁ : ℕ} {inv₁ : Bool} {p₂ : ℕ} {inv₂ : Bool} {ws : WordProgram}
    (hp : (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).Pre σ)
    (hpre : ∃ more, R.program = (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2 ++ more)
    (hseg : ∀ f ∈ L, ∀ its ∈ f.2.1, MergeSegs k₁ k₂ p₁ p₂ its) :
    Record.MergeItems Cat K (R.withState σ L)
      (R.withState ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ)
        (stepFaces (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).step L))
      key k₁ k₂ (crossWord ws p₁ inv₁).length (crossWord ws p₂ inv₂).length p₁ p₂ (mergeNodes ws p₁ inv₁ p₂ inv₂).1
      ws.length :=
  mergeItems_of_stepB hF hI hp hpre (len_le_of_pre hpre) hseg

end MergeStep

/-! ## An absorbing step on records with given crossings -/

section AbsorbStep

variable {Cat K} {R : Record} {σ : NState} {L : List (List ℕ × List (List RItem) × ℕ)}

/-- **An absorbing step of the normal form, where it applies and its items stand in groups in every entry, is an
absorption on the records with the crossings of the states.** -/
theorem absorbItems_of_stepB (hF : Cat.FlatCat) {B : ℕ} (hI : Record.StepInvB Cat K R σ L B)
    {key kc kr pc : ℕ} {inv : Bool} {z d : ℕ} {ws : WordProgram}
    (hp : (TStep.absorb key kc kr pc inv z d ws).Pre σ)
    (hpre : ∃ more, R.program = (ws ++ absorbNodes ws pc z inv) ++ more)
    (hBd : (ws ++ absorbNodes ws pc z inv).length ≤ B)
    (hseg : ∀ f ∈ L, ∀ its ∈ f.2.1, AbsorbSegs kc kr pc z its) :
    Record.AbsorbItems Cat K (R.withState σ L)
      (R.withState ((TStep.absorb key kc kr pc inv z d ws).apply σ)
        (stepFaces (TStep.absorb key kc kr pc inv z d ws).step L))
      key kc kr (crossWord ws pc inv).length (ws.word z).length pc z d (if inv then pc else ws.length)
      (if inv then ws.length else pc) ws.length (ws.length + 1) (ws.length + 2) := by
  obtain ⟨hws, hkey, h₁, h₂, -⟩ := hp
  subst hws hkey
  set R' := R.withState ((TStep.absorb σ.b kc kr pc inv z d σ.ws).apply σ)
    (stepFaces (TStep.absorb σ.b kc kr pc inv z d σ.ws).step L) with hR'
  have hlc : pc < σ.ws.length := (hI.crossLt _ h₁).2
  have hlz : z < σ.ws.length := (hI.readLt _ h₂).2
  have hkc : kc < σ.b := (hI.crossLt _ h₁).1
  have hkr : kr < σ.b := (hI.readLt _ h₂).1
  have hlen := len_le_of_pre hpre
  have hwp : (R.withState σ L).program.length = R.program.length := rfl
  simp only [absorbNodes, List.length_append] at hlen
  have hlen' : σ.ws.length + 2 < R.program.length := by split at hlen <;> simp at hlen <;> omega
  have hlenB : σ.ws.length + 2 < B := by
    simp only [absorbNodes, List.length_append] at hBd
    split at hBd <;> simp at hBd <;> omega
  have hB := hI.backward
  have hc := hI.crossLookup h₁
  have g₀ : R.program.getD σ.ws.length .empty = .dual pc := by
    rw [hI.getD_of_pre hpre (by simp [absorbNodes]; split <;> simp)]; simp [absorbNodes]; split <;> simp
  have g₁ : R.program.getD (σ.ws.length + 1) .empty =
      .cat (if inv then pc else σ.ws.length) z := by
    rw [hI.getD_of_pre hpre (by simp [absorbNodes]; split <;> simp)]; simp [absorbNodes]; split <;> simp
  have g₂ : R.program.getD (σ.ws.length + 2) .empty =
      .cat (σ.ws.length + 1) (if inv then σ.ws.length else pc) := by
    rw [hI.getD_of_pre hpre (by simp [absorbNodes]; split <;> simp)]; simp [absorbNodes]; split <;> simp
  have hO : Record.AbsorbOcc Cat (R.withState σ L) kc pc z σ.ws.length (σ.ws.length + 1) (σ.ws.length + 2) := by
    cases inv
    · exact absorbOcc_direct (r := R.withState σ L) hF hB ⟨hlc, hlz, by omega, by omega, hlen'⟩ g₀ (by have h' := g₁; simp only [Bool.false_eq_true, ite_false, ite_true] at h'; exact h') (by have h' := g₂; simp only [Bool.false_eq_true, ite_false, ite_true] at h'; exact h') hc
    · exact absorbOcc_inverse (r := R.withState σ L) hF hB ⟨hlc, hlz, by omega, by omega, hlen'⟩ g₀ (by have h' := g₁; simp only [Bool.false_eq_true, ite_false, ite_true] at h'; exact h') (by have h' := g₂; simp only [Bool.false_eq_true, ite_false, ite_true] at h'; exact h')
        hc
  refine
    { program := rfl
      exprs := rfl
      forms := rfl
      backward := hB
      faces := rfl
      segs := hseg
      ne₁ := by omega
      ne₂ := by omega
      itemFresh := fun it hit => by have := hI.itemKey hit; omega
      crossFresh := fun p hp => by
        rw [Record.withState_cross] at hp
        obtain ⟨c, hc, he⟩ := List.mem_map.mp hp
        have := (hI.crossLt c hc).1
        simp only [Prod.mk.injEq] at he
        omega
      readFresh := fun p d' h => by
        rw [Record.withState_reads] at h
        have : σ.b < σ.b := (hI.readLt _ h).1
        omega
      crossC := by rw [Record.withState_cross]; exact List.mem_map.mpr ⟨_, h₁, rfl⟩
      uniqC := fun p hp => by
        rw [Record.withState_cross] at hp
        obtain ⟨c, hc', he⟩ := List.mem_map.mp hp
        obtain ⟨k, q, v⟩ := c
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact (hI.crossUniq hc' h₁).1
      readR := by rw [Record.withState_reads]; exact h₂
      uniqR := fun p d' h => by
        rw [Record.withState_reads] at h
        have := List.inj_on_of_nodup_map hI.readNd h h₂ rfl
        simp only [Prod.mk.injEq] at this
        exact this.2
      notReadC := fun p d' h => by
        rw [Record.withState_reads] at h
        exact hI.crossRead h₁ h rfl
      notCrossR := fun p h => by
        rw [Record.withState_cross] at h
        obtain ⟨c, hc', he⟩ := List.mem_map.mp h
        simp only [Prod.mk.injEq] at he
        exact hI.crossRead hc' h₂ he.1
      crossings := fun y => by
        rw [hR', Record.withState_cross, Record.withState_cross]
        simp only [TStep.apply, List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨c, ⟨hc', hn⟩, rfl⟩; exact ⟨⟨c, hc', rfl⟩, hn⟩
        · rintro ⟨⟨c, hc', rfl⟩, hn⟩; exact ⟨c, ⟨hc', hn⟩, rfl⟩
      readouts := fun y => by
        rw [hR', Record.withState_reads, Record.withState_reads]
        simp [TStep.apply]
      invs := fun κ hκ => by
        rw [hR', Record.withState_invs, Record.withState_invs]
        simp only [TStep.apply]
        exact lookup_filter fun c _ hc' => by simp [hc', hκ]
      inProg := ⟨by omega, by omega, by omega, by omega, hlen'⟩
      nodeP := g₂
      nodeN₁ := g₁
      nodeN₀ := g₀
      shape := by cases inv <;> simp
      order := ⟨by omega, by omega, hlc, hlz⟩
      occRead := hO.occRead
      newAbsent := fun q hq => hI.absentNew q (by rcases hq with rfl | rfl | rfl <;> omega)
        (by rcases hq with rfl | rfl | rfl <;> omega)
      newKey := hO.newKey }

theorem absorbItems_of_step (hF : Cat.FlatCat) (hI : Record.StepInv Cat K R σ L)
    {key kc kr pc : ℕ} {inv : Bool} {z d : ℕ} {ws : WordProgram}
    (hp : (TStep.absorb key kc kr pc inv z d ws).Pre σ)
    (hpre : ∃ more, R.program = (ws ++ absorbNodes ws pc z inv) ++ more)
    (hseg : ∀ f ∈ L, ∀ its ∈ f.2.1, AbsorbSegs kc kr pc z its) :
    Record.AbsorbItems Cat K (R.withState σ L)
      (R.withState ((TStep.absorb key kc kr pc inv z d ws).apply σ)
        (stepFaces (TStep.absorb key kc kr pc inv z d ws).step L))
      key kc kr (crossWord ws pc inv).length (ws.word z).length pc z d (if inv then pc else ws.length)
      (if inv then ws.length else pc) ws.length (ws.length + 1) (ws.length + 2) :=
  absorbItems_of_stepB hF hI hp hpre (len_le_of_pre hpre) hseg

end AbsorbStep

end SymPlGH.Paper.Section14Record
