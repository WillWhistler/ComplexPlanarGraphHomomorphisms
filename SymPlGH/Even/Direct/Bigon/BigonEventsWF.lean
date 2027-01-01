module

public import SymPlGH.Even.Direct.BundleEvents
public import SymPlGH.Even.Direct.Bigon.BigonClose

/-!
# The events of the steps of a move are a well-formed record

See Section 14. The writers of tags 1 and 2 name the
ribbons of their step `k` as `sweepName base k j`. If every ribbon named by the events of the earlier steps is below
the base or of an earlier step, and every output of the later events is of a later step, the two lists append to a
well-formed record (`wiringWellFormed_append_steps`). The events of one clearing at the step `k` are a well-formed
record whose names are below the base, of an earlier step or of the step `k`, and whose outputs are of the step `k`
(`clearStepEvents_wf`, `clearStepEvents_names`, `clearStepEvents_outputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The ribbons named by a list of events are below the base or of a step before `κ`. -/
def NamesBefore (base κ : ℕ) (E : List WiringEvent) : Prop :=
  ∀ ev ∈ E, ∀ iv ∈ ev.2, iv.1 < base ∨ ∃ k j, k < κ ∧ iv.1 = sweepName base k j

/-- The outputs of a list of events are of a step from `κ` on. -/
def OutputsFrom (base κ : ℕ) (E : List WiringEvent) : Prop :=
  ∀ ev ∈ E, ∀ out ∈ ev.outputs, ∃ k j, κ ≤ k ∧ out.1 = sweepName base k j

/-- **Events of later steps append to a well-formed record** (for Lemma 14.13). -/
theorem wiringWellFormed_append_steps (base κ : ℕ) (E₁ E₂ : List WiringEvent) (w₁ : WiringWellFormed E₁)
    (w₂ : WiringWellFormed E₂) (h₁ : NamesBefore base κ E₁) (h₂ : OutputsFrom base κ E₂) :
    WiringWellFormed (E₁ ++ E₂) := by
  refine wiringWellFormed_append_apart E₁ E₂ w₁ w₂ (fun ev hev out hout ev' hev' iv hiv e => ?_)
  obtain ⟨k,j,hk,ho⟩ := h₂ ev hev out hout
  rcases h₁ ev' hev' iv hiv with h | ⟨k',j',hk',hi⟩
  · rw [e,ho] at h; unfold sweepName at h; omega
  · rw [e,ho] at hi
    have := (sweepName_injective base hi).1
    omega

/-- Names before a bound are preserved by concatenation. -/
theorem NamesBefore.append {base κ : ℕ} {E₁ E₂ : List WiringEvent} (h₁ : NamesBefore base κ E₁)
    (h₂ : NamesBefore base κ E₂) : NamesBefore base κ (E₁ ++ E₂) := fun ev hev =>
  (List.mem_append.mp hev).elim (h₁ ev) (h₂ ev)

/-- If every name in the events is a base name or a sweep name of a step before `κ`, the same holds
    for any larger bound `κ'`. -/
theorem NamesBefore.mono {base κ κ' : ℕ} {E : List WiringEvent} (h : NamesBefore base κ E) (le : κ ≤ κ') :
    NamesBefore base κ' E := fun ev hev iv hiv =>
  (h ev hev iv hiv).imp_right fun ⟨k,j,hk,e⟩ => ⟨k,j,by omega,e⟩

/-- Outputs from a bound are preserved by concatenation. -/
theorem OutputsFrom.append {base κ : ℕ} {E₁ E₂ : List WiringEvent} (h₁ : OutputsFrom base κ E₁)
    (h₂ : OutputsFrom base κ E₂) : OutputsFrom base κ (E₁ ++ E₂) := fun ev hev =>
  (List.mem_append.mp hev).elim (h₁ ev) (h₂ ev)

/-- If every output of the events is a sweep name of a step from `κ'` on, the same holds for any
    smaller bound `κ ≤ κ'`. -/
theorem OutputsFrom.mono {base κ κ' : ℕ} {E : List WiringEvent} (h : OutputsFrom base κ' E) (le : κ ≤ κ') :
    OutputsFrom base κ E := fun ev hev out hout =>
  let ⟨k,j,hk,e⟩ := h ev hev out hout; ⟨k,j,by omega,e⟩

/-- A ribbon below the base or of a step before `k` is not a ribbon of the step `k`. -/
theorem ne_sweepName_of_before {base k e : ℕ} (h : e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j) (j : ℕ) :
    e ≠ sweepName base k j := by
  intro he
  rcases h with h | ⟨k',j',hk,e'⟩
  · rw [he] at h; unfold sweepName at h; omega
  · rw [he] at e'; have := (sweepName_injective base e').1; omega

/-- The auxiliary names of a clearing at the step `k` through the legs `os`: the slots after those of the chain. -/
def clearAux (base k : ℕ) (os : List ℕ) : ℕ → ℕ := fun j => sweepName base k (2 * os.length + 1 + j)

/-- The events of the clearing of the chain `links` from `root` through the legs `os` at the step `k`, on `m`. -/
def clearStepEvents (m : Macro) (base k : ℕ) (os : List ℕ) (links : List StripLink) : List WiringEvent :=
  if links = [] then [] else
    clearEvents (fun e => (macroWord m e).length) (clearAux base k os) links (clearChain base k os 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k os 0))

/-- The outputs of the events of a clearing step are named above the base. -/
theorem clearStepEvents_above (m : Macro) (base k : ℕ) (os : List ℕ) (links : List StripLink) :
    ∀ ev ∈ clearStepEvents m base k os links, ∀ out ∈ ev.outputs, ∃ k' j, out.1 = sweepName base k' j := by
  intro ev hev out hout
  unfold clearStepEvents at hev
  split_ifs at hev with hl
  · exact absurd hev List.not_mem_nil
  rcases clearEvents_outputs _ _ _ _ _ _ ev hev out hout with h | ⟨j,h⟩
  · rcases List.mem_cons.mp h with h | h
    · exact ⟨k,0,h⟩
    · by_cases hos : os = []
      · subst hos
        simp [clearChain,chainMiddles,chainOut] at h
        exact ⟨k,0,h⟩
      obtain ⟨-,-,-,-,-,tsJ,outJ⟩ := clearChain_props base k os hos
      rcases List.mem_append.mp h with h | h
      · obtain ⟨j,e⟩ := tsJ out.1 (List.mem_append_right _ h); exact ⟨k,j,e⟩
      · rw [List.mem_singleton] at h; obtain ⟨j,e⟩ := outJ; exact ⟨k,j,h.trans e⟩
  · exact ⟨k,_,h⟩

/-- **The events of a clearing at the step `k` are a well-formed record** (Section 14), when the
crossed ribbons are below
the base or of an earlier step. -/
theorem clearStepEvents_wf (m : Macro) (base k : ℕ) (os : List ℕ) (links : List StripLink) (one : os ≠ [])
    (cross : ∀ p ∈ chainCross links, p.1 < base ∨ ∃ k' j, k' < k ∧ p.1 = sweepName base k' j) :
    WiringWellFormed (clearStepEvents m base k os links) := by
  unfold clearStepEvents
  split_ifs with hl
  · exact wiringWellFormed_nil
  obtain ⟨-,-,BB',tsNe,ndts,tsJ,outJ⟩ := clearChain_props base k os one
  obtain ⟨cNd,cJ⟩ := clearChain_fresh base k os 0
  have last := chainMiddles_last' (clearChain base k os 0) (sweepName base k 0) (clearChain_ne base k os 0 one)
  -- the slots of the chain
  have slots : ∀ w ∈ sweepName base k 0 :: (chainMiddles (clearChain base k os 0) ++
      [chainOut (sweepName base k 0) (clearChain base k os 0)]), ∃ j, j ≤ 2 * os.length ∧ w = sweepName base k j := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨0,by omega,rfl⟩
    rw [last] at hw
    have p := clearChain_names base k os 0
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (p.subset (List.mem_append_right _ hw))
    simp only [List.mem_range'_1] at hj
    exact ⟨j,by omega,rfl⟩
  have nd : (sweepName base k 0 :: (chainMiddles (clearChain base k os 0) ++
      [chainOut (sweepName base k 0) (clearChain base k os 0)])).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_,?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact (tsNe _ (List.mem_append_right _ h)).1 rfl
      · rw [List.mem_singleton] at h; exact BB' h.symm
    · rw [last]; exact (List.nodup_append.mp cNd).2.1
  refine wiringWellFormed_clearEvents _ _ (fun a b h => by
      unfold clearAux at h; have := (sweepName_injective base h).2; omega) links _ _ _ nd
    (fun j => ⟨fun w hw h => ?_,fun p hp h => ?_⟩) (fun w hw p hp h => ?_)
  · obtain ⟨j',hj',e⟩ := slots w hw
    rw [e] at h; unfold clearAux at h
    have := (sweepName_injective base h).2; omega
  · exact ne_sweepName_of_before (cross p hp) _ h.symm
  · obtain ⟨j',_,e⟩ := slots w hw
    exact ne_sweepName_of_before (cross p hp) j' (h ▸ e)

/-- The ribbons named by the events of a clearing at the step `k`: the crossed ribbons and ribbons of the step `k`. -/
theorem clearStepEvents_names (m : Macro) (base k : ℕ) (os : List ℕ) (links : List StripLink) (one : os ≠ [])
    (cross : ∀ p ∈ chainCross links, p.1 < base ∨ ∃ k' j, k' < k ∧ p.1 = sweepName base k' j) :
    NamesBefore base (k+1) (clearStepEvents m base k os links) := by
  intro ev hev iv hiv
  unfold clearStepEvents at hev
  split_ifs at hev with hl
  · exact absurd hev List.not_mem_nil
  obtain ⟨-,-,-,-,-,tsJ,outJ⟩ := clearChain_props base k os one
  rcases List.mem_append.mp hev with h | h
  · rcases bundleEvents_names _ _ _ _ ev h iv hiv with h' | ⟨p,hp,h'⟩ | ⟨j,h'⟩
    · exact Or.inr ⟨k,0,by omega,h'⟩
    · rw [h']; exact (cross p hp).imp_right fun ⟨k',j,hk,e⟩ => ⟨k',j,by omega,e⟩
    · exact Or.inr ⟨k,_,by omega,h'⟩
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
    rcases hiv with rfl | rfl
    · exact Or.inr ⟨k,0,by omega,rfl⟩
    · rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨j,e⟩ := tsJ _ (List.mem_append_right _ hw); exact Or.inr ⟨k,j,by omega,e⟩
      · rw [List.mem_singleton] at hw; obtain ⟨j,e⟩ := outJ; exact Or.inr ⟨k,j,by omega,hw.trans e⟩

/-- The outputs of the events of a clearing at the step `k` are ribbons of the step `k`. -/
theorem clearStepEvents_outputs (m : Macro) (base k : ℕ) (os : List ℕ) (links : List StripLink) (one : os ≠ []) :
    OutputsFrom base k (clearStepEvents m base k os links) := by
  intro ev hev out hout
  unfold clearStepEvents at hev
  split_ifs at hev with hl
  · exact absurd hev List.not_mem_nil
  obtain ⟨-,-,-,-,-,tsJ,outJ⟩ := clearChain_props base k os one
  rcases clearEvents_outputs _ _ _ _ _ _ ev hev out hout with h | ⟨j,h⟩
  · rcases List.mem_cons.mp h with h | h
    · exact ⟨k,0,le_rfl,h⟩
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨j,e⟩ := tsJ _ (List.mem_append_right _ h); exact ⟨k,j,le_rfl,e⟩
      · rw [List.mem_singleton] at h; obtain ⟨j,e⟩ := outJ; exact ⟨k,j,le_rfl,h.trans e⟩
  · exact ⟨k,_,le_rfl,h⟩


/-- A renaming of passed old ribbons into slots from `j₀` on of the step `k`, injective on them. -/
def PassSlots (base k j₀ : ℕ) (σ : ℕ → ℕ) (olds : List ℕ) : Prop :=
  (∀ e ∈ olds, ∃ j, j₀ ≤ j ∧ σ e = sweepName base k j) ∧ ∀ e ∈ olds, ∀ e' ∈ olds, σ e = σ e' → e = e'

/-- The renaming of passed old ribbons by their index takes slots from `j₀` on. -/
theorem passSlots_passName (base k j₀ : ℕ) (olds : List ℕ) : PassSlots base k j₀ (passName base k j₀ olds) olds :=
  ⟨fun e _ => ⟨j₀ + olds.idxOf e,by omega,rfl⟩,fun _ he _ _ h => passName_injOn base k j₀ olds he h⟩

/-- **The events of a corner pass at the step `k` are a well-formed record** (Section 14), for a
renaming `σ` of the passed
old ribbons into distinct slots from `o` on of the step `k`: the bundles in the slots `jB` and `jB'` of the step `k`,
the auxiliary ribbons at the step `k+1` from the slot 3 on, the old ribbons of the passed leaves distinct and below the
base or of an earlier step. -/
theorem passEvents_step_wf_of (len : ℕ → ℕ) (base k jB jB' o : ℕ) (σ : ℕ → ℕ) (fs : List FringeLeaf)
    (hB : jB ≠ jB') (ho : jB < o ∧ jB' < o) (ndOld : (fs.flatMap leafOld).Nodup)
    (hσ : PassSlots base k o σ (fs.flatMap leafOld))
    (old : ∀ e ∈ fs.flatMap leafOld, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j) :
    WiringWellFormed (passEvents len (fun j => sweepName base (k+1) (3 + j)) σ fs
      (sweepName base k jB) (sweepName base k jB')) ∧
    NamesBefore base (k+2) (passEvents len (fun j => sweepName base (k+1) (3 + j)) σ fs (sweepName base k jB)
      (sweepName base k jB')) ∧
    OutputsFrom base k (passEvents len (fun j => sweepName base (k+1) (3 + j)) σ fs (sweepName base k jB)
      (sweepName base k jB')) := by
  have inj : ∀ {a b c d : ℕ}, sweepName base a b = sweepName base c d → a = c ∧ b = d := fun h =>
    sweepName_injective base h
  have crossMem : ∀ p ∈ pathCrossings fs, p.1 ∈ fs.flatMap leafOld := fun p hp =>
    (pathCrossings_perm fs).subset (List.mem_map_of_mem hp)
  obtain ⟨slot,σinj⟩ := hσ
  refine ⟨?_,?_,?_⟩
  · refine wiringWellFormed_passEvents len _ _ (fun a b h => by have := (inj h).2; omega) fs _ _
      (fun h => hB (inj h).2) (ndOld.map_on fun a ha b hb h => σinj a ha b hb h)
      (fun j => ⟨fun h => by have := (inj h).1; omega,fun h => by have := (inj h).1; omega,
        fun e he => ⟨fun h => ne_sweepName_of_before ((old e he).imp_right fun ⟨k',j',hk,e'⟩ => ⟨k',j',by omega,e'⟩) _
          h.symm,fun h => by
            obtain ⟨j',-,hj'⟩ := slot e he
            rw [hj'] at h; have := (inj h).1; omega⟩⟩)
      (fun e he => by
        obtain ⟨j',hj',e'⟩ := slot e he
        refine ⟨fun h => ne_sweepName_of_before (old e he) _ h.symm,
          fun h => ne_sweepName_of_before (old e he) _ h.symm,fun h => ?_,fun h => ?_,fun e'' he'' h => ?_⟩
        · rw [e'] at h; have := (inj h).2; omega
        · rw [e'] at h; have := (inj h).2; omega
        · rw [e'] at h; exact ne_sweepName_of_before (old e'' he'') _ h.symm)
  · intro ev hev iv hiv
    have oldK : ∀ e ∈ fs.flatMap leafOld, e < base ∨ ∃ k' j, k' < k + 2 ∧ e = sweepName base k' j := fun e he =>
      (old e he).imp_right fun ⟨k',j',hk,e'⟩ => ⟨k',j',by omega,e'⟩
    simp only [passEvents,List.mem_append] at hev
    rcases hev with (h | h) | h
    · rcases bundleEvents_names _ _ _ _ ev h iv hiv with h' | ⟨p,hp,h'⟩ | ⟨j,h'⟩
      · exact Or.inr ⟨k,jB,by omega,h'⟩
      · rw [h']; exact oldK _ (crossMem p hp)
      · exact Or.inr ⟨k+1,3 + j,by omega,h'⟩
    · simp [contEvents] at h; subst h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
      rcases hiv with rfl | rfl
      · exact Or.inr ⟨k,jB,by omega,rfl⟩
      · exact Or.inr ⟨k,jB',by omega,rfl⟩
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
      rcases hiv with rfl | rfl
      · exact oldK e he
      · obtain ⟨j',-,e'⟩ := slot e he
        exact Or.inr ⟨k,j',by omega,e'⟩
  · intro ev hev out hout
    rcases passEvents_outputs _ _ _ _ _ _ ev hev out hout with h | h | h | ⟨j,h⟩
    · exact ⟨k,jB,le_rfl,h⟩
    · exact ⟨k,jB',le_rfl,h⟩
    · obtain ⟨e,he,h'⟩ := List.mem_map.mp h
      obtain ⟨j',-,e'⟩ := slot e he
      exact ⟨k,j',le_rfl,h'.symm.trans e'⟩
    · exact ⟨k+1,3 + j,by omega,h⟩

/-- **The events of a corner pass at the step `k` are a well-formed record** (Section 14), the
passed old ribbons renamed
by their index into the slots from `o` on. -/
theorem passEvents_step_wf_idx (len : ℕ → ℕ) (base k jB jB' o : ℕ) (fs : List FringeLeaf) (hB : jB ≠ jB')
    (ho : jB < o ∧ jB' < o) (ndOld : (fs.flatMap leafOld).Nodup)
    (old : ∀ e ∈ fs.flatMap leafOld, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j) :
    WiringWellFormed (passEvents len (fun j => sweepName base (k+1) (3 + j)) (passName base k o (fs.flatMap leafOld))
      fs (sweepName base k jB) (sweepName base k jB')) ∧
    NamesBefore base (k+2) (passEvents len (fun j => sweepName base (k+1) (3 + j))
      (passName base k o (fs.flatMap leafOld)) fs (sweepName base k jB) (sweepName base k jB')) ∧
    OutputsFrom base k (passEvents len (fun j => sweepName base (k+1) (3 + j))
      (passName base k o (fs.flatMap leafOld)) fs (sweepName base k jB) (sweepName base k jB')) :=
  passEvents_step_wf_of len base k jB jB' o _ fs hB ho ndOld (passSlots_passName base k o _) old

end SymPlGH.Record.Direct
