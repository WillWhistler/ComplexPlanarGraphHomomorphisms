module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesMergedState

/-!
# The entries of the faces across the shaded bigon avoid the hanging trees of the bigon (proof of Lemma 14.23)

An entry of a face of the record matched by a white face of the state is the stretch on the edge of its dart, then a
run of a vertex tree (`entry_delim`). The run reads no leg of the hanging trees of the bigon, nor does the stretch
when the move keeps it, that is when the dart is neither corner of the bigon (`sb_entry_avoid`); likewise for a face
listed to end at a dart (`sb_endAt_avoid`). A dart of a cycle list is moved by the walk to the dart after it
(`cycle_pairs_pred_sb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open Record

section Lists

/-- **Each dart of a cycle list with the dart before it**: the walk moves the dart before to the dart. -/
theorem cycle_pairs_pred_sb {α : Type} {p : Equiv.Perm α} {l : List α}
    (h : SymPlGH.Decision.Even.Open.IsCycleList p l) :
    ∀ pr ∈ l.zip (l.rotate (l.length - 1)), p pr.2 = pr.1 := by
  intro pr hpr
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpr
  have hkl : k < l.length := by simp at hk; omega
  rw [List.getElem_zip]
  simp only
  rw [cycle_rotate_pred_sl h k hkl]
  exact Equiv.apply_symm_apply _ _

theorem forall₂_append_split_sb {α β : Type} {R : α → β → Prop} :
    ∀ {A B : List α} {T : List β}, List.Forall₂ R (A ++ B) T →
      ∃ T₁ T₂, T = T₁ ++ T₂ ∧ List.Forall₂ R A T₁ ∧ List.Forall₂ R B T₂
  | [], _, T, h => ⟨[], T, rfl, .nil, h⟩
  | _ :: _, _, _, h => by
    cases h with
    | cons h₁ h₂ =>
      obtain ⟨T₁, T₂, rfl, hA, hB⟩ := forall₂_append_split_sb h₂
      exact ⟨_ :: T₁, T₂, rfl, .cons h₁ hA, hB⟩

/-- A run closed by a dart, its entries matched: the first entry, the middle entries and the last entry. -/
theorem forall₂_one_split_sb {α β : Type} {R : α → β → Prop} {a : α} {A : List α} {q : α} {T : List β} :
    List.Forall₂ R (a :: (A ++ [q])) T →
      ∃ t₀ T₁ t₁, T = t₀ :: (T₁ ++ [t₁]) ∧ R a t₀ ∧ List.Forall₂ R A T₁ ∧ R q t₁ := by
  intro h
  cases h with
  | cons h₀ hrest =>
    obtain ⟨T₁, T₂, rfl, hA, hq⟩ := forall₂_append_split_sb hrest
    cases hq with
    | cons hq₁ hq₂ =>
      cases hq₂
      exact ⟨_, T₁, _, rfl, h₀, hA, hq₁⟩

end Lists

section Avoid

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D}

/-- **An entry of a face matched by a white face avoids the hanging trees of the bigon**: its run always, the whole
entry when its dart is neither corner of the bigon. -/
theorem sb_entry_avoid (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {fds : List D} {R : List ℕ → ℂ}
    {rd : List (ℕ ⊕ ℕ)} (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R rd)
    (hwhite : ∀ w ∈ fds, st.C.faceColour w = false) {k : ℕ} (hk : k < f.2.1.length) :
    (∀ n ∈ readingLegs r.program nm ((f.2.1[k]).drop
        (r.stretchItems (r.graph.R (f.1[k]'(by rw [← hI.facesNodup.2.2 f hf]; exact hk)))).length),
      n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) ∧
    (f.1[k]'(by rw [← hI.facesNodup.2.2 f hf]; exact hk) ≠ r.graph.sbQ d →
      f.1[k]'(by rw [← hI.facesNodup.2.2 f hf]; exact hk) ≠ r.graph.sbP d →
      ∀ n ∈ readingLegs r.program nm f.2.1[k], n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) := by
  have hlen := hI.facesNodup.2.2 f hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hval := dartsOf_val_norm e f.1 hlt
  have hlenD : (dartsOf e f.1).length = f.1.length := by
    have := congrArg List.length hval; simpa using this
  obtain ⟨u, A, B, hu', -, tr, htr, G, hent, hDl⟩ := entry_delim hd hu hs hf hm hwhite k hk (by omega)
  have hw : (e (st.S.right ((dartsOf e f.1)[k]'(by omega)))).val = r.graph.R (f.1[k]'(by omega)) := by
    rw [hd.2.1.2.1]
    congr 1
    have h1 := List.getElem_of_eq hval (i := k) (by simp; omega)
    simpa using h1
  rw [hw] at hent
  have hGav : ∀ n ∈ readingLegs r.program nm G, n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
    intro n hn
    refine sb_vertex_legs_not_JI hd hu hI hS htr ?_
    obtain ⟨it, hit, hnit⟩ := List.mem_flatMap.mp hn
    exact List.mem_flatMap.mpr ⟨it, mem_ritems_of_delim hDl it hit, hnit⟩
  refine ⟨?_, fun hQ hP => ?_⟩
  · rw [hent, List.drop_left]
    exact hGav
  · have hkeep := sb_keep_R hI d hFS hdc hFd hRR hf (List.getElem_mem _) hQ hP
    intro n hn
    rw [hent, readingLegs_append] at hn
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨it, hit, hnit⟩ := List.mem_flatMap.mp hn
      unfold Record.stretchItems at hit
      cases hlk : r.stretches.lookup (r.graph.R (f.1[k]'(by omega))) with
      | none => rw [hlk] at hit; simp at hit
      | some ls =>
        rw [hlk] at hit
        obtain ⟨g, hg, hitg⟩ := List.mem_flatMap.mp hit
        exact sb_kept_legs_not_JI hd hu hI hS (mem_of_lookup' hlk) hkeep hg
          (List.mem_flatMap.mpr ⟨it, hitg, hnit⟩)
    · exact hGav n hn

/-- **The entries of a matched face listed to end at a dart avoid the hanging trees of the bigon**: each run, and
each whole entry whose dart is neither corner of the bigon. -/
theorem sb_endAt_avoid (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {fds : List D} {R : List ℕ → ℂ}
    {rd : List (ℕ ⊕ ℕ)} (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R rd)
    (hwhite : ∀ w ∈ fds, st.C.faceColour w = false) (ws : WordProgram) (x : ℕ) {i : ℕ}
    (hi : i < (endAt ws f x).2.1.length) :
    (∀ n ∈ readingLegs r.program nm (((endAt ws f x).2.1[i]).drop
        (r.stretchItems (r.graph.R ((endAt ws f x).1[i]'(by
          have h1 := hI.facesNodup.2.2 f hf
          simp only [endAt, List.length_rotate] at hi ⊢; omega)))).length),
      n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) ∧
    ((endAt ws f x).1[i]'(by
          have h1 := hI.facesNodup.2.2 f hf
          simp only [endAt, List.length_rotate] at hi ⊢; omega) ≠ r.graph.sbQ d →
      (endAt ws f x).1[i]'(by
          have h1 := hI.facesNodup.2.2 f hf
          simp only [endAt, List.length_rotate] at hi ⊢; omega) ≠ r.graph.sbP d →
      ∀ n ∈ readingLegs r.program nm (endAt ws f x).2.1[i],
        n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) := by
  have hlen := hI.facesNodup.2.2 f hf
  have hi' : i < f.2.1.length := by simpa [endAt] using hi
  have hpos : 0 < f.2.1.length := by omega
  set s := f.1.idxOf x + 1 with hs'
  have hk : (i + s) % f.2.1.length < f.2.1.length := Nat.mod_lt _ hpos
  have e₁ : (endAt ws f x).2.1[i] = f.2.1[(i + s) % f.2.1.length] := by
    show (f.2.1.rotate s)[i]'(by simpa using hi') = _
    rw [List.getElem_rotate]
  have e₂ : (endAt ws f x).1[i]'(by simp only [endAt, List.length_rotate]; omega) =
      f.1[(i + s) % f.2.1.length]'(by omega) := by
    show (f.1.rotate s)[i]'(by simp; omega) = _
    rw [List.getElem_rotate]
    congr 1
    rw [hlen]
  obtain ⟨a₁, a₂⟩ := sb_entry_avoid hd hu hI hs hS hFS hdc hFd hRR hf hm hwhite hk
  rw [e₁, e₂]
  exact ⟨a₁, a₂⟩

end Avoid

end SymPlGH.Paper.Section14Record
