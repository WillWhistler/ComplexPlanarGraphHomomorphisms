module

public import SymPlGH.Paper.Section14RecordMoveCleanTransfer
public import SymPlGH.Paper.Section14RecordMoveShadedFacesCleanForm

/-!
# What the cleaning keeps (proof of Lemma 14.23)

The removal of a ghost drops its legs from the contents of the white corners and from the summed legs; the removal
of a ghost of a fringe changes no content of a white corner. So after the cleaning the content of a white corner is
the old content without some legs that the state after the cleaning no longer has (`clean₃_segLegs`): a content
whose legs all survive is kept (`clean₃_seg_of_survive`). Likewise a face whose legs all survive is read as before,
with the same map (`FaceForm.eq_of_survive`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]

theorem ghostKeep_filter_filter (G₁ G₂ : List ℕ) (l : List Item) :
    (l.filter (ghostKeep G₁)).filter (ghostKeep G₂) = l.filter (ghostKeep (G₁ ++ G₂)) := by
  rw [List.filter_filter]
  congr 1
  funext x
  rcases x with n | c
  · simp only [ghostKeep, List.mem_append]
    by_cases h₁ : n ∈ G₁ <;> by_cases h₂ : n ∈ G₂ <;> simp [h₁, h₂]
  · simp [ghostKeep]

theorem filter_ghostKeep_nil' (l : List Item) : l.filter (ghostKeep []) = l :=
  List.filter_eq_self.mpr fun x _ => by rcases x with n | c <;> simp [ghostKeep]

/-- The contents of the white corners and the summed legs after the cleaning: some legs removed, and gone. -/
def SegLegs (st st' : OState D) : Prop :=
  ∃ G : List ℕ, (∀ z, st'.seg z = (st.seg z).filter (ghostKeep G)) ∧ (∀ n ∈ G, n ∉ st'.legs) ∧
    ∀ n ∈ st'.legs, n ∈ st.legs

theorem SegLegs.refl (st : OState D) : SegLegs st st :=
  ⟨[], fun _ => (filter_ghostKeep_nil' _).symm, fun _ h => absurd h List.not_mem_nil, fun _ h => h⟩

theorem SegLegs.trans {s₀ s₁ s₂ : OState D} (h₁ : SegLegs s₀ s₁) (h₂ : SegLegs s₁ s₂) : SegLegs s₀ s₂ := by
  obtain ⟨G₁, a₁, b₁, c₁⟩ := h₁
  obtain ⟨G₂, a₂, b₂, c₂⟩ := h₂
  refine ⟨G₁ ++ G₂, fun z => by rw [a₂, a₁, ghostKeep_filter_filter], fun n hn => ?_, fun n hn => c₁ n (c₂ n hn)⟩
  rcases List.mem_append.mp hn with hn | hn
  · exact fun h => b₁ n hn (c₂ n h)
  · exact b₂ n hn

theorem segLegs_dropGhost (Kt : OpenKit) (st : OState D) : SegLegs st (st.dropGhost Kt) := by
  unfold OState.dropGhost
  split
  · refine ⟨st.ghostLegs, fun z => rfl, fun n hn h => ?_, fun n h => (List.mem_filter.mp h).1⟩
    have := (List.mem_filter.mp h).2
    simp [hn] at this
  · cases st.ghostEdge with
    | none => exact SegLegs.refl st
    | some e =>
      exact ⟨[], fun _ => (filter_ghostKeep_nil' _).symm, fun _ h => absurd h List.not_mem_nil,
        fun n h => (List.mem_filter.mp h).1⟩

theorem segLegs_iterate (Kt : OpenKit) : ∀ (n : ℕ) (st : OState D), SegLegs st ((OState.dropGhost Kt)^[n] st)
  | 0, st => SegLegs.refl st
  | n + 1, st => by
    rw [Function.iterate_succ_apply]
    exact (segLegs_dropGhost Kt st).trans (segLegs_iterate Kt n _)

theorem segLegs_dropGhosts (Kt : OpenKit) (st : OState D) : SegLegs st (st.dropGhosts Kt) :=
  segLegs_iterate Kt _ st

theorem segLegs_wrapRoot (st : OState D) : SegLegs st st.wrapRoot := SegLegs.refl st

/-- **The cleaning removes from the contents of the white corners only legs that are gone.** -/
theorem clean₃_segLegs (Kt : OpenKit) (st : OState D) : SegLegs st (st.clean₃ Kt) :=
  ((segLegs_dropGhosts Kt st).trans (segLegs_wrapRoot _)).trans (segLegs_dropGhosts Kt _)

/-- **A content of a white corner whose legs all survive the cleaning is kept.** -/
theorem clean₃_seg_of_survive (Kt : OpenKit) (st : OState D) (z : D)
    (h : ∀ n, Sum.inl n ∈ st.seg z → n ∈ (st.clean₃ Kt).legs) : (st.clean₃ Kt).seg z = st.seg z := by
  obtain ⟨G, hseg, hG, -⟩ := clean₃_segLegs Kt st
  rw [hseg]
  refine List.filter_eq_self.mpr fun x hx => ?_
  rcases x with n | c
  · simp only [ghostKeep, Bool.not_eq_true', decide_eq_false_iff_not]
    exact fun hn => hG n hn (h n hx)
  · rfl

/-- **A face whose legs all survive** is read as before, with the same map, across a face form. -/
theorem FaceForm.eq_of_survive {Kt : OpenKit} {st st' : OState D} {L : List D} {R R' : List ℕ → ℂ}
    (h : FaceForm Kt st st' L R R') (hs : ∀ n ∈ itemLegs (st.deco.reading L), n ∈ st'.legs) :
    st'.deco.reading L = st.deco.reading L ∧
      ∀ ℓ : ℕ → ℕ, R' ((itemLegs (st.deco.reading L)).map ℓ) = R ((itemLegs (st.deco.reading L)).map ℓ) := by
  obtain ⟨ps, -, -, hside, hrd, hR⟩ := h
  have hnil : pairSides ps = [] := List.eq_nil_iff_forall_not_mem.mpr fun n hn =>
    (hside n hn).2 (hs n (hside n hn).1)
  have hrd' : st'.deco.reading L = st.deco.reading L := by
    rw [hrd, hnil]; exact filter_ghostKeep_nil' _
  refine ⟨hrd', fun ℓ => ?_⟩
  have h₁ := hR ℓ
  rw [hrd', hnil] at h₁
  rw [h₁]
  have hcup : ∀ ℓ', pairCups ps ℓ' = 1 := by
    intro ℓ'
    unfold pairCups
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hp₁ : p.1 = [] := List.eq_nil_iff_forall_not_mem.mpr fun n hn => by
      have : n ∈ pairSides ps := List.mem_flatMap.mpr ⟨p, hp, List.mem_append_left _ hn⟩
      rw [hnil] at this; cases this
    have hp₂ : p.2 = [] := List.eq_nil_iff_forall_not_mem.mpr fun n hn => by
      have : n ∈ pairSides ps := List.mem_flatMap.mpr ⟨p, hp, List.mem_append_right _ hn⟩
      rw [hnil] at this; cases this
    simp [SymPlGH.Paper.Section14Record.sideCup, hp₁, hp₂]
  simp only [sumVars, hcup, one_mul]

end SymPlGH.Decision.Even.Open
