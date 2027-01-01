module

public import SymPlGH.Decision.Even.Open.SeedBuildGood
public import SymPlGH.Decision.Even.Open.SeedInv
public import SymPlGH.Decision.Even.Open.SeedJoinMap

/-!
# The selector data of the seed state

Lemma 14.5, with the marked vertices protected (Theorem 42.1): the seed state of a
seed map has the data of the open selector (`OpenSelectorData`): its outer face is the listed outer face, white and
one cycle of the face walk, met by every component; the marked vertices are the two ports, each with a dart on the
outer face; and the map is plane. For the seed map of the data of a seed map these follow from the laws of the seed
map, the plane rotation of the data and its connectivity (`SeedData.selData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source

namespace SeedMap

variable {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {Kt : OpenKit} (EK : EntKit Kt)
  (vcp : V → VCoupon)

/-- A dart is an outer dart of the seed state exactly when it is listed on the outer face. -/
theorem outerP_state (d : SM.D) : (SM.state EK vcp).OuterP d ↔ d ∈ SM.outer := by
  simp [OState.OuterP, OuterListed, SeedMap.state, facePieces]

/-- The first mark occurs in the tree of a vertex exactly at the first port. -/
theorem markOne_mem_tree_items (v : V) :
    Sum.inr markOne ∈ (SM.tree EK vcp v).items ↔ v = SM.port₁ := by
  rw [SM.tree_items EK vcp v]
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
      rcases List.mem_append.mp hi with hi | hi
      · simp at hi
      · rcases List.mem_append.mp hi with hi | hi
        · rw [List.mem_singleton] at hi
          exact absurd (Sum.inr.inj hi).symm (SM.cnm_ne_markOne _)
        · simp at hi
    · rcases List.mem_append.mp h with h | h
      · simp at h
      · obtain ⟨k, hk, he⟩ := List.mem_map.mp h
        rcases SM.mem_markOf hk with ⟨hv, -⟩ | ⟨-, -, hk'⟩
        · exact hv
        · rw [hk'] at he
          exact absurd (Sum.inr.inj he) (by decide)
  · intro hv
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨markOne, ?_, rfl⟩))
    simp [markOf, hv]

/-- The second mark occurs in the tree of a vertex exactly at the second port. -/
theorem markTwo_mem_tree_items (hG : SM.Good) (v : V) :
    Sum.inr markTwo ∈ (SM.tree EK vcp v).items ↔ v = SM.port₂ := by
  rw [SM.tree_items EK vcp v]
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
      rcases List.mem_append.mp hi with hi | hi
      · simp at hi
      · rcases List.mem_append.mp hi with hi | hi
        · rw [List.mem_singleton] at hi
          exact absurd (Sum.inr.inj hi).symm (SM.cnm_ne_markTwo _)
        · simp at hi
    · rcases List.mem_append.mp h with h | h
      · simp at h
      · obtain ⟨k, hk, he⟩ := List.mem_map.mp h
        rcases SM.mem_markOf hk with ⟨-, hk'⟩ | ⟨hv, -, -⟩
        · rw [hk'] at he
          exact absurd (Sum.inr.inj he) (by decide)
        · exact hv
  · intro hv
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨markTwo, ?_, rfl⟩))
    rw [hv, SM.markOf_port₂ hG]
    exact List.mem_singleton_self _

/-- **The marked darts of the seed state are the darts at the two ports.** -/
theorem markedP_state (hG : SM.Good) (d : SM.D) :
    (SM.state EK vcp).markedP d ↔ d.1 = SM.port₁ ∨ d.1 = SM.port₂ := by
  unfold OState.markedP
  constructor
  · rintro ⟨r, hr, hd, hm⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hr
    have hw : d.1 = w := SM.fst_of_mem_root_cons_rest (by
      rcases hd with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h)
    rcases hm with h | h
    · exact .inl (hw.trans ((SM.markOne_mem_tree_items EK vcp w).mp h))
    · exact .inr (hw.trans ((SM.markTwo_mem_tree_items EK vcp hG w).mp h))
  · intro h
    refine ⟨⟨SM.root d.1, SM.rest d.1, SM.tree EK vcp d.1⟩,
      List.mem_map.mpr ⟨d.1, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, ?_, ?_⟩
    · rcases List.mem_cons.mp (SM.mem_root_cons_rest d) with h' | h'
      · exact .inl h'
      · exact .inr h'
    · rcases h with h | h
      · exact .inl ((SM.markOne_mem_tree_items EK vcp d.1).mpr h)
      · exact .inr ((SM.markTwo_mem_tree_items EK vcp hG d.1).mpr h)

end SeedMap

namespace SeedData

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (D : SeedData V A)

/-- The seed map is the plane rotation of the data, relabelled. -/
def sdartIso : D.seedMap.S.Isomorphism (⟨D.rot, D.pair⟩ : PermutationSystem A) :=
  ⟨D.sdart, D.sdart_left, D.sdart_right⟩

/-- The left map of the seed map is the rotation transported to its darts. -/
theorem seedMap_left_eq : D.seedMap.S.left = D.sdart.symm.permCongr D.rot := by
  refine Equiv.ext fun d => ?_
  rw [Equiv.permCongr_apply, Equiv.symm_symm]
  apply D.sdart.injective
  rw [D.sdart_left, Equiv.apply_symm_apply]

/-- The left map of the seed map keeps the vertex of a dart. -/
theorem seedMap_left_fst (x : D.seedMap.D) : (D.seedMap.S.left x).1 = x.1 := by
  obtain ⟨v, i⟩ := x
  rfl

/-- The rotation cycles of the seed map are its vertices. -/
theorem seedMap_sameCycle (d e : D.seedMap.D) : D.seedMap.S.left.SameCycle d e ↔ d.1 = e.1 := by
  rw [seedMap_left_eq, sameCycle_permCongr, Equiv.symm_symm, D.sameCycle, D.host_sdart, D.host_sdart]

/-- **The selector data of the seed state** (for Theorem 42.1). -/
theorem selData (hplane : (⟨D.rot, D.pair⟩ : PermutationSystem A).planarEulerMeasure = 0)
    (hconn : ∀ x y, (⟨D.rot, D.pair⟩ : PermutationSystem A).Connected x y) {Kt : OpenKit} (EK : EntKit Kt)
    (vcp : V → VCoupon) :
    OpenSelectorData (D.seedMap.state EK vcp).S (D.seedMap.state EK vcp).C (D.seedMap.state EK vcp).OuterP
      (D.seedMap.state EK vcp).markedP := by
  have hG := D.good
  have hout := hG.records.outerCycle D.seedMap.outer (List.mem_singleton_self _)
  have hmark := fun d => D.seedMap.markedP_state EK vcp hG d
  have houter := fun d => D.seedMap.outerP_state EK vcp d
  refine ⟨fun d => ?_, fun d hd => ?_, fun d => ?_, fun d e hd he _ => ?_, fun d => ?_, fun d hd => ?_,
    fun a b c ha hb hc => ?_, ?_⟩
  · rw [houter, houter]
    change facePerm D.seedMap.S d ∈ D.seedMap.outer ↔ d ∈ D.seedMap.outer
    constructor
    · intro h
      have := hout.1.inv_apply_mem h
      rwa [show (facePerm D.seedMap.S)⁻¹ (facePerm D.seedMap.S d) = d from
        (facePerm D.seedMap.S).symm_apply_apply d] at this
    · exact fun h => hout.1.apply_mem h
  · rw [houter] at hd
    exact hout.2 d hd
  · obtain ⟨w, hw⟩ : ∃ w, w ∈ D.seedMap.outer := ⟨_, List.getElem_mem (hout.1.length_pos)⟩
    exact ⟨w, (D.sdartIso.connected_iff d w).mpr (hconn _ _), (houter w).mpr hw⟩
  · rw [houter] at hd he
    exact hout.1.sameCycle_of_mem hd he
  · rw [hmark, hmark]
    change (D.seedMap.S.left d).1 = _ ∨ (D.seedMap.S.left d).1 = _ ↔ _
    rw [seedMap_left_fst]
  · have hport : ∀ p, (p = D.seedMap.port₁ ∨ p = D.seedMap.port₂) →
        ∃ w ∈ D.seedMap.outer, D.seedMap.right w = D.seedMap.topCorner p := by
      rintro p (rfl | rfl)
      · exact (SeedMap.mem_readCorners_iff _ _ _).mp hG.top₁
      · exact (SeedMap.mem_readCorners_iff _ _ _).mp hG.top₂
    obtain ⟨w, hw, hwt⟩ := hport d.1 ((hmark d).mp hd)
    refine ⟨facePerm D.seedMap.S w, (D.seedMap_sameCycle _ _).mpr ?_, (houter _).mpr (hout.1.apply_mem hw)⟩
    change d.1 = (D.seedMap.S.left (D.seedMap.right w)).1
    rw [hwt, seedMap_left_fst]
    rfl
  · rcases (hmark a).mp ha with h₁ | h₁ <;> rcases (hmark b).mp hb with h₂ | h₂ <;>
      rcases (hmark c).mp hc with h₃ | h₃
    all_goals first
      | exact .inl ((D.seedMap_sameCycle _ _).mpr (h₁.trans h₂.symm))
      | exact .inr (.inl ((D.seedMap_sameCycle _ _).mpr (h₁.trans h₃.symm)))
      | exact .inr (.inr ((D.seedMap_sameCycle _ _).mpr (h₂.trans h₃.symm)))
  · exact D.sdartIso.planarEulerMeasure_eq.trans hplane

end SeedData

end SymPlGH.Decision.Even.Open
