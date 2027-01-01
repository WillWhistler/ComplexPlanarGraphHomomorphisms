module

public import SymPlGH.Decision.Even.Open.SeedBuild

/-!
# The seed map of the data of a seed map and its records

The seed map (`SeedData.seedMap`) has the half-degrees of the data, its shores and ports, the pairing and the colouring
read through the numbering of the darts (`SeedData.sdart`), and the faces listed once each from a dart of `L`
(`SeedData.faceList`): the black faces, the white faces other than the face through the ports, and that face as the
outer face. Its records are those of a state (`SeedData.records`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

/-- The darts of a vertex of a seed map, from its root. -/
theorem SeedMap.root_cons_rest {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) (v : V) :
    SM.root v :: SM.rest v = (List.finRange (2 * SM.half v)).map fun i => (⟨v, i⟩ : SeedDart SM.half) := by
  have hn : 0 < 2 * SM.half v := by have := SM.half_pos v; omega
  unfold SeedMap.root SeedMap.rest
  rw [show List.finRange (2 * SM.half v) = (List.finRange (2 * SM.half v)).head
    (by simp; omega) :: (List.finRange (2 * SM.half v)).tail from (List.cons_head_tail _).symm]
  simp only [List.map_cons, List.tail_cons]
  congr 2
  apply Fin.ext
  simp [List.head_eq_getElem]

/-- **The darts of a vertex of a seed map, from its root, are a listed cycle of the inverse rotation.** -/
theorem SeedMap.isCycleList_vert {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) (v : V) :
    IsCycleList (seedLeft SM.half)⁻¹ (SM.root v :: SM.rest v) := by
  have hn : 0 < 2 * SM.half v := by have := SM.half_pos v; omega
  rw [SM.root_cons_rest v]
  refine ⟨by simp; omega, (List.nodup_finRange _).map fun i j h => by simpa using h, fun i hi => ?_⟩
  simp only [List.getElem_map, List.getElem_finRange]
  have hs : ∀ j : Fin (2 * SM.half v), (seedLeft SM.half)⁻¹ ⟨v, j⟩ = ⟨v, finRotate _ j⟩ := by
    intro j
    change (Equiv.sigmaCongrRight fun v => (finRotate (2 * SM.half v)).symm).symm _ = _
    rw [Equiv.sigmaCongrRight_symm]
    simp
  rw [hs]
  congr 1
  apply Fin.ext
  rw [finRotate_val]
  simp

/-- Every seed dart lies in the dart list of its vertex. -/
theorem SeedMap.mem_root_cons_rest {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) (d : SeedDart SM.half) :
    d ∈ SM.root d.1 :: SM.rest d.1 := by
  rw [SM.root_cons_rest]
  exact List.mem_map.mpr ⟨d.2, List.mem_finRange _, rfl⟩

/-- Every member of the dart list of a vertex is hosted at it. -/
theorem SeedMap.fst_of_mem_root_cons_rest {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {v : V}
    {d : SeedDart SM.half} (h : d ∈ SM.root v :: SM.rest v) : d.1 = v := by
  rw [SM.root_cons_rest] at h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
  rfl

namespace SeedData

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (D : SeedData V A)

/-- The face permutation of the darts. -/
def face : Equiv.Perm A := D.rot * D.pair

/-- The face permutation is rotation after pairing. -/
theorem face_apply (x : A) : D.face x = D.rot (D.pair x) := rfl

/-- The face permutation keeps the colour of a dart. -/
theorem col_face_pow (n : ℕ) (x : A) : D.col ((D.face ^ n) x) = D.col x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, face_apply, D.col_face, ih]

/-- Darts in the same face have the same colour. -/
theorem col_of_sameCycle {x y : A} (h : D.face.SameCycle x y) : D.col y = D.col x := by
  obtain ⟨n, -, hn⟩ := h.exists_pow_eq'
  rw [← hn, D.col_face_pow]

/-- A dart of `L` on the face of a dart. -/
def start (x : A) : A := if D.shore (D.host x) = false then x else D.face x

/-- Every dart lies in the same face as its start dart. -/
theorem start_sameCycle (x : A) : D.face.SameCycle x (D.start x) := by
  unfold start
  split_ifs
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact ⟨1, by simp⟩

/-- The start of every dart is on the left shore. -/
theorem shore_start (x : A) : D.shore (D.host (D.start x)) = false := by
  unfold start
  split_ifs with h
  · exact h
  · rw [face_apply, D.host_rot, D.shore_pair]
    simpa using h

/-- The least dart of the face through the ports. -/
def outerMin : A := (exists_cycleMin D.face D.x₀).choose

/-- The outer start dart is the minimum of its face. -/
theorem outerMin_min : IsCycleMin D.face D.outerMin := (exists_cycleMin D.face D.x₀).choose_spec.1

/-- The least outer dart lies on the face cycle of `x₀`. -/
theorem outerMin_sameCycle : D.face.SameCycle D.outerMin D.x₀ := (exists_cycleMin D.face D.x₀).choose_spec.2

/-- The outer face is white. -/
theorem col_outerMin : D.col D.outerMin = false := by
  rw [← D.col₀, D.col_of_sameCycle D.outerMin_sameCycle]

/-- The least darts of the black faces. -/
def blackMins : List A := (cycleMins D.face).filter fun x => D.col x = true

/-- The least darts of the white faces other than the face through the ports. -/
def whiteMins : List A := (cycleMins D.face).filter fun x => D.col x = false ∧ x ≠ D.outerMin

/-- The pairing at the seed darts. -/
def right' : Equiv.Perm (SeedDart D.half) := D.dartEquiv.symm.permCongr D.pair

/-- The dart equivalence turns the seed right move into pairing. -/
theorem dartEquiv_right' (d : SeedDart D.half) : D.dartEquiv (D.right' d) = D.pair (D.dartEquiv d) := by
  rw [right', Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- A listed face at the seed darts. -/
def faceList' (x : A) : List (SeedDart D.half) := (orbitList D.face (D.start x)).map D.dartEquiv.symm

/-- **The seed map of the data.** -/
def seedMap : SeedMap V where
  half := D.half
  half_pos := D.half_pos
  shore := D.shore
  right := D.right'
  colour d := D.col (D.dartEquiv d)
  right_invol d := by
    apply D.dartEquiv.injective
    rw [D.dartEquiv_right', D.dartEquiv_right', D.pair_invol]
  shore_right d := by
    rw [← D.host_dartEquiv, ← D.host_dartEquiv d, D.dartEquiv_right', D.shore_pair]
  colour_face d := by
    change D.col (D.dartEquiv (seedLeft D.half (D.right' d))) = _
    rw [D.dartEquiv_seedLeft, D.dartEquiv_right', D.col_face]
  colour_right d := by
    rw [D.dartEquiv_right', D.col_pair]
  blacks := D.blackMins.map D.faceList'
  whites := D.whiteMins.map D.faceList'
  outer := D.faceList' D.outerMin
  port₁ := D.port₁
  port₂ := D.port₂

/-- **The numbering of the darts of the seed map.** -/
def sdart : D.seedMap.D ≃ A := D.dartEquiv

/-- The seed dart of the left neighbour is the rotated dart. -/
theorem sdart_left (d : D.seedMap.D) : D.sdart (D.seedMap.S.left d) = D.rot (D.sdart d) := D.dartEquiv_seedLeft d
/-- The inverse left map of the seed map is the inverse rotation on darts. -/
theorem sdart_left_inv (d : D.seedMap.D) : D.sdart (D.seedMap.S.left⁻¹ d) = D.rot⁻¹ (D.sdart d) :=
  D.dartEquiv_seedLeft_inv d


/-- The seed dart of the right neighbour is the paired dart. -/
theorem sdart_right (d : D.seedMap.D) : D.sdart (D.seedMap.S.right d) = D.pair (D.sdart d) := D.dartEquiv_right' d

/-- The seed dart of a dart is hosted at its vertex. -/
theorem host_sdart (d : D.seedMap.D) : D.host (D.sdart d) = d.1 := D.host_dartEquiv d

/-- The face colour of a dart of the seed map is the colour of its dart. -/
theorem colour_sdart (d : D.seedMap.D) : D.seedMap.C.faceColour d = D.col (D.sdart d) := rfl

/-- The seed map keeps the shores of vertices. -/
theorem shore_seedMap (v : V) : D.seedMap.shore v = D.shore v := rfl

/-- The root of a vertex of the seed map is the root dart. -/
theorem sdart_root (v : V) : D.sdart (D.seedMap.root v) = D.root v := D.dartEquiv_root v

/-- The face permutation of the seed map is the face permutation on darts. -/
theorem sdart_facePerm (d : D.seedMap.D) : D.sdart (facePerm D.seedMap.S d) = D.face (D.sdart d) := by
  rw [facePerm, Equiv.Perm.mul_apply, sdart_left, sdart_right]
  rfl

/-- **A listed face of the seed map**, from its dart of `L`. -/
def faceList (x : A) : List D.seedMap.D := (orbitList D.face (D.start x)).map D.sdart.symm

/-- The black faces of the seed map are the face lists of the black minima. -/
theorem seedMap_blacks : D.seedMap.blacks = D.blackMins.map D.faceList := rfl

/-- The white faces of the seed map are the face lists of the white minima. -/
theorem seedMap_whites : D.seedMap.whites = D.whiteMins.map D.faceList := rfl

/-- The outer face of the seed map is the face list of the least outer dart. -/
theorem seedMap_outer : D.seedMap.outer = D.faceList D.outerMin := rfl

/-- Every face list is a cycle of the face permutation. -/
theorem isCycleList_faceList (x : A) : IsCycleList (facePerm D.seedMap.S) (D.faceList x) :=
  (isCycleList_orbitList D.face (D.start x)).map _ D.sdart.symm.injective fun a => by
    apply D.sdart.injective
    rw [D.sdart_facePerm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A dart lies in the face list of `x` exactly when its seed dart is on the face cycle of `x`. -/
theorem mem_faceList (x : A) (d : D.seedMap.D) : d ∈ D.faceList x ↔ D.face.SameCycle x (D.sdart d) := by
  unfold faceList
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Equiv.apply_symm_apply]
    exact (D.start_sameCycle x).trans ((mem_orbitList _ _ _).mp hz)
  · intro h
    exact ⟨D.sdart d, (mem_orbitList _ _ _).mpr ((D.start_sameCycle x).symm.trans h), Equiv.symm_apply_apply _ _⟩

/-- Every dart of a face list has the colour of the face. -/
theorem colour_faceList {x : A} {d : D.seedMap.D} (hd : d ∈ D.faceList x) :
    D.seedMap.C.faceColour d = D.col x := by
  rw [colour_sdart, D.col_of_sameCycle ((D.mem_faceList x d).mp hd)]

/-- The least darts of all faces, black, white and outer. -/
def allMins : List A := D.blackMins ++ D.whiteMins ++ [D.outerMin]

/-- The face minima are distinct. -/
theorem allMins_nodup : D.allMins.Nodup := by
  unfold allMins blackMins whiteMins
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨(cycleMins_nodup _).filter _, (cycleMins_nodup _).filter _,
    fun a ha b hb hab => ?_⟩, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
  · rw [List.mem_filter] at ha hb
    subst hab
    have h₁ := ha.2
    have h₂ := hb.2
    simp only [decide_eq_true_eq] at h₁ h₂
    rw [h₂.1] at h₁
    exact Bool.false_ne_true h₁
  · rw [List.mem_singleton] at hb
    subst hab hb
    rcases List.mem_append.mp ha with h | h
    · rw [List.mem_filter] at h
      have := h.2
      simp only [decide_eq_true_eq, D.col_outerMin] at this
      exact Bool.false_ne_true this
    · rw [List.mem_filter] at h
      have := h.2
      simp only [decide_eq_true_eq, ne_eq, not_true_eq_false, and_false] at this

/-- Every listed face minimum is the minimum of its face. -/
theorem allMins_min (x : A) (hx : x ∈ D.allMins) : IsCycleMin D.face x := by
  unfold allMins blackMins whiteMins at hx
  rcases List.mem_append.mp hx with h | h
  · rcases List.mem_append.mp h with h | h
    · exact (mem_cycleMins _ _).mp (List.mem_filter.mp h).1
    · exact (mem_cycleMins _ _).mp (List.mem_filter.mp h).1
  · rw [List.mem_singleton.mp h]
    exact D.outerMin_min

/-- Every face minimum is listed. -/
theorem mem_allMins (x : A) (hx : IsCycleMin D.face x) : x ∈ D.allMins := by
  unfold allMins blackMins whiteMins
  have hm := (mem_cycleMins D.face x).mpr hx
  by_cases hc : D.col x = true
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hm, by simpa using hc⟩))
  · by_cases ho : x = D.outerMin
    · exact List.mem_append_right _ (List.mem_singleton.mpr ho)
    · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hm, ?_⟩))
      simp only [decide_eq_true_eq]
      exact ⟨by simpa using hc, ho⟩

/-- The black, white and outer faces of the seed map are the face lists of all minima. -/
theorem faces_eq : D.seedMap.blacks ++ D.seedMap.whites ++ [D.seedMap.outer] = D.allMins.map D.faceList := by
  rw [seedMap_blacks, seedMap_whites, seedMap_outer, allMins, List.map_append, List.map_append, List.map_singleton]

/-- The darts of all face lists are the darts of the cycle lists. -/
theorem faces_flatten : (D.allMins.map D.faceList).flatten =
    (cycleLists D.face D.start D.allMins).flatten.map D.sdart.symm := by
  rw [List.map_flatten]
  unfold cycleLists
  rw [List.map_map]
  rfl

/-- **The records of the seed map are those of a state.** -/
theorem records : RecInv D.seedMap.S D.seedMap.C
    ((Finset.univ.toList : List V).map fun v => (D.seedMap.root v, D.seedMap.rest v)) D.seedMap.blacks
    D.seedMap.whites [D.seedMap.outer] where
  vertCycle v hv := by
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    exact D.seedMap.isCycleList_vert w
  rootBlack v hv := by
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    rw [colour_sdart, sdart_left, sdart_root]
    exact D.col_root w
  blackCycle L hL := by
    rw [seedMap_blacks] at hL
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hL
    refine ⟨D.isCycleList_faceList x, fun d hd => ?_⟩
    rw [D.colour_faceList hd]
    have := (List.mem_filter.mp hx).2
    simpa using this
  whiteCycle L hL := by
    rw [seedMap_whites] at hL
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hL
    refine ⟨D.isCycleList_faceList x, fun d hd => ?_⟩
    rw [D.colour_faceList hd]
    have := (List.mem_filter.mp hx).2
    simp only [decide_eq_true_eq] at this
    exact this.1
  outerCycle L hL := by
    rw [List.mem_singleton.mp hL, seedMap_outer]
    refine ⟨D.isCycleList_faceList D.outerMin, fun d hd => ?_⟩
    rw [D.colour_faceList hd, D.col_outerMin]
  vertNodup := by
    rw [List.flatMap_map]
    refine List.nodup_flatMap.mpr ⟨fun v _ => (D.seedMap.isCycleList_vert v).nodup,
      (Finset.nodup_toList _).pairwise_of_forall_ne fun v _ w _ hvw d hd₁ hd₂ => hvw ?_⟩
    exact (D.seedMap.fst_of_mem_root_cons_rest hd₁).symm.trans (D.seedMap.fst_of_mem_root_cons_rest hd₂)
  vertCover d := by
    rw [List.flatMap_map]
    exact List.mem_flatMap.mpr ⟨d.1, Finset.mem_toList.mpr (Finset.mem_univ _), D.seedMap.mem_root_cons_rest d⟩
  faceNodup := by
    rw [D.faces_eq, D.faces_flatten]
    exact (cycleLists_nodup D.face D.start D.start_sameCycle D.allMins_nodup D.allMins_min).map
      D.sdart.symm.injective
  face_cover d := by
    rw [D.faces_eq]
    obtain ⟨m, hm, hmd⟩ := exists_cycleMin D.face (D.sdart d)
    exact List.mem_flatten.mpr ⟨D.faceList m, List.mem_map_of_mem (D.mem_allMins m hm),
      (D.mem_faceList m d).mpr hmd⟩

end SeedData

end SymPlGH.Decision.Even.Open
