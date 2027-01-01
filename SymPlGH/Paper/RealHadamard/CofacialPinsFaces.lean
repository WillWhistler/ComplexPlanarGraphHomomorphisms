module

public import SymPlGH.Paper.RealHadamard.CofacialPinsDegree

/-!
# Degree two with pins on several faces, in each sector

Assign every pin to one of finitely many specified faces. Group the pins by
their face, their shore and their prescribed label, and record for each group the
total of the neighbour sums over its pins (Section 49). Fixing these totals cuts the solution space
into sectors. In a sector,
every direction has zero total at every group, so the merged equation holds at
each merged vertex, and the parity lemma with exceptions merged inside faces
makes all third differences of the quartic phase vanish.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype ι] [DecidableEq ι]

/-- The total of the neighbour sums of `ℓ` over the pins assigned to the face
`key.1`, on the shore `key.2.1`, with prescribed label `key.2.2`. -/
def groupTotal (G : MultiGraph V E) (P : Finset V) (f : V → ι) (shore : V → Bool)
    (κx : V → ZMod 2 × ZMod 2) (key : ι × Bool × (ZMod 2 × ZMod 2))
    (ℓ : V → ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  ∑ p ∈ P.filter (fun p => f p = key.1 ∧ shore p = key.2.1 ∧ κx p = key.2.2),
    neighbourSum G ℓ p

omit [Fintype V] [Fintype ι] in
/-- Zero totals on all groups give zero totals on every union of groups of one
face. -/
theorem sum_neighbourSum_eq_zero_of_groupTotal {G : MultiGraph V E} {P : Finset V} {f : V → ι}
    {shore : V → Bool} {κx : V → ZMod 2 × ZMod 2} {ℓ : V → ZMod 2 × ZMod 2}
    (h : ∀ key, groupTotal G P f shore κx key ℓ = 0) (R : Bool × (ZMod 2 × ZMod 2) → Prop)
    [DecidablePred R] (j : ι) :
    ∑ p ∈ P.filter (fun p => f p = j ∧ R (shore p, κx p)), neighbourSum G ℓ p = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => (shore p, κx p))
    (t := Finset.univ.filter R) (fun p hp => by
      simp only [Finset.mem_filter] at hp
      simpa using hp.2.2)]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hset : (P.filter (fun p => f p = j ∧ R (shore p, κx p))).filter
      (fun p => (shore p, κx p) = k) =
      P.filter (fun p => f p = (j, k).1 ∧ shore p = (j, k).2.1 ∧ κx p = (j, k).2.2) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, hf, -⟩, hk'⟩
      exact ⟨hp, hf, congrArg Prod.fst hk', congrArg Prod.snd hk'⟩
    · rintro ⟨hp, hf, h1, h2⟩
      have hk' : (shore p, κx p) = k := Prod.ext h1 h2
      exact ⟨⟨hp, hf, hk' ▸ (Finset.mem_filter.mp hk).2⟩, hk'⟩
  rw [hset]
  exact h (j, k)

omit [Fintype V] in
theorem sum_neighbourSum_shoreLabel_left {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) (X Y Z U : V → ZMod 2 × ZMod 2) (T : Finset V)
    (hT : ∀ v ∈ T, side v = false) (hZ : ∑ v ∈ T, neighbourSum G Z v = 0)
    (hU : ∑ v ∈ T, neighbourSum G U v = 0) :
    ∑ v ∈ T, neighbourSum G (shoreLabel side X Y Z U) v = 0 := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum, Prod.fst_zero, Finset.sum_congr rfl fun v hv => by
      rw [neighbourSum_shoreLabel_fst hside, ite_eq_left (hT v hv)], ← Prod.fst_sum, hZ]
    rfl
  · rw [Prod.snd_sum, Prod.snd_zero, Finset.sum_congr rfl fun v hv => by
      rw [neighbourSum_shoreLabel_snd hside, ite_eq_left (hT v hv)], ← Prod.snd_sum, hU]
    rfl

omit [Fintype V] in
theorem sum_neighbourSum_shoreLabel_right {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) (X Y Z U : V → ZMod 2 × ZMod 2) (T : Finset V)
    (hT : ∀ v ∈ T, side v = true) (hX : ∑ v ∈ T, neighbourSum G X v = 0)
    (hY : ∑ v ∈ T, neighbourSum G Y v = 0) :
    ∑ v ∈ T, neighbourSum G (shoreLabel side X Y Z U) v = 0 := by
  have hT' : ∀ v ∈ T, ¬ side v = false := fun v hv => by rw [hT v hv]; decide
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum, Prod.fst_zero, Finset.sum_congr rfl fun v hv => by
      rw [neighbourSum_shoreLabel_fst hside, ite_eq_right (hT' v hv)], ← Prod.fst_sum, hX]
    rfl
  · rw [Prod.snd_sum, Prod.snd_zero, Finset.sum_congr rfl fun v hv => by
      rw [neighbourSum_shoreLabel_snd hside, ite_eq_right (hT' v hv)], ← Prod.snd_sum, hY]
    rfl

/-- The edge form vanishes when the parity lemma with exceptions merged inside
faces applies to its labelling. -/
theorem edgeForm_eq_zero_faces {G : MultiGraph V E} {P : Finset V}
    (f : V → ι) (hplane : (faceApexGraph G P f).IsPlane) {side : V → Bool}
    (hside : G.ProperSide side) {X Y Z U : V → ZMod 2 × ZMod 2}
    (hX : ∀ v ∉ P, neighbourSum G X v = 0) (hY : ∀ v ∉ P, neighbourSum G Y v = 0)
    (hZ : ∀ v ∉ P, neighbourSum G Z v = 0) (hU : ∀ v ∉ P, neighbourSum G U v = 0)
    (s₀ : Bool) {t : ZMod 2 × ZMod 2} (T : Finset V) (hTP : T ⊆ P)
    (hT : ∀ v ∈ T, side v = s₀ ∧ shoreLabel side X Y Z U v = t)
    (hrest : ∀ v ∈ P, v ∉ T → shoreLabel side X Y Z U v = 0)
    (hsum : ∀ j, ∑ v ∈ T.filter (fun v => f v = j),
      neighbourSum G (shoreLabel side X Y Z U) v = 0) :
    edgeForm G side X Y Z U = 0 := by
  rw [edgeForm_eq_quarticPhase hside, quarticPhase_eq_labelEdgeCount hside,
    ZMod.natCast_eq_zero_iff_even]
  refine even_labelEdgeCount_of_faceMerge f hTP hplane hside _ (fun _ => s₀) (fun _ => t)
    hT (fun v hv hl => ?_) hsum (by decide) (by decide)
  by_cases hvP : v ∈ P
  · exact absurd (hrest v hvP hv) hl
  · exact neighbourSum_shoreLabel_eq_zero hside hX hY hZ hU v hvP

omit [Fintype V] [DecidableEq V] [Fintype ι] in
theorem filter_filter_face (P : Finset V) (f : V → ι) (q : V → Prop) [DecidablePred q] (j : ι) :
    (P.filter q).filter (fun v => f v = j) = P.filter (fun v => f v = j ∧ q v) := by
  ext v
  simp only [Finset.mem_filter]
  tauto

/-- **Degree two with pins on several faces, in a sector.** Let the pins `P` of a
plane bipartite multigraph lie on the faces `f`. Let `s` satisfy the neighbour
equation at every free vertex, and let `d₀, d₁, d₂` satisfy it too, vanish at the
pins and have zero total at every group of pins of one face, shore and label of
`s`. Then the third difference of the quartic phase at `s` in the directions
`d₀, d₁, d₂` vanishes. -/
theorem cubeSum_quarticPhase_eq_zero_faces {G : MultiGraph V E}
    {P : Finset V} (f : V → ι) (hplane : (faceApexGraph G P f).IsPlane) {side : V → Bool}
    (hside : G.ProperSide side) (s : V → ZMod 2 × ZMod 2)
    (hs : ∀ v ∉ P, neighbourSum G s v = 0) (d : Fin 3 → V → ZMod 2 × ZMod 2)
    (hd : ∀ j, ∀ v ∉ P, neighbourSum G (d j) v = 0) (hd₀ : ∀ j, ∀ v ∈ P, d j v = 0)
    (hgroup : ∀ j key, groupTotal G P f side s key (d j) = 0) :
    ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2,
      quarticPhase G (s + a • d 0 + b • d 1 + c • d 2) = 0 := by
  refine cubeSum_quarticPhase_eq_zero_of_covers hside s d fun p q r u hcov => ?_
  have hfree := neighbourSum_cubeCorner (G := G) hs hd
  have hsl := shoreLabel_cubeCorner side (s := s) hd₀ p q r u
  set w : Fin 4 → V → ZMod 2 × ZMod 2 := ![s, d 0, d 1, d 2] with hw
  have hgroupw : ∀ i, i ≠ 0 → ∀ key, groupTotal G P f side s key (w i) = 0 := by
    intro i hi key
    fin_cases i
    · exact absurd rfl hi
    · exact hgroup 0 key
    · exact hgroup 1 key
    · exact hgroup 2 key
  have hunion : ∀ i, i ≠ 0 → ∀ (b : Bool) (g : ZMod 2 × ZMod 2 → ZMod 2) (j : ι),
      ∑ v ∈ (P.filter fun v => side v = b ∧ g (s v) = 1).filter (fun v => f v = j),
        neighbourSum G (w i) v = 0 := by
    intro i hi b g j
    have h := sum_neighbourSum_eq_zero_of_groupTotal (hgroupw i hi)
      (fun k : Bool × (ZMod 2 × ZMod 2) => k.1 = b ∧ g k.2 = 1) j
    rw [filter_filter_face]
    exact h
  have hone : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
  rcases covers_cases p q r u hcov with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · refine edgeForm_eq_zero_faces f hplane hside (hfree p) (hfree q) (hfree r) (hfree u)
      false (t := (1, 0)) ∅ (Finset.empty_subset _) (by simp) (fun v hv _ => ?_)
      (fun j => by simp)
    rw [hsl v hv]
    simp only [h1, h2, h3, h4, ite_false]
    split_ifs <;> rfl
  · -- the base point in the first left slot
    refine edgeForm_eq_zero_faces f hplane hside (hfree p) (hfree q) (hfree r) (hfree u)
      false (t := (1, 0)) (P.filter fun v => side v = false ∧ (s v).1 = 1)
      (Finset.filter_subset _ _) (fun v hv => ?_) (fun v hv hvT => ?_) (fun j => ?_)
    · obtain ⟨hvP, hsd, h1v⟩ := Finset.mem_filter.mp hv
      rw [hsl v hvP]
      simp only [h1, h2, h3, h4, ite_true, ite_false]
      rw [ite_eq_left hsd, h1v]
      exact ⟨hsd, rfl⟩
    · rw [hsl v hv]
      simp only [h1, h2, h3, h4, ite_true, ite_false]
      by_cases hsd : side v = false
      · rw [ite_eq_left hsd, hone _ fun h => hvT (Finset.mem_filter.mpr ⟨hv, hsd, h⟩)]
        rfl
      · rw [ite_eq_right hsd]
        rfl
    · exact sum_neighbourSum_shoreLabel_left hside _ _ _ _ _
        (fun v hv => (Finset.mem_filter.mp (Finset.mem_of_mem_filter v hv)).2.1)
        (hunion r h3 false Prod.fst j) (hunion u h4 false Prod.fst j)
  · -- the base point in the second left slot
    refine edgeForm_eq_zero_faces f hplane hside (hfree p) (hfree q) (hfree r) (hfree u)
      false (t := (0, 1)) (P.filter fun v => side v = false ∧ (s v).2 = 1)
      (Finset.filter_subset _ _) (fun v hv => ?_) (fun v hv hvT => ?_) (fun j => ?_)
    · obtain ⟨hvP, hsd, h1v⟩ := Finset.mem_filter.mp hv
      rw [hsl v hvP]
      simp only [h1, h2, h3, h4, ite_true, ite_false]
      rw [ite_eq_left hsd, h1v]
      exact ⟨hsd, rfl⟩
    · rw [hsl v hv]
      simp only [h1, h2, h3, h4, ite_true, ite_false]
      by_cases hsd : side v = false
      · rw [ite_eq_left hsd, hone _ fun h => hvT (Finset.mem_filter.mpr ⟨hv, hsd, h⟩)]
        rfl
      · rw [ite_eq_right hsd]
        rfl
    · exact sum_neighbourSum_shoreLabel_left hside _ _ _ _ _
        (fun v hv => (Finset.mem_filter.mp (Finset.mem_of_mem_filter v hv)).2.1)
        (hunion r h3 false Prod.snd j) (hunion u h4 false Prod.snd j)
  · -- the base point in the first right slot
    refine edgeForm_eq_zero_faces f hplane hside (hfree p) (hfree q) (hfree r) (hfree u)
      true (t := (1, 0)) (P.filter fun v => side v = true ∧ (s v).1 = 1)
      (Finset.filter_subset _ _) (fun v hv => ?_) (fun v hv hvT => ?_) (fun j => ?_)
    · obtain ⟨hvP, hsd, h1v⟩ := Finset.mem_filter.mp hv
      have hsd' : ¬ side v = false := by rw [hsd]; decide
      rw [hsl v hvP]
      simp only [h1, h2, h3, h4, ite_true, ite_false]
      rw [ite_eq_right hsd', h1v]
      exact ⟨hsd, rfl⟩
    · rw [hsl v hv]
      simp only [h1, h2, h3, h4, ite_true, ite_false]
      by_cases hsd : side v = false
      · rw [ite_eq_left hsd]
        rfl
      · have hsd' : side v = true := by simpa using hsd
        rw [ite_eq_right hsd, hone _ fun h => hvT (Finset.mem_filter.mpr ⟨hv, hsd', h⟩)]
        rfl
    · exact sum_neighbourSum_shoreLabel_right hside _ _ _ _ _
        (fun v hv => (Finset.mem_filter.mp (Finset.mem_of_mem_filter v hv)).2.1)
        (hunion p h1 true Prod.fst j) (hunion q h2 true Prod.fst j)
  · -- the base point in the second right slot
    refine edgeForm_eq_zero_faces f hplane hside (hfree p) (hfree q) (hfree r) (hfree u)
      true (t := (0, 1)) (P.filter fun v => side v = true ∧ (s v).2 = 1)
      (Finset.filter_subset _ _) (fun v hv => ?_) (fun v hv hvT => ?_) (fun j => ?_)
    · obtain ⟨hvP, hsd, h1v⟩ := Finset.mem_filter.mp hv
      have hsd' : ¬ side v = false := by rw [hsd]; decide
      rw [hsl v hvP]
      simp only [h1, h2, h3, h4, ite_true, ite_false]
      rw [ite_eq_right hsd', h1v]
      exact ⟨hsd, rfl⟩
    · rw [hsl v hv]
      simp only [h1, h2, h3, h4, ite_true, ite_false]
      by_cases hsd : side v = false
      · rw [ite_eq_left hsd]
        rfl
      · have hsd' : side v = true := by simpa using hsd
        rw [ite_eq_right hsd, hone _ fun h => hvT (Finset.mem_filter.mpr ⟨hv, hsd', h⟩)]
        rfl
    · exact sum_neighbourSum_shoreLabel_right hside _ _ _ _ _
        (fun v hv => (Finset.mem_filter.mp (Finset.mem_of_mem_filter v hv)).2.1)
        (hunion p h1 true Prod.snd j) (hunion q h2 true Prod.snd j)

end SymPlGH.Paper.RealHadamard
