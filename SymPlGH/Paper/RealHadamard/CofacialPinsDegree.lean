module

public import SymPlGH.Paper.RealHadamard.CofacialPinsMerge

/-!
# The quartic phase has degree two on the solution space

Labels `ℓ : V → 𝔽₂²` stand for the `x` bits on the left shore and the `y` bits
on the right shore. The only phase of degree above two is
`∑_{uv ∈ E} Q(x_u) Q(y_v)` with `Q(x) = x₁x₂` (Section 49).
On the affine space cut out by prescribed labels at the pins and the neighbour
equation at every free vertex, it has degree at most two when the pins lie on one
face: all its third differences vanish. Expanding a third difference gives terms
`∑_{uv ∈ E} a_u a'_u b_v c_v`, each the number of edges between the
classes `11` of a labelling to which the parity lemma with cofacial exceptions
applies.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement

variable {V E : Type}

/-- The quadratic form `Q(x) = x₁ x₂` on `𝔽₂²`. -/
def quadQ (a : ZMod 2 × ZMod 2) : ZMod 2 := a.1 * a.2

/-- The quartic phase `∑_e Q(ℓ_{src e}) Q(ℓ_{dst e})`. -/
def quarticPhase [Fintype E] (G : MultiGraph V E) (ℓ : V → ZMod 2 × ZMod 2) : ZMod 2 :=
  ∑ e, quadQ (ℓ (G.src e)) * quadQ (ℓ (G.dst e))

/-- The labelling that reads the first bit of `X` and the second bit of `Y` on the
left shore, and the first bit of `Z` and the second bit of `U` on the right
shore. -/
def shoreLabel (side : V → Bool) (X Y Z U : V → ZMod 2 × ZMod 2) (v : V) : ZMod 2 × ZMod 2 :=
  if side v = false then ((X v).1, (Y v).2) else ((Z v).1, (U v).2)

theorem quadQ_mul_quadQ (a b : ZMod 2 × ZMod 2) :
    quadQ a * quadQ b = if a = (1, 1) ∧ b = (1, 1) then 1 else 0 := by
  revert a b; unfold quadQ; decide

/-- The quartic phase counts, modulo two, the edges between the classes `11`. -/
theorem quarticPhase_eq_labelEdgeCount [Fintype E] {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) (ℓ : V → ZMod 2 × ZMod 2) :
    quarticPhase G ℓ = (labelEdgeCount G side ℓ (1, 1) (1, 1) : ZMod 2) := by
  classical
  unfold quarticPhase labelEdgeCount
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [quadQ_mul_quadQ]
  have hs := hside e
  unfold JoinsLabels
  by_cases h1 : ℓ (G.src e) = (1, 1) <;> by_cases h2 : ℓ (G.dst e) = (1, 1)
  · have : side (G.src e) = false ∨ side (G.dst e) = false := by
      cases ha : side (G.src e) <;> cases hb : side (G.dst e) <;> simp_all
    rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left]
    rcases this with h | h
    · exact Or.inl ⟨h, h1, h2⟩
    · exact Or.inr ⟨h, h2, h1⟩
  all_goals
    rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]

section Labels

variable [Fintype E] [DecidableEq V]

theorem neighbourSum_shoreLabel_fst {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) (X Y Z U : V → ZMod 2 × ZMod 2) (v : V) :
    (neighbourSum G (shoreLabel side X Y Z U) v).1 =
      if side v = false then (neighbourSum G Z v).1 else (neighbourSum G X v).1 := by
  have h := map_neighbourSum G (shoreLabel side X Y Z U) (AddMonoidHom.fst _ _) v
  have hZ := map_neighbourSum G Z (AddMonoidHom.fst _ _) v
  have hX := map_neighbourSum G X (AddMonoidHom.fst _ _) v
  simp only [AddMonoidHom.coe_fst] at h hZ hX
  rw [h]
  split_ifs with hv
  · rw [hZ]
    refine scalarNeighbourSum_congr hside v fun w hw => ?_
    have : side w = true := by cases hw' : side w <;> simp_all
    simp [shoreLabel, this]
  · rw [hX]
    refine scalarNeighbourSum_congr hside v fun w hw => ?_
    have : side w = false := by cases hw' : side w <;> cases hv' : side v <;> simp_all
    simp [shoreLabel, this]

theorem neighbourSum_shoreLabel_snd {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) (X Y Z U : V → ZMod 2 × ZMod 2) (v : V) :
    (neighbourSum G (shoreLabel side X Y Z U) v).2 =
      if side v = false then (neighbourSum G U v).2 else (neighbourSum G Y v).2 := by
  have h := map_neighbourSum G (shoreLabel side X Y Z U) (AddMonoidHom.snd _ _) v
  have hU := map_neighbourSum G U (AddMonoidHom.snd _ _) v
  have hY := map_neighbourSum G Y (AddMonoidHom.snd _ _) v
  simp only [AddMonoidHom.coe_snd] at h hU hY
  rw [h]
  split_ifs with hv
  · rw [hU]
    refine scalarNeighbourSum_congr hside v fun w hw => ?_
    have : side w = true := by cases hw' : side w <;> simp_all
    simp [shoreLabel, this]
  · rw [hY]
    refine scalarNeighbourSum_congr hside v fun w hw => ?_
    have : side w = false := by cases hw' : side w <;> cases hv' : side v <;> simp_all
    simp [shoreLabel, this]

theorem neighbourSum_shoreLabel_eq_zero {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) {P : Finset V} {X Y Z U : V → ZMod 2 × ZMod 2}
    (hX : ∀ v ∉ P, neighbourSum G X v = 0) (hY : ∀ v ∉ P, neighbourSum G Y v = 0)
    (hZ : ∀ v ∉ P, neighbourSum G Z v = 0) (hU : ∀ v ∉ P, neighbourSum G U v = 0)
    (v : V) (hv : v ∉ P) : neighbourSum G (shoreLabel side X Y Z U) v = 0 := by
  refine Prod.ext ?_ ?_
  · rw [neighbourSum_shoreLabel_fst hside]
    split_ifs <;> simp [hX v hv, hZ v hv]
  · rw [neighbourSum_shoreLabel_snd hside]
    split_ifs <;> simp [hY v hv, hU v hv]

end Labels

/-- The coefficient of the `i`-th generator at the corner `(a, b, c)` of the cube:
the base point always, the `j`-th direction when the `j`-th coordinate is one. -/
def cubeCoeff (a b c : ZMod 2) : Fin 4 → ZMod 2 :=
  ![1, a, b, c]

/-- A choice of generators for the four slots that uses all three directions. -/
def CoversDirections (p q r u : Fin 4) : Prop :=
  ∀ j : Fin 3, p = j.succ ∨ q = j.succ ∨ r = j.succ ∨ u = j.succ

instance (p q r u : Fin 4) : Decidable (CoversDirections p q r u) := by
  unfold CoversDirections; infer_instance

/-- The cube sum of a product of slot coefficients detects the choices that use
every direction. -/
theorem sum_cubeCoeff :
    ∀ p q r u : Fin 4, ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2,
      cubeCoeff a b c p * cubeCoeff a b c q * cubeCoeff a b c r * cubeCoeff a b c u =
        if CoversDirections p q r u then 1 else 0 := by
  decide

/-- A choice using every direction uses the base point at most once. -/
theorem covers_cases :
    ∀ p q r u : Fin 4, CoversDirections p q r u →
      (p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ u ≠ 0) ∨ (p = 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ u ≠ 0) ∨
        (p ≠ 0 ∧ q = 0 ∧ r ≠ 0 ∧ u ≠ 0) ∨ (p ≠ 0 ∧ q ≠ 0 ∧ r = 0 ∧ u ≠ 0) ∨
          (p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ u = 0) := by
  decide

section Cube

variable [Fintype E]

/-- The four-linear form `∑_e X¹_l Y²_l Z¹_r U²_r` over edge occurrences, with `l`
the endpoint on the left shore and `r` the endpoint on the right shore. -/
def edgeForm (G : MultiGraph V E) (side : V → Bool) (X Y Z U : V → ZMod 2 × ZMod 2) : ZMod 2 :=
  ∑ e, if side (G.src e) = false then
      (X (G.src e)).1 * (Y (G.src e)).2 * (Z (G.dst e)).1 * (U (G.dst e)).2
    else (X (G.dst e)).1 * (Y (G.dst e)).2 * (Z (G.src e)).1 * (U (G.src e)).2

theorem edgeForm_eq_quarticPhase {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) (X Y Z U : V → ZMod 2 × ZMod 2) :
    edgeForm G side X Y Z U = quarticPhase G (shoreLabel side X Y Z U) := by
  unfold edgeForm quarticPhase
  refine Finset.sum_congr rfl fun e _ => ?_
  have hs := hside e
  by_cases h : side (G.src e) = false
  · have h' : side (G.dst e) = true := by cases hd : side (G.dst e) <;> simp_all
    simp only [h, ite_true, shoreLabel, h', quadQ]
    simp
    ring
  · have h' : side (G.src e) = true := by cases hd : side (G.src e) <;> simp_all
    have h'' : side (G.dst e) = false := by cases hd : side (G.dst e) <;> simp_all
    simp only [h, shoreLabel, h'', quadQ]
    simp
    ring

theorem shoreLabel_self (side : V → Bool) (ℓ : V → ZMod 2 × ZMod 2) :
    shoreLabel side ℓ ℓ ℓ ℓ = ℓ := by
  funext v
  unfold shoreLabel
  split_ifs <;> rfl

theorem fst_sum_smul {ι : Type} (s : Finset ι) (c : ι → ZMod 2) (w : ι → V → ZMod 2 × ZMod 2)
    (v : V) : ((∑ i ∈ s, c i • w i) v).1 = ∑ i ∈ s, c i * (w i v).1 := by
  rw [Finset.sum_apply, Prod.fst_sum]
  rfl

theorem snd_sum_smul {ι : Type} (s : Finset ι) (c : ι → ZMod 2) (w : ι → V → ZMod 2 × ZMod 2)
    (v : V) : ((∑ i ∈ s, c i • w i) v).2 = ∑ i ∈ s, c i * (w i v).2 := by
  rw [Finset.sum_apply, Prod.snd_sum]
  rfl

variable (G : MultiGraph V E) (side : V → Bool) (c : Fin 4 → ZMod 2)
  (w : Fin 4 → V → ZMod 2 × ZMod 2)

theorem edgeForm_sum₁ (Y Z U : V → ZMod 2 × ZMod 2) :
    edgeForm G side (∑ i, c i • w i) Y Z U = ∑ i, c i * edgeForm G side (w i) Y Z U := by
  unfold edgeForm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [fst_sum_smul]
  split_ifs <;> simp only [Finset.sum_mul] <;>
    exact Finset.sum_congr rfl fun i _ => by ring

theorem edgeForm_sum₂ (X Z U : V → ZMod 2 × ZMod 2) :
    edgeForm G side X (∑ i, c i • w i) Z U = ∑ i, c i * edgeForm G side X (w i) Z U := by
  unfold edgeForm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [snd_sum_smul]
  split_ifs <;> simp only [Finset.sum_mul, Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun i _ => by ring

theorem edgeForm_sum₃ (X Y U : V → ZMod 2 × ZMod 2) :
    edgeForm G side X Y (∑ i, c i • w i) U = ∑ i, c i * edgeForm G side X Y (w i) U := by
  unfold edgeForm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [fst_sum_smul]
  split_ifs <;> simp only [Finset.sum_mul, Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun i _ => by ring

theorem edgeForm_sum₄ (X Y Z : V → ZMod 2 × ZMod 2) :
    edgeForm G side X Y Z (∑ i, c i • w i) = ∑ i, c i * edgeForm G side X Y Z (w i) := by
  unfold edgeForm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [snd_sum_smul]
  split_ifs <;> simp only [Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun i _ => by ring

end Cube

theorem sum_move₃ {ι : Type} [Fintype ι] (F : ZMod 2 → ZMod 2 → ZMod 2 → ι → ZMod 2) :
    ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2, ∑ i, F a b c i =
      ∑ i, ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2, F a b c i := by
  calc _ = ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ i, ∑ c : ZMod 2, F a b c i :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a : ZMod 2, ∑ i, ∑ b : ZMod 2, ∑ c : ZMod 2, F a b c i :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The cube point `s + a d₀ + b d₁ + c d₂` as a combination of the four generators. -/
theorem cubePoint_eq (s : V → ZMod 2 × ZMod 2) (d : Fin 3 → V → ZMod 2 × ZMod 2) (a b c : ZMod 2) :
    s + a • d 0 + b • d 1 + c • d 2 = ∑ i, cubeCoeff a b c i • ![s, d 0, d 1, d 2] i := by
  simp [Fin.sum_univ_four, cubeCoeff]

section Main

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- The edge form of a labelling read off by shores vanishes when the parity lemma
with cofacial exceptions applies to it. -/
theorem edgeForm_eq_zero {G : MultiGraph V E} {P : Finset V}
    (hplane : (apexGraph G P).IsPlane) {side : V → Bool} (hside : G.ProperSide side)
    {X Y Z U : V → ZMod 2 × ZMod 2}
    (hX : ∀ v ∉ P, neighbourSum G X v = 0) (hY : ∀ v ∉ P, neighbourSum G Y v = 0)
    (hZ : ∀ v ∉ P, neighbourSum G Z v = 0) (hU : ∀ v ∉ P, neighbourSum G U v = 0)
    (s₀ : Bool) {t : ZMod 2 × ZMod 2} (ht : t ≠ 0)
    (hpin : ∀ v ∈ P, shoreLabel side X Y Z U v ≠ 0 →
      side v = s₀ ∧ shoreLabel side X Y Z U v = t) :
    edgeForm G side X Y Z U = 0 := by
  rw [edgeForm_eq_quarticPhase hside, quarticPhase_eq_labelEdgeCount hside,
    ZMod.natCast_eq_zero_iff_even]
  exact even_labelEdgeCount_of_cofacial hplane hside _ s₀ ht hpin
    (fun v hv _ => neighbourSum_shoreLabel_eq_zero hside hX hY hZ hU v hv) (by decide) (by decide)

omit [Fintype V] [DecidableEq V] in
/-- The third difference of the quartic phase at `s` in the directions `d` is a sum
of edge forms of the generators `s, d₀, d₁, d₂`, one for each choice of generators
for the four slots that uses every direction. It vanishes when all these edge
forms do. -/
theorem cubeSum_quarticPhase_eq_zero_of_covers {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) (s : V → ZMod 2 × ZMod 2) (d : Fin 3 → V → ZMod 2 × ZMod 2)
    (h : ∀ p q r u : Fin 4, CoversDirections p q r u →
      edgeForm G side (![s, d 0, d 1, d 2] p) (![s, d 0, d 1, d 2] q) (![s, d 0, d 1, d 2] r)
        (![s, d 0, d 1, d 2] u) = 0) :
    ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2,
      quarticPhase G (s + a • d 0 + b • d 1 + c • d 2) = 0 := by
  set w : Fin 4 → V → ZMod 2 × ZMod 2 := ![s, d 0, d 1, d 2] with hw
  have hexp : ∀ a b c : ZMod 2, quarticPhase G (s + a • d 0 + b • d 1 + c • d 2) =
      ∑ p, ∑ q, ∑ r, ∑ u, cubeCoeff a b c p * (cubeCoeff a b c q * (cubeCoeff a b c r *
        (cubeCoeff a b c u * edgeForm G side (w p) (w q) (w r) (w u)))) := by
    intro a b c
    have h4 : quarticPhase G (s + a • d 0 + b • d 1 + c • d 2) =
        edgeForm G side (s + a • d 0 + b • d 1 + c • d 2) (s + a • d 0 + b • d 1 + c • d 2)
          (s + a • d 0 + b • d 1 + c • d 2) (s + a • d 0 + b • d 1 + c • d 2) := by
      rw [edgeForm_eq_quarticPhase hside, shoreLabel_self]
    rw [h4, cubePoint_eq, edgeForm_sum₁]
    simp_rw [edgeForm_sum₂, edgeForm_sum₃, edgeForm_sum₄, Finset.mul_sum]
    rfl
  simp_rw [hexp]
  rw [sum_move₃]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [sum_move₃]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [sum_move₃]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [sum_move₃]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hcoef : ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2,
      cubeCoeff a b c p * (cubeCoeff a b c q * (cubeCoeff a b c r *
        (cubeCoeff a b c u * edgeForm G side (w p) (w q) (w r) (w u)))) =
      (if CoversDirections p q r u then 1 else 0) * edgeForm G side (w p) (w q) (w r) (w u) := by
    rw [← sum_cubeCoeff]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hcoef]
  by_cases hcov : CoversDirections p q r u
  · rw [ite_eq_left hcov, one_mul]
    exact h p q r u hcov
  · rw [ite_eq_right hcov, zero_mul]

omit [Fintype V] in
/-- The corners `s, d₀, d₁, d₂` of a cube of directions satisfy the neighbour equation at every
free vertex when `s` and the directions do. -/
theorem neighbourSum_cubeCorner {G : MultiGraph V E} {P : Finset V} {s : V → ZMod 2 × ZMod 2}
    (hs : ∀ v ∉ P, neighbourSum G s v = 0) {d : Fin 3 → V → ZMod 2 × ZMod 2}
    (hd : ∀ j, ∀ v ∉ P, neighbourSum G (d j) v = 0) :
    ∀ i, ∀ v ∉ P, neighbourSum G (![s, d 0, d 1, d 2] i) v = 0 := by
  intro i v hv
  fin_cases i
  · exact hs v hv
  · exact hd 0 v hv
  · exact hd 1 v hv
  · exact hd 2 v hv

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The corners of a cube of directions vanishing at the pins, other than the base point,
vanish at the pins. -/
theorem cubeCorner_eq_zero {P : Finset V} {s : V → ZMod 2 × ZMod 2}
    {d : Fin 3 → V → ZMod 2 × ZMod 2} (hd₀ : ∀ j, ∀ v ∈ P, d j v = 0) :
    ∀ i, i ≠ 0 → ∀ v ∈ P, ![s, d 0, d 1, d 2] i v = 0 := by
  intro i hi v hv
  fin_cases i
  · exact absurd rfl hi
  · exact hd₀ 0 v hv
  · exact hd₀ 1 v hv
  · exact hd₀ 2 v hv

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- At a pin, the shore label of four corners of a cube of directions vanishing at the pins
keeps the coordinates of the base point in the slots that hold it, and is zero elsewhere. -/
theorem shoreLabel_cubeCorner {P : Finset V} (side : V → Bool) {s : V → ZMod 2 × ZMod 2}
    {d : Fin 3 → V → ZMod 2 × ZMod 2} (hd₀ : ∀ j, ∀ v ∈ P, d j v = 0) (p q r u : Fin 4) :
    ∀ v ∈ P, shoreLabel side (![s, d 0, d 1, d 2] p) (![s, d 0, d 1, d 2] q)
        (![s, d 0, d 1, d 2] r) (![s, d 0, d 1, d 2] u) v =
      if side v = false then ((if p = 0 then (s v).1 else 0), (if q = 0 then (s v).2 else 0))
      else ((if r = 0 then (s v).1 else 0), (if u = 0 then (s v).2 else 0)) := by
  intro v hv
  have hlab : ∀ i, ![s, d 0, d 1, d 2] i v = if i = 0 then s v else 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp
    · rw [ite_eq_right hi, cubeCorner_eq_zero hd₀ i hi v hv]
  unfold shoreLabel
  rw [hlab p, hlab q, hlab r, hlab u]
  split_ifs <;> rfl

/-- **The quartic phase has degree at most two with cofacial pins.** Let `G` be a
plane bipartite multigraph whose pins `P` lie on one face. Let `s` satisfy the
neighbour equation at every free vertex, and let `d₀, d₁, d₂` satisfy it too and
vanish at the pins. Then the third difference of the quartic phase at `s` in the
directions `d₀, d₁, d₂` vanishes. -/
theorem cubeSum_quarticPhase_eq_zero {G : MultiGraph V E}
    {P : Finset V} (hplane : (apexGraph G P).IsPlane) {side : V → Bool}
    (hside : G.ProperSide side) (s : V → ZMod 2 × ZMod 2)
    (hs : ∀ v ∉ P, neighbourSum G s v = 0) (d : Fin 3 → V → ZMod 2 × ZMod 2)
    (hd : ∀ j, ∀ v ∉ P, neighbourSum G (d j) v = 0) (hd₀ : ∀ j, ∀ v ∈ P, d j v = 0) :
    ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2,
      quarticPhase G (s + a • d 0 + b • d 1 + c • d 2) = 0 := by
  refine cubeSum_quarticPhase_eq_zero_of_covers hside s d fun p q r u hcov => ?_
  have hfree := neighbourSum_cubeCorner (G := G) hs hd
  have hsl := shoreLabel_cubeCorner side (s := s) hd₀ p q r u
  set w : Fin 4 → V → ZMod 2 × ZMod 2 := ![s, d 0, d 1, d 2] with hw
  · rcases covers_cases p q r u hcov with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · refine edgeForm_eq_zero hplane hside (hfree p) (hfree q) (hfree r) (hfree u) false
        (t := (1, 0)) (by decide) fun v hv hne => absurd ?_ hne
      rw [hsl v hv]
      simp only [h1, h2, h3, h4, ite_false]
      split_ifs <;> rfl
    · refine edgeForm_eq_zero hplane hside (hfree p) (hfree q) (hfree r) (hfree u) false
        (t := (1, 0)) (by decide) fun v hv hne => ?_
      rw [hsl v hv] at hne ⊢
      simp only [h1, h2, h3, h4, ite_true, ite_false] at hne ⊢
      by_cases hsd : side v = false
      · rw [ite_eq_left hsd] at hne ⊢
        have : (s v).1 ≠ 0 := fun h0 => hne (by rw [h0]; rfl)
        exact ⟨hsd, by rw [zmod_two_eq_one_of_ne_zero _ this]⟩
      · rw [ite_eq_right hsd] at hne
        exact absurd rfl hne
    · refine edgeForm_eq_zero hplane hside (hfree p) (hfree q) (hfree r) (hfree u) false
        (t := (0, 1)) (by decide) fun v hv hne => ?_
      rw [hsl v hv] at hne ⊢
      simp only [h1, h2, h3, h4, ite_true, ite_false] at hne ⊢
      by_cases hsd : side v = false
      · rw [ite_eq_left hsd] at hne ⊢
        have : (s v).2 ≠ 0 := fun h0 => hne (by rw [h0]; rfl)
        exact ⟨hsd, by rw [zmod_two_eq_one_of_ne_zero _ this]⟩
      · rw [ite_eq_right hsd] at hne
        exact absurd rfl hne
    · refine edgeForm_eq_zero hplane hside (hfree p) (hfree q) (hfree r) (hfree u) true
        (t := (1, 0)) (by decide) fun v hv hne => ?_
      rw [hsl v hv] at hne ⊢
      simp only [h1, h2, h3, h4, ite_true, ite_false] at hne ⊢
      by_cases hsd : side v = false
      · rw [ite_eq_left hsd] at hne
        exact absurd rfl hne
      · rw [ite_eq_right hsd] at hne ⊢
        have : (s v).1 ≠ 0 := fun h0 => hne (by rw [h0]; rfl)
        exact ⟨by simpa using hsd, by rw [zmod_two_eq_one_of_ne_zero _ this]⟩
    · refine edgeForm_eq_zero hplane hside (hfree p) (hfree q) (hfree r) (hfree u) true
        (t := (0, 1)) (by decide) fun v hv hne => ?_
      rw [hsl v hv] at hne ⊢
      simp only [h1, h2, h3, h4, ite_true, ite_false] at hne ⊢
      by_cases hsd : side v = false
      · rw [ite_eq_left hsd] at hne
        exact absurd rfl hne
      · rw [ite_eq_right hsd] at hne ⊢
        have : (s v).2 ≠ 0 := fun h0 => hne (by rw [h0]; rfl)
        exact ⟨by simpa using hsd, by rw [zmod_two_eq_one_of_ne_zero _ this]⟩

end Main

end SymPlGH.Paper.RealHadamard
