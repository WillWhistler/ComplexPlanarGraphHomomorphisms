module

public import SymPlGH.Paper.RealHadamard.Defs
public import SymPlGH.Paper.RealHadamard.CofacialPinsDegree
public import PlanarHom.PlanarityLRFullGraphPlanarity

/-!
# The twist of order sixteen: what can fail

Two examples for the twist `H((i,x),(j,y)) = (-1)^(i·y + x·j + Q(x) Q(y))`
(Section 49).

* **A cubic with two faces.** Three paths `u - zᵢ - v` with left middle vertices
  `zᵢ`, two right leaves at each `zᵢ` with prescribed labels `y = 01, 00`, and one
  left leaf with prescribed `x = 00` at each of `u`, `v`. The neighbour-sum
  equations of the free vertices force `x_{z₃} = x_{z₁} + x_{z₂}` and
  `y_v = y_u + 01`, and leave `s = x_{z₁}`, `t = x_{z₂}`, `y_u` free. On these
  solutions the phase `∑_{uv ∈ E} Q(x_u) Q(y_v)` is `(s₁t₂ + s₂t₁) y_{u1}`, which
  has degree three: no polynomial of degree at most two in the six free bits
  agrees with it.
* **Failure of the unrestricted pin test.** A right star centre with two left
  terminals and two left leaves pinned to `(0, a)` and `(0, b)`, `a ≠ b`. At the
  terminal colours `(0, x)` and `(0, x + a + b)` the table of the twinned double is
  `2 · 4 · ∑_y (-1)^((Q(x) + Q(x') + Q(a) + Q(b)) Q(y))`, which takes both values
  `2 · 4 · 4` and `2 · 4 · 2`. Hence the tables of parallel copies, the entrywise
  powers, lie on infinitely many rays.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

/-! ## Functions of degree at most two over `𝔽₂` -/

section Degree

variable {n : ℕ}

/-- A function on `𝔽₂ⁿ` given by a polynomial of degree at most two. -/
def DegreeLeTwo (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∃ (c : ZMod 2) (l : Fin n → ZMod 2) (p : Fin n → Fin n → ZMod 2), ∀ z,
    f z = c + ∑ k, l k * z k + ∑ k, ∑ m, p k m * z k * z m

/-- The third difference `Δ_a Δ_b Δ_c f (z)`. -/
def thirdDifference (f : (Fin n → ZMod 2) → ZMod 2) (a b c z : Fin n → ZMod 2) : ZMod 2 :=
  f (z + a + b + c) - f (z + a + b) - f (z + a + c) - f (z + b + c) +
    f (z + a) + f (z + b) + f (z + c) - f z

/-- Third differences of a function of degree at most two vanish. -/
theorem DegreeLeTwo.thirdDifference_eq_zero {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : DegreeLeTwo f) (a b c z : Fin n → ZMod 2) : thirdDifference f a b c z = 0 := by
  obtain ⟨c₀, l, p, hf⟩ := hf
  have hl : ∀ k, l k * (z + a + b + c) k - l k * (z + a + b) k - l k * (z + a + c) k -
      l k * (z + b + c) k + l k * (z + a) k + l k * (z + b) k + l k * (z + c) k -
      l k * z k = 0 := fun k => by simp only [Pi.add_apply]; ring
  have hp : ∀ k m, p k m * (z + a + b + c) k * (z + a + b + c) m -
      p k m * (z + a + b) k * (z + a + b) m - p k m * (z + a + c) k * (z + a + c) m -
      p k m * (z + b + c) k * (z + b + c) m + p k m * (z + a) k * (z + a) m +
      p k m * (z + b) k * (z + b) m + p k m * (z + c) k * (z + c) m -
      p k m * z k * z m = 0 := fun k m => by simp only [Pi.add_apply]; ring
  have hL := Finset.sum_eq_zero (s := Finset.univ) fun k _ => hl k
  have hP := Finset.sum_eq_zero (s := Finset.univ) fun k _ =>
    Finset.sum_eq_zero (s := Finset.univ) fun m _ => hp k m
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hL hP
  unfold thirdDifference
  rw [hf, hf, hf, hf, hf, hf, hf, hf]
  linear_combination hL + hP

/-- A function with a nonzero third difference is not of degree at most two. -/
theorem not_degreeLeTwo_of_thirdDifference {f : (Fin n → ZMod 2) → ZMod 2}
    {a b c z : Fin n → ZMod 2} (h : thirdDifference f a b c z ≠ 0) : ¬ DegreeLeTwo f :=
  fun hf => h (hf.thirdDifference_eq_zero a b c z)

end Degree

/-! ## A cubic with two faces -/

section Cubic

/-- The graph of the cubic example, on thirteen vertices:
`0, 1, 2` are `z₁, z₂, z₃` (left); `3, 4` are the left leaves at `u`, `v`;
`5, 6` are `u`, `v` (right); `7, 8`, `9, 10`, `11, 12` are the right leaves at
`z₁`, `z₂`, `z₃`, prescribed `01` and `00`. Edges `0-2` join `zᵢ` to `u`, edges
`3-5` join `zᵢ` to `v`, edges `6-11` the right leaves, edges `12, 13` the left
leaves. -/
def cubicGraph : MultiGraph (Fin 13) (Fin 14) where
  src := ![0, 1, 2, 0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4]
  dst := ![5, 5, 5, 6, 6, 6, 7, 8, 9, 10, 11, 12, 5, 6]

/-- The free vertices `z₁, z₂, z₃, u, v`. Each has degree four. -/
def cubicFree : Finset (Fin 13) := {0, 1, 2, 5, 6}

theorem degree_cubicGraph_free : ∀ w ∈ cubicFree, degree cubicGraph w = 4 := by
  decide

/-- The prescribed labels: `00` at the left leaves and at the right leaves
labelled `00`, `01` at the right leaves labelled `01`. -/
def CubicPins (lab : Fin 13 → ZMod 2 × ZMod 2) : Prop :=
  lab 3 = 0 ∧ lab 4 = 0 ∧ lab 7 = (0, 1) ∧ lab 8 = 0 ∧ lab 9 = (0, 1) ∧ lab 10 = 0 ∧
    lab 11 = (0, 1) ∧ lab 12 = 0

/-- A labelling of the cubic example solving the equations: pins as prescribed,
and neighbour sum zero at every free vertex. -/
def CubicSolution (lab : Fin 13 → ZMod 2 × ZMod 2) : Prop :=
  CubicPins lab ∧ ∀ w ∈ cubicFree, neighbourSum cubicGraph lab w = 0

/-- The solution with free parameters `s = x_{z₁}`, `t = x_{z₂}` and `y = y_u`. -/
def cubicLabelling (s t y : ZMod 2 × ZMod 2) : Fin 13 → ZMod 2 × ZMod 2 :=
  ![s, t, s + t, 0, 0, y, y + (0, 1), (0, 1), 0, (0, 1), 0, (0, 1), 0]

theorem neighbourSum_cubic_u (lab : Fin 13 → ZMod 2 × ZMod 2) :
    neighbourSum cubicGraph lab 5 = lab 0 + lab 1 + lab 2 + lab 3 := by
  simp [neighbourSum, Fin.sum_univ_succ, cubicGraph]
  abel

theorem neighbourSum_cubic_z₁ (lab : Fin 13 → ZMod 2 × ZMod 2) :
    neighbourSum cubicGraph lab 0 = lab 5 + lab 6 + lab 7 + lab 8 := by
  simp [neighbourSum, Fin.sum_univ_succ, cubicGraph]
  abel

theorem cubicLabelling_solution (s t y : ZMod 2 × ZMod 2) :
    CubicSolution (cubicLabelling s t y) := by
  refine ⟨by simp [CubicPins, cubicLabelling], ?_⟩
  revert s t y
  decide

/-- The solutions of the cubic example are exactly the labellings
`cubicLabelling s t y`: `x_{z₃} = x_{z₁} + x_{z₂}` and `y_v = y_u + 01`, with
`x_{z₁}`, `x_{z₂}`, `y_u` free. -/
theorem cubicSolution_iff (lab : Fin 13 → ZMod 2 × ZMod 2) :
    CubicSolution lab ↔ ∃ s t y, lab = cubicLabelling s t y := by
  constructor
  · rintro ⟨⟨h3, h4, h7, h8, h9, h10, h11, h12⟩, hfree⟩
    have hu := hfree 5 (by decide)
    have hz := hfree 0 (by decide)
    rw [neighbourSum_cubic_u, h3] at hu
    rw [neighbourSum_cubic_z₁, h7, h8] at hz
    have h2 : lab 2 = lab 0 + lab 1 := by
      generalize lab 0 = a at hu ⊢
      generalize lab 1 = b at hu ⊢
      generalize lab 2 = c at hu ⊢
      revert a b c; decide
    have h6 : lab 6 = lab 5 + (0, 1) := by
      generalize lab 5 = a at hz ⊢
      generalize lab 6 = b at hz ⊢
      revert a b; decide
    refine ⟨lab 0, lab 1, lab 5, funext fun w => ?_⟩
    fin_cases w <;> simp [cubicLabelling, h2, h3, h4, h6, h7, h8, h9, h10, h11, h12]
  · rintro ⟨s, t, y, rfl⟩
    exact cubicLabelling_solution s t y

/-- On the solutions, the phase is `(s₁t₂ + s₂t₁) y_{u1}`. -/
theorem quarticPhase_cubicLabelling (s t y : ZMod 2 × ZMod 2) :
    quarticPhase cubicGraph (cubicLabelling s t y) = (s.1 * t.2 + s.2 * t.1) * y.1 := by
  revert s t y
  decide

/-- The phase as a function of the six free bits `(s₁, s₂, t₁, t₂, y₁, y₂)`. -/
def cubicPhaseOfParams (z : Fin 6 → ZMod 2) : ZMod 2 :=
  quarticPhase cubicGraph (cubicLabelling (z 0, z 1) (z 2, z 3) (z 4, z 5))

theorem cubicPhaseOfParams_eq (z : Fin 6 → ZMod 2) :
    cubicPhaseOfParams z = (z 0 * z 3 + z 1 * z 2) * z 4 :=
  quarticPhase_cubicLabelling _ _ _

/-- The phase of the cubic example on its solutions has degree three in the free
parameters: it agrees with no polynomial of degree at most two. -/
theorem not_degreeLeTwo_cubicPhase : ¬ DegreeLeTwo cubicPhaseOfParams := by
  apply not_degreeLeTwo_of_thirdDifference (a := Pi.single 0 1) (b := Pi.single 3 1)
    (c := Pi.single 4 1) (z := 0)
  simp only [thirdDifference, cubicPhaseOfParams_eq]
  decide

/-! ### The pins lie on two faces -/

/-- The pins of the cubic example: the eight leaves. -/
def cubicPinSet : Finset (Fin 13) := {3, 4, 7, 8, 9, 10, 11, 12}

/-- The face of each pin: face `0` between paths one and two holds the leaves at
`z₁`, `z₂`, `u`, `v`; face `1` between paths two and three holds the leaves at
`z₃`. -/
def cubicFace (w : Fin 13) : Fin 2 := if w = 11 ∨ w = 12 then 1 else 0

open PlanarHom.Complexity in
/-- The face apex graph of the cubic example as a numbered code: the fourteen
edges of the graph, then the edges from the apex `13` of face `0` and the apex
`14` of face `1` to their pins. -/
def cubicApexCode : MixedCode where
  vertices := 15
  edges := [(0, 5, 0), (1, 5, 0), (2, 5, 0), (0, 6, 0), (1, 6, 0), (2, 6, 0), (0, 7, 0),
    (0, 8, 0), (1, 9, 0), (1, 10, 0), (2, 11, 0), (2, 12, 0), (3, 5, 0), (4, 6, 0),
    (13, 3, 0), (13, 4, 0), (13, 7, 0), (13, 8, 0), (13, 9, 0), (13, 10, 0),
    (14, 11, 0), (14, 12, 0)]
  unaries := []

theorem cubicApexCode_valid : cubicApexCode.Valid 1 0 := by
  unfold PlanarHom.Complexity.MixedCode.Valid cubicApexCode
  decide

/-- The position of a pin among the apex edges. -/
def cubicPinIndex : Fin 13 → ℕ := ![0, 0, 0, 0, 1, 0, 0, 2, 3, 4, 5, 6, 7]

/-- The edge of the code representing an edge of the face apex graph. -/
def cubicApexEdge : Fin 14 ⊕ cubicPinSet → Fin cubicApexCode.edges.length
  | .inl e => ⟨e.val, by have := e.isLt; simp [cubicApexCode]; omega⟩
  | .inr p => ⟨14 + cubicPinIndex p.1, by
      have : cubicPinIndex p.1 < 8 := by revert p; decide
      simp [cubicApexCode]; omega⟩

/-- The vertex of the code representing a vertex of the face apex graph. -/
def cubicApexVertex : Fin 13 ⊕ Fin 2 → Fin 15 := Sum.elim (Fin.castAdd 2) (Fin.natAdd 13)

theorem cubicApexCode_planar :
    (cubicApexCode.toMultiGraph cubicApexCode_valid).Planar :=
  PlanarHom.PlanarityLRRealization.inputGraph_planar_of_accept _ cubicApexCode_valid
    (by decide +kernel)

/-- **The pins of the cubic example lie on two faces**: the face apex graph, with
one new vertex in each of the two faces joined to the pins assigned to it, is
plane. -/
theorem cubic_pins_on_two_faces :
    (faceApexGraph cubicGraph cubicPinSet cubicFace).IsPlane := by
  refine (fromPlanarHomGraph_isPlane cubicApexCode_planar).of_injectiveGraphMap
    cubicApexVertex cubicApexEdge ?_ ?_ ?_ ?_
  · exact finSumFinEquiv.injective
  · intro a b h; revert a b; decide
  · rintro (e | ⟨p, hp⟩)
    · fin_cases e <;> rfl
    · simp only [cubicPinSet, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rintro (e | ⟨p, hp⟩)
    · fin_cases e <;> rfl
    · simp only [cubicPinSet, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **A two-face counterexample.** The cubic example has its pins on two faces,
its free vertices have degree four, and on its solutions the quartic phase has
degree three. -/
theorem cubic_two_face_counterexample :
    (faceApexGraph cubicGraph cubicPinSet cubicFace).IsPlane ∧
      (∀ w ∈ cubicFree, degree cubicGraph w = 4) ∧ ¬ DegreeLeTwo cubicPhaseOfParams :=
  ⟨cubic_pins_on_two_faces, degree_cubicGraph_free, not_degreeLeTwo_cubicPhase⟩

end Cubic

/-! ## Failure of the unrestricted pin test -/

section Star

/-- Componentwise addition in `𝔽₂²`. -/
def bitsAdd (a b : Bits) : Bits := (a.1 ^^ b.1, a.2 ^^ b.2)

/-- A left colour of the twinned double of the twist with frequency `i = 0`,
label `x` and twin bit `0`. -/
def twistLeftPin (x : Bits) : Colour 16 := (false, twistIndex (false, false) x, false)

/-- The binary table of the star: a summed right centre joined to the two
terminals and to two left leaves pinned to the colours `twistLeftPin a`, `twistLeftPin b`. -/
def starTable (a b : Bits) : Matrix (Colour 16) (Colour 16) ℤ := fun t t' =>
  ∑ w : Colour 16, twinnedDouble twist16 t w * twinnedDouble twist16 t' w *
    twinnedDouble twist16 (twistLeftPin a) w * twinnedDouble twist16 (twistLeftPin b) w

/-- The coefficient `Q(x) + Q(x') + Q(a) + Q(b)` of `Q(y)`, with `x' = x + a + b`. -/
def starCoefficient (a b x : Bits) : Bool :=
  bitsQ x ^^ bitsQ (bitsAdd (bitsAdd x a) b) ^^ bitsQ a ^^ bitsQ b

/-- At the terminals `(0, x)` and `(0, x + a + b)`: the twin bit of the centre
gives `2`, the frequency `j` gives `4`, and the label `y` gives
`∑_y (-1)^(coefficient · Q(y))`. -/
theorem starTable_apply (a b x : Bits) :
    starTable a b (twistLeftPin x) (twistLeftPin (bitsAdd (bitsAdd x a) b)) =
      2 * 4 * ∑ y : Bits, if starCoefficient a b x && bitsQ y then -1 else 1 := by
  revert a b x
  decide

/-- For distinct `a`, `b` the star sum takes both values `2 · 4 · 4` and
`2 · 4 · 2`. -/
theorem starTable_two_values (a b : Bits) (hab : a ≠ b) :
    (∃ x, starTable a b (twistLeftPin x) (twistLeftPin (bitsAdd (bitsAdd x a) b)) = 32) ∧
      ∃ x, starTable a b (twistLeftPin x) (twistLeftPin (bitsAdd (bitsAdd x a) b)) = 16 := by
  revert a b
  decide

/-- Two tables on the same ray: proportional by a nonzero rational scalar. -/
def SameRay {ι : Type} (A B : Matrix ι ι ℤ) : Prop :=
  ∃ c : ℚ, c ≠ 0 ∧ ∀ i j, (A i j : ℚ) = c * B i j

/-- The table of `k` parallel copies of the star at the same two terminals: the
entrywise `k`-th power. -/
def starCopies (a b : Bits) (k : ℕ) : Matrix (Colour 16) (Colour 16) ℤ := fun t t' =>
  starTable a b t t' ^ k

theorem pow_eq_of_sameRay {k m : ℕ} {A B : ℚ} (hA : A = 32 ^ k) (hB : B = 16 ^ k)
    {c : ℚ} (h1 : A = c * 32 ^ m) (h2 : B = c * 16 ^ m) : k = m := by
  have e : (32 : ℚ) ^ k * 16 ^ m = 32 ^ m * 16 ^ k := by
    rw [← hA, ← hB, h1, h2]; ring
  have h32 : ((2 : ℕ) ^ 5) ^ k * (2 ^ 4) ^ m = (2 ^ 5) ^ m * (2 ^ 4) ^ k := by
    norm_num; exact_mod_cast e
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at h32
  have := Nat.pow_right_injective (le_refl 2) h32
  omega

/-- For distinct pinned labels, no two numbers of parallel copies give tables on
the same ray. -/
theorem starCopies_not_sameRay (a b : Bits) (hab : a ≠ b) {k m : ℕ} (hkm : k ≠ m) :
    ¬ SameRay (starCopies a b k) (starCopies a b m) := by
  rintro ⟨c, -, hc⟩
  obtain ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩ := starTable_two_values a b hab
  have h1 := hc (twistLeftPin x) (twistLeftPin (bitsAdd (bitsAdd x a) b))
  have h2 := hc (twistLeftPin x') (twistLeftPin (bitsAdd (bitsAdd x' a) b))
  simp only [starCopies, hx, hx', Int.cast_pow] at h1 h2
  exact hkm (pow_eq_of_sameRay (A := ((32 : ℤ) : ℚ) ^ k) (B := ((16 : ℤ) : ℚ) ^ k)
    (by norm_num) (by norm_num) (by simpa using h1) (by simpa using h2))

/-- The tables of parallel copies of the star lie on infinitely many rays: no
finite set of tables meets the ray of every one of them. -/
theorem starCopies_infinitely_many_rays (a b : Bits) (hab : a ≠ b) :
    ¬ ∃ F : Finset (Matrix (Colour 16) (Colour 16) ℤ),
      ∀ k, ∃ B ∈ F, SameRay (starCopies a b k) B := by
  rintro ⟨F, hF⟩
  choose g hgF hg using hF
  have hinf : ¬ Function.Injective fun k : ℕ => (⟨g k, hgF k⟩ : F) := fun hinj =>
    not_injective_infinite_finite _ hinj
  simp only [Function.Injective, not_forall] at hinf
  obtain ⟨k, m, hkm, hne⟩ := hinf
  have hgkm : g k = g m := congrArg Subtype.val hkm
  obtain ⟨c, hc0, hc⟩ := hg k
  obtain ⟨d, hd0, hd⟩ := hg m
  refine starCopies_not_sameRay a b hab hne ⟨c / d, div_ne_zero hc0 hd0, fun i j => ?_⟩
  rw [hc i j, hd i j, hgkm]
  field_simp

end Star

end SymPlGH.Paper.RealHadamard
