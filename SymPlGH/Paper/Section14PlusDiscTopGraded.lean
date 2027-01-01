module

public import SymPlGH.Paper.Section14PlusDiscPrograms

/-!
# The values of the discs graded by their top labels (proof of Lemma 14.36, the list of the fold)

In the list of the fold, the set `R` of a disc of Rule 1 is the union over the local labels and over the directions of
the discs inside it (Lemma 14.50), and the direction of a disc carries its list (the space `𝓜(π, ω', ω_Δ)` in which its
value lies, and the list in `π`). So the map of a disc may depend on the top labels of the discs inside it, and its
top label is computed from theirs (NR3). We place the value of a disc of top label `g` in the summand `g` of the space
`Fin G → V` of the families of vectors indexed by the top labels (`gradedVal`). A family of shapes whose maps and top
labels read the top labels of the discs inside (`DiscShapesT`) gives ordinary shapes on the graded space
(`gradedShapes`): the map of a shape at a choice sums, over the top labels `ts` of the discs inside, the map at `ts` at
the summands `ts`, placed in the summand of the top label it computes. At graded values it is the graded value of the
map at the top labels of the values (`gradedShapes_map_single`).

* `DiscShapesT`, `gradedShapes`, `gradedShapes_map_single`: the shapes reading the top labels and their graded form;
* `gradedVal`, `gradedVal_ne_zero_iff`, `gradedDir`, `gradedVal_eq_smul_dir`: the graded values and directions;
* `graded_hval`: **the value of a disc in the form of its graded shape at its choice** (the fact `hval` of the
  recursion of the values at the graded values), from the value at the top labels of the discs inside it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

section Graded

variable (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (r G : ℕ)

/-- **Shapes that read the top labels of the discs inside**: finitely many shapes; at every shape and choice a number
of discs inside, and for every family `ts` of top labels of the discs inside a multilinear map and a top label. -/
structure DiscShapesT where
  count : ℕ
  holes : Fin count → Fin r → ℕ
  map : (s : Fin count) → (v : Fin r) → (Fin (holes s v) → Fin G) →
    MultilinearMap (RingHom.id K) (fun _ : Fin (holes s v) => V) V
  topOf : (s : Fin count) → (v : Fin r) → (Fin (holes s v) → Fin G) → Fin G

variable {K V r G}

/-- **The shapes on the graded space**: at a shape and a choice, the sum over the top labels `ts` of the discs inside
of the map at `ts` at the summands `ts` of the arguments, placed in the summand of the top label `topOf ts`. -/
def gradedShapes (Sh : DiscShapesT K V r G) : DiscShapes K (Fin G → V) r where
  count := Sh.count
  holes := Sh.holes
  map s v := ∑ ts : Fin (Sh.holes s v) → Fin G,
    (LinearMap.single K (fun _ : Fin G => V) (Sh.topOf s v ts)).compMultilinearMap
      ((Sh.map s v ts).compLinearMap fun j => LinearMap.proj (R := K) (φ := fun _ : Fin G => V) (ts j))

/-- **The graded map at graded arguments**: at the arguments `w j` placed in the summands `t j`, the map of the graded
shape is the map at the top labels `t` at `w`, placed in the summand `topOf t`. -/
theorem gradedShapes_map_single (Sh : DiscShapesT K V r G) (s : Fin Sh.count) (v : Fin r)
    (t : Fin (Sh.holes s v) → Fin G) (w : Fin (Sh.holes s v) → V) :
    (gradedShapes Sh).map s v (fun j => Pi.single (t j) (w j)) = Pi.single (Sh.topOf s v t) (Sh.map s v t w) := by
  change (∑ ts : Fin (Sh.holes s v) → Fin G,
    (LinearMap.single K (fun _ : Fin G => V) (Sh.topOf s v ts)).compMultilinearMap
      ((Sh.map s v ts).compLinearMap fun j => LinearMap.proj (R := K) (φ := fun _ : Fin G => V) (ts j)))
      (fun j => Pi.single (t j) (w j)) = _
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single t]
  · simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply, LinearMap.proj_apply,
      Pi.single_eq_same]
    rfl
  · intro ts _ hts
    obtain ⟨j, hj⟩ : ∃ j, ts j ≠ t j := by
      by_contra h
      exact hts (funext fun j => not_not.mp fun hj => h ⟨j, hj⟩)
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply]
    rw [MultilinearMap.map_coord_zero _ j (by simp [LinearMap.proj_apply, Pi.single_eq_of_ne hj]), map_zero]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- **The graded value**: the value `w` placed in the summand of the top label `g`. -/
def gradedVal (g : Fin G) (w : V) : Fin G → V := Pi.single g w

theorem gradedVal_ne_zero_iff (g : Fin G) (w : V) : gradedVal g w ≠ 0 ↔ w ≠ 0 := by
  unfold gradedVal
  constructor
  · intro h hw
    exact h (by rw [hw, Pi.single_zero])
  · intro h h0
    exact h (by simpa using congrFun h0 g)

/-- **The graded directions**: at the code `(l, g)` of a line and a top label, the direction of the line in the summand
`g`. -/
def gradedDir {r₀ : ℕ} (dir : Fin r₀ → V) (c : Fin (r₀ * G)) : Fin G → V :=
  Pi.single (finProdFinEquiv.symm c).2 (dir (finProdFinEquiv.symm c).1)

/-- **A graded value is a multiple of the graded direction of its code** when the value is that multiple of the
direction of its line. -/
theorem gradedVal_eq_smul_dir {r₀ : ℕ} (dir : Fin r₀ → V) (g : Fin G) (w : V) (l : Fin r₀) (c : K)
    (h : w = c • dir l) : gradedVal g w = c • gradedDir dir (finProdFinEquiv (l, g)) := by
  simp only [gradedVal, gradedDir, Equiv.symm_apply_apply, h, Pi.single_smul']

/-- **The value of a disc in the form of its graded shape at its choice** (the fact `hval` at the graded values): let
the value of a disc be a nonzero multiple of the map of its shape at its choice, at the top labels of the discs of its
row, at their values, and let its top label be the top label of the shape at these top labels. Then its graded value
is a nonzero multiple of the map of the graded shape at its choice at the graded values of its row. -/
theorem graded_hval (Sh : DiscShapesT K V r G) {Z : Type} (val : ℕ → Z → V) (top : ℕ → Z → Fin G) (t : ℕ)
    (s : Fin Sh.count) (row : Fin r → List ℕ) (choice : Fin r) (z : Z)
    (hval : ∃ c : K, c ≠ 0 ∧ val t z = c • Sh.map s choice (fun j => top ((row choice).getD j 0) z)
      (fun j => val ((row choice).getD j 0) z))
    (htop : top t z = Sh.topOf s choice (fun j => top ((row choice).getD j 0) z)) :
    ∃ c : K, c ≠ 0 ∧ gradedVal (top t z) (val t z) =
      c • (gradedShapes Sh).map s choice (fun j => gradedVal (top ((row choice).getD j 0) z)
        (val ((row choice).getD j 0) z)) := by
  obtain ⟨c, hc, hv⟩ := hval
  refine ⟨c, hc, ?_⟩
  have h := gradedShapes_map_single Sh s choice (fun j => top ((row choice).getD j 0) z)
    (fun j => val ((row choice).getD j 0) z)
  unfold gradedVal
  rw [htop, hv, Pi.single_smul']
  exact congrArg (fun y => c • y) h.symm

end Graded

end SymPlGH.Paper.Section14Record
