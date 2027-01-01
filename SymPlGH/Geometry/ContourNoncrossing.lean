module

public import SymPlGH.Geometry.ContourProgram
public import SymPlGH.Geometry.ContourCrossing
public import SymPlGH.Geometry.ContourComponents
public import SymPlGH.Source.Map.MapEulerBound

/-!
# The contour of a spanning forest of a planar map is noncrossing

Lemmas 15.7 and 17.22 and Section 13.

Let `M` be a well-formed planar map and `f` pairing-closed tree flags forming a spanning forest
(`treeMap M f` has the components of `M`, and `V = (tree darts)/2 + C`). Write `ρ` for the
rotation, `τ` for the pairing on tree darts (identity elsewhere), `σ` for the pairing on
off-tree darts (identity elsewhere) and `c = ρ τ`, the contour step (`contourPerm`). Then the
face permutation is `ρ p = c σ`.

* The Euler bound for the system `(ρ, τ)` gives `#c + V − T/2 ≤ 2C`, so `#c ≤ C`.
* Planarity of `M` gives `#(c σ) = 2C − V + n/2 = C + |supp σ|/2`.
* Each transposition of `σ` adds at most one orbit, so `#(c σ) ≤ #c + |supp σ|/2`.

Hence `#c = C`: the contour has one cycle per component (`orbitCount_contourPerm`), and the
bound is attained (`orbitCount_face_eq`), so the off-tree word of every contour cycle is
noncrossing (`chordWordNoncrossing_contourWord`) by `chordWordNoncrossing_of_orbitCount_eq`.
-/

@[expose] public section

namespace SymPlGH.Geometry

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation Equiv

variable (M : MapCode) (hM : M.WellFormed) (f : Fin M.dartCount → Bool)
  (hf : ∀ a, f (M.pairing a) = f a)

/-- The pairing restricted to the darts with flag `b`, the identity elsewhere. -/
def flagPairing (b : Bool) : Perm (Fin M.dartCount) where
  toFun d := if f d = b then M.pairing d else d
  invFun d := if f d = b then M.pairing d else d
  left_inv d := by
    by_cases h : f d = b
    · simp [h, hf, hM.2.1 d]
    · simp [h]
  right_inv d := by
    by_cases h : f d = b
    · simp [h, hf, hM.2.1 d]
    · simp [h]

include hf in
/-- The flag pairing for `b` sends a dart labelled `b` to its partner and fixes every other dart. -/
theorem flagPairing_apply (b : Bool) (d : Fin M.dartCount) :
    flagPairing M hM f hf b d = if f d = b then M.pairing d else d := rfl

/-- The flag pairing is an involution. -/
theorem flagPairing_mul_self (b : Bool) : flagPairing M hM f hf b * flagPairing M hM f hf b = 1 := by
  ext d
  simp only [Perm.mul_apply, flagPairing_apply, Perm.one_apply]
  by_cases h : f d = b
  · simp [h, hf, hM.2.1 d]
  · simp [h]

/-- The support of the flag pairing with bit `b` consists of the darts with flag `b`. -/
theorem flagPairing_support (b : Bool) :
    (flagPairing M hM f hf b).supportFinset = Finset.univ.filter fun d => f d = b := by
  ext d
  simp only [Perm.mem_supportFinset_iff, flagPairing_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : f d = b
  · simp [h, hM.2.2 d]
  · simp [h]

/-- The contour step as a permutation. -/
noncomputable def contourPerm : Perm (Fin M.dartCount) :=
  M.rotationPermutation hM * flagPairing M hM f hf true

/-- The contour permutation sends a dart to its contour step. -/
theorem contourPerm_apply (d : Fin M.dartCount) :
    contourPerm M hM f hf d = contourStep M f d := by
  simp only [contourPerm, Perm.mul_apply, rotationPermutation_apply, flagPairing_apply,
    contourStep]
  by_cases h : f d = true <;> simp [h]

/-- The face permutation factors through the contour permutation and the flag pairing. -/
theorem face_eq_contour_mul :
    M.rotationPermutation hM * M.pairingPermutation hM =
      contourPerm M hM f hf * flagPairing M hM f hf false := by
  ext d
  simp only [contourPerm, Perm.mul_apply, rotationPermutation_apply, pairingPermutation_apply,
    flagPairing_apply]
  cases h : f d <;> simp [h, hf]

/-- The contour walk of length `k` from `a` lists the first `k` iterates of the contour permutation
    at `a`. -/
theorem contourWalk_eq (a : Fin M.dartCount) (k : ℕ) :
    contourWalk M f a k = (List.range k).map fun t => (contourPerm M hM f hf ^ t) a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [contourWalk, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [pow_zero, Perm.one_apply, Function.comp_def, pow_succ, Perm.mul_apply,
      contourPerm_apply]

variable {M hM f hf}

/-- The counts of a spanning forest of a planar map. -/
theorem contour_counts (plane : M.IsPlanar)
    (connects : (treeMap M f).componentCount = M.componentCount)
    (acyclic : M.vertexCount = treeDartCount M f / 2 + M.componentCount) :
    orbitCount (contourPerm M hM f hf) = M.componentCount ∧
      orbitCount (contourPerm M hM f hf * flagPairing M hM f hf false) =
        orbitCount (contourPerm M hM f hf) + (flagPairing M hM f hf false).supportFinset.card / 2 := by
  set τ := flagPairing M hM f hf true
  set σ := flagPairing M hM f hf false
  set c := contourPerm M hM f hf
  -- the Euler bound for the tree system
  have hbound := euler_orbit_bound (M.rotationPermutation hM) τ (flagPairing_mul_self M hM f hf true)
  have hsys : (eulerComponentSystem (M.rotationPermutation hM) τ).componentCount =
      (treeMap M f).componentCount := by
    have hrot : Function.Bijective (treeMap M f).rotation := hM.1
    have hpair : Function.Involutive (treeMap M f).pairing := fun d => by
      have := congrArg (fun g : Perm (Fin M.dartCount) => g d) (flagPairing_mul_self M hM f hf true)
      exact this
    rw [componentCount_eq_system (treeMap M f) hrot hpair]
    rfl
  rw [hsys, connects] at hbound
  have hT : τ.supportFinset.card = treeDartCount M f := by
    rw [flagPairing_support]; rfl
  have hS : σ.supportFinset.card + treeDartCount M f = M.dartCount := by
    rw [flagPairing_support, ← hT, flagPairing_support]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M.dartCount)))
      (fun d => f d = true)
    simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at this
    omega
  have hTeven : 2 ∣ treeDartCount M f := by
    rw [← hT]; exact Perm.two_dvd_card_supportFinset (by rw [sq]; exact flagPairing_mul_self M hM f hf true)
  have hneven : 2 ∣ M.dartCount := by
    have := Perm.two_dvd_card_supportFinset (σ := M.pairingPermutation hM)
      (by rw [sq]; exact M.pairingPermutation_mul_self hM)
    rwa [M.pairingPermutation_support_eq_univ hM, Finset.card_univ, Fintype.card_fin] at this
  -- planarity
  have hplanar := plane.2
  rw [eulerCharacteristic, vertexCount_eq_orbitCount M hM, faceCount_eq_orbitCount M hM,
    facePermutation_eq_rotation_mul_pairing M hM, face_eq_contour_mul M hM f hf] at hplanar
  have hV := acyclic
  rw [vertexCount_eq_orbitCount M hM] at hV
  have hinc := orbitCount_mul_involution_le _ c σ (flagPairing_mul_self M hM f hf false) rfl
  have hE : (M.edgeCount : ℤ) = M.dartCount / 2 := by simp [edgeCount]
  rw [hE] at hplanar
  rw [hT] at hbound
  simp only [Nat.cast_zero, mul_zero, sub_zero] at hplanar
  obtain ⟨t, ht⟩ := hTeven
  obtain ⟨u, hu⟩ := hneven
  have hσ2 : σ.supportFinset.card / 2 = u - t := by omega
  rw [hσ2] at hinc ⊢
  have h2t : treeDartCount M f / 2 = t := by omega
  have hdc : ((M.dartCount : ℤ) / 2) = u := by rw [hu]; push_cast; omega
  rw [hdc] at hplanar
  have hcσ : contourPerm M hM f hf * flagPairing M hM f hf false = c * σ := rfl
  rw [hcσ] at hplanar
  rw [h2t] at hbound hV
  have hc : M.rotationPermutation hM * τ = c := rfl
  rw [hc] at hbound
  have htu : t ≤ u := by omega
  have : ((u - t : ℕ) : ℤ) = (u : ℤ) - t := by push_cast [Nat.cast_sub htu]; ring
  constructor <;> omega

include hM hf in
/-- **The off-tree word of a contour cycle is noncrossing.** -/
theorem chordWordNoncrossing_contourWord (plane : M.IsPlanar)
    (connects : (treeMap M f).componentCount = M.componentCount)
    (acyclic : M.vertexCount = treeDartCount M f / 2 + M.componentCount)
    (a : Fin M.dartCount) (k : ℕ) (hnd : (contourWalk M f a k).Nodup) :
    ChordWordNoncrossing M.pairing (contourWord M f a k) := by
  have hcount := (contour_counts (hM := hM) (hf := hf) plane connects acyclic).2
  have hinj : ∀ s t, s < k → t < k → (contourPerm M hM f hf ^ s) a =
      (contourPerm M hM f hf ^ t) a → s = t := by
    intro s t hs ht he
    rw [contourWalk_eq M hM f hf] at hnd
    exact List.inj_on_of_nodup_map hnd (List.mem_range.2 hs) (List.mem_range.2 ht) he
  have key := chordWordNoncrossing_of_orbitCount_eq _ _ (flagPairing_mul_self M hM f hf false)
    hcount a k hinj
  have hword : contourWord M f a k =
      ((List.range k).map fun t => (contourPerm M hM f hf ^ t) a).filter
        fun z => decide (flagPairing M hM f hf false z ≠ z) := by
    rw [contourWord, contourWalk_eq M hM f hf]
    refine List.filter_congr fun z _ => ?_
    simp only [flagPairing_apply]
    by_cases h : f z = true <;> simp [h, hM.2.2 z]
  rw [hword]
  intro x y hsub
  apply key x y
  have hx : f x = false := by
    have := (List.mem_filter.1 (hsub.subset (List.mem_cons_self ..))).2
    by_contra hx; simp [flagPairing_apply, hx] at this
  have hy : f y = false := by
    have := (List.mem_filter.1 (hsub.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2
    by_contra hy; simp [flagPairing_apply, hy] at this
  simpa [flagPairing_apply, hx, hy] using hsub

end SymPlGH.Geometry
