module

public import SymPlGH.Paper.RealHadamard.ParityLocal
public import SymPlGH.Paper.OrderEight.PlanarPairCounts
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import SymPlGH.Paper.Darts

@[expose] public section

attribute [local simp] Function.swap

/-!
# Strands of the medial graph of a rotation system

Let `K` be a multigraph with a rotation system `R`: `σ` turns round each vertex, `θ` reverses a
dart, and the faces are the cycles of `σ ∘ θ`. The medial graph has a vertex in the middle of
each edge and an arc for each corner `(a, σ a)` of `K`. Name the corner by the dart `a`.

At the middle of the edge with darts `d`, `θ d` the four arc ends are the corners `d`, `θ d`
(on the `σ`-sides of the two darts) and `σ⁻¹ d`, `σ⁻¹ θ d` (on their `σ⁻¹`-sides). The corners
`d` and `θ d` are opposite there, and so are `σ⁻¹ d` and `σ⁻¹ θ d`. A *strand* goes straight
through every middle: it is a class of corners under `a ~ θ a` and `a ~ σ⁻¹ θ σ a`. The two
branches through the middle of the edge `e` are the strands of the corners `(e, true)` and
`σ⁻¹ (e, true)`.

For a set `𝒯` of strands with indicator `T` let `X_T(e) = T(first e) + T(second e)`.
Combinatorially, `X_T` meets every vertex and every face evenly. If every mod-two cycle of `K`
has a face potential, which holds on the sphere, then:
* every edge set meeting every face evenly is a cut, by duality over `𝔽₂`; so each `X_T` is the
  cut of a vector, which is harmonic as `X_T` is a cycle;
* the cut of every harmonic `y` is some `X_T`: with `φ` a face potential of `δy`, the jump
  `y(host a) + φ(face of the corner a)` across a corner is constant along each strand.
This is the description of harmonic vectors by strands, after Shank.
-/

namespace SymPlGH.Paper.OrderEight

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Paper.RealHadamard (FacePotential)
open Finset

section Duality

variable {E W K : Type*} [Fintype E] [Fintype W] [DecidableEq W] [Field K]

/-- A vector orthogonal to the kernel of `Mᵀ` lies in the range of `M`. -/
theorem exists_mulVec_eq_of_orthogonal (M : Matrix E W K) (x : E → K)
    (hx : ∀ c, M.transpose.mulVec c = 0 → x ⬝ᵥ c = 0) : ∃ y, M.mulVec y = x := by
  classical
  let f := M.transpose.mulVecLin
  let φ : Module.Dual K (E → K) :=
    { toFun := fun c => x ⬝ᵥ c
      map_add' := fun a b => by simp [dotProduct_add]
      map_smul' := fun r a => by simp [dotProduct_smul] }
  have hφ : φ ∈ LinearMap.range f.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro c hc
    exact hx c hc
  obtain ⟨ψ, hψ⟩ := hφ
  let y : W → K := fun v => ψ (fun j => if v = j then 1 else 0)
  have hψw : ∀ w : W → K, ψ w = w ⬝ᵥ y := by
    intro w
    conv_lhs => rw [pi_eq_sum_univ w]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  refine ⟨y, funext fun e => ?_⟩
  have h1 := LinearMap.congr_fun hψ (fun j => if e = j then (1 : K) else 0)
  rw [LinearMap.dualMap_apply] at h1
  change ψ (M.transpose.mulVec (fun j => if e = j then (1 : K) else 0)) =
    x ⬝ᵥ (fun j => if e = j then (1 : K) else 0) at h1
  rw [hψw, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec] at h1
  simpa [dotProduct] using h1

end Duality

theorem zmod2_sub_eq_add : ∀ s t : ZMod 2, s - t = s + t := by decide

variable {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq (Dart F)]
variable {K : MultiGraph W F} (R : RotationRows K)

omit [Fintype W] [DecidableEq (Dart F)] in
/-- The cycle condition read on darts: the boundary of `x` at `v` sums `x` over the darts at `v`. -/
theorem coboundary_transpose_mulVec_apply (x : F → ZMod 2) (v : W) :
    (K.coboundaryMatrix (ZMod 2)).transpose.mulVec x v =
      ∑ f, ((if K.src f = v then (1 : ZMod 2) else 0) + (if K.dst f = v then 1 else 0)) * x f := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coboundaryMatrix]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> (generalize x f = z; revert z; decide)

omit [Fintype W] [DecidableEq (Dart F)] in
theorem coboundary_transpose_mulVec_darts (x : F → ZMod 2) (v : W) :
    (K.coboundaryMatrix (ZMod 2)).transpose.mulVec x v =
      ∑ a : Dart F, if (K.dartPair a).1 = v then x a.1 else 0 := by
  rw [coboundary_transpose_mulVec_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_bool]
  simp only [dartPair, ite_true, Bool.false_eq_true, ite_false]
  split_ifs <;> ring

/-- One step of a strand through the middle of the edge of `σ a`: from the corner `a` to the
opposite corner `σ⁻¹ θ σ a`. -/
def strandTurn (a : Dart F) : Dart F :=
  R.rotation.symm (reversePerm F (R.rotation a))

/-- Two corners are consecutive on a strand. -/
def StrandStep (a b : Dart F) : Prop :=
  b = reversePerm F a ∨ b = strandTurn R a

/-- Corners lying on one strand. -/
def strandSetoid : Setoid (Dart F) :=
  Relation.EqvGen.setoid (StrandStep R)

/-- **The strands of the medial graph**: classes of corners of the rotation system, a corner
being named by the dart that it follows. -/
abbrev MedialStrand := Quotient (strandSetoid R)

noncomputable instance : Fintype (MedialStrand R) := Fintype.ofFinite _

/-- The strand through the corner `a`. -/
def strandOf (a : Dart F) : MedialStrand R :=
  Quotient.mk (strandSetoid R) a

omit [Fintype W] [DecidableEq W] [Fintype F] in
theorem strandOf_reverse (a : Dart F) : strandOf R (reversePerm F a) = strandOf R a :=
  (Quotient.sound (s := strandSetoid R) (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm

omit [Fintype W] [DecidableEq W] [Fintype F] in
theorem strandOf_turn (a : Dart F) : strandOf R (strandTurn R a) = strandOf R a :=
  (Quotient.sound (s := strandSetoid R) (Relation.EqvGen.rel _ _ (Or.inr rfl))).symm

/-- The first branch through the middle of `e`: the strand of the corner `(e, true)`. -/
def firstBranch (e : F) : MedialStrand R :=
  strandOf R (e, true)

/-- The second branch through the middle of `e`: the strand of the corner `σ⁻¹ (e, true)`. -/
def secondBranch (e : F) : MedialStrand R :=
  strandOf R (R.rotation.symm (e, true))

omit [Fintype W] [DecidableEq W] [Fintype F] in
theorem strandOf_eq_firstBranch (a : Dart F) : strandOf R a = firstBranch R a.1 := by
  obtain ⟨e, b⟩ := a
  cases b
  · exact strandOf_reverse R (e, true)
  · rfl

omit [Fintype W] [DecidableEq W] [Fintype F] in
theorem strandOf_symm_eq_secondBranch (a : Dart F) :
    strandOf R (R.rotation.symm a) = secondBranch R a.1 := by
  obtain ⟨e, b⟩ := a
  cases b
  · have h : strandTurn R (R.rotation.symm (e, true)) = R.rotation.symm (e, false) := by
      simp only [strandTurn, Equiv.apply_symm_apply]
      rfl
    rw [← h, strandOf_turn]
    rfl
  · rfl

/-- The edge set of a set of strands: the edges at whose middle exactly one of the two branches
lies in the set. -/
def strandCut (T : MedialStrand R → ZMod 2) (e : F) : ZMod 2 :=
  T (firstBranch R e) + T (secondBranch R e)

omit [Fintype W] [DecidableEq W] [Fintype F] in
theorem strandCut_dart (T : MedialStrand R → ZMod 2) (a : Dart F) :
    strandCut R T a.1 = T (strandOf R a) + T (strandOf R (R.rotation.symm a)) := by
  rw [strandOf_eq_firstBranch, strandOf_symm_eq_secondBranch]
  rfl

omit [Fintype W] in
/-- The edge set of a set of strands meets every vertex evenly. -/
theorem strandCut_isCycle (T : MedialStrand R → ZMod 2) :
    (K.coboundaryMatrix (ZMod 2)).transpose.mulVec (strandCut R T) = 0 := by
  funext v
  rw [coboundary_transpose_mulVec_darts]
  have h : ∑ a : Dart F, (if (K.dartPair a).1 = v then T (strandOf R (R.rotation.symm a)) else 0) =
      ∑ a : Dart F, if (K.dartPair a).1 = v then T (strandOf R a) else 0 := by
    rw [← Equiv.sum_comp R.rotation]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [R.rotation_host, Equiv.symm_apply_apply]
  have hsplit : ∑ a : Dart F, (if (K.dartPair a).1 = v then strandCut R T a.1 else 0) =
      (∑ a : Dart F, if (K.dartPair a).1 = v then T (strandOf R a) else 0) +
        ∑ a : Dart F, (if (K.dartPair a).1 = v then T (strandOf R (R.rotation.symm a)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [strandCut_dart]
    split_ifs <;> simp
  rw [hsplit, h, CharTwo.add_self_eq_zero]
  rfl

/-- An edge function meets every face evenly: its sum against every function on darts that is
constant along faces vanishes. -/
def FaceEven (x : F → ZMod 2) : Prop :=
  ∀ p : Dart F → ZMod 2, (∀ a, p (R.facePerm a) = p a) → ∑ a : Dart F, p a * x a.1 = 0

omit [Fintype W] [DecidableEq W] in
/-- The edge set of a set of strands meets every face evenly. -/
theorem strandCut_faceEven (T : MedialStrand R → ZMod 2) : FaceEven R (strandCut R T) := by
  intro p hp
  simp only [strandCut_dart, mul_add, Finset.sum_add_distrib]
  have h : ∑ a : Dart F, p a * T (strandOf R (R.rotation.symm a)) =
      ∑ a : Dart F, p a * T (strandOf R a) := by
    rw [← Equiv.sum_comp R.facePerm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hp]
    change p a * T (strandOf R (R.rotation.symm (R.rotation (reversePerm F a)))) = _
    rw [Equiv.symm_apply_apply, strandOf_reverse]
  rw [h, CharTwo.add_self_eq_zero]

/-- **Face-even edge sets are cuts.** If every cycle has a face potential, an edge function that
meets every face evenly is the cut of a vector on the vertices. -/
theorem exists_cut_of_faceEven
    (hG : ∀ x : F → ZMod 2, (K.coboundaryMatrix (ZMod 2)).transpose.mulVec x = 0 →
      Nonempty (FacePotential R x))
    (x : F → ZMod 2) (hx : FaceEven R x) :
    ∃ y : W → ZMod 2, ∀ e, y (K.src e) + y (K.dst e) = x e := by
  have horth : ∀ c, (K.coboundaryMatrix (ZMod 2)).transpose.mulVec c = 0 → x ⬝ᵥ c = 0 := by
    intro c hc
    obtain ⟨S⟩ := hG c hc
    have h := hx S.pot S.face
    rw [dotProduct, ← h, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool, ← S.cross e]
    generalize S.pot (e, true) = s
    generalize S.pot (e, false) = t
    generalize x e = z
    revert s t z
    decide
  obtain ⟨y, hy⟩ := exists_mulVec_eq_of_orthogonal (K.coboundaryMatrix (ZMod 2)) x horth
  refine ⟨y, fun e => ?_⟩
  have h := congrFun hy e
  rw [coboundaryMatrix_apply, zmod2_sub_eq_add] at h
  exact h

section Jump

variable {R}

omit [Fintype W] [DecidableEq W] [Fintype F] in
theorem host_rotation_symm (a : Dart F) :
    (K.dartPair (R.rotation.symm a)).1 = (K.dartPair a).1 := by
  have h := R.rotation_host (R.rotation.symm a)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

omit [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq (Dart F)] in
theorem cut_dart (y : W → ZMod 2) (a : Dart F) :
    y (K.dartPair a).1 + y (K.dartPair a).2 = y (K.src a.1) + y (K.dst a.1) := by
  obtain ⟨e, b⟩ := a
  cases b
  · simp only [dartPair, Bool.false_eq_true, ite_false]
    exact add_comm _ _
  · rfl

variable (y : W → ZMod 2) (S : FacePotential R (fun e => y (K.src e) + y (K.dst e)))

omit [Fintype W] [DecidableEq W] [Fintype F] in
theorem pot_reverse (a : Dart F) :
    S.pot (reversePerm F a) = S.pot a + (y (K.src a.1) + y (K.dst a.1)) := by
  obtain ⟨e, b⟩ := a
  have hc := S.cross e
  beta_reduce at hc
  cases b
  · change S.pot (e, true) = S.pot (e, false) + (y (K.src e) + y (K.dst e))
    generalize y (K.src e) + y (K.dst e) = z at hc ⊢
    generalize S.pot (e, true) = s at hc ⊢
    generalize S.pot (e, false) = t at hc ⊢
    revert s t z
    decide
  · change S.pot (e, false) = S.pot (e, true) + (y (K.src e) + y (K.dst e))
    generalize y (K.src e) + y (K.dst e) = z at hc ⊢
    generalize S.pot (e, true) = s at hc ⊢
    generalize S.pot (e, false) = t at hc ⊢
    revert s t z
    decide

/-- The jump across the corner `a`: the value of `y` at its vertex plus the face potential at the
face in which the corner lies. -/
def cornerJump (a : Dart F) : ZMod 2 :=
  y (K.dartPair a).1 + S.pot (R.rotation a)

omit [Fintype W] [DecidableEq W] [Fintype F] in
theorem cornerJump_reverse (a : Dart F) : cornerJump y S (reversePerm F a) = cornerJump y S a := by
  unfold cornerJump
  have hf : R.rotation (reversePerm F a) = R.facePerm a := rfl
  rw [hf, S.face, S.rotation, dartPair_reverse_fst]
  rw [← cut_dart y a]
  have := CharTwo.add_self_eq_zero (y (K.dartPair a).1)
  linear_combination -this

omit [Fintype W] [DecidableEq W] [Fintype F] in
theorem cornerJump_turn (a : Dart F) : cornerJump y S (strandTurn R a) = cornerJump y S a := by
  unfold cornerJump strandTurn
  rw [Equiv.apply_symm_apply, host_rotation_symm, dartPair_reverse_fst, pot_reverse,
    ← R.rotation_host a, ← cut_dart y (R.rotation a)]
  have := CharTwo.add_self_eq_zero (y (K.dartPair (R.rotation a)).2)
  linear_combination this

/-- The jump as a function on strands. -/
def strandJump : MedialStrand R → ZMod 2 :=
  Quotient.lift (s := strandSetoid R) (cornerJump y S) fun a b h => by
    induction h with
    | rel a b hr =>
      rcases hr with rfl | rfl
      · exact (cornerJump_reverse y S a).symm
      · exact (cornerJump_turn y S a).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [Fintype W] [DecidableEq W] [Fintype F] in
theorem strandCut_strandJump (e : F) :
    y (K.src e) + y (K.dst e) = strandCut R (strandJump y S) e := by
  unfold strandCut firstBranch secondBranch strandOf strandJump
  simp only [Quotient.lift_mk]
  unfold cornerJump
  rw [Equiv.apply_symm_apply, host_rotation_symm, S.rotation]
  have := CharTwo.add_self_eq_zero (y (K.dartPair ((e, true) : Dart F)).1 + S.pot (e, true))
  linear_combination -this

end Jump

omit [Fintype W] in
/-- **Harmonic vectors are sets of strands** (after Shank), on a rotation
system on which every cycle has a face potential. The cut of `y` meets every vertex evenly
exactly when it is the edge set of a set of strands, and every set of strands arises from some
vector. -/
theorem cycle_iff_exists_strandCut
    (hG : ∀ x : F → ZMod 2, (K.coboundaryMatrix (ZMod 2)).transpose.mulVec x = 0 →
      Nonempty (FacePotential R x))
    (y : W → ZMod 2) :
    (K.coboundaryMatrix (ZMod 2)).transpose.mulVec (fun e => y (K.src e) + y (K.dst e)) = 0 ↔
      ∃ T : MedialStrand R → ZMod 2, ∀ e, y (K.src e) + y (K.dst e) = strandCut R T e := by
  constructor
  · intro hy
    obtain ⟨S⟩ := hG _ hy
    exact ⟨strandJump y S, strandCut_strandJump y S⟩
  · rintro ⟨T, hT⟩
    have h : (fun e => y (K.src e) + y (K.dst e)) = strandCut R T := funext hT
    rw [h]
    exact strandCut_isCycle R T

/-- Every set of strands is the cut of a vector, when every cycle has a face potential. -/
theorem exists_cut_eq_strandCut
    (hG : ∀ x : F → ZMod 2, (K.coboundaryMatrix (ZMod 2)).transpose.mulVec x = 0 →
      Nonempty (FacePotential R x))
    (T : MedialStrand R → ZMod 2) :
    ∃ y : W → ZMod 2, ∀ e, y (K.src e) + y (K.dst e) = strandCut R T e :=
  exists_cut_of_faceEven R hG _ (strandCut_faceEven R T)

end SymPlGH.Paper.OrderEight
