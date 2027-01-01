module

public import SymPlGH.Geometry.PlaneRowsOfPerm
public import PlanarHom.FisherPolygonEuler

/-!
# Two roots joined to the two ends of a chord in every component

Let `G` be a plane multigraph with an edge `ζ` from `w₀` to `w₁`, and edges
`χ j` from `a j` to `b j` (`j < c`, the chords) lying in different components,
separated from each other and from `ζ` by a labelling constant along the edges.
Adding the edges `w₀ — a j` and `w₁ — b j` for all `j` keeps `G` plane
(`twoRootGraph_planar`). In a drawing, each component is drawn with the face
on one side of its chord outside; the two roots and the components form a
subdivided `K_{2,c}`.

The proof runs on the two-permutation system of plane rotation rows of `G`
together with `2c` isolated edges, by successor exchanges (`SymPlGH.Join`):

* the end of `w₀ — a j` is placed just before the chord at `a j`, the end of
  `w₁ — b j` just after the chord at `b j` (an isolated edge glued at a corner);
* the end at `w₁` is placed just before `ζ`, joining the component of the
  chord `j` to the component of the roots;
* the end at `w₀` is placed just after `ζ`; this corner and the new end lie on
  one face, read off four steps of the face permutation: the new edge, the
  chord, the edge at `w₁` and `ζ`.

The final rotation is explicit; its rows are the cycles of the rotation
(`SymPlGH.RowsOfPerm.planar_of_rotationPerm`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoRoot

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Bridge.RotationContour SymPlGH.Join SymPlGH.StarInsertion
open scoped Classical

/-- The graph with the new edges `w₀ — a j` and `w₁ — b j`. -/
def twoRootGraph {W E : Type} (G : MultiGraph W E) (w₀ w₁ : W) {c : ℕ} (a b : Fin c → W) :
    MultiGraph W (E ⊕ (Fin c ⊕ Fin c)) where
  src := Sum.elim G.src (Sum.elim (fun _ => w₀) (fun _ => w₁))
  dst := Sum.elim G.dst (Sum.elim a b)

section Joins

variable {W E : Type} [Fintype W] [Fintype E] [DecidableEq W] [DecidableEq E]
variable {G : MultiGraph W E} (R : RotationRows G) {c : ℕ} (ζ : E) (χ : Fin c → E)

/-- The points of the system: old darts and the darts of the new edges. -/
abbrev Pt (E : Type) (c : ℕ) := Dart E ⊕ ((Fin c ⊕ Fin c) × Bool)

/-- The plane rows together with `2c` isolated edges. -/
def start : PermutationSystem (Pt E c) := (rotationSystem R).sum (isoEdges (Fin c ⊕ Fin c))

/-- The chord dart at `a j`. -/
abbrev δ (j : Fin c) : Pt E c := .inl (χ j, true)
/-- The chord dart at `b j`. -/
abbrev δ' (j : Fin c) : Pt E c := .inl (χ j, false)
/-- The dart before the chord at `a j`. -/
abbrev π (j : Fin c) : Pt E c := .inl (R.rotation.symm (χ j, true))
/-- The dart of `ζ` at `w₀`. -/
abbrev ζp : Pt E c := .inl (ζ, true)
/-- The dart of `ζ` at `w₁`. -/
abbrev ζm : Pt E c := .inl (ζ, false)
/-- The dart before `ζ` at `w₁`. -/
abbrev πζ : Pt E c := .inl (R.rotation.symm (ζ, false))
/-- The end of `w₀ — a j` at `a j`. -/
abbrev xa (j : Fin c) : Pt E c := .inr (.inl j, false)
/-- The end of `w₀ — a j` at `w₀`. -/
abbrev x0 (j : Fin c) : Pt E c := .inr (.inl j, true)
/-- The end of `w₁ — b j` at `b j`. -/
abbrev yb (j : Fin c) : Pt E c := .inr (.inr j, false)
/-- The end of `w₁ — b j` at `w₁`. -/
abbrev y1 (j : Fin c) : Pt E c := .inr (.inr j, true)

/-- Gluing the two new edges of the chord `j` at its two ends. -/
def stepA (S : PermutationSystem (Pt E c)) (j : Fin c) : PermutationSystem (Pt E c) :=
  join (join S (π R χ j) (xa j)) (δ' χ j) (yb j)

/-- The first phase: the new edges glued at the chords `j < k`. -/
def phaseA : ℕ → PermutationSystem (Pt E c)
  | 0 => start R
  | k + 1 => if h : k < c then stepA R χ (phaseA k) ⟨k, h⟩ else phaseA k

/-- The dart at `w₁` before which the new edge `j` is placed. -/
def pz (j : Fin c) : Pt E c := if h : j.val = 0 then πζ R ζ else y1 ⟨j.val - 1, by omega⟩

/-- Joining the new edges of the chord `j` at the two roots. -/
def stepB (S : PermutationSystem (Pt E c)) (j : Fin c) : PermutationSystem (Pt E c) :=
  join (join S (pz R ζ j) (y1 j)) (ζp ζ) (x0 j)

/-- The second phase: the chords `j < k` joined at the roots. -/
def phaseB : ℕ → PermutationSystem (Pt E c)
  | 0 => phaseA R χ c
  | k + 1 => if h : k < c then stepB R ζ (phaseB k) ⟨k, h⟩ else phaseB k

/-- Joining keeps the right permutation. -/
theorem join_right' (S : PermutationSystem (Pt E c)) (p q : Pt E c) : (join S p q).right = S.right := rfl

/-- Phase A keeps the right permutation. -/
theorem phaseA_right (k : ℕ) : (phaseA R χ k).right = (start R).right := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [phaseA]
    split_ifs
    · exact ih
    · exact ih

/-- Phase B keeps the right permutation. -/
theorem phaseB_right (k : ℕ) : (phaseB R ζ χ k).right = (start R).right := by
  induction k with
  | zero => exact phaseA_right R χ c
  | succ k ih =>
    simp only [phaseB]
    split_ifs
    · exact ih
    · exact ih

/-- The starting right permutation reverses old darts. -/
theorem start_right_inl (d : Dart E) : (start (c := c) R).right (.inl d) = .inl (reversePerm E d) := rfl

/-- The right permutation of the starting system flips the Boolean of a new dart: it sends `(x, s)`
    to `(x, !s)`. -/
theorem start_right_inr (x : Fin c ⊕ Fin c) (s : Bool) :
    (start (c := c) R).right (.inr (x, s)) = .inr (x, !s) := by
  change Sum.inr ((isoEdges (Fin c ⊕ Fin c)).right (x, s)) = _
  rw [isoEdges_right_apply]

/-- The starting left permutation rotates old darts. -/
theorem start_left_inl (d : Dart E) : (start (c := c) R).left (.inl d) = .inl (R.rotation d) := rfl

/-- The starting left permutation fixes new darts. -/
theorem start_left_inr (x : (Fin c ⊕ Fin c) × Bool) : (start (c := c) R).left (.inr x) = .inr x := rfl

/-! ### Hosts and labels -/

variable (lab : W → ℕ) (hlab : ∀ e, lab (G.src e) = lab (G.dst e)) (hζ : lab (G.src ζ) = c)
  (hχ : ∀ j, lab (G.src (χ j)) = j) (hloop : ∀ j, G.src (χ j) ≠ G.dst (χ j)) (hroots : G.src ζ ≠ G.dst ζ)

/-- The inverse rotation keeps the host. -/
theorem host_symm (d : Dart E) : (G.dartPair (R.rotation.symm d)).1 = (G.dartPair d).1 := by
  have := RotationRows.rotation_host R (R.rotation.symm d)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- The host of the true dart of an edge is its source. -/
theorem host_true (e : E) : (G.dartPair (e, true)).1 = G.src e := by simp [MultiGraph.dartPair]

/-- The host of the false dart of an edge is its target. -/
theorem host_false (e : E) : (G.dartPair (e, false)).1 = G.dst e := by simp [MultiGraph.dartPair]

include hlab hχ hloop in
/-- The darts `π i` and `δ' j` differ. -/
theorem π_ne_δ' (i j : Fin c) : π R χ i ≠ δ' χ j := by
  intro h
  have h' := congrArg (fun z => (G.dartPair z).1) (Sum.inl_injective h)
  simp only [host_symm, host_true, host_false] at h'
  by_cases hij : i = j
  · subst hij; exact hloop i h'
  · have := congrArg lab h'
    rw [hχ, ← hlab, hχ] at this
    exact hij (Fin.ext this)

include hχ in
/-- The darts `π i` and `π j` differ for `i ≠ j`. -/
theorem π_ne_π {i j : Fin c} (hij : i ≠ j) : π R χ i ≠ π R χ j := by
  intro h
  have h' := congrArg (fun z => lab (G.dartPair z).1) (Sum.inl_injective h)
  simp only [host_symm, host_true, hχ] at h'
  exact hij (Fin.ext h')

include hlab hχ in
/-- The darts `δ' i` and `δ' j` differ for `i ≠ j`. -/
theorem δ'_ne_δ' {i j : Fin c} (hij : i ≠ j) : δ' (E := E) χ i ≠ δ' χ j := by
  intro h
  have h' := congrArg (fun z => lab (G.dartPair z).1) (Sum.inl_injective h)
  simp only [host_false, ← hlab, hχ] at h'
  exact hij (Fin.ext h')

include hlab hζ hχ in
/-- The darts `π j` and `ζp` differ. -/
theorem π_ne_ζp (j : Fin c) : π R χ j ≠ ζp ζ := by
  intro h
  have h' := congrArg (fun z => lab (G.dartPair z).1) (Sum.inl_injective h)
  simp only [host_symm, host_true, hχ, hζ] at h'
  exact absurd h' (ne_of_lt j.isLt)

include hlab hζ hχ in
/-- The darts `π j` and `πζ` differ. -/
theorem π_ne_πζ (j : Fin c) : π R χ j ≠ πζ R ζ := by
  intro h
  have h' := congrArg (fun z => lab (G.dartPair z).1) (Sum.inl_injective h)
  simp only [host_symm, host_true, host_false, hχ, ← hlab, hζ] at h'
  exact absurd h' (ne_of_lt j.isLt)

include hlab hζ hχ in
/-- The darts `δ' j` and `ζp` differ. -/
theorem δ'_ne_ζp (j : Fin c) : δ' (E := E) χ j ≠ ζp ζ := by
  intro h
  have h' := congrArg (fun z => lab (G.dartPair z).1) (Sum.inl_injective h)
  simp only [host_true, host_false, ← hlab, hχ, hζ] at h'
  exact absurd h' (ne_of_lt j.isLt)

include hlab hζ hχ in
/-- The darts `δ' j` and `πζ` differ. -/
theorem δ'_ne_πζ (j : Fin c) : δ' (E := E) χ j ≠ πζ R ζ := by
  intro h
  have h' := congrArg (fun z => lab (G.dartPair z).1) (Sum.inl_injective h)
  simp only [host_symm, host_false, ← hlab, hχ, hζ] at h'
  exact absurd h' (ne_of_lt j.isLt)

include hroots in
/-- The darts `ζp` and `πζ` differ. -/
theorem ζp_ne_πζ : ζp (c := c) ζ ≠ πζ R ζ := by
  intro h
  have h' := congrArg (fun z => (G.dartPair z).1) (Sum.inl_injective h)
  simp only [host_symm, host_true, host_false] at h'
  exact hroots h'

/-! ### The values of the joins -/

/-- A step of phase A keeps the left successor of every dart other than `π k`, `xa k`, `δ' k` and
    `yb k`. -/
theorem stepA_left_other (S : PermutationSystem (Pt E c)) (k : Fin c) {z : Pt E c}
    (h1 : z ≠ π R χ k) (h2 : z ≠ xa k) (h3 : z ≠ δ' χ k) (h4 : z ≠ yb k) :
    (stepA R χ S k).left z = S.left z := by
  simp only [stepA, join_left_apply, h1, h2, h3, h4, ite_false]

include hlab hχ hloop in
/-- The phase A step at `k` sends `π k` to the old image of `xa k`. -/
theorem stepA_left_π (S : PermutationSystem (Pt E c)) (k : Fin c) :
    (stepA R χ S k).left (π R χ k) = S.left (xa k) := by
  have h := π_ne_δ' R χ lab hlab hχ hloop k k
  simp only [stepA, join_left_apply, h, ite_false]
  simp

/-- The phase A step at `k` sends `xa k` to the old image of `π k`. -/
theorem stepA_left_xa (S : PermutationSystem (Pt E c)) (k : Fin c) :
    (stepA R χ S k).left (xa k) = S.left (π R χ k) := by
  simp only [stepA, join_left_apply]
  simp

/-- The phase A step at `k` sends `δ' k` to the image of `yb k` after joining `π k` and `xa k`. -/
theorem stepA_left_δ' (S : PermutationSystem (Pt E c)) (k : Fin c) :
    (stepA R χ S k).left (δ' χ k) = (join S (π R χ k) (xa k)).left (yb k) := by
  simp only [stepA, join_left_apply]
  simp

/-- Joining at `π k` and `xa k` keeps the left successor of `yb k`. -/
theorem join_left_yb (S : PermutationSystem (Pt E c)) (k : Fin c) :
    (join S (π R χ k) (xa k)).left (yb k) = S.left (yb k) := by
  simp only [join_left_apply]
  simp

/-- A step of phase A at `k` sends `yb k` to the image of `δ' χ k` under the join of `π R χ k` and
    `xa k`. -/
theorem stepA_left_yb (S : PermutationSystem (Pt E c)) (k : Fin c) :
    (stepA R χ S k).left (yb k) = (join S (π R χ k) (xa k)).left (δ' χ k) := by
  simp only [stepA, join_left_apply]
  simp

include hlab hχ hloop in
/-- Joining at `π k` and `xa k` keeps the left successor of `δ' k`. -/
theorem join_left_δ' (S : PermutationSystem (Pt E c)) (k : Fin c) :
    (join S (π R χ k) (xa k)).left (δ' χ k) = S.left (δ' χ k) := by
  have h := (π_ne_δ' R χ lab hlab hχ hloop k k).symm
  simp only [join_left_apply, h, ite_false]
  simp

/-- A step of phase B keeps the left successor of every dart other than `pz k`, `y1 k`, `ζp` and
    `x0 k`. -/
theorem stepB_left_other (S : PermutationSystem (Pt E c)) (k : Fin c) {z : Pt E c}
    (h1 : z ≠ pz R ζ k) (h2 : z ≠ y1 k) (h3 : z ≠ ζp ζ) (h4 : z ≠ x0 k) :
    (stepB R ζ S k).left z = S.left z := by
  simp only [stepB, join_left_apply, h1, h2, h3, h4, ite_false]

/-- The darts `pz k` and `x0 j` differ. -/
theorem pz_ne_x0 (k j : Fin c) : pz R ζ k ≠ x0 j := by
  unfold pz; split_ifs <;> simp

/-- The darts `pz k` and `y1 k` differ. -/
theorem pz_ne_y1 (k : Fin c) : pz R ζ k ≠ y1 k := by
  unfold pz; split_ifs with h
  · simp
  · intro e
    have e' := congrArg Prod.fst (Sum.inr_injective e)
    have := congrArg Fin.val (Sum.inr_injective e')
    simp at this; omega

include hroots in
/-- The darts `pz k` and `ζp` differ. -/
theorem pz_ne_ζp (k : Fin c) : pz R ζ k ≠ ζp ζ := by
  unfold pz; split_ifs
  · exact (ζp_ne_πζ R ζ hroots).symm
  · simp

include hroots in
/-- The phase B step at `k` sends `pz k` to the old image of `y1 k`. -/
theorem stepB_left_pz (S : PermutationSystem (Pt E c)) (k : Fin c) :
    (stepB R ζ S k).left (pz R ζ k) = S.left (y1 k) := by
  have h1 := pz_ne_ζp R ζ hroots k
  have h2 := pz_ne_x0 R ζ k k
  simp only [stepB, join_left_apply, h1, h2, ite_false, ite_true]

/-- The phase B step at `k` sends `y1 k` to the old image of `pz k`. -/
theorem stepB_left_y1 (S : PermutationSystem (Pt E c)) (k : Fin c) :
    (stepB R ζ S k).left (y1 k) = S.left (pz R ζ k) := by
  have h := (pz_ne_y1 R ζ k).symm
  simp only [stepB, join_left_apply, h, ite_false, ite_true]
  simp

/-- The phase B step at `k` sends `ζp` to the old image of `x0 k`. -/
theorem stepB_left_ζp (S : PermutationSystem (Pt E c)) (k : Fin c) :
    (stepB R ζ S k).left (ζp ζ) = S.left (x0 k) := by
  have h := (pz_ne_x0 R ζ k k).symm
  simp only [stepB, join_left_apply, h, ite_false, ite_true]
  simp

include hroots in
/-- The phase B step at `k` sends `x0 k` to the old image of `ζp`. -/
theorem stepB_left_x0 (S : PermutationSystem (Pt E c)) (k : Fin c) :
    (stepB R ζ S k).left (x0 k) = S.left (ζp ζ) := by
  have h := (pz_ne_ζp R ζ hroots k).symm
  simp only [stepB, join_left_apply, h, ite_false, ite_true]
  simp

/-! ### The first phase -/

/-- For `j ≠ k`, `j < k + 1` exactly when `j < k`. -/
theorem lt_succ_iff_of_ne {j k : ℕ} (h : j ≠ k) : (j < k + 1) = (j < k) := by
  apply propext; constructor <;> intro <;> omega

include hlab hχ hloop in
/-- After phase A with `k` steps, the left permutation sends the first `k` of the `yb` points to
    the rotations of their darts, fixes the other `yb`, all `x0` and `y1` points, and sends each
    untouched dart to its rotation. -/
theorem phaseA_values (k : ℕ) (hk : k ≤ c) :
    (∀ j : Fin c, (phaseA R χ k).left (π R χ j) = if j.val < k then xa j else δ χ j) ∧
    (∀ j : Fin c, (phaseA R χ k).left (xa j) = if j.val < k then δ χ j else xa j) ∧
    (∀ j : Fin c, (phaseA R χ k).left (δ' χ j) =
      if j.val < k then yb j else .inl (R.rotation (χ j, false))) ∧
    (∀ j : Fin c, (phaseA R χ k).left (yb j) =
      if j.val < k then .inl (R.rotation (χ j, false)) else yb j) ∧
    (∀ j : Fin c, (phaseA R χ k).left (x0 j) = x0 j) ∧
    (∀ j : Fin c, (phaseA R χ k).left (y1 j) = y1 j) ∧
    (∀ d : Dart E, (∀ j, (.inl d : Pt E c) ≠ π R χ j) → (∀ j, (.inl d : Pt E c) ≠ δ' χ j) →
      (phaseA R χ k).left (.inl d) = .inl (R.rotation d)) := by
  induction k with
  | zero =>
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun d _ _ => ?_⟩ <;>
      simp [phaseA, start_left_inl, start_left_inr]
  | succ k ih =>
    have hkc : k < c := by omega
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih (by omega)
    let K : Fin c := ⟨k, hkc⟩
    have hA : phaseA R χ (k + 1) = stepA R χ (phaseA R χ k) K := by
      simp only [phaseA, hkc, ↓reduceDIte]; rfl
    rw [hA]
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun d h1 h2 => ?_⟩
    · by_cases hj : j = K
      · subst hj
        rw [stepA_left_π R χ lab hlab hχ hloop, i2]
        simp [K]
      · have hjv : j.val ≠ k := fun e => hj (Fin.ext e)
        rw [stepA_left_other R χ _ K (π_ne_π R χ lab hχ hj) (by simp) (π_ne_δ' R χ lab hlab hχ hloop j K)
          (by simp), i1]
        simp only [lt_succ_iff_of_ne hjv]
    · by_cases hj : j = K
      · subst hj
        rw [stepA_left_xa, i1]
        simp [K]
      · have hjv : j.val ≠ k := fun e => hj (Fin.ext e)
        rw [stepA_left_other R χ _ K (by simp) (by simp [hj]) (by simp) (by simp), i2]
        simp only [lt_succ_iff_of_ne hjv]
    · by_cases hj : j = K
      · subst hj
        rw [stepA_left_δ', join_left_yb, i4]
        simp [K]
      · have hjv : j.val ≠ k := fun e => hj (Fin.ext e)
        rw [stepA_left_other R χ _ K (π_ne_δ' R χ lab hlab hχ hloop K j).symm (by simp)
          (δ'_ne_δ' χ lab hlab hχ hj) (by simp), i3]
        simp only [lt_succ_iff_of_ne hjv]
    · by_cases hj : j = K
      · subst hj
        rw [stepA_left_yb, join_left_δ' R χ lab hlab hχ hloop, i3]
        simp [K]
      · have hjv : j.val ≠ k := fun e => hj (Fin.ext e)
        rw [stepA_left_other R χ _ K (by simp) (by simp) (by simp) (by simp [hj]), i4]
        simp only [lt_succ_iff_of_ne hjv]
    · rw [stepA_left_other R χ _ K (by simp) (by simp) (by simp) (by simp), i5]
    · rw [stepA_left_other R χ _ K (by simp) (by simp) (by simp) (by simp), i6]
    · rw [stepA_left_other R χ _ K (h1 K) (by simp) (h2 K) (by simp), i7 d h1 h2]

/-! ### The second phase -/

/-- The dart `pz (j + 1)` is `y1 j`. -/
theorem pz_succ (j : ℕ) (h : j + 1 < c) : pz R ζ ⟨j + 1, h⟩ = y1 ⟨j, by omega⟩ := by simp [pz]

include hlab hζ hχ hloop hroots in
/-- After phase B with `k` steps, the left permutation threads the root point and the first `k` of
    the `y1` points in order towards `ζm`, and agrees with phase A off the special points. -/
theorem phaseB_values (k : ℕ) (hk : k ≤ c) :
    ((phaseB R ζ χ k).left (ζp ζ) =
      if h : 0 < k then x0 ⟨k - 1, by omega⟩ else .inl (R.rotation (ζ, true))) ∧
    (∀ j : Fin c, (phaseB R ζ χ k).left (x0 j) =
      if j.val < k then (if j.val = 0 then .inl (R.rotation (ζ, true)) else x0 ⟨j.val - 1, by omega⟩)
      else x0 j) ∧
    ((phaseB R ζ χ k).left (πζ R ζ) = if h : 0 < k then y1 ⟨0, by omega⟩ else ζm ζ) ∧
    (∀ j : Fin c, (phaseB R ζ χ k).left (y1 j) =
      if j.val < k then (if h : j.val + 1 < k then y1 ⟨j.val + 1, by omega⟩ else ζm ζ) else y1 j) ∧
    (∀ z : Pt E c, z ≠ ζp ζ → z ≠ πζ R ζ → (∀ j, z ≠ x0 j) → (∀ j, z ≠ y1 j) →
      (phaseB R ζ χ k).left z = (phaseA R χ c).left z) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := phaseA_values R χ lab hlab hχ hloop c le_rfl
  induction k with
  | zero =>
    refine ⟨?_, fun j => ?_, ?_, fun j => ?_, fun z _ _ _ _ => rfl⟩
    · change (phaseA R χ c).left (ζp ζ) = _
      rw [a7 _ (fun j => (π_ne_ζp R ζ χ lab hlab hζ hχ j).symm) (fun j => (δ'_ne_ζp ζ χ lab hlab hζ hχ j).symm)]
      simp
    · change (phaseA R χ c).left (x0 j) = _
      rw [a5]; simp
    · change (phaseA R χ c).left (πζ R ζ) = _
      rw [a7 _ (fun j => (π_ne_πζ R ζ χ lab hlab hζ hχ j).symm) (fun j => (δ'_ne_πζ R ζ χ lab hlab hζ hχ j).symm)]
      simp
    · change (phaseA R χ c).left (y1 j) = _
      rw [a6]; simp
  | succ k ih =>
    have hkc : k < c := by omega
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega)
    let K : Fin c := ⟨k, hkc⟩
    have hB : phaseB R ζ χ (k + 1) = stepB R ζ (phaseB R ζ χ k) K := by
      simp only [phaseB, hkc, ↓reduceDIte]; rfl
    rw [hB]
    refine ⟨?_, fun j => ?_, ?_, fun j => ?_, fun z h1 h2 h3 h4 => ?_⟩
    · rw [stepB_left_ζp, i2]
      simp [K]
    · by_cases hj : j = K
      · subst hj
        rw [stepB_left_x0 R ζ hroots, i1]
        by_cases k0 : k = 0
        · subst k0; simp [K]
        · have : 0 < k := Nat.pos_of_ne_zero k0
          simp [K, k0, this]
      · have hjv : j.val ≠ k := fun e => hj (Fin.ext e)
        rw [stepB_left_other R ζ _ K (pz_ne_x0 R ζ K j).symm (by simp) (by simp) (by simp [hj]), i2]
        simp only [lt_succ_iff_of_ne hjv]
    · by_cases k0 : k = 0
      · have e : pz R ζ K = πζ R ζ := by simp [pz, K, k0]
        rw [← e, stepB_left_pz R ζ hroots, i4]
        simp [K, k0]
      · have e : pz R ζ K = y1 ⟨k - 1, by omega⟩ := by simp [pz, K, k0]
        rw [stepB_left_other R ζ _ K (by rw [e]; simp) (by simp) (ζp_ne_πζ R ζ hroots).symm (by simp), i3]
        have : 0 < k := Nat.pos_of_ne_zero k0
        simp [this]
    · by_cases hj : j = K
      · subst hj
        rw [stepB_left_y1]
        by_cases k0 : k = 0
        · have e : pz R ζ K = πζ R ζ := by simp [pz, K, k0]
          rw [e, i3]
          simp [K, k0]
        · have e : pz R ζ K = y1 ⟨k - 1, by omega⟩ := by simp [pz, K, k0]
          rw [e, i4]
          have : k - 1 < k := by omega
          simp [K, this, show ¬ (k - 1 + 1 < k) by omega]
      · have hjv : j.val ≠ k := fun e => hj (Fin.ext e)
        by_cases hjk : j.val + 1 = k
        · have e : pz R ζ K = y1 j := by
            have k0 : k ≠ 0 := by omega
            simp only [pz, K, k0, ↓reduceDIte]
            congr 2; omega
          rw [← e, stepB_left_pz R ζ hroots, e, i4]
          simp only [lt_irrefl, ↓reduceIte, K]
          have h1 : j.val < k + 1 := by omega
          have h2 : j.val + 1 < k + 1 := by omega
          simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
          congr 2; omega
        · have hne : y1 j ≠ pz R ζ K := by
            unfold pz
            split_ifs with k0
            · simp
            · intro e
              have := congrArg Fin.val (Sum.inr_injective (congrArg Prod.fst (Sum.inr_injective e)))
              simp only [K] at this; omega
          rw [stepB_left_other R ζ _ K hne (by simp [hj]) (by simp) (by simp), i4]
          by_cases hlt : j.val < k
          · have h1 : j.val < k + 1 := by omega
            by_cases hlt2 : j.val + 1 < k
            · have h2 : j.val + 1 < k + 1 := by omega
              simp [hlt, h1, hlt2, h2]
            · omega
          · have h1 : ¬ j.val < k + 1 := by omega
            simp [hlt, h1]
    · have hz1 : z ≠ pz R ζ K := by
        unfold pz; split_ifs
        · exact h2
        · exact h4 _
      rw [stepB_left_other R ζ _ K hz1 (h4 K) h1 (h3 K), i5 z h1 h2 h3 h4]

/-! ### Labels of the components -/

/-- The label of a point: the label of its host for an old dart, `j` for the
darts of the new edges of the chord `j`. -/
def idx (G : MultiGraph W E) (lab : W → ℕ) : Pt E c → ℕ
  | .inl d => lab (G.dartPair d).1
  | .inr (.inl j, _) => j.val
  | .inr (.inr j, _) => j.val

/-- Merging two equal labels leaves the labelling unchanged. -/
theorem merge_eq_self {α : Type} (L : α → ℕ) {a b : α} (h : L a = L b) : merge L a b = L := by
  funext d; simp only [merge]; split_ifs with hd
  · rw [hd, h]
  · rfl

include hlab in
/-- The index labelling `idx G lab` respects the starting system of `R`. -/
theorem respects_start : Respects (start (c := c) R) (idx G lab) := by
  refine ⟨?_, ?_⟩
  · rintro (d | ⟨x | x, s⟩)
    · change lab (G.dartPair (R.rotation d)).1 = lab (G.dartPair d).1
      rw [RotationRows.rotation_host]
    · rfl
    · rfl
  · rintro (⟨e, s⟩ | ⟨x | x, s⟩)
    · change lab (G.dartPair (e, !s)).1 = lab (G.dartPair (e, s)).1
      cases s <;> simp [MultiGraph.dartPair, hlab]
    · rw [start_right_inr]; rfl
    · rw [start_right_inr]; rfl

/-- Joining respects the merged labelling. -/
theorem respects_join {S : PermutationSystem (Pt E c)} {L : Pt E c → ℕ} (h : Respects S L) (p q : Pt E c) :
    Respects (join S p q) (merge L (S.left p) (S.left q)) :=
  h.swapLeft (S.left p) (S.left q)

include hlab hχ in
/-- The index of `π j` is `j`. -/
theorem idx_π (j : Fin c) : idx G lab (π R χ j) = j.val := by
  simp [idx, host_symm, host_true, hχ]

include hlab hχ in
/-- The index of `δ' j` is `j`. -/
theorem idx_δ' (j : Fin c) : idx G lab (δ' χ j) = j.val := by
  simp [idx, host_false, ← hlab, hχ]

include hlab hζ in
/-- The index of `πζ` is `c`. -/
theorem idx_πζ : idx (c := c) G lab (πζ R ζ) = c := by
  simp [idx, host_symm, host_false, ← hlab, hζ]

include hlab hζ in
/-- The index of `ζp` is `c`. -/
theorem idx_ζp : idx (c := c) G lab (ζp ζ) = c := by
  simp [idx, host_true, hζ]

include hlab hχ hloop in
/-- Phase A respects the index labelling. -/
theorem respects_phaseA (k : ℕ) (hk : k ≤ c) : Respects (phaseA R χ k) (idx G lab) := by
  induction k with
  | zero => exact respects_start R lab hlab
  | succ k ih =>
    have hkc : k < c := by omega
    have r := ih (by omega)
    let K : Fin c := ⟨k, hkc⟩
    have hA : phaseA R χ (k + 1) = stepA R χ (phaseA R χ k) K := by
      simp only [phaseA, hkc, ↓reduceDIte]; rfl
    rw [hA]
    have r1 := respects_join r (π R χ K) (xa K)
    rw [merge_eq_self _ (by rw [r.1, r.1, idx_π R χ lab hlab hχ]; rfl)] at r1
    have r2 := respects_join r1 (δ' χ K) (yb K)
    rw [merge_eq_self _ (by rw [r1.1, r1.1, idx_δ' χ lab hlab hχ]; rfl)] at r2
    exact r2

/-- The labels after the chords `j < k` are joined at the roots: their labels
become `c`. -/
def idxB (G : MultiGraph W E) (lab : W → ℕ) (k : ℕ) (z : Pt E c) : ℕ :=
  if idx G lab z < k then c else idx G lab z

include hlab hζ hχ hloop in
/-- Phase B respects the phase B labelling. -/
theorem respects_phaseB (k : ℕ) (hk : k ≤ c) : Respects (phaseB R ζ χ k) (idxB G lab k) := by
  induction k with
  | zero =>
    have : idxB (c := c) G lab 0 = idx G lab := by funext z; simp [idxB]
    rw [this]
    exact respects_phaseA R χ lab hlab hχ hloop c le_rfl
  | succ k ih =>
    have hkc : k < c := by omega
    have r := ih (by omega)
    let K : Fin c := ⟨k, hkc⟩
    have hB : phaseB R ζ χ (k + 1) = stepB R ζ (phaseB R ζ χ k) K := by
      simp only [phaseB, hkc, ↓reduceDIte]; rfl
    rw [hB]
    have r1 := respects_join r (pz R ζ K) (y1 K)
    have lp : idxB G lab k (pz R ζ K) = c := by
      unfold pz; split_ifs with k0
      · simp [idxB, idx_πζ R ζ lab hlab hζ]
      · have k0' : k ≠ 0 := k0
        simp only [idxB, idx]
        exact ite_eq_left_of_eq_true _ _ (eq_true (by simp only [K]; omega))
    have lq : idxB G lab k (y1 K) = k := by simp [idxB, idx, K]
    have e1 : merge (idxB G lab k) ((phaseB R ζ χ k).left (pz R ζ K)) ((phaseB R ζ χ k).left (y1 K)) =
        idxB G lab (k + 1) := by
      funext z
      simp only [merge]
      rw [r.1 (pz R ζ K), r.1 (y1 K), lp, lq]
      simp only [idxB]
      split_ifs <;> omega
    rw [e1] at r1
    have r2 := respects_join r1 (ζp ζ) (x0 K)
    rw [merge_eq_self _ (by
      rw [r1.1, r1.1]
      simp only [idxB, idx_ζp ζ lab hlab hζ]
      simp [idx, K])] at r2
    exact r2

/-! ### The Euler measure along the joins -/

/-- A fixed point is only in its own cycle. -/
theorem eq_of_sameCycle_fixed {α : Type} [Finite α] {f : Equiv.Perm α} {a b : α} (h : f.SameCycle a b)
    (hb : f b = b) : a = b := by
  obtain ⟨i, hi⟩ := h
  have hb' := Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hb i
  exact (f ^ i).injective (hi.trans hb'.symm)

/-- The starting system has Euler measure zero. -/
theorem start_plane (plane : (rotationSystem R).planarEulerMeasure = 0) :
    (start (c := c) R).planarEulerMeasure = 0 :=
  sum_isoEdges_plane (rotationSystem R) (Fin c ⊕ Fin c) plane
    (fun a => by rcases a with ⟨e, s⟩; simp [rotationSystem, reversePerm])
    (fun a => by rcases a with ⟨e, s⟩; cases s <;> simp [rotationSystem, reversePerm])

include hlab hχ hloop in
/-- Phase A has Euler measure zero. -/
theorem phaseA_plane (plane : (rotationSystem R).planarEulerMeasure = 0) (k : ℕ) (hk : k ≤ c) :
    (phaseA R χ k).planarEulerMeasure = 0 := by
  induction k with
  | zero => exact start_plane R plane
  | succ k ih =>
    have hkc : k < c := by omega
    have P := ih (by omega)
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := phaseA_values R χ lab hlab hχ hloop k (by omega)
    let K : Fin c := ⟨k, hkc⟩
    have hKv : K.val = k := rfl
    have hA : phaseA R χ (k + 1) = stepA R χ (phaseA R χ k) K := by
      simp only [phaseA, hkc, ↓reduceDIte]; rfl
    rw [hA]
    have hr := phaseA_right R χ k
    have P1 := join_plane_isolated (phaseA R χ k) P (p := π R χ K) (e₁ := xa K) (e₂ := x0 K)
      (by rw [a2]; simp [hKv]) (by rw [a5]) (by rw [hr, start_right_inr]; rfl) (by rw [hr, start_right_inr]; rfl)
      (by rw [a1]; simp [hKv]) (by rw [a1]; simp [hKv])
    exact join_plane_isolated _ P1 (p := δ' χ K) (e₁ := yb K) (e₂ := y1 K)
      (by rw [join_left_yb, a4]; simp [hKv]) (by simp only [join_left_apply]; simp [a6])
      (by rw [join_right', hr, start_right_inr]; rfl) (by rw [join_right', hr, start_right_inr]; rfl)
      (by rw [join_left_δ' R χ lab hlab hχ hloop, a3]; simp [hKv]) (by rw [join_left_δ' R χ lab hlab hχ hloop, a3]; simp [hKv])

include hlab hζ in
/-- The phase B index of `pz` is `c`. -/
theorem idxB_pz (k : ℕ) (K : Fin c) (hK : K.val = k) : idxB G lab k (pz R ζ K) = c := by
  unfold pz; split_ifs with k0
  · simp only [idxB, idx_πζ R ζ lab hlab hζ]
    split_ifs <;> rfl
  · simp only [idxB, idx]
    exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))

/-- The phase B index of `y1 K` is `k`. -/
theorem idxB_y1 (k : ℕ) (K : Fin c) (hK : K.val = k) : idxB G lab k (y1 K) = k := by
  simp [idxB, idx, hK]

include hlab hζ hχ hloop hroots in
/-- Phase B has Euler measure zero. -/
theorem phaseB_plane (plane : (rotationSystem R).planarEulerMeasure = 0) (k : ℕ) (hk : k ≤ c) :
    (phaseB R ζ χ k).planarEulerMeasure = 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := phaseA_values R χ lab hlab hχ hloop c le_rfl
  induction k with
  | zero => exact phaseA_plane R χ lab hlab hχ hloop plane c le_rfl
  | succ k ih =>
    have hkc : k < c := by omega
    have P := ih (by omega)
    obtain ⟨b1, b2, b3, b4, b5⟩ := phaseB_values R ζ χ lab hlab hζ hχ hloop hroots k (by omega)
    let K : Fin c := ⟨k, hkc⟩
    have hKv : K.val = k := rfl
    have hB : phaseB R ζ χ (k + 1) = stepB R ζ (phaseB R ζ χ k) K := by
      simp only [phaseB, hkc, ↓reduceDIte]; rfl
    rw [hB]
    set S := phaseB R ζ χ k with hS
    have r := respects_phaseB R ζ χ lab hlab hζ hχ hloop k (by omega)
    have P1 : (join S (pz R ζ K) (y1 K)).planarEulerMeasure = 0 := by
      apply join_plane_of_not_connected S P
      intro hc
      have := r.connected hc
      rw [r.1, r.1, idxB_pz R ζ lab hlab hζ k K rfl, idxB_y1 lab k K rfl] at this
      omega
    set S1 := join S (pz R ζ K) (y1 K) with hS1
    have hr : S1.right = (start R).right := phaseB_right R ζ χ k
    have hpz_xa : xa K ≠ pz R ζ K := by unfold pz; split_ifs <;> simp
    have hpz_δ' : δ' χ K ≠ pz R ζ K := by
      unfold pz; split_ifs
      · exact δ'_ne_πζ R ζ χ lab hlab hζ hχ K
      · simp
    have v1 : S1.left (xa K) = δ χ K := by
      rw [hS1, join_left_apply_ne _ hpz_xa (by simp), b5 _ (by simp) (by simp) (by simp) (by simp), a2]
      simp [hKv, hkc]
    have v2 : S1.left (δ' χ K) = yb K := by
      rw [hS1, join_left_apply_ne _ hpz_δ' (by simp), b5 _ (δ'_ne_ζp ζ χ lab hlab hζ hχ K)
        (δ'_ne_πζ R ζ χ lab hlab hζ hχ K) (by simp) (by simp), a3]
      simp [hKv, hkc]
    have v3 : S1.left (y1 K) = ζm ζ := by
      rw [hS1, join_left_apply_q]
      by_cases k0 : k = 0
      · have e : pz R ζ K = πζ R ζ := by simp [pz, K, k0]
        rw [e, b3]; simp [k0]
      · have e : pz R ζ K = y1 ⟨k - 1, by omega⟩ := by simp [pz, K, k0]
        rw [e, b4]
        have : k - 1 < k := by omega
        simp [this, show ¬ (k - 1 + 1 < k) by omega]
    have v4 : S1.left (x0 K) = x0 K := by
      rw [hS1, join_left_apply_ne _ (pz_ne_x0 R ζ K K).symm (by simp), b2]
      simp [hKv]
    have step : ∀ z, (S1.left * S1.right).SameCycle z ((S1.left * S1.right) z) :=
      fun z => (Equiv.Perm.SameCycle.refl _ z).apply_right
    have f1 : (S1.left * S1.right) (x0 K) = δ χ K := by
      rw [Equiv.Perm.mul_apply, hr, start_right_inr]; exact v1
    have f2 : (S1.left * S1.right) (δ χ K) = yb K := by
      rw [Equiv.Perm.mul_apply, hr, start_right_inl]; exact v2
    have f3 : (S1.left * S1.right) (yb K) = ζm ζ := by
      rw [Equiv.Perm.mul_apply, hr, start_right_inr]; exact v3
    have f4 : (S1.left * S1.right) (ζm ζ) = S1.left (ζp ζ) := by
      rw [Equiv.Perm.mul_apply, hr, start_right_inl]; rfl
    have chain : (S1.left * S1.right).SameCycle (x0 K) (S1.left (ζp ζ)) := by
      refine (step _).trans ?_
      rw [f1]; refine (step _).trans ?_
      rw [f2]; refine (step _).trans ?_
      rw [f3, ← f4]; exact step _
    apply join_plane_of_sameFace S1 P1
    · intro h
      have := eq_of_sameCycle_fixed h v4
      simp at this
    · rw [v4]; exact chain.symm

/-! ### The final rotation -/

/-- The vertex of a point in the graph with the new edges. -/
def fh (G : MultiGraph W E) (ζ : E) (χ : Fin c → E) : Pt E c → W
  | .inl d => (G.dartPair d).1
  | .inr (.inl _, true) => G.src ζ
  | .inr (.inl j, false) => G.src (χ j)
  | .inr (.inr _, true) => G.dst ζ
  | .inr (.inr j, false) => G.dst (χ j)

include hlab hζ hχ hloop hroots in
/-- After the final phase, the left permutation sends the root point to the first `y1` point (or
    `ζm` if `c = 0`), each `y1 j` to the next one (or `ζm` after the last), and each untouched dart
    to its rotation. -/
theorem final_values :
    (∀ j, (phaseB R ζ χ c).left (π R χ j) = xa j) ∧
    (∀ j, (phaseB R ζ χ c).left (xa j) = δ χ j) ∧
    (∀ j, (phaseB R ζ χ c).left (δ' χ j) = yb j) ∧
    (∀ j, (phaseB R ζ χ c).left (yb j) = .inl (R.rotation (χ j, false))) ∧
    ((phaseB R ζ χ c).left (ζp ζ) =
      if h : 0 < c then x0 ⟨c - 1, by omega⟩ else .inl (R.rotation (ζ, true))) ∧
    (∀ j : Fin c, (phaseB R ζ χ c).left (x0 j) =
      if j.val = 0 then .inl (R.rotation (ζ, true)) else x0 ⟨j.val - 1, by omega⟩) ∧
    ((phaseB R ζ χ c).left (πζ R ζ) = if h : 0 < c then y1 ⟨0, h⟩ else ζm ζ) ∧
    (∀ j : Fin c, (phaseB R ζ χ c).left (y1 j) =
      if h : j.val + 1 < c then y1 ⟨j.val + 1, h⟩ else ζm ζ) ∧
    (∀ d : Dart E, (∀ j, (.inl d : Pt E c) ≠ π R χ j) → (∀ j, (.inl d : Pt E c) ≠ δ' χ j) →
      (.inl d : Pt E c) ≠ ζp ζ → (.inl d : Pt E c) ≠ πζ R ζ →
      (phaseB R ζ χ c).left (.inl d) = .inl (R.rotation d)) := by
  obtain ⟨a1, a2, a3, a4, -, -, a7⟩ := phaseA_values R χ lab hlab hχ hloop c le_rfl
  obtain ⟨b1, b2, b3, b4, b5⟩ := phaseB_values R ζ χ lab hlab hζ hχ hloop hroots c le_rfl
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, b1, fun j => ?_, b3, fun j => ?_,
    fun d h1 h2 h3 h4 => ?_⟩
  · rw [b5 _ (π_ne_ζp R ζ χ lab hlab hζ hχ j) (π_ne_πζ R ζ χ lab hlab hζ hχ j) (by simp) (by simp), a1]
    simp
  · rw [b5 _ (by simp) (by simp) (by simp) (by simp), a2]; simp
  · rw [b5 _ (δ'_ne_ζp ζ χ lab hlab hζ hχ j) (δ'_ne_πζ R ζ χ lab hlab hζ hχ j) (by simp) (by simp), a3]
    simp
  · rw [b5 _ (by simp) (by simp) (by simp) (by simp), a4]; simp
  · rw [b2]; simp
  · rw [b4]; simp
  · rw [b5 _ h3 h4 (by simp) (by simp), a7 d h1 h2]

include hlab hζ hχ hloop hroots in
/-- The final left permutation keeps the hosts. -/
theorem final_host (z : Pt E c) : fh G ζ χ ((phaseB R ζ χ c).left z) = fh G ζ χ z := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := final_values R ζ χ lab hlab hζ hχ hloop hroots
  rcases z with d | ⟨j | j, s⟩
  · by_cases h1 : ∃ j, (.inl d : Pt E c) = π R χ j
    · obtain ⟨j, hj⟩ := h1
      rw [hj, f1]
      simp [fh, host_symm, host_true, -RotationRows.rotation_apply]
    by_cases h2 : ∃ j, (.inl d : Pt E c) = δ' χ j
    · obtain ⟨j, hj⟩ := h2
      rw [hj, f3]
      simp [fh, host_false, -RotationRows.rotation_apply]
    by_cases h3 : (.inl d : Pt E c) = ζp ζ
    · rw [h3, f5]
      split_ifs <;> simp [fh, host_true, RotationRows.rotation_host, -RotationRows.rotation_apply]
    by_cases h4 : (.inl d : Pt E c) = πζ R ζ
    · rw [h4, f7]
      split_ifs <;> simp [fh, host_symm, host_false, -RotationRows.rotation_apply]
    simp only [not_exists] at h1 h2
    rw [f9 d h1 h2 h3 h4]
    simp [fh, RotationRows.rotation_host, -RotationRows.rotation_apply]
  · cases s
    · rw [f2]; simp [fh, host_true, -RotationRows.rotation_apply]
    · rw [f6]; split_ifs <;> simp [fh, host_true, RotationRows.rotation_host, -RotationRows.rotation_apply]
  · cases s
    · rw [f4]; simp [fh, host_false, RotationRows.rotation_host, -RotationRows.rotation_apply]
    · rw [f8]; split_ifs <;> simp [fh, host_false, -RotationRows.rotation_apply]

include hlab hζ hχ hloop hroots in
/-- In the final system the darts of a host lie in one cycle. -/
theorem final_cycles (z z' : Pt E c) (h : fh G ζ χ z = fh G ζ χ z') :
    (phaseB R ζ χ c).left.SameCycle z z' := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := final_values R ζ χ lab hlab hζ hχ hloop hroots
  set L := (phaseB R ζ χ c).left with hL
  have step : ∀ x, L.SameCycle x (L x) := fun x => (Equiv.Perm.SameCycle.refl _ x).apply_right
  have s2 : ∀ (n : ℕ) (hn : n < c), L.SameCycle (x0 ⟨n, hn⟩) (.inl (R.rotation (ζ, true))) := by
    intro n
    induction n with
    | zero => intro hn; have := step (x0 ⟨0, hn⟩); rw [f6] at this; simpa using this
    | succ n ih =>
      intro hn
      have := step (x0 ⟨n + 1, hn⟩)
      rw [f6] at this
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
      exact this.trans (ih (by omega))
  have s3 : ∀ (m n : ℕ) (hn : n < c), n + m + 1 = c → L.SameCycle (y1 ⟨n, hn⟩) (ζm ζ) := by
    intro m
    induction m with
    | zero =>
      intro n hn e
      have := step (y1 ⟨n, hn⟩)
      rw [f8] at this
      simpa [show ¬ (n + 1 < c) by omega] using this
    | succ m ih =>
      intro n hn e
      have := step (y1 ⟨n, hn⟩)
      rw [f8] at this
      simp only [show n + 1 < c by omega, ↓reduceDIte] at this
      exact this.trans (ih (n + 1) (by omega) (by omega))
  have s1 : ∀ d, L.SameCycle (.inl d) (.inl (R.rotation d)) := by
    intro d
    by_cases h1 : ∃ j, (.inl d : Pt E c) = π R χ j
    · obtain ⟨j, hj⟩ := h1
      have hd : d = R.rotation.symm (χ j, true) := Sum.inl_injective hj
      have e1 := step (.inl d)
      rw [hj, f1] at e1
      have e2 := step (xa j)
      rw [f2] at e2
      rw [hj]
      simpa [hd] using e1.trans e2
    by_cases h2 : ∃ j, (.inl d : Pt E c) = δ' χ j
    · obtain ⟨j, hj⟩ := h2
      have hd : d = (χ j, false) := Sum.inl_injective hj
      have e1 := step (.inl d)
      rw [hj, f3] at e1
      have e2 := step (yb j)
      rw [f4] at e2
      rw [hj]
      simpa [hd] using e1.trans e2
    by_cases h3 : (.inl d : Pt E c) = ζp ζ
    · have hd : d = (ζ, true) := Sum.inl_injective h3
      have e1 := step (.inl d)
      rw [h3, f5] at e1
      rw [h3]
      subst hd
      split_ifs at e1 with hc
      · exact e1.trans (s2 (c - 1) (by omega))
      · exact e1
    by_cases h4 : (.inl d : Pt E c) = πζ R ζ
    · have hd : d = R.rotation.symm (ζ, false) := Sum.inl_injective h4
      have e1 := step (.inl d)
      rw [h4, f7] at e1
      rw [h4]
      subst hd
      have hr : (.inl (R.rotation (R.rotation.symm (ζ, false))) : Pt E c) = ζm ζ := by simp
      rw [hr]
      split_ifs at e1 with hc
      · exact e1.trans (s3 (c - 1) 0 hc (by omega))
      · exact e1
    simp only [not_exists] at h1 h2
    have e1 := step (.inl d)
    rwa [f9 d h1 h2 h3 h4] at e1
  have old : ∀ d d' : Dart E, (G.dartPair d).1 = (G.dartPair d').1 → L.SameCycle (.inl d) (.inl d') := by
    intro d d' hdd
    obtain ⟨n, hn⟩ := ((PlanarHom.Fisher.rotation_sameCycle_iff_host R d d').mpr hdd).exists_nat_pow_eq
    rw [← hn]
    clear hn
    induction n with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans (s1 _)
  have anchor : ∀ x : Pt E c, ∃ d : Dart E, (G.dartPair d).1 = fh G ζ χ x ∧ L.SameCycle x (.inl d) := by
    rintro (d | ⟨j | j, s⟩)
    · exact ⟨d, rfl, Equiv.Perm.SameCycle.refl _ _⟩
    · cases s
      · refine ⟨(χ j, true), by simp [fh, host_true, -RotationRows.rotation_apply], ?_⟩
        have := step (xa j); rwa [f2] at this
      · refine ⟨R.rotation (ζ, true), by simp [fh, host_true, RotationRows.rotation_host, -RotationRows.rotation_apply], s2 j.val j.isLt⟩
    · cases s
      · refine ⟨R.rotation (χ j, false), by simp [fh, host_false, RotationRows.rotation_host, -RotationRows.rotation_apply], ?_⟩
        have := step (yb j); rwa [f4] at this
      · refine ⟨(ζ, false), by simp [fh, host_false, -RotationRows.rotation_apply], s3 (c - 1 - j.val) j.val j.isLt (by omega)⟩
  obtain ⟨d, hd, hzd⟩ := anchor z
  obtain ⟨d', hd', hzd'⟩ := anchor z'
  exact hzd.trans ((old d d' (hd.trans (h.trans hd'.symm))).trans hzd'.symm)

end Joins

/-! ### Planarity -/

section Planar

variable {W E : Type} [Fintype W] [Fintype E] [DecidableEq W] [DecidableEq E]

/-- **Two roots joined to the two ends of a chord in every component keep a
plane graph plane.** The edge `ζ` runs from the root `w₀` to the root `w₁`,
the chord `χ j` from `a j` to `b j`; the labelling `lab` is constant along the
edges, `c` at the roots and `j` at the chord `j`. -/
theorem twoRootGraph_planar (G : MultiGraph W E) (plane : G.Planar) {c : ℕ} (ζ : E) (χ : Fin c → E)
    (lab : W → ℕ) (hlab : ∀ e, lab (G.src e) = lab (G.dst e)) (hζ : lab (G.src ζ) = c)
    (hχ : ∀ j, lab (G.src (χ j)) = j) (hloop : ∀ j, G.src (χ j) ≠ G.dst (χ j))
    (hroots : G.src ζ ≠ G.dst ζ) :
    (twoRootGraph G (G.src ζ) (G.dst ζ) (fun j => G.src (χ j)) (fun j => G.dst (χ j))).Planar := by
  obtain ⟨R, hR⟩ := exists_planeRows G plane
  let G' := twoRootGraph G (G.src ζ) (G.dst ζ) (fun j => G.src (χ j)) (fun j => G.dst (χ j))
  let darts : Dart (E ⊕ (Fin c ⊕ Fin c)) ≃ Pt E c := Equiv.sumProdDistrib E (Fin c ⊕ Fin c) Bool
  let L := (phaseB R ζ χ c).left
  let ρ : Equiv.Perm (Dart (E ⊕ (Fin c ⊕ Fin c))) := darts.trans (L.trans darts.symm)
  have hρ : ∀ a, darts (ρ a) = L (darts a) := fun a => by simp [ρ]
  have hostG : ∀ a, (G'.dartPair a).1 = fh G ζ χ (darts a) := by
    rintro ⟨e | j | j, s⟩ <;> cases s <;> simp [G', darts, twoRootGraph, MultiGraph.dartPair, fh]
  have host : ∀ a, (G'.dartPair (ρ a)).1 = (G'.dartPair a).1 := by
    intro a
    rw [hostG, hostG, hρ]
    exact final_host R ζ χ lab hlab hζ hχ hloop hroots _
  have cyc : ∀ a b, (G'.dartPair a).1 = (G'.dartPair b).1 → ρ.SameCycle a b := by
    intro a b hab
    rw [hostG, hostG] at hab
    obtain ⟨n, hn⟩ := (final_cycles R ζ χ lab hlab hζ hχ hloop hroots _ _ hab).exists_nat_pow_eq
    have pw : ∀ m : ℕ, darts ((ρ ^ m) a) = (L ^ m) (darts a) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hρ, ih, pow_succ', Equiv.Perm.mul_apply]
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    apply darts.injective
    rw [pw, hn]
  refine RowsOfPerm.planar_of_rotationPerm G' ρ host cyc (phaseB R ζ χ c)
    (phaseB_plane R ζ χ lab hlab hζ hχ hloop hroots hR c le_rfl) darts hρ ?_
  rintro ⟨e | j | j, s⟩ <;>
    simp [darts, phaseB_right, start_right_inl, start_right_inr, reversePerm]

end Planar

end SymPlGH.TwoRoot
