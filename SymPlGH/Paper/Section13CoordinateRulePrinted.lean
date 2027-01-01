module

public import SymPlGH.Paper.Section13StepsFamilyRuleTheorem

/-!
# Theorem 13.16 (the coordinate rule), as printed

A label wire with label set `L` is identified with `ℂ^L` by its orthonormal basis `(e_a)`; its
copying tensor is `copyMatrix L` and its vector `1` is the constant vector. A *self-passage*
(`SelfPassage P`) is a passage `P : L ⊗ L → L ⊗ L` of the wire through itself: a unitary with the
two equations (13.passage), that is `P (1 ⊗ x) = x ⊗ 1` and the naturality for the adjoint of the
copying tensor; with `P² = 1`, so that its inverse is `P` itself and is a passage too, which makes it
a passage between label wires; and with the Yang–Baxter relation (13.yb) for three passages equal to
`P`. The theorem asks in addition that `P` fix the copying tensor.

`theorem_13_14_printed`: for such a self-passage there is one linear map `Φ` from the diagrams of the
set `L` (in the copying tensor, the vector `1`, their adjoints and the exchange) with `j` inputs and
`k` outputs to the maps from `L^{⊗ j}` to `L^{⊗ k}`, for all `j, k`, that respects composition,
juxtaposition and adjoints and carries the copying tensor, `1` and the exchange to the copying
tensor, `1` and `P`; it is injective and preserves `tr (f^* g)`, so that a linear relation holds
among diagrams iff it holds among their images; and its values are linear combinations of realisable
maps if the self-passage is realisable. If a basis vector `e_a` is transparent for the self-passage,
the same holds with `e_a` among the generators, carried to `e_a`, its values being combinations of
realisable maps if `e_a` is realisable too.

The proof is that of the paper: the theorem is the case of one wire of Lemma 13.17
(`StepsFamilyRule.family_rule_basis`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.CoordinateRulePrinted

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Paper.StepsFamilyRule
open scoped Matrix

variable {L : Type} [Fintype L] [DecidableEq L]

/-- **A self-passage of a label wire that fixes the copying tensor** (Section 13.6), the wire being
`ℂ^L` in its basis: a unitary `P : L ⊗ L → L ⊗ L` with the equations (13.passage), `P (1 ⊗ x) =
x ⊗ 1` and `P (cp^* ⊗ 1) = (1 ⊗ cp^*)(P ⊗ 1)(1 ⊗ P)`, with `P² = 1`, the Yang–Baxter relation
(13.yb) with all three passages equal to `P`, and `P cp = cp`. -/
structure SelfPassage (P : Matrix (L × L) (L × L) ℂ) : Prop where
  /-- `P` is unitary. -/
  iso : Pᴴ * P = 1
  coiso : P * Pᴴ = 1
  /-- `P (1 ⊗ x) = x ⊗ 1` (the first equation of (13.passage)). -/
  ones : ∀ a, ∑ x, passageBlock P a x = 1
  /-- `P (cp^* ⊗ 1) = (1 ⊗ cp^*)(P ⊗ 1)(1 ⊗ P)` (the second equation of (13.passage)). -/
  copy : MatrixPassNatural (successiveCablePassage P P) P (coordinateCopy (C := L))ᴴ
  /-- `P² = 1`. -/
  square : P * P = 1
  /-- The Yang–Baxter relation (13.yb) with all three passages equal to `P`. -/
  yb : ProbeHalfBraid P P P
  /-- `P cp = cp`. -/
  fixesCopy : P * copyMatrix L = copyMatrix L

namespace SelfPassage

variable {P : Matrix (L × L) (L × L) ℂ}

/-- A self-passage is self-adjoint: its inverse `Pᴴ` is `P`. -/
theorem conjTranspose_eq (hP : SelfPassage P) : Pᴴ = P := by
  calc Pᴴ = Pᴴ * (P * P) := by rw [hP.square, Matrix.mul_one]
    _ = (Pᴴ * P) * P := by rw [Matrix.mul_assoc]
    _ = P := by rw [hP.iso, Matrix.one_mul]

/-- A self-passage carries both vectors `1` across: `P (e_b ⊗ 1) = 1 ⊗ e_b`, in entries. -/
theorem unitFlip (hP : SelfPassage P) (a b : L) :
    passageBlock P a b *ᵥ (fun _ : L => (1 : ℂ)) = if a = b then (fun _ : L => (1 : ℂ)) else 0 := by
  set v : L × L → ℂ := fun p => if p.2 = b then 1 else 0 with hvdef
  set u : L × L → ℂ := fun p => if p.1 = b then 1 else 0 with hudef
  have hv : P *ᵥ v = u := by
    funext q
    obtain ⟨y, c⟩ := q
    have h := congrFun (congrFun (hP.ones c) y) b
    simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply] at h
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hvdef, hudef, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact h
  have hu : P *ᵥ u = v := by
    rw [← hv, Matrix.mulVec_mulVec, hP.square, Matrix.one_mulVec]
  funext y
  have h := congrFun hu (y, a)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hvdef, hudef, mul_ite, mul_one,
    mul_zero] at h
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)] at h
  simp only [ite_true] at h
  simp only [Matrix.mulVec, dotProduct, passageBlock, mul_one]
  rw [h]
  by_cases e : a = b
  · simp [e]
  · simp [e]

/-- **The label wire with its self-passage as a family of one label wire.** -/
def oneWireFamily (hP : SelfPassage P) : CodeFamily Unit where
  X _ := L
  cross _ _ := P
  unitary _ _ := ⟨hP.iso, hP.coiso⟩
  magic _ _ := checkerboardBlockProjections_of_copyNatural P hP.iso hP.coiso hP.copy hP.ones
  unitFlip _ _ a b := hP.unitFlip a b
  opposite _ _ := hP.conjTranspose_eq.symm
  braid _ _ _ := hP.yb
  fixesCopy _ := hP.fixesCopy

end SelfPassage

/-- `e_a` is **transparent** for the passage `P`: `P (v ⊗ e_a) = e_a ⊗ v` for every `v`. -/
def TransparentBasis (P : Matrix (L × L) (L × L) ℂ) (a : L) : Prop :=
  ∀ v : L → ℂ, P *ᵥ (fun p : L × L => v p.1 * (if p.2 = a then 1 else 0)) =
    fun q : L × L => (if q.1 = a then 1 else 0) * v q.2

/-- A transparent basis vector in entries: `P (e_x ⊗ e_a) = e_a ⊗ e_x`. -/
theorem TransparentBasis.entry {P : Matrix (L × L) (L × L) ℂ} {a : L} (h : TransparentBasis P a) (x : L)
    (y : L × L) : P y (x, a) = if y = (a, x) then 1 else 0 := by
  have e := congrFun (h (fun x' => if x' = x then 1 else 0)) y
  have lhs : (P *ᵥ fun p : L × L => (if p.1 = x then (1 : ℂ) else 0) * (if p.2 = a then 1 else 0)) y
      = P y (x, a) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [lhs] at e
  rw [e]
  obtain ⟨y1, y2⟩ := y
  by_cases h1 : y1 = a <;> by_cases h2 : y2 = x <;> simp [h1, h2]

/-- **Theorem 13.16 (the coordinate rule), as printed.** Let the label wire `ℂ^L` with label set `L`
have a self-passage `P` that fixes the copying tensor. There is one linear map `Φ` from the diagrams
of the set `L` with `j` inputs and `k` outputs (the strings of `j` and `k` factors, `u` and `v`) to
the linear maps from `L^{⊗ j}` to `L^{⊗ k}`, for all `j` and `k`, that respects composition,
juxtaposition and adjoints and carries the copying tensor to the copying tensor, `1` to `1` and the
exchange to `P`; it is injective and preserves `tr (f^* g)`, so that a linear relation holds among
diagrams iff it holds among their images; its values are linear combinations of realisable maps if
the self-passage is realisable (`FamRuleStatement`). If a basis vector `e_a` is transparent for the
self-passage, the same holds with the basis vector of `a` among the generators, carried to `e_a`, the
values being linear combinations of realisable maps if `e_a` is realisable too. -/
theorem theorem_13_14_printed (P : Matrix (L × L) (L × L) ℂ) (hP : SelfPassage P) :
    FamRuleStatement (σ := Unit) (fun _ => L) (fun _ => ∅) (fun _ _ => P) ∧
      ∀ a : L, TransparentBasis P a →
        FamRuleStatement (σ := Unit) (fun _ => L) (fun _ => {a}) (fun _ _ => P) := by
  refine ⟨family_rule hP.oneWireFamily, fun a ha => ?_⟩
  refine family_rule_basis hP.oneWireFamily (fun _ => {a}) ?_
  intro s a' ha' t y x
  rw [Set.mem_singleton_iff] at ha'
  subst ha'
  exact ha.entry x y

end SymPlGH.Paper.CoordinateRulePrinted
