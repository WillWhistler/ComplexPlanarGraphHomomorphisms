module

public import SymPlGH.Paper.Section13CoordinatesTheorem
public import SymPlGH.Paper.Section13PrintedBRigidity
public import SymPlGH.Problem.FixedCouponEmptyDiagram

/-!
# The realisable maps of strings of a label wire (Theorem 13.16)

A label wire `Λ` is given by a word `u` of `a` legs and an isometric chart `J` of its basis. The
string of `k` copies of `Λ` side by side has the word `strWord u k` of `k * a` legs and the chart
`strChart J k`, the product of `k` copies of `J`. A map between strings is realisable if it is read in
these charts, up to a nonzero scalar of the field, by a placed operator (`Placed`). These maps contain
the identities (the empty gadget for the empty string, `1 ∈ Placed u u J J` for one wire), and are
closed under composition, juxtaposition and adjoints (`gadgetMaps`), so that Theorem 13.16 gives
values in the span of the realisable maps (`coordinate_rule_gadget`, `coordinate_rule_basis_gadget`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Coordinates

open SymPlGH.TwoSorted SymPlGH.TwoSorted.LabelWireRigidity MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr}

section Empty

def Section13CoordinatesRealisable.emptyCode : GraphCode := ⟨0, 0, []⟩
open Section13CoordinatesRealisable

def Section13CoordinatesRealisable.emptyPlane : PlaneInput := by
  have valid : emptyCode.Valid := fun e => Fin.elim0 e
  let _ : IsEmpty (Fin emptyCode.edges.length) := by dsimp [emptyCode]; infer_instance
  exact ⟨emptyCode, valid, PlanarCounting.Statement.fromPlanarHomGraph_isPlane
    (PlanarHom.MultiGraph.planar_of_isEmpty_edges
      (PlanarCounting.Statement.toPlanarHomGraph (emptyCode.toGraph valid)))⟩

def emptyGadget (R : ResiduePalette Pr) (w : Fin 0 → Bool) : ResidueBoundaryGadget R w where
  input := noFieldsInput Pr emptyPlane
  ports := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  typed i := i.elim0
  ordered := by
    let _ : IsEmpty (Fin (noFieldsInput Pr emptyPlane).graph.val.edges.length) :=
      ⟨fun e => Fin.elim0 e⟩
    refine ⟨PlanarHom.MultiGraph.edgelessDrawing _, ?_, ?_, ?_, ?_⟩
    · rintro (v | v) <;> exact Fin.elim0 v
    · intro e
      exact Fin.elim0 e
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  legal := ⟨fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩

@[instance_reducible] private def emptyUnique (X : Type*) : Unique (Fin 0 → X) :=
  ⟨⟨Fin.elim0⟩, fun _ => funext fun i => i.elim0⟩

private theorem emptyGadget_tensor (w : Fin 0 → Bool) (pins : Fin 0 → Fin l ⊕ Fin r) :
    (emptyGadget R w).tensor pins = 1 := by
  let _ := emptyUnique (Fin l)
  let _ := emptyUnique (Fin r)
  rw [ResidueBoundaryGadget.tensor, ite_eq_left (fun i => i.elim0)]
  simp only [FieldedInput.pinnedValue, weightedEdgeTableValue, emptyGadget, noFieldsInput,
    emptyPlane, emptyCode, List.length_nil]
  change (∑ x : Fin 0 → Fin l, ∑ y : Fin 0 → Fin r, _) = 1
  rw [Fintype.sum_unique (ι := Fin 0 → Fin l), Fintype.sum_unique (ι := Fin 0 → Fin r)]
  change ((∏ _ : Fin 0, _) * (∏ _ : Fin 0, _)) * (∏ _ : Fin 0, _) = 1
  simp only [Fintype.prod_empty, mul_one]

/-- The empty gadget, a placed operator from the empty word to itself with the table `1`. -/
def emptyOperator (R : ResiduePalette Pr) :
    MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool) 0 0 where
  gadget := emptyGadget R _
  entry i := i.elim0
  exit i := i.elim0

theorem emptyOperator_table (R : ResiduePalette Pr) :
    (emptyOperator R).table = 1 := by
  ext y x
  simp only [table, Matrix.of_apply, emptyOperator, emptyGadget_tensor, Matrix.one_apply]
  rw [if_pos (Subsingleton.elim _ _)]

end Empty

section Strings

variable {I : Type} [Fintype I] [DecidableEq I] {a : ℕ}

theorem pos_of_lt_mul {k p : ℕ} (h : p < k * a) : 0 < a :=
  Nat.pos_of_ne_zero (by rintro rfl; simp at h)

/-- The word of `k` copies of the word `u` side by side. -/
def strWord (u : Fin a → Bool) (k : ℕ) : Fin (k * a) → Bool :=
  fun p => u ⟨p.val % a, Nat.mod_lt _ (pos_of_lt_mul p.isLt)⟩

/-- The chart of `k` copies of the chart `J` side by side. -/
def strChart (J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ) (k : ℕ) :
    Matrix (Fin (k * a) → Fin l ⊕ Fin r) (Fin k → I) ℂ :=
  Matrix.of fun x y => ∏ i : Fin k, J (fun t => x (finProdFinEquiv (i, t))) (y i)

/-- The legs of `k * a` places as `k` blocks of `a`. -/
def blocksEquiv (C : Type) (k a : ℕ) : (Fin (k * a) → C) ≃ (Fin k → Fin a → C) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl C)).trans (Equiv.curry _ _ _)

theorem blocksEquiv_apply (C : Type) (k a : ℕ) (x : Fin (k * a) → C) (i : Fin k) (t : Fin a) :
    blocksEquiv C k a x i t = x (finProdFinEquiv (i, t)) := rfl

theorem strChart_isometry (J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ) (iso : Jᴴ * J = 1) (k : ℕ) :
    (strChart J k)ᴴ * strChart J k = 1 := by
  refine Matrix.ext fun y y' => ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, strChart, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← (blocksEquiv (Fin l ⊕ Fin r) k a).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, ← blocksEquiv_apply]
  rw [← Fintype.prod_sum (fun i z => star (J z (y i)) * J z (y' i))]
  have h : ∀ i, ∑ z, star (J z (y i)) * J z (y' i) = if y i = y' i then 1 else 0 := fun i => by
    have := congrFun (congrFun iso (y i)) (y' i)
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.conjTranspose_apply] using this
  simp only [h, Finset.prod_boole, Finset.mem_univ, true_implies, Matrix.one_apply, funext_iff]

end Strings

section Gadget

variable {I : Type} [Fintype I] [DecidableEq I] {a : ℕ}

theorem strWord_append (u : Fin a → Bool) (j j' : ℕ) :
    Fin.append (strWord u j) (strWord u j') ∘ Fin.cast (Nat.add_mul j j' a) = strWord u (j + j') := by
  funext p
  obtain ⟨q, rfl⟩ := (finCongr (Nat.add_mul j j' a)).symm.surjective p
  simp only [Function.comp_apply, finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  refine Fin.addCases (fun q => ?_) (fun q => ?_) q
  · rw [Fin.append_left]
    simp only [strWord]
    congr 1
  · rw [Fin.append_right]
    simp only [strWord]
    congr 1
    ext
    simp [Nat.mul_add_mod]

theorem strChart_append (J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ) (j j' : ℕ) :
    (orderedProductChart (strChart J j) (strChart J j')).submatrix
      (fun pins => pins ∘ Fin.cast (Nat.add_mul j j' a).symm) (Fin.appendEquiv j j').symm =
      strChart J (j + j') := by
  ext x y
  simp only [orderedProductChart, Matrix.submatrix_apply, Matrix.kronecker_apply, id,
    Fin.appendEquiv_symm_apply, strChart, Matrix.of_apply, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    funext t
    simp only [Function.comp_apply]
    congr 1
    ext
    simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, finProdFinEquiv_apply_val]
    try ring

theorem juxt_eq_kronecker {k j k' j' : ℕ} (A : Mat I k j) (B : Mat I k' j') :
    juxt A B = (A ⊗ₖ B).submatrix (Fin.appendEquiv k k').symm (Fin.appendEquiv j j').symm := by
  refine Matrix.ext fun y x => ?_
  rw [juxt_apply]
  rfl

variable (R) (embed : Pr.field.K →+* ℂ) (u : Fin a → Bool) (J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ)

/-- The realisable maps between strings of the label wire: read in the charts of the strings by a
placed operator, up to a nonzero scalar. -/
def strPlaced (j k : ℕ) : Set (Mat I k j) :=
  Placed R embed (strWord u j) (strWord u k) (strChart J j) (strChart J k)

variable {R embed u J}

theorem strPlaced_mul {j k m : ℕ} (iso : Jᴴ * J = 1) {A : Mat I m k} {B : Mat I k j}
    (hA : A ∈ strPlaced R embed u J k m) (hB : B ∈ strPlaced R embed u J j k) :
    A * B ∈ strPlaced R embed u J j m :=
  placed_series (strChart_isometry J iso k) hB hA

theorem strPlaced_juxt {k j k' j' : ℕ} {A : Mat I k j} {B : Mat I k' j'}
    (hA : A ∈ strPlaced R embed u J j k) (hB : B ∈ strPlaced R embed u J j' k') :
    juxt A B ∈ strPlaced R embed u J (j + j') (k + k') := by
  rw [juxt_eq_kronecker]
  exact placed_recast (placed_parallel hA hB) (Nat.add_mul j j' a) (Nat.add_mul k k' a)
    (strWord_append u j j') (strWord_append u k k') _ _ (strChart_append J j j')
    (strChart_append J k k')

theorem strPlaced_zero : (1 : Mat I 0 0) ∈ strPlaced R embed u J 0 0 := by
  have base : (1 : Matrix Unit Unit ℂ) ∈ Placed R embed (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → Bool) emptyPacketChart emptyPacketChart := by
    refine ⟨emptyOperator R, 1, one_ne_zero, ?_⟩
    rw [emptyOperator_table]
    ext y x
    simp [emptyPacketChart, Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim y x]
  have h : (1 : Matrix Unit Unit ℂ).submatrix (Equiv.equivPUnit (Fin 0 → I))
      (Equiv.equivPUnit (Fin 0 → I)) ∈ strPlaced R embed u J 0 0 :=
    placed_recast base (Nat.zero_mul a) (Nat.zero_mul a)
      (funext fun p => absurd p.isLt (by simp)) (funext fun p => absurd p.isLt (by simp))
      (Equiv.equivPUnit (Fin 0 → I)) (Equiv.equivPUnit (Fin 0 → I))
      (by ext x y; simp [emptyPacketChart, strChart]) (by ext x y; simp [emptyPacketChart, strChart])
  rw [Matrix.submatrix_one_equiv] at h
  exact h

theorem strPlaced_one (hwire : (1 : Matrix I I ℂ) ∈ Placed R embed u u J J) :
    (1 : Mat I 1 1) ∈ strPlaced R embed u J 1 1 := by
  have hu : u ∘ Fin.cast (Nat.one_mul a) = strWord u 1 := by
    funext p
    simp only [Function.comp_apply, strWord]
    congr 1; ext; simp [Nat.mod_eq_of_lt (show p.val < a by have := p.isLt; omega)]
  have hJ : J.submatrix (fun pins => pins ∘ Fin.cast (Nat.one_mul a).symm) (Equiv.funUnique (Fin 1) I) =
      strChart J 1 := by
    ext x y
    simp only [Matrix.submatrix_apply, strChart, Matrix.of_apply, Fin.prod_univ_one,
      Equiv.funUnique_apply]
    congr 1
  have h := placed_recast hwire (Nat.one_mul a) (Nat.one_mul a) hu hu
    (Equiv.funUnique (Fin 1) I) (Equiv.funUnique (Fin 1) I) hJ hJ
  rw [Matrix.submatrix_one_equiv] at h
  exact h

theorem strPlaced_id (hwire : (1 : Matrix I I ℂ) ∈ Placed R embed u u J J) :
    ∀ n, (1 : Mat I n n) ∈ strPlaced R embed u J n n
  | 0 => strPlaced_zero
  | n + 1 => by
    have := strPlaced_juxt (strPlaced_id hwire n) (strPlaced_one (R := R) (embed := embed) hwire)
    rw [juxt_one] at this
    exact this

variable (R embed u J)

/-- **The realisable maps of strings of the label wire** form a family closed under composition,
juxtaposition and adjoints that contains the identities. -/
def gadgetMaps (iso : Jᴴ * J = 1) (hwire : (1 : Matrix I I ℂ) ∈ Placed R embed u u J J)
    (mirror : MarkedMirrorPlacement R) (conj : Pr.field.K →+* Pr.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (Pr.block x y ^ (mirror.period - 1)) = star (embed (Pr.block x y)))
    (left : ∀ m x, embed (Pr.leftFields.get (mirror.leftLabel m) x) =
      star (embed (Pr.leftFields.get m x)))
    (right : ∀ m x, embed (Pr.rightFields.get (mirror.rightLabel m) x) =
      star (embed (Pr.rightFields.get m x))) : RealisableMaps I where
  mem {k j} M := M ∈ strPlaced R embed u J j k
  one_mem n := strPlaced_id hwire n
  mul_mem hA hB := strPlaced_mul iso hA hB
  juxt_mem hA hB := strPlaced_juxt hA hB
  adjoint_mem hA := placed_adjoint mirror conj compatible edge left right hA

end Gadget

section Printed

variable {I : Type} [Fintype I] [DecidableEq I] {a : ℕ} {embed : Pr.field.K →+* ℂ}
  {u : Fin a → Bool} {J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ}

/-- **Theorem 13.16 (the coordinate rule), with the realisable maps.** Let `Λ` be a label wire with
label set `I`, given by the word `u` and the isometric chart `J` of its basis, with its identity, its
copying tensor and its vector `1` realisable, and let `P` be a self-passage that fixes the copying
tensor. There is one linear map `Φ` from the diagrams of the set `I` with `j` inputs and `k` outputs
to the linear maps from `Λ^{⊗ j}` to `Λ^{⊗ k}` that respects composition, juxtaposition and
adjoints and carries `cp₀` to `cp`, `1₀` to `1` and `σ₀` to `P`. It is injective and preserves
`tr (f^* g)`, so that a linear relation holds among diagrams iff it holds among their images; its
values are linear combinations of realisable maps if the self-passage is realisable. -/
theorem coordinate_rule_gadget {P : Mat I 2 2} (hP : IsSelfPassage P) (hcp : P * cpM I = cpM I)
    (iso : Jᴴ * J = 1) (hwire : (1 : Matrix I I ℂ) ∈ Placed R embed u u J J)
    (hcopy : cpM I ∈ strPlaced R embed u J 1 2) (hones : onesM I ∈ strPlaced R embed u J 0 1)
    (mirror : MarkedMirrorPlacement R) (conj : Pr.field.K →+* Pr.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (Pr.block x y ^ (mirror.period - 1)) = star (embed (Pr.block x y)))
    (left : ∀ m x, embed (Pr.leftFields.get (mirror.leftLabel m) x) =
      star (embed (Pr.leftFields.get m x)))
    (right : ∀ m x, embed (Pr.rightFields.get (mirror.rightLabel m) x) =
      star (embed (Pr.rightFields.get m x))) :
    ∃ Φ : ∀ j k : ℕ, diagrams I (∅ : Set I) j k →ₗ[ℂ] Mat I k j,
      IsRule ∅ P Φ ∧ (∀ Ψ, IsRule ∅ P Ψ → Ψ = Φ) ∧
      (∀ j k, Function.Injective (Φ j k)) ∧
      (∀ j k (A B : diagrams I ∅ j k),
        ((Φ j k A)ᴴ * Φ j k B).trace = ((A : Mat I k j)ᴴ * (B : Mat I k j)).trace) ∧
      (∀ j k {ι : Type} (w : Finset ι) (c : ι → ℂ) (A : ι → diagrams I ∅ j k),
        ∑ i ∈ w, c i • (A i : Mat I k j) = 0 ↔ ∑ i ∈ w, c i • Φ j k (A i) = 0) ∧
      (P ∈ strPlaced R embed u J 2 2 → ∀ j k (A : diagrams I ∅ j k),
        Φ j k A ∈ Submodule.span ℂ (strPlaced R embed u J j k)) := by
  obtain ⟨Φ, h1, h2, h3, h4, h5, h6⟩ := coordinate_rule hP hcp
  exact ⟨Φ, h1, h2, h3, h4, h5, fun hPR j k A =>
    h6 (gadgetMaps R embed u J iso hwire mirror conj compatible edge left right) hcopy hones hPR
      (fun _ h => absurd h (Set.notMem_empty _)) j k A⟩

/-- **Theorem 13.16, with a basis vector among the generators, with the realisable maps.** If a basis
vector `e_a` of the label wire is realisable and transparent for the self-passage, the same holds with
the basis vector of `a` among the generators of the diagrams, carried to `e_a`. -/
theorem coordinate_rule_basis_gadget {P : Mat I 2 2} (hP : IsSelfPassage P) (hcp : P * cpM I = cpM I)
    (iso : Jᴴ * J = 1) (hwire : (1 : Matrix I I ℂ) ∈ Placed R embed u u J J)
    (hcopy : cpM I ∈ strPlaced R embed u J 1 2) (hones : onesM I ∈ strPlaced R embed u J 0 1)
    (mirror : MarkedMirrorPlacement R) (conj : Pr.field.K →+* Pr.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (Pr.block x y ^ (mirror.period - 1)) = star (embed (Pr.block x y)))
    (left : ∀ m x, embed (Pr.leftFields.get (mirror.leftLabel m) x) =
      star (embed (Pr.leftFields.get m x)))
    (right : ∀ m x, embed (Pr.rightFields.get (mirror.rightLabel m) x) =
      star (embed (Pr.rightFields.get m x)))
    (c : I) (hreal : basisM I c ∈ strPlaced R embed u J 0 1)
    (htrans : P * juxt (basisM I c) (1 : Mat I 1 1) = juxt (1 : Mat I 1 1) (basisM I c)) :
    ∃ Φ : ∀ j k : ℕ, diagrams I ({c} : Set I) j k →ₗ[ℂ] Mat I k j,
      IsRule {c} P Φ ∧ (∀ Ψ, IsRule {c} P Ψ → Ψ = Φ) ∧
      (∀ j k, Function.Injective (Φ j k)) ∧
      (∀ j k (A B : diagrams I {c} j k),
        ((Φ j k A)ᴴ * Φ j k B).trace = ((A : Mat I k j)ᴴ * (B : Mat I k j)).trace) ∧
      (∀ j k {ι : Type} (w : Finset ι) (d : ι → ℂ) (A : ι → diagrams I {c} j k),
        ∑ i ∈ w, d i • (A i : Mat I k j) = 0 ↔ ∑ i ∈ w, d i • Φ j k (A i) = 0) ∧
      (P ∈ strPlaced R embed u J 2 2 → ∀ j k (A : diagrams I {c} j k),
        Φ j k A ∈ Submodule.span ℂ (strPlaced R embed u J j k)) := by
  obtain ⟨Φ, h1, h2, h3, h4, h5, h6⟩ := coordinate_rule_basis hP hcp c htrans
  exact ⟨Φ, h1, h2, h3, h4, h5, fun hPR j k A =>
    h6 (gadgetMaps R embed u J iso hwire mirror conj compatible edge left right) hcopy hones hPR
      (fun b hb => by rw [Set.mem_singleton_iff.mp hb]; exact hreal) j k A⟩

end Printed

end SymPlGH.Paper.Coordinates
