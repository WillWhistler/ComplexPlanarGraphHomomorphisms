module

public import SymPlGH.Paper.Section31SeveralArgumentsIdentity
public import SymPlGH.Paper.Section31SeveralArgumentsClasses
public import SymPlGH.Paper.Section31SeveralArgumentsDrawings
public import SymPlGH.Hardness.Ordinary.HolantQuotientAccess

/-!
# Plane Holant inputs drawn over a list of binary labels (Section 31.6)

A palette whose signatures are drawn as plane gadgets over binary labels with
the identity among them is evaluated on a plane Holant input by the plane
graph printed by the gate compiler (`compiledGraph`), whose value is the
Holant value (`compiled_value`). The same input is well formed for every
palette of the same shape (`wellFormed_of_sameShape`, `liftProgram`).

When every edge drawn carries the identity, the value of the compiled graph
read with all-ones labels is the number of colours to the number of classes
of its identity edges (`allOnes_value`); this counts the variables of an input
in polynomial time.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.SeveralArguments

open PlanarCounting.Statement SymPlGH.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.HolantNetwork SymPlGH.Hardness.Sorted.ShoreRewrite
open scoped Classical BigOperators Matrix

/-! ### Palettes of one shape -/

/-- Two palettes of one shape: the same numbers of signatures on each side and
the same arities. -/
def SameShape {K K' : Type} {d d' : ℕ} (A : Palette K d) (B : Palette K' d') : Prop :=
  (A.left.length = B.left.length ∧ ∀ i (h : i < A.left.length) (h' : i < B.left.length),
      (A.left.get ⟨i, h⟩).arity = (B.left.get ⟨i, h'⟩).arity) ∧
    (A.right.length = B.right.length ∧ ∀ i (h : i < A.right.length) (h' : i < B.right.length),
      (A.right.get ⟨i, h⟩).arity = (B.right.get ⟨i, h'⟩).arity)

theorem rowValid_of_shape {K K' : Type} {d d' e : ℕ} {A : List (SymPlGH.Statement.Signature K d)} {B : List (SymPlGH.Statement.Signature K' d')}
    (hlen : A.length = B.length)
    (har : ∀ i (h : i < A.length) (h' : i < B.length), (A.get ⟨i, h⟩).arity = (B.get ⟨i, h'⟩).arity)
    {row : Row e} (valid : row.Valid A) : row.Valid B := by
  obtain ⟨h, hr⟩ := valid
  exact ⟨hlen ▸ h, hr.trans (har _ h _)⟩

/-- A code well formed for a palette is well formed for every palette of the
same shape. -/
theorem wellFormed_of_sameShape {K K' : Type} {d d' : ℕ} {A : Palette K d} {B : Palette K' d'}
    (shape : SameShape A B) {code : RawCode} (wf : code.WellFormed A) : code.WellFormed B :=
  ⟨fun row hrow => rowValid_of_shape shape.1.1 shape.1.2 (wf.1 row hrow),
    fun row hrow => rowValid_of_shape shape.2.1 shape.2.2 (wf.2.1 row hrow), wf.2.2.1, wf.2.2.2⟩

theorem SameShape.trans {K K' K'' : Type} {d d' d'' : ℕ} {A : Palette K d} {B : Palette K' d'}
    {C : Palette K'' d''} (h1 : SameShape A B) (h2 : SameShape B C) : SameShape A C :=
  ⟨⟨h1.1.1.trans h2.1.1, fun i h h' => (h1.1.2 i h (h1.1.1 ▸ h)).trans (h2.1.2 i _ h')⟩,
    ⟨h1.2.1.trans h2.2.1, fun i h h' => (h1.2.2 i h (h1.2.1 ▸ h)).trans (h2.2.2 i _ h')⟩⟩

/-- The plane input of a palette, read as a plane input of a palette of the
same shape. -/
def liftInput {d d' : ℕ} {P : SymPlGH.Statement.Presentation d} {Q : SymPlGH.Statement.Presentation d'}
    (shape : SameShape P.palette Q.palette) (input : PlaneInput P) : PlaneInput Q :=
  ⟨input.val, wellFormed_of_sameShape shape input.property.1, input.property.2⟩

/-- Lifting plane inputs between palettes of one shape is a program. -/
def liftProgram {d d' : ℕ} (P : SymPlGH.Statement.Presentation d) (Q : SymPlGH.Statement.Presentation d')
    (shape : SameShape P.palette Q.palette) :
    Program (PlaneInput P) (PlaneInput Q) (planeInputBitEncoding P) (planeInputBitEncoding Q) where
  run := liftInput shape
  outputSize := PolynomialOutputSize.transport_encoding (rawInputEncoding := planeInputBitEncoding P)
    (rawOutputEncoding := planeInputBitEncoding P) (rawFunction := id) id (liftInput shape)
    (fun _ => rfl) (fun _ => rfl) (polynomialOutputSize_id (planeInputBitEncoding P))
  polytime := PolytimeComputable.transport_encoding (rawInputEncoding := planeInputBitEncoding P)
    (rawOutputEncoding := planeInputBitEncoding P) (rawFunction := id) id (liftInput shape)
    (fun _ => rfl) (fun _ => rfl) (identity_polytime (planeInputBitEncoding P))

/-! ### Drawn palettes -/

section Drawn

variable {F : ExactFieldPresentation} {d : ℕ} (src : Palette F.K d)
variable {Col : Type} [Fintype Col] {nc : ℕ} (colour : Fin nc ≃ Col) {b : ℕ}
variable (Ls : Fin (b + 1) → Matrix Col Col F.K)
variable (dl : ∀ i : Fin src.left.length, RawDrawing (b + 1) (src.left.get i).arity)
variable (dr : ∀ j : Fin src.right.length, RawDrawing (b + 1) (src.right.get j).arity)

/-- The palette drawn by gadgets of the shape of `src`. -/
def drawnPalette : Palette F.K nc :=
  ⟨List.ofFn fun i => (dl i).sig Ls colour, List.ofFn fun j => (dr j).sig Ls colour⟩

/-- The presentation of a drawn palette. -/
abbrev drawnPres : SymPlGH.Statement.Presentation nc :=
  Hardness.Sorted.Cycles.exactPresentation F (drawnPalette src colour Ls dl dr)

theorem drawnPalette_left_get (i : Fin (drawnPalette src colour Ls dl dr).left.length) :
    (drawnPalette src colour Ls dl dr).left.get i = (dl (Fin.cast List.length_ofFn i)).sig Ls colour :=
  List.get_ofFn _ i

theorem drawnPalette_right_get (j : Fin (drawnPalette src colour Ls dl dr).right.length) :
    (drawnPalette src colour Ls dl dr).right.get j = (dr (Fin.cast List.length_ofFn j)).sig Ls colour :=
  List.get_ofFn _ j

/-- The drawn palette has the shape of `src`. -/
theorem sameShape_drawn : SameShape src (drawnPalette src colour Ls dl dr) := by
  refine ⟨⟨List.length_ofFn.symm, fun i h h' => ?_⟩, ⟨List.length_ofFn.symm, fun i h h' => ?_⟩⟩
  · rw [drawnPalette_left_get]
    rfl
  · rw [drawnPalette_right_get]
    rfl

/-- The left drawings of the drawn palette. -/
def drawLeftOf : ∀ i : Fin (drawnPres src colour Ls dl dr).palette.left.length,
    BinaryDrawing (RingHom.id F.K) Ls colour ((drawnPres src colour Ls dl dr).palette.left.get i) :=
  fun i => SymPlGH.Hardness.Sorted.Pump.BinaryDrawing.transport' (drawnPalette_left_get src colour Ls dl dr i)
    ((dl (Fin.cast List.length_ofFn i)).toBinaryDrawing Ls colour)

/-- The right drawings of the drawn palette. -/
def drawRightOf : ∀ j : Fin (drawnPres src colour Ls dl dr).palette.right.length,
    BinaryDrawing (RingHom.id F.K) Ls colour ((drawnPres src colour Ls dl dr).palette.right.get j) :=
  fun j => SymPlGH.Hardness.Sorted.Pump.BinaryDrawing.transport' (drawnPalette_right_get src colour Ls dl dr j)
    ((dr (Fin.cast List.length_ofFn j)).toBinaryDrawing Ls colour)

/-- The compiled graph of a code over the drawn palette. -/
abbrev drawnGraph (code : RawCode) : MixedCode :=
  compiledGraph (drawnPres src colour Ls dl dr) (drawLeftOf src colour Ls dl dr)
    (drawRightOf src colour Ls dl dr) (Fin.last b) code

/-- **The compiled graph has the Holant value.** -/
theorem compiled_value (tieD : ∀ x, Ls (Fin.last b) x x = 1)
    (tieO : ∀ x y, x ≠ y → Ls (Fin.last b) x y = 0) (code : RawCode)
    (well : code.WellFormed (drawnPalette src colour Ls dl dr)) :
    totalEvaluation Ls (fun l : Fin 0 => l.elim0) (fun _ => 1) (drawnGraph src colour Ls dl dr code) =
      holant (drawnPalette src colour Ls dl dr) code := by
  have tieId : Ls (Fin.last b) = 1 := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; rw [tieD, Matrix.one_apply_eq]
    · rw [tieO x y hxy, Matrix.one_apply_ne hxy]
  have valid := network_valid
    (leftTemplate (drawnPres src colour Ls dl dr).palette (drawLeftOf src colour Ls dl dr) (Fin.last b))
    (rightTemplate (drawnPres src colour Ls dl dr).palette (drawRightOf src colour Ls dl dr))
    0 [] code (fits_of_wellFormed (drawnPres src colour Ls dl dr).palette code well) (by simp)
  have h1 := (PlanarHom.FixedGadgetNetwork.fixedTemplateNetworkValue_eq_totalEvaluation _ Ls _ valid).symm
  have h2 := networkValue_eq_holant (pal := (drawnPres src colour Ls dl dr).palette)
    (drawLeft := drawLeftOf src colour Ls dl dr) (drawRight := drawRightOf src colour Ls dl dr)
    (tie := Fin.last b) code well tieId
  exact h1.symm.trans h2

/-- The compiled graph of a plane code is plane. -/
theorem drawnGraph_planarValid (code : RawCode) (well : code.WellFormed (drawnPalette src colour Ls dl dr))
    (plane : code.IsPlane) : AllPlane (b + 1) (drawnGraph src colour Ls dl dr code) :=
  compiledGraph_planarValid (drawnPres src colour Ls dl dr) (drawLeftOf src colour Ls dl dr)
    (drawRightOf src colour Ls dl dr) (Fin.last b) code well plane

/-- The compiled graph of a plane input of a palette of the shape of `src` is
printed in polynomial time. -/
theorem fp_drawnGraph {d' : ℕ} (P : SymPlGH.Statement.Presentation d') (hP : SameShape P.palette src) :
    FP (BitEncoding.ofLocal (planeInputBitEncoding P)) MixedCode.encoding
      (fun input : PlaneInput P => drawnGraph src colour Ls dl dr input.val) := by
  have shape : SameShape P.palette (drawnPalette src colour Ls dl dr) :=
    hP.trans (sameShape_drawn src colour Ls dl dr)
  have lift := FP.ofLocalProgram (liftProgram P (drawnPres src colour Ls dl dr) shape)
  exact (lift.comp (fp_compiledGraph (drawnPres src colour Ls dl dr) (drawLeftOf src colour Ls dl dr)
    (drawRightOf src colour Ls dl dr) (Fin.last b))).congr fun _ => rfl

end Drawn

/-! ### Counting the classes of identity edges -/

section Count

variable {Col : Type} [Fintype Col] {b : ℕ} {K : Type} [Field K]

/-- The labels used for counting: all-ones matrices and the identity last. -/
def countLabels (Col : Type) [Fintype Col] (K : Type) [Field K] (b : ℕ) :
    Fin (b + 1) → Matrix Col Col K :=
  extTables (fun _ : Fin b => Matrix.of fun _ _ => (1 : K))

theorem countLabels_diag (x : Col) : countLabels Col K b (Fin.last b) x x = 1 := by
  simp [countLabels, extTables]

theorem countLabels_off (x y : Col) (hxy : x ≠ y) : countLabels Col K b (Fin.last b) x y = 0 := by
  simp [countLabels, extTables, Matrix.one_apply_ne hxy]

/-- **The value with all-ones labels**: the number of colours to the number
of classes of the identity edges. -/
theorem allOnes_value (g : MixedCode) (hg : g.Valid (b + 1) 0) :
    totalEvaluation (countLabels Col K b) (fun l : Fin 0 => l.elim0) (fun _ => 1) g =
      (Fintype.card Col : K) ^ (contract b g).vertices := by
  rw [totalEvaluation_valid _ _ _ _ hg, countLabels, evaluate_extTables_contract _ g hg]
  unfold MixedCode.evaluate
  have hu : (contract b g).unaries = [] := rfl
  have edge1 : ∀ σ : Fin (contract b g).vertices → Col, ∀ ε ∈ (contract b g).edges,
      binaryValue (contract b g).vertices b (fun _ : Fin b => Matrix.of fun _ _ => (1 : K)) σ ε = 1 := by
    intro σ ε _
    unfold binaryValue
    split_ifs <;> rfl
  simp only [Finset.prod_const_one, one_mul, hu, List.map_nil, List.prod_nil, mul_one]
  rw [Finset.sum_congr rfl fun σ _ => List.prod_eq_one fun x hx => by
    obtain ⟨ε, hε, rfl⟩ := List.mem_map.mp hx
    exact edge1 σ ε hε]
  simp [Finset.card_univ]

end Count

end SymPlGH.Paper.SeveralArguments
