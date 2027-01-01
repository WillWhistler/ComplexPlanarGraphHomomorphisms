module

public import SymPlGH.Hardness.Ordinary.Channel.UniversalAtoms
public import SymPlGH.Hardness.Ordinary.Channel.UniversalIsing
public import SymPlGH.Hardness.Ordinary.BalancedLibrary
public import SymPlGH.Hardness.Sorted.CyclesDrawn
public import SymPlGH.Problem.PromiseQueries
public import SymPlGH.Hardness.Ordinary.PaletteSub
public import SymPlGH.Hardness.Ordinary.AccessNeutral
public import SymPlGH.Hardness.Ordinary.DrawnFrameAccess

/-!
# The atoms of the universal case in the library of balanced drawings

Section 33, universal case.
On the cube colours of one `W`-block the labels of the level restrict to
the identity `I`, `H ∘ E_W` (charge one), `H̄ ∘ E_W` (charge minus one), the
binary `R` and the all-ones table, all with `W`-block local entries. Read
through the complex embedding, `H ∘ E_W` is `g(x) g(y) U(x, y)` with a sign
gauge `g` (`CubeLabels`). The atoms of the class palette
`palU` (the binary `R` and the mixed triangle), their mirrors, `eq3` and the
identity cup are then members of the library of balanced drawings over
these labels (`CubeLabels.drawn_atom`, `drawn_mirror`, `drawn_eq3`,
`cup_mem`), so every tied-free member is drawn (`genPal_drawn`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open PlanarHom PlanarHom.Boolean SymPlGH SymPlGH.HolantNetwork
open SymPlGH.Hardness.Sorted.Cycles
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.IsingProbes SymPlGH.MixedTriangles PlanarHom.Complexity.MixedCode
open scoped BigOperators Classical ComplexConjugate

/-- The charges of the cube labels `I, H ∘ E_W, H̄ ∘ E_W, R, J`. -/
def cubeCharge : Fin 5 → ℤ := ![0, 1, -1, 0, 0]

/-- **Cube labels of the universal case**: five labels over an exact field
reading as the identity, `g g' U`, its conjugate, `R` and the all-ones
table. -/
structure CubeLabels (e : ℕ) (F : ExactFieldPresentation) where
  N : Fin 5 → Matrix (Cube e) (Cube e) F.K
  g : Cube e → ℂ
  U : Matrix (Cube e) (Cube e) ℂ
  R : Matrix (Cube e) (Cube e) ℝ
  g_sq : ∀ x, g x * g x = 1
  g_real : ∀ x, star (g x) = g x
  U_symm : ∀ x y, U x y = U y x
  U_diag : ∀ x, U x x = 1
  R_symm : ∀ x y, R x y = R y x
  one : ∀ x y, N 0 x y = if x = y then 1 else 0
  hE : ∀ x y, F.complexEmbedding (N 1 x y) = g x * g y * U x y
  hbE : ∀ x y, F.complexEmbedding (N 2 x y) = g x * g y * star (U x y)
  hR : ∀ x y, F.complexEmbedding (N 3 x y) = (R x y : ℂ)
  ones : ∀ x y, N 4 x y = 1

namespace CubeLabels

variable {e : ℕ} {F : ExactFieldPresentation} (P : CubeLabels e F)

/-- The library of balanced drawings over the cube labels. -/
abbrev lib : OrderedTensorLibrary (Cube e) F.K := balancedLibrary P.N cubeCharge

/-- The binary `R` as a tensor of the cube. -/
def rTensor : SymPlGH.Hardness.Sorted.Cycles.Tensor e := ofBinary (P.R.map (fun r => (r : ℂ)))

/-- The mixed triangle on the cube. -/
def triTensor : SymPlGH.Hardness.Sorted.Cycles.Tensor e := fun l =>
  P.U (l.getD 1 cube0) (l.getD 2 cube0) * star (P.U (l.getD 0 cube0) (l.getD 1 cube0)) *
    star (P.U (l.getD 0 cube0) (l.getD 2 cube0))

/-- The class palette: `R` at arity two, the triangle at arity three. -/
def palU : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e) := fun n =>
  if n = 2 then {P.rTensor} else if n = 3 then {P.triTensor} else ∅

/-- The undirected tally of a multigraph is its graph tally. -/
theorem tallyU_eq_graphTally {V E : Type} [Fintype E] (G : MultiGraph V E) (w : E → ℤ) (x : V) :
    MultiGraph.tallyU G w x = graphTally G w x := by
  rw [MultiGraph.tallyU_eq_add]
  rfl

/-- One edge with a neutral label is balanced. -/
theorem edge_mem (k : Fin 5) (hk : cubeCharge k = 0) :
    boundaryGraphValue boundaryEdgeGraph (fun _ => P.N k) (fun _ => 1) ∈ P.lib.values 2 := by
  refine ⟨Empty, Unit, inferInstance, inferInstance, boundaryEdgeGraph, fun _ => k,
    ⟨boundaryEdgeOrderedDrawing⟩, fun x => ?_, rfl⟩
  rw [tallyU_eq_graphTally]
  simp [graphTally, hk]

/-- The boundary value of the single-edge graph labelled `N k` is the binary `N k`. -/
theorem edge_value (k : Fin 5) (p : Fin 2 → Cube e) :
    boundaryGraphValue boundaryEdgeGraph (fun _ => P.N k) (fun _ => 1) p = P.N k (p 0) (p 1) := by
  simp [boundaryGraphValue, boundaryEdgeGraph]

/-- The cup tensor lies in the library. -/
theorem cup_mem : cupTensor ∈ P.lib.values 2 := by
  have h := P.edge_mem 0 rfl
  convert h using 1
  funext p
  rw [P.edge_value, P.one]
  rfl

/-- The `R`-tensor is drawn in the library. -/
theorem drawn_rTensor : Drawn F.complexEmbedding P.lib 2 P.rTensor := by
  refine ⟨1, _, P.edge_mem 3 rfl, fun p => ?_⟩
  rw [P.edge_value, map_one, one_mul, P.hR]
  simp [rTensor, ofBinary, List.ofFn_succ]

/-- The mirror of the `R`-tensor is drawn in the library. -/
theorem drawn_mirror_rTensor : Drawn F.complexEmbedding P.lib 2 (mirrorT P.rTensor) := by
  refine P.drawn_rTensor.congr fun l hl => ?_
  match l, hl with
  | [x, y], _ =>
    simp only [mirrorT, rTensor, ofBinary, Matrix.map_apply, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, Complex.conj_ofReal]
    rw [P.R_symm]

/-- The loop triangle over the cube labels with label pattern `k`. -/
theorem loopTriangle_mem (r : Bool) (k : Fin 4 → Fin 5)
    (balanced : ∀ p : Fin 3, graphTally (loopTriangleGraph r) (cubeCharge ∘ k) (.inl p) = 0) :
    boundaryGraphValue (loopTriangleGraph r) (fun ε => P.N (k ε)) (fun _ => 1) ∈ P.lib.values 3 := by
  refine ⟨Empty, Fin 4, inferInstance, inferInstance, loopTriangleGraph r, k,
    ⟨loopTriangleOrderedDrawing r⟩, fun x => ?_, rfl⟩
  rw [tallyU_eq_graphTally]
  rcases x with p | v
  · exact balanced p
  · exact v.elim

private theorem gauge_four (a b c : ℂ) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) :
    a * b * (b * c) * (c * a) * (a * a) = 1 := by
  linear_combination (a * a * b * b * c * c) * ha + (a * a * b * b) * hc + (a * a) * hb + ha

/-- The triangle tensor is the complex embedding of the boundary value of the loop triangle with
    labels `2, 1, 2, 1`. -/
theorem triTensor_value (p : Fin 3 → Cube e) :
    P.triTensor (List.ofFn p) = F.complexEmbedding
      (boundaryGraphValue (loopTriangleGraph false) (fun ε => P.N (![2, 1, 2, 1] ε)) (fun _ => 1) p) := by
  rw [boundaryGraphValue_loopTriangle]
  change _ = F.complexEmbedding (P.N 2 (p 0) (p 1) * P.N 1 (p 1) (p 2) * P.N 2 (p 2) (p 0) *
    P.N 1 (p 0) (p 0))
  simp only [map_mul, P.hE, P.hbE, P.U_diag]
  simp only [triTensor, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [P.U_symm (p 2) (p 0)]
  have g4 := gauge_four (P.g (p 0)) (P.g (p 1)) (P.g (p 2)) (P.g_sq _) (P.g_sq _) (P.g_sq _)
  linear_combination (-(P.U (p 1) (p 2) * star (P.U (p 0) (p 1)) * star (P.U (p 0) (p 2)))) * g4

/-- The loop triangle with labels `2, 1, 2, 1` has zero tally at every port. -/
theorem triTensor_balanced (p : Fin 3) :
    graphTally (loopTriangleGraph false) (cubeCharge ∘ ![2, 1, 2, 1]) (.inl p) = 0 := by
  rw [graphTally_loopTriangle]
  fin_cases p <;> simp [cubeCharge, loopPort]

/-- The triangle tensor is drawn in the library. -/
theorem drawn_triTensor : Drawn F.complexEmbedding P.lib 3 P.triTensor :=
  ⟨1, _, P.loopTriangle_mem false ![2, 1, 2, 1] triTensor_balanced, fun p => by
    rw [map_one, one_mul]; exact P.triTensor_value p⟩

/-- The mirrored triangle tensor is the complex embedding of the boundary value of the mirrored
    loop triangle with labels `2, 1, 1, 2`. -/
theorem mirror_triTensor_value (p : Fin 3 → Cube e) :
    mirrorT P.triTensor (List.ofFn p) = F.complexEmbedding
      (boundaryGraphValue (loopTriangleGraph true) (fun ε => P.N (![2, 1, 1, 2] ε)) (fun _ => 1) p) := by
  rw [boundaryGraphValue_loopTriangle]
  change _ = F.complexEmbedding (P.N 2 (p 0) (p 1) * P.N 1 (p 1) (p 2) * P.N 1 (p 2) (p 0) *
    P.N 2 (p 2) (p 2))
  simp only [map_mul, P.hE, P.hbE, P.U_diag, star_one]
  simp only [mirrorT, triTensor, List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, map_mul, Complex.star_def, Complex.conj_conj]
  rw [P.U_symm (p 1) (p 0), P.U_symm (p 2) (p 1), P.U_symm (p 2) (p 0)]
  simp only [← Complex.star_def]
  have g4 := gauge_four (P.g (p 2)) (P.g (p 1)) (P.g (p 0)) (P.g_sq _) (P.g_sq _) (P.g_sq _)
  linear_combination (-(star (P.U (p 0) (p 1)) * P.U (p 1) (p 2) * P.U (p 0) (p 2))) * g4

/-- The mirrored loop triangle with labels `2, 1, 1, 2` has zero tally at every port. -/
theorem mirror_triTensor_balanced (p : Fin 3) :
    graphTally (loopTriangleGraph true) (cubeCharge ∘ ![2, 1, 1, 2]) (.inl p) = 0 := by
  rw [graphTally_loopTriangle]
  fin_cases p <;> simp [cubeCharge, loopPort]

/-- The mirror of the triangle tensor is drawn in the library. -/
theorem drawn_mirror_triTensor : Drawn F.complexEmbedding P.lib 3 (mirrorT P.triTensor) :=
  ⟨1, _, P.loopTriangle_mem true ![2, 1, 1, 2] mirror_triTensor_balanced, fun p => by
    rw [map_one, one_mul]; exact P.mirror_triTensor_value p⟩

/-- The ternary star value lies in the library. -/
theorem star_mem : starValue P.N 3 0 ∈ P.lib.values 3 := by
  refine ⟨Unit ⊕ Fin 3, Fin 3 × Fin 2, inferInstance, inferInstance,
    equalityStarGraph 3, fun _ => 0, ⟨equalityStarOrderedDrawing 3⟩, fun x => ?_, rfl⟩
  rw [tallyU_eq_graphTally]
  have := graphTally_equalityStar 3 (cubeCharge 0) x
  simp only [cubeCharge, Matrix.cons_val_zero] at this
  rw [show (cubeCharge ∘ fun _ : Fin 3 × Fin 2 => (0 : Fin 5)) = fun _ => (0 : ℤ) from rfl, this]
  rcases x with _ | _ | _ <;> simp

/-- The ternary equality is the complex embedding of the ternary star value. -/
theorem eq3_value (p : Fin 3 → Cube e) :
    eq3 (List.ofFn p) = F.complexEmbedding (starValue P.N 3 0 p) := by
  rw [starValue_one P.N 3 0 (fun x y => (P.one x y).trans (by congr))]
  simp only [eq3, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, map_sum, Fin.prod_univ_three]
  by_cases h01 : p 0 = p 1
  · by_cases h12 : p 1 = p 2
    · rw [ite_eq_left (show p 0 = p 1 ∧ p 1 = p 2 from ⟨h01, h12⟩), Finset.sum_eq_single (p 0)]
      · simp [h01, h12]
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    · rw [ite_eq_right (show ¬(p 0 = p 1 ∧ p 1 = p 2) from fun h => h12 h.2)]
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      by_cases h1 : p 1 = c <;> by_cases h2 : p 2 = c <;> simp_all
  · rw [ite_eq_right (show ¬(p 0 = p 1 ∧ p 1 = p 2) from fun h => h01 h.1)]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    by_cases h0 : p 0 = c <;> by_cases h1 : p 1 = c <;> simp_all

/-- The ternary equality is drawn in the library. -/
theorem drawn_eq3 : Drawn F.complexEmbedding P.lib 3 eq3 :=
  ⟨1, _, P.star_mem, fun p => by rw [map_one, one_mul]; exact P.eq3_value p⟩

/-- Every tied-free member of the class palette is drawn. -/
theorem genPal_drawn_palU {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e}
    (h : GenPal (coeffField F) P.palU n f) : Drawn F.complexEmbedding P.lib n f := by
  refine genPal_drawn (coeffField F) (fun z hz => hz) P.palU P.cup_mem (fun {n f} hf => ?_)
    (fun {n f} hf => ?_) P.drawn_eq3 h
  · unfold palU at hf
    split_ifs at hf with h2 h3
    · subst h2; rw [Set.mem_singleton_iff.mp hf]; exact P.drawn_rTensor
    · subst h3; rw [Set.mem_singleton_iff.mp hf]; exact P.drawn_triTensor
    · exact hf.elim
  · unfold palU at hf
    split_ifs at hf with h2 h3
    · subst h2; rw [Set.mem_singleton_iff.mp hf]; exact P.drawn_mirror_rTensor
    · subst h3; rw [Set.mem_singleton_iff.mp hf]; exact P.drawn_mirror_triTensor
    · exact hf.elim

/-- The class palette is drawn over the cube labels. -/
theorem palette_drawn : PaletteDrawn P.N cubeCharge P.palU where
  cup := P.cup_mem
  atom := fun hf => P.genPal_drawn_palU (GenPal.atom hf)
  mirror := fun hf => P.genPal_drawn_palU (GenPal.atomMirror hf)
  equality := P.drawn_eq3

section Access

open PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
variable {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)

/-- **Access with finitely many tied-free binaries appended** as neutral labels. -/
theorem access_frameActual (access : BinaryPaletteAccessU host F P.N cubeCharge) {b : ℕ}
    (Ms : Fin b → Matrix (Cube e) (Cube e) F.K)
    (hMs : ∀ l, Ms l ∈ SymPlGH.Hardness.Sorted.PumpOne.frameActual F P.palU) :
    BinaryPaletteAccessU host F (appendFamily P.N Ms) (appendFamily cubeCharge (fun _ : Fin b => 0)) :=
  access_frameActual_of_drawn host P.palette_drawn access Ms hMs

/-- The positive tests' access: tied-free binaries alone, under the
directed balance with zero charges. -/
theorem paletteAccess_frameActual (access : BinaryPaletteAccessU host F P.N cubeCharge) (b : ℕ)
    (Ms : Fin b → Matrix (Cube e) (Cube e) F.K)
    (hMs : ∀ l, Ms l ∈ SymPlGH.Hardness.Sorted.PumpOne.frameActual F P.palU) :
    SymPlGH.Hardness.Sorted.PaletteAccess host F Ms (fun _ => 0) :=
  paletteAccess_frameActual_of_drawn host P.palette_drawn access b Ms hMs

/-- The normalized `R` is a strict Ising point of the tied-free frame. -/
theorem half_frameZero {ρ : Fin e → ℝ} (strict : ∀ j, 0 < ρ j ∧ ρ j < 1) (dR : ℝ) (hdR : 0 < dR)
    (ising : ∀ x y, P.R x y = dR * tensor ρ x y) :
    uniformHalfIsingKernel F.K e ∈ matrixAllOnesComponent (frameZero F P.palU) frameZero_ones := by
  let T : Matrix (Cube e) (Cube e) F.K := (P.N 3 cube0 cube0)⁻¹ • P.N 3
  have mem3 : P.N 3 ∈ frameZero F P.palU := by
    refine mem_frameZero_of_genPal (GenPal.atom (show P.rTensor ∈ P.palU 2 by simp [palU])) fun x y => ?_
    simp [rTensor, ofBinary, P.hR]
  have d0 : F.complexEmbedding (P.N 3 cube0 cube0) = (dR : ℂ) := by
    rw [P.hR, ising]; simp
  refine uniformHalf_mem_frameZero F P.palU T (frameZero_smul mem3 _) ρ strict fun x y => ?_
  simp only [T, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, d0, P.hR, ising]
  have : (dR : ℂ) ≠ 0 := by exact_mod_cast hdR.ne'
  push_cast
  field_simp

end Access

end CubeLabels

end SymPlGH.Hardness.Ordinary.Channel
