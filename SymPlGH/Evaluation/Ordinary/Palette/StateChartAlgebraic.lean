module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePalette
public import SymPlGH.Evaluation.Ordinary.Record.PhysAlgebraic
public import SymPlGH.Core.SplitExpectationAlgebraicAtoms

/-!
# The charts of the palette with field lines on states are algebraic

Lemma 17.26 (the record field contains the entries of the tables) and
Theorem 17.5 (the code chart `e_a = vec P_a / √d`). The entries of an ordinary sheet with
unit scale are products of torsion numbers, so every graph value is algebraic and every class tensor is algebraic up
to one nonzero scalar (`classValue_scaled_mem_algNum`); so is every matrix placed in the class library, in particular
every diagram of its library alphabet (`placed_scaled_mem_algNum`, `libRead_scaled_mem_algNum`). An idempotent that
is algebraic up to a nonzero scalar is algebraic (`idempotent_mem_algNum_of_scaled`). The commutant channel of the
code is an idempotent placed by a class tensor up to a nonzero scalar, so its entries are algebraic
(`paletteChannel_mem_algNum`); its columns separate the atoms, so the atoms are algebraic (`paletteAtoms_algebraic`).
Hence the code chart (`codeIso_algebraic`), the chart of every letter (`stateIota_algebraic`: the state of a field
line, a permutation or the code chart) and the chart of every word (`stateChartL_algebraic`) have algebraic entries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum star_mem_algNum)
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter liftCore_mem_algNum liftPhase_mem_algNum
  sqrt_mem_algNum natCast_mem_algNum lineLetterPass_state_mem_algNum)
open scoped Matrix Kronecker

/-! ## Idempotents and atoms -/

/-- An idempotent matrix whose entries are algebraic after one nonzero scalar has algebraic entries. -/
theorem idempotent_mem_algNum_of_scaled {n : Type} [Fintype n] (Q : Matrix n n ℂ) (hQ : Q * Q = Q)
    (κ : ℂ) (hκ : κ ≠ 0) (h : ∀ i j, κ * Q i j ∈ algNum) (i j : n) : Q i j ∈ algNum := by
  by_cases hne : Q = 0
  · rw [hne, Matrix.zero_apply]
    exact zero_mem _
  obtain ⟨i₀, j₀, h₀⟩ : ∃ i j, Q i j ≠ 0 := by
    by_contra! h'
    exact hne (Matrix.ext h')
  have e₁ : ∑ k, (κ * Q i₀ k) * (κ * Q k j₀) = κ * (κ * Q i₀ j₀) := by
    have hq := congrFun (congrFun hQ i₀) j₀
    rw [Matrix.mul_apply] at hq
    calc ∑ k, (κ * Q i₀ k) * (κ * Q k j₀) = κ * κ * ∑ k, Q i₀ k * Q k j₀ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = κ * (κ * Q i₀ j₀) := by rw [hq]; ring
  have hκalg : κ ∈ algNum := by
    have e₂ : κ = (∑ k, (κ * Q i₀ k) * (κ * Q k j₀)) * (κ * Q i₀ j₀)⁻¹ := by
      rw [e₁, mul_assoc, mul_inv_cancel₀ (mul_ne_zero hκ h₀), mul_one]
    rw [e₂]
    exact mul_mem (sum_mem fun k _ => mul_mem (h _ _) (h _ _)) (inv_mem (h _ _))
  have e₃ : Q i j = κ⁻¹ * (κ * Q i j) := by rw [← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  rw [e₃]
  exact mul_mem (inv_mem hκalg) (h i j)

/-- **The atoms of a code of multiplicity one are algebraic when its commutant channel is**: the columns of the
channel act on the atoms by scalars and separate them. -/
theorem codeAtom_mem_algNum_of_channel {I : Type} [Fintype I] [DecidableEq I] {T : Matrix (I × I) (I × I) ℂ}
    (D : SplitExpectationModel I T) (one : ∀ a, D.multiplicity a = 1)
    (hQ : ∀ ij p, D.commutantChannel ij p ∈ algNum) (a : Fin D.blockCount) (x y : I) :
    D.codeAtom a x y ∈ algNum :=
  D.codeAtom_mem_algebraicClosure one hQ a x y

/-- The compression of a matrix algebraic up to a scalar by an algebraic matrix is algebraic up to the same scalar. -/
theorem compress_mem_algNum_of_scaled {m n : Type} [Fintype m] (A : Matrix m n ℂ) (B : Matrix m m ℂ)
    (hA : ∀ i j, A i j ∈ algNum) (κ : ℂ) (hB : ∀ i j, κ * B i j ∈ algNum) (i j : n) :
    κ * (Aᴴ * B * A) i j ∈ algNum := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine sum_mem fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine sum_mem fun k _ => ?_
  rw [Matrix.conjTranspose_apply]
  have e : κ * (star (A k i) * B k l * A l j) = star (A k i) * (κ * B k l) * A l j := by ring
  rw [e]
  exact mul_mem (mul_mem (star_mem_algNum (hA k i)) (hB k l)) (hA l j)

/-! ## The class library of an ordinary sheet -/

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y))

/-- The entries of an ordinary sheet with unit scale are algebraic: products of torsion phases and core entries. -/
theorem liftEntry_mem_algNum (scale : L.scale = 1) (x y : Fin q) : ι (M x y) ∈ algNum := by
  have h : ι (M x y) = L.scale * L.rowPhase x * L.colPhase y * L.core (L.rowClass x) (L.colClass y) :=
    L.entry x y
  first | rw [h, scale, ← L.phase_eq] | (rw [h, scale]; dsimp only; rw [← L.phase_eq])
  exact mul_mem (mul_mem (mul_mem (one_mem _) (liftPhase_mem_algNum L x)) (liftPhase_mem_algNum L y))
    (liftCore_mem_algNum L _ _)

/-- Every graph value of the matrix of an ordinary sheet with unit scale is algebraic. -/
theorem graphValue_mem_algNum (scale : L.scale = 1) {n : ℕ} {f : (Fin n → Fin q) → ℂ}
    (hf : f ∈ SymPlGH.orderedBoundaryGraphValues ({M.map ι} : Set (Matrix (Fin q) (Fin q) ℂ)) n)
    (x : Fin n → Fin q) : f x ∈ algNum := by
  obtain ⟨V, E, _, _, G, _, A, hA, rfl⟩ := hf
  unfold SymPlGH.boundaryGraphValue
  refine sum_mem fun c _ => mul_mem (prod_mem fun _ _ => one_mem _) (prod_mem fun e _ => ?_)
  rw [Set.mem_singleton_iff.mp (hA e), Matrix.map_apply]
  exact liftEntry_mem_algNum L scale _ _

/-- **A class tensor of an ordinary sheet with unit scale is algebraic up to one nonzero scalar.** -/
theorem classValue_scaled_mem_algNum (scale : L.scale = 1) {m : ℕ} {f : (Fin m → Fin L.order) → ℂ}
    (hf : f ∈ (classLibrary L).values m) : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, c * f y ∈ algNum := by
  obtain ⟨g, hg, c, hc, hgc⟩ := hf
  refine ⟨c, hc, fun y => ?_⟩
  choose s hs using SymPlGH.Evaluation.Parity.UniformCover.surjective (π := L.rowClass) L.row_card L.rowSize_pos
  have e : g (fun i => s (y i)) = c * f y := by
    rw [hgc]
    change c * f (fun i => L.rowClass (s (y i))) = c * f y
    simp only [hs]
  rw [← e]
  exact graphValue_mem_algNum L scale hg _

/-- A matrix placed in the class library of an ordinary sheet with unit scale is algebraic up to one nonzero scalar. -/
theorem placed_scaled_mem_algNum (scale : L.scale = 1) {X Y : Word Unit}
    (A : Matrix (Index (fun _ : Unit => L.order) Y) (Index (fun _ : Unit => L.order) X) ℂ)
    (hA : Nonempty (SymPlGH.PlacedRectangular (classLibrary L) (RingHom.id ℂ) (rectOf L.order A))) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, c * A i j ∈ algNum := by
  obtain ⟨F⟩ := hA
  obtain ⟨c, hc, hcT⟩ := classValue_scaled_mem_algNum L scale
    (show SymPlGH.ordinaryRectangularTensor F.table ∈ (classLibrary L).values (wlen X + wlen Y) from F.actual)
  refine ⟨c * F.scale, mul_ne_zero hc F.nonzero, fun i j => ?_⟩
  have h1 := congrFun (congrFun F.read (flat L.order Y i)) (flat L.order X j)
  simp only [Matrix.map_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, rectOf, Matrix.submatrix_apply,
    Equiv.symm_apply_apply] at h1
  have h2 := hcT (SymPlGH.TwoSorted.operatorContour (flat L.order X j) (flat L.order Y i))
  rw [SymPlGH.ordinaryRectangularTensor_contour, h1] at h2
  rw [mul_assoc]
  exact h2

/-- **Every diagram of the library alphabet of the class library is algebraic up to one nonzero scalar.** -/
theorem libRead_scaled_mem_algNum (scale : L.scale = 1) {X Y : Word Unit}
    (F : Diagram (libAlphabet (classLibrary L)).Gen X Y) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, c * libRead (classLibrary L) F i j ∈ algNum :=
  placed_scaled_mem_algNum L scale _ (exists_placed_libRead L.order_pos (fun _ _ hf => classLibrary_star L scale hf)
    (unit_mem L) (wire_mem L) F)

end Lift

/-! ## The code of the palette -/

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The commutant channel of the code of the palette is algebraic**: it is an idempotent placed by a class tensor up
to a nonzero scalar. -/
theorem paletteChannel_mem_algNum (ij p : Fin L.order × Fin L.order) :
    P.code.split.commutantChannel ij p ∈ algNum := by
  obtain ⟨T, hT, s, hs, read⟩ := P.code.codePlacement
  obtain ⟨c, hc, hcT⟩ := classValue_scaled_mem_algNum L P.scale
    (show SymPlGH.ordinaryRectangularTensor T ∈ (classLibrary L).values (2 + 2) from hT)
  have hscaled : ∀ ij p, (c * s) * P.code.split.commutantChannel ij p ∈ algNum := by
    intro ij p
    have h1 := congrFun (congrFun read ((finTwoArrowEquiv (Fin L.order)).symm ij))
      ((finTwoArrowEquiv (Fin L.order)).symm p)
    simp only [Matrix.map_apply, RingHom.id_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      Equiv.apply_symm_apply, smul_eq_mul] at h1
    have h2 := hcT (SymPlGH.TwoSorted.operatorContour ((finTwoArrowEquiv (Fin L.order)).symm p)
      ((finTwoArrowEquiv (Fin L.order)).symm ij))
    rw [SymPlGH.ordinaryRectangularTensor_contour] at h2
    rw [mul_assoc, ← h1]
    exact h2
  exact idempotent_mem_algNum_of_scaled _ P.code.split.commutantChannel_idempotent.eq (c * s)
    (mul_ne_zero hc hs) hscaled ij p

/-- **The atoms of the code of the palette are algebraic.** -/
theorem paletteAtoms_algebraic (a : P.atoms.A) (i j : Fin L.order) : IsAlgebraic ℚ (P.atoms.P a i j) :=
  mem_algNum.mp (codeAtom_mem_algNum_of_channel P.code.split P.code.oneMultiplicity (paletteChannel_mem_algNum P)
    a i j)

/-! ## The charts -/

/-- The entries of the matrix of an equivalence are algebraic numbers. -/
theorem ofEquiv_mem_algNum {X Y : Type} [DecidableEq Y] (e : X ≃ Y) (y : Y) (x : X) : ofEquiv e y x ∈ algNum := by
  rw [ofEquiv_apply]
  split_ifs
  exacts [one_mem _, zero_mem _]

/-- The entries of an identity matrix are algebraic numbers. -/
theorem one_apply_mem_algNum {X : Type} [DecidableEq X] (y x : X) : (1 : Matrix X X ℂ) y x ∈ algNum := by
  rw [Matrix.one_apply]
  split_ifs
  exacts [one_mem _, zero_mem _]

/-- **The code chart is algebraic** when the atoms are: its entries are the entries of the atoms over `√d`. -/
theorem codeIso_algebraic {n : ℕ} (C : Structural.CodeAtoms (Fin n)) (hC : ∀ a i j, IsAlgebraic ℚ (C.P a i j))
    (p : Fin n × Fin n) (a : C.A) : IsAlgebraic ℚ (Structural.codeIso C p a) := by
  rw [← mem_algNum]
  have hd : ((Real.sqrt (C.d : ℝ) : ℝ) : ℂ) ∈ algNum :=
    sqrt_mem_algNum (Nat.cast_nonneg _) (by exact_mod_cast natCast_mem_algNum C.d)
  change C.P a p.1 p.2 / ((Real.sqrt (C.d : ℝ) : ℝ) : ℂ) ∈ algNum
  rw [div_eq_mul_inv]
  exact mul_mem (mem_algNum.mpr (hC a p.1 p.2)) (inv_mem hd)

/-- The entries of the letter charts of the state palette are algebraic. -/
theorem stateIota_mem_algNum : ∀ (a : PLetter L.period) (x : Index (lineExtAlph P words).dim (letterWordL P a))
    (k : Fin (stateDim P a)), stateIota P words a x k ∈ algNum
  | some (.line r d), x, _ => lineLetterPass_state_mem_algNum L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ (r, d) x
  | some .even, x, k => ofEquiv_mem_algNum (wordPaletteIdx P words (.letter (some .even))) x k
  | some (.odd o), x, k => ofEquiv_mem_algNum (wordPaletteIdx P words (.letter (some (.odd o)))) x k
  | none, p, k => by
    change Structural.codeIso P.atoms p k ∈ algNum
    exact mem_algNum.mpr (codeIso_algebraic P.atoms (paletteAtoms_algebraic P) p k)

/-- The entries of the charts of the palette with field lines on states are algebraic numbers. -/
theorem stateChartL_mem_algNum : ∀ (X : Word (PLetter L.period)) (i : Index (lineExtAlph P words).dim (rL P words X))
    (j : Index (stateDim P) X), stateChartL P words X i j ∈ algNum
  | .empty, i, j => one_apply_mem_algNum (X := Unit) i j
  | .letter a, i, j => stateIota_mem_algNum P words a i j
  | .tensor X Y, i, j => mul_mem (stateChartL_mem_algNum X i.1 j.1) (stateChartL_mem_algNum Y i.2 j.2)

/-- **The chart of every word is algebraic.** -/
theorem stateChartL_algebraic (X : Word (PLetter L.period)) (i : Index (lineExtAlph P words).dim (rL P words X))
    (j : Index (stateDim P) X) : IsAlgebraic ℚ (stateChartL P words X i j) :=
  mem_algNum.mp (stateChartL_mem_algNum P words X i j)

end SymPlGH.Evaluation.Ordinary.Palette
