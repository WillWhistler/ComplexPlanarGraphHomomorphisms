module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZCupAlg
public import SymPlGH.Evaluation.Ordinary.Palette.StateZAlgebraic
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZReadLine
public import SymPlGH.Decision.Spaces.DiagramCompression

/-!
# The controlled projectors of the strand and of the lines have algebraic entries

Lemma 17.29 (the record field contains the entries of the tables),
Theorem 17.5 (the code chart `e_a = vec P_a / √d`).

A diagram whose generators all read with algebraic entries reads with algebraic entries (`read'_mem_algNum`): the
coherence maps are permutations, and products, Kronecker products and adjoints keep algebraic entries. The charts of
the palette are algebraic: the identity on the strand, the presenting isometries of the odd strands built from the core
of the lift and the field vector `φ₀`, the states of the lines and the code chart (`iota_mem_algNum`,
`iotaL_mem_algNum`). So the expansion of every generator with an algebraic host is algebraic (`expandGen_mem_algNum`),
and so are the generators of the enlarged record palette the readers use: the grade reader of the strand, the product
and the unit of the strand, the crossings of the letters (cabled from the four-cycle) and the vacuum of the code.
Hence the controlled projector of the strand (`recordZReadA_mem_algNum`) and the vacuum readers of the letters
(`recordZReadVac_mem_algNum`) have algebraic entries at a chart of the record code letter with algebraic entries, when
their normalizations are algebraic.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum star_mem_algNum)
open SymPlGH.Evaluation.Parity (liftMoment)
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter liftCore_mem_algNum liftPhi_mem_algNum
  liftMoment_mem_algNum sqrt_sum_normSq_mem_algNum lineLetterPass_state_mem_algNum natCast_mem_algNum)
open scoped Matrix Kronecker

/-! ## Diagrams of algebraic generators -/

/-- **A diagram whose marked generators read with algebraic entries reads with algebraic entries**: the coherence maps
are permutations, and products, Kronecker products and adjoints keep algebraic entries. -/
theorem read'_mem_algNum {Λ : Type} (F : Alphabet Λ) {S : ∀ {X Y : Word Λ}, F.Gen X Y → Prop}
    (hS : ∀ {X Y : Word Λ} (g : F.Gen X Y), S g → ∀ i j, F.read g i j ∈ algNum) {X Y : Word Λ}
    {D : Diagram F.Gen X Y} (hD : D.TwoSided S) : ∀ i j, F.read' D i j ∈ algNum := by
  induction hD with
  | gen g h => exact hS g h
  | id X => exact fun i j => one_apply_mem_algNum i j
  | assoc X Y Z => exact fun i j => ofEquiv_mem_algNum _ i j
  | unitL X => exact fun i j => ofEquiv_mem_algNum _ i j
  | unitR X => exact fun i j => ofEquiv_mem_algNum _ i j
  | comp _ _ ihD ihE => exact mul_apply_mem_algNum ihE ihD
  | tensor _ _ ihD ihE => exact kronecker_apply_mem_algNum ihD ihE
  | adjoint _ ih => exact conjTranspose_apply_mem_algNum ih

/-- The chart of every word of a typed realization is algebraic when the charts of its letters are. -/
theorem realizationChart_mem_algNum {Λ Λ' : Type} {A : Alphabet Λ} {B : Alphabet Λ'}
    (T : SymPlGH.Evaluation.Odd.TypedRealization A B) (h : ∀ a i j, T.iota a i j ∈ algNum) :
    ∀ (X : Word Λ) i j, T.chart X i j ∈ algNum
  | .empty, i, j => one_apply_mem_algNum (X := Unit) i j
  | .letter a, i, j => h a i j
  | .tensor X Y, i, j => mul_mem (realizationChart_mem_algNum T h X i.1 j.1) (realizationChart_mem_algNum T h Y i.2 j.2)

/-! ## Cabled crossings -/

section Crossing

variable {Λ : Type} (F : Alphabet Λ)

/-- The cabled passage of a word has algebraic entries when the passages of its letters do. -/
theorem cable_mem_algNum (m : ℕ) (c : ∀ ℓ : Λ, Matrix (Fin (F.dim ℓ) × Fin m) (Fin m × Fin (F.dim ℓ)) ℂ)
    (hc : ∀ ℓ i j, c ℓ i j ∈ algNum) : ∀ (W : Word Λ) i j, cable F m c W i j ∈ algNum
  | .empty, p, q => by
    change (if p.2 = q.1 then (1 : ℂ) else 0) ∈ algNum
    split_ifs
    exacts [one_mem _, zero_mem _]
  | .letter ℓ, p, q => hc ℓ p q
  | .tensor X Y, ((x, y), e'), (e, (x₀, y₀)) => by
    rw [cable_tensor_apply]
    exact sum_mem fun e₁ _ => mul_mem (cable_mem_algNum m c hc X _ _) (cable_mem_algNum m c hc Y _ _)

/-- **The crossing of two words cabled from algebraic letter crossings has algebraic entries.** -/
theorem crossing_mem_algNum
    (χ : ∀ ℓ ℓ' : Λ, Mat F.dim (.tensor (.letter ℓ) (.letter ℓ')) (.tensor (.letter ℓ') (.letter ℓ)))
    (hχ : ∀ ℓ ℓ' i j, χ ℓ ℓ' i j ∈ algNum) : ∀ (X Y : Word Λ) i j, crossing F χ X Y i j ∈ algNum
  | .empty, Y, p, q => by
    change (if p.1 = q.2 then (1 : ℂ) else 0) ∈ algNum
    split_ifs
    exacts [one_mem _, zero_mem _]
  | .letter ℓ, Y, p, q => cable_mem_algNum F (F.dim ℓ) (fun ℓ' => χ ℓ ℓ') (fun ℓ' => hχ ℓ ℓ') Y p q
  | .tensor X₁ X₂, Y, (y, (x₁', x₂')), ((x₁, x₂), y') => by
    rw [crossing_tensor_left_apply]
    exact sum_mem fun y'' _ => mul_mem (crossing_mem_algNum χ hχ X₁ Y _ _) (crossing_mem_algNum χ hχ X₂ Y _ _)

end Crossing

/-! ## The charts and the expanded generators of the palette -/

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "κ" => (Word.letter (none : PLetter L.period))

/-- The entries of the host matrix are algebraic. -/
theorem tri_H_mem_algNum (a b : Fin L.order) : P.tri.H a b ∈ algNum :=
  liftCore_mem_algNum L a b

/-- The base scalar `c₀` is algebraic. -/
theorem c₀_mem_algNum : P.c₀ ∈ algNum :=
  sqrt_sum_normSq_mem_algNum (fun a => liftMoment L a P.r₀) fun a => liftMoment_mem_algNum L a P.r₀

/-- The field vector of the chart of the odd strand is algebraic. -/
theorem φ₀_mem_algNum (b : Fin L.order) : P.φ₀ b ∈ algNum :=
  liftPhi_mem_algNum L P.r₀ (c₀_mem_algNum P) b

/-- The entries of the odd strand embedding are algebraic numbers. -/
theorem oddIso_mem_algNum (p : Fin L.order × Fin L.order) (C : Fin L.order) : oddIso P.tri P.φ₀ p C ∈ algNum := by
  unfold oddIso
  split_ifs
  · exact mul_mem (star_mem_algNum (tri_H_mem_algNum P _ _)) (φ₀_mem_algNum P _)
  · exact zero_mem _

/-- The entries of the dual odd strand embedding are algebraic numbers. -/
theorem oddDualIso_mem_algNum (p : Fin L.order × Fin L.order) (C : Fin L.order) :
    oddDualIso P.tri P.φ₀ p C ∈ algNum := by
  unfold oddDualIso
  split_ifs
  · exact mul_mem (tri_H_mem_algNum P _ _) (star_mem_algNum (φ₀_mem_algNum P _))
  · exact zero_mem _

/-- The entries of the code isometry are algebraic numbers. -/
theorem codeIso_mem_algNum (p : Fin L.order × Fin L.order) (k : P.atoms.A) : codeIso P.atoms p k ∈ algNum :=
  mem_algNum.mpr (codeIso_algebraic P.atoms (paletteAtoms_algebraic P) p k)

/-- **The chart of every letter of the palette is algebraic**: the identity on the strand, the presenting isometry of
an odd strand, the unit on a line and the code chart. -/
theorem iota_mem_algNum : ∀ (a : PLetter L.period) i j, iota P a i j ∈ algNum
  | some .even, i, j => one_apply_mem_algNum (X := Fin L.order) i j
  | some (.odd true), i, j => oddIso_mem_algNum P i j
  | some (.odd false), i, j => oddDualIso_mem_algNum P i j
  | some (.line _ _), _, _ => one_mem _
  | none, p, k => by
    change codeIso P.atoms p k ∈ algNum
    exact codeIso_mem_algNum P p k

/-- The spreading of a letter onto its line object is algebraic: the state of a line, the identity otherwise. -/
theorem spreadL_mem_algNum : ∀ (a : PLetter L.period) i j, spreadL P a i j ∈ algNum
  | some .even, i, j => one_apply_mem_algNum (X := Fin L.order) i j
  | some (.odd _), i, j => one_apply_mem_algNum (X := Fin L.order × Fin L.order) i j
  | some (.line r d), x, _ => lineLetterPass_state_mem_algNum L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ (r, d) x
  | none, i, j => one_apply_mem_algNum (X := Fin L.order × Fin L.order) i j

/-- The entries of the letter charts are algebraic. -/
theorem iotaL_mem_algNum (a : PLetter L.period) : ∀ i j, iotaL P a i j ∈ algNum :=
  mul_apply_mem_algNum (spreadL_mem_algNum P a) (iota_mem_algNum P a)

/-- The chart of every word of the palette is algebraic. -/
theorem chartW_mem_algNum (X : Word (PLetter L.period)) : ∀ i j, (letterRealization P).chart X i j ∈ algNum :=
  realizationChart_mem_algNum (letterRealization P) (iota_mem_algNum P) X

/-- The chart of every word of the palette with the lines on their line objects is algebraic. -/
theorem chartL_mem_algNum (X : Word (PLetter L.period)) : ∀ i j, chartL P words X i j ∈ algNum :=
  realizationChart_mem_algNum (linePaletteRealization P words) (iotaL_mem_algNum P) X

/-- **The expansion of a generator with an algebraic host is algebraic**: the host compressed by the charts and
carried to the line objects. -/
theorem expandGen_mem_algNum {X Y : Word (PLetter L.period)} (g : PalGen L.period words X Y)
    (hg : ∀ i j, host P words g i j ∈ algNum) : ∀ i j, expandGen P words g i j ∈ algNum :=
  mul_apply_mem_algNum (mul_apply_mem_algNum (chartL_mem_algNum P words Y)
    (mul_apply_mem_algNum (mul_apply_mem_algNum (conjTranspose_apply_mem_algNum (chartW_mem_algNum P Y)) hg)
      (chartW_mem_algNum P X)))
    (conjTranspose_apply_mem_algNum (chartL_mem_algNum P words X))

/-- The reading of a generator of the palette with field lines on states is algebraic when its matrix is. -/
theorem statePalette_read_mem_algNum {X Y : Word (PLetter L.period)} (g : (statePalette P words).Gen X Y)
    (hg : ∀ i j, g.1 i j ∈ algNum) : ∀ i j, (statePalette P words).read g i j ∈ algNum :=
  mul_apply_mem_algNum (mul_apply_mem_algNum (conjTranspose_apply_mem_algNum (stateChartL_mem_algNum P words Y)) hg)
    (stateChartL_mem_algNum P words X)

/-! ## The hosts of the readers -/

/-- The entries of the code projection are algebraic. -/
theorem codePK_mem_algNum : ∀ p p', codePK P.atoms p p' ∈ algNum :=
  mul_apply_mem_algNum (codeIso_mem_algNum P) (conjTranspose_apply_mem_algNum (codeIso_mem_algNum P))

/-- The entries of the class diagonal are algebraic numbers. -/
theorem classDiag_mem_algNum (n : ℕ) (p : Fin n × Fin n) (u : Unit) : classDiag (n := n) p u ∈ algNum := by
  unfold classDiag
  split_ifs
  exacts [one_mem _, zero_mem _]

/-- The reader of the grade on the strand has algebraic entries: the code projection with its second input bent up. -/
theorem readAM_mem_algNum : ∀ i j, readAM P.atoms i j ∈ algNum :=
  mul_apply_mem_algNum (kronecker_apply_mem_algNum (codePK_mem_algNum P) one_apply_mem_algNum)
    (mul_apply_mem_algNum (conjTranspose_apply_mem_algNum (ofEquiv_mem_algNum _))
      (mul_apply_mem_algNum (kronecker_apply_mem_algNum one_apply_mem_algNum (classDiag_mem_algNum L.order))
        (conjTranspose_apply_mem_algNum (ofEquiv_mem_algNum _))))

/-- The four-cycle of the triangle data of the lift has algebraic entries. -/
theorem fourCycle_mem_algNum : ∀ i j, fourCycle P.tri i j ∈ algNum := fun _ _ =>
  div_mem (mul_mem (mul_mem (mul_mem (tri_H_mem_algNum P _ _) (tri_H_mem_algNum P _ _))
    (star_mem_algNum (tri_H_mem_algNum P _ _))) (star_mem_algNum (tri_H_mem_algNum P _ _))) (natCast_mem_algNum _)

/-! ## The generators of the readers in the enlarged record palette -/

section Gens

variable (Pz : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even : PLetter L.period))
  (Word.letter (some CompiledLetter.even : PLetter L.period)))

/-- **The generators of the enlarged record palette reading with algebraic entries.** -/
def AlgGenX : ∀ {X Y : Word (PLetter L.period)}, RecordGenX L.period words X Y → Prop :=
  fun g => ∀ i j, (recordPaletteX P words Pz).read g i j ∈ algNum

/-- A generator of the palette with an algebraic host reads with algebraic entries. -/
theorem algGenX_pal {X Y : Word (PLetter L.period)} (g : PalGen L.period words X Y)
    (hg : ∀ i j, host P words g i j ∈ algNum) : AlgGenX P words Pz (.old (.pal g)) :=
  statePalette_read_mem_algNum P words (statePaletteGen P words g) (expandGen_mem_algNum P words g hg)

/-- The grade reader of the strand reads with algebraic entries. -/
theorem algGenX_readA : AlgGenX P words Pz (.old (.pal .readA)) :=
  algGenX_pal P words Pz .readA (readAM_mem_algNum P)

/-- The product of the strand reads with algebraic entries. -/
theorem algGenX_mulA : AlgGenX P words Pz .mulA :=
  statePalette_read_mem_algNum P words _ (conjTranspose_apply_mem_algNum (copyMatrix_mem_algNum L.order))

/-- The unit of the strand reads with algebraic entries. -/
theorem algGenX_unitA : AlgGenX P words Pz .unitA :=
  statePalette_read_mem_algNum P words _ fun _ _ => one_mem _

/-- The crossing of two letters reads with algebraic entries: the cabled four-cycle of their realized words. -/
theorem algGenX_cross (a b : PLetter L.period) : AlgGenX P words Pz (.cross a b) :=
  statePalette_read_mem_algNum P words _
    (crossing_mem_algNum (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms))
      (fun _ _ => fourCycle_mem_algNum P) (letterWordL P a) (letterWordL P b))

/-- The vacuum of the code reads with algebraic entries: the code chart at the vacuum atom. -/
theorem algGenX_vacuum : AlgGenX P words Pz (.old .vacuum) := by
  refine statePalette_read_mem_algNum P words _ fun i j => ?_
  change (codeIso P.atoms * Matrix.of fun (k : P.atoms.A) (_ : Unit) => if k = P.atoms.vac then (1 : ℂ) else 0)
    i j ∈ algNum
  refine mul_apply_mem_algNum (codeIso_mem_algNum P) (fun k u => ?_) i j
  change (if k = P.atoms.vac then (1 : ℂ) else 0) ∈ algNum
  split_ifs
  exacts [one_mem _, zero_mem _]

variable {P words}

/-- **The cabled crossing of a letter past a word is a diagram of algebraic generators.** -/
theorem crossDiagL_twoSided (a : PLetter L.period) :
    ∀ Y : Word (PLetter L.period), (crossDiagL (words := words) a Y).TwoSided (AlgGenX P words Pz)
  | .empty => .comp (.unitR _) (.adjoint (.unitL _))
  | .letter b => .gen _ (algGenX_cross P words Pz a b)
  | .tensor Y₁ Y₂ => .comp (.adjoint (.assoc _ _ _)) (.comp (.tensor (crossDiagL_twoSided a Y₁) (.id _))
      (.comp (.assoc _ _ _) (.comp (.tensor (.id _) (crossDiagL_twoSided a Y₂)) (.adjoint (.assoc _ _ _)))))

/-- **The cabled crossing of two words is a diagram of algebraic generators.** -/
theorem crossDiag_twoSided :
    ∀ X Y : Word (PLetter L.period), (crossDiag (words := words) X Y).TwoSided (AlgGenX P words Pz)
  | .empty, _ => .comp (.unitL _) (.adjoint (.unitR _))
  | .letter a, Y => crossDiagL_twoSided Pz a Y
  | .tensor X₁ X₂, Y => .comp (.assoc _ _ _) (.comp (.tensor (.id _) (crossDiag_twoSided X₂ Y))
      (.comp (.adjoint (.assoc _ _ _)) (.comp (.tensor (crossDiag_twoSided X₁ Y) (.id _)) (.assoc _ _ _))))

/-- The centre choices of the strand are a diagram of algebraic generators. -/
theorem rqCentreDiag_twoSided : (rqCentreDiag L words).TwoSided (AlgGenX P words Pz) :=
  .comp (.adjoint (.gen _ (algGenX_mulA P words Pz)))
    (.comp (.tensor (.id _) (.comp (.adjoint (.gen _ (algGenX_mulA P words Pz)))
      (.adjoint (crossDiag_twoSided Pz αA αA)))) (.adjoint (.assoc _ _ _)))

/-- The reader of the strand at the refined tags is a diagram of algebraic generators. -/
theorem rqDiagA_twoSided : (rqDiagA L words).TwoSided (AlgGenX P words Pz) :=
  .comp (.gen _ (algGenX_readA P words Pz))
    (.comp (.tensor (.id _) (rqCentreDiag_twoSided Pz)) (.adjoint (.assoc _ _ _)))

/-- The vacuum of the record code letter is a diagram of algebraic generators. -/
theorem vacZDiag_twoSided : (vacZDiag L words).TwoSided (AlgGenX P words Pz) :=
  .comp (.adjoint (.unitL _)) (.tensor (.gen _ (algGenX_vacuum P words Pz))
    (.comp (.adjoint (.unitL _)) (.tensor (.gen _ (algGenX_unitA P words Pz)) (.gen _ (algGenX_unitA P words Pz)))))

/-- The vacuum reader of a letter is a diagram of algebraic generators. -/
theorem rqDiagVac_twoSided (y : CompiledLetter L.period) : (rqDiagVac L words y).TwoSided (AlgGenX P words Pz) :=
  .comp (.adjoint (.unitL _)) (.tensor (vacZDiag_twoSided Pz) (.id _))

end Gens

/-! ## The readers of the record palette at refined tags -/

variable {P words}

/-- **The controlled projector of the strand at the refined tags has algebraic entries** (Lemma 17.26), at a chart of
the record code letter with algebraic entries and an algebraic normalization. -/
theorem recordZReadA_mem_algNum (Z : ZChart P words) (hZ : ∀ r a, IsAlgebraic ℚ (Z.iso r a)) {cA : ℂ}
    (hc : cA ∈ algNum) (i j) : recordZReadA P words Z cA i j ∈ algNum := by
  rw [recordZReadA, Matrix.smul_apply, smul_eq_mul]
  refine mul_mem hc ?_
  exact mul_apply_mem_algNum (mul_apply_mem_algNum
    (conjTranspose_apply_mem_algNum fun i j => mem_algNum.mpr (zChartX_algebraic Z hZ (.tensor κ αA) i j))
    (read'_mem_algNum (recordPaletteX P words Z.proj) (fun _ h => h) (rqDiagA_twoSided Z.proj)))
    (fun i j => mem_algNum.mpr (zChartX_algebraic Z hZ αA i j)) i j

/-- **The vacuum reader of a letter has algebraic entries** (Lemma 17.26), at a chart of the record code letter with
algebraic entries and an algebraic normalization. -/
theorem recordZReadVac_mem_algNum (Z : ZChart P words) (hZ : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
    (y : CompiledLetter L.period) {c : ℂ} (hc : c ∈ algNum) (i j) : recordZReadVac P words Z y c i j ∈ algNum := by
  rw [recordZReadVac, Matrix.smul_apply, smul_eq_mul]
  refine mul_mem hc ?_
  exact mul_apply_mem_algNum (mul_apply_mem_algNum
    (conjTranspose_apply_mem_algNum fun i j =>
      mem_algNum.mpr (zChartX_algebraic Z hZ (.tensor κ (.letter (some y))) i j))
    (read'_mem_algNum (recordPaletteX P words Z.proj) (fun _ h => h) (rqDiagVac_twoSided Z.proj y)))
    (fun i j => mem_algNum.mpr (zChartX_algebraic Z hZ (.letter (some y)) i j)) i j

end SymPlGH.Evaluation.Ordinary.Palette
