module

public import SymPlGH.Paper.Section15StepsBothSidesAssembly
public import SymPlGH.Paper.Section15StepsListFullPlaces
public import SymPlGH.Paper.Section15StepsLiftsPaddingFaithful
public import SymPlGH.Paper.Section15StepsSymmetryConcrete
public import SymPlGH.Paper.Section15StepsSymmetryCInstanceJoined
public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete
public import SymPlGH.Paper.Section15StepsFineStringsConcrete
public import SymPlGH.Paper.ComponentGrades.Strand
public import SymPlGH.Evaluation.Odd.Fine.SelfMonodromyGrades
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCut

/-!
# Printed statements of Section 15, Part D (Lemmas 15.29 to 15.55), each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a conjunction, in the
setting of the paper, and proves it from the theorems that state its clauses.

The setting of Part D is one weighted Hadamard matrix of finite type, presented over a field with a conjugation and
the square roots, with its support pair, and the fine classes of that pair: in the formal development a cell
`cell : RNatCell S C finite` of the matrix at the support pair, which carries the matrices of the shores, the
transfers of their banks in both directions, the conjugation and the square roots of the field, and the fine code
data. Every two-power cyclic datum of finite raw type with a conjugation and the square roots has such a cell at every
support pair (`exists_rnatCell`). The theorems below hold at every cell.

* `lemma_15_29_printed`: Lemma 15.29 (Step 4: the grades form a group, and the product is graded), at every component
  of the unit of every fine datum.
* `lemma_15_39_printed`: Lemma 15.39 ((7h) both sides; the fine classes pass every string returning to a place).
* `lemma_15_40_printed`: Lemma 15.40 ((7i) every place of a list is full; the padding is faithful).
* `lemma_15_44_printed`: Lemma 15.44 (Step 9: (i), (ii), (iii)).
* `lemma_15_45_printed`: Lemma 15.45 ((10a) places and cups pass every lift).
* `lemma_15_48_printed`: Lemma 15.48 ((10d) the two passages of two lifts are inverse to each other).
* `lemma_15_51_printed`: Lemma 15.51 ((10g) every place survives).
* `lemma_15_53_printed`: Lemma 15.53 ((10i) the range rule for a single wire).
* `lemma_15_55_printed`: Lemma 15.55 ((10k) single wires and the lifts of grade zero).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.PrintedFirstB

/-! ### Lemma 15.29 -/

section Grades

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Fine
open scoped Matrix

attribute [local instance] SymPlGH.Evaluation.Odd.Fine.StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

/-- The passage of a fine strand through a fine strand keeps the grades of both its factors, at a component of the
fine opening. -/
theorem fineCut_pass_keeps_grades {d : FineCodeData X CR CL} (c : FineCut d) (p p' : Bool)
    (a : (c.strands.strand p).ι) (b : (c.strands.strand p').ι) :
    ((c.strands.strand p).proj a ⊗ₘ (c.strands.strand p').proj b) ≫
        c.crossings.pass p (c.strands.strand p').A.obj =
      c.crossings.pass p (c.strands.strand p').A.obj ≫
        ((c.strands.strand p').proj b ⊗ₘ (c.strands.strand p).proj a) := by
  have hn : ((c.strands.strand p).A.obj ◁ (c.strands.strand p').proj b) ≫
      c.crossings.pass p (c.strands.strand p').A.obj =
      c.crossings.pass p (c.strands.strand p').A.obj ≫ ((c.strands.strand p').proj b ▷ (c.strands.strand p).A.obj) :=
    c.crossings.natProj p p' b
  have hM := d.fineCutCrossings_monodromyGraded c.R c.hV c.hp c.pass c.hk c.full c.vacR c.vacL c.hzR c.hzL c.hmin
  have he : ((c.strands.strand p).proj a ▷ (c.strands.strand p').A.obj) ≫
      c.crossings.pass p (c.strands.strand p').A.obj =
      c.crossings.pass p (c.strands.strand p').A.obj ≫ ((c.strands.strand p').A.obj ◁ (c.strands.strand p).proj a) := by
    cases p <;> cases p'
    · exact c.crossings.projFlip_self hM false a
    · exact c.crossings.projFlip_L_R a
    · exact c.crossings.projFlip_R_L a
    · exact c.crossings.projFlip_self hM true a
  rw [MonoidalCategory.tensorHom_def, Category.assoc, hn, ← Category.assoc, he, Category.assoc,
    ← MonoidalCategory.tensorHom_def']

/-- The dagger of the category of a cut. -/
abbrev cutDagger {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : SymPlGH.MonoidalDagger C}
    {R : SymPlGH.Evaluation.Symmetric.PositiveRead D} (_ : CutStrands R) :
    SymPlGH.MonoidalDagger C := D

/-- **Lemma 15.29 (Step 4: the grades form a group, and the product is graded)**, as printed, on every component of
the unit (a component `c` of the fine opening of a fine datum `d`), for the fine classes of each side `p` (`D_L` for
`false`, `D_R` for `true`): the numbers of the labels form an abelian group, the grades, in exactly one way such that
the number of `P_0` is `0` and `μ (Π_γ ⊗ Π_γ') μ^* = s⁻¹ Π_(γ+γ')` for all `γ`, `γ'` (and the group law of the grades
is that one); the unit has the grade zero; the cup `μ^* 1` lies in the sum of the products of the parts of opposite
grades; and every passage of the fine classes of a side through those of a side keeps the grades of both its
factors. -/
theorem lemma_15_29_printed {d : FineCodeData X CR CL} (c : FineCut d) :
    (∀ p : Bool,
      (∃! G : AddCommGroup (c.strands.strand p).ι,
        (@OfNat.ofNat (c.strands.strand p).ι 0 (@Zero.toOfNat0 (c.strands.strand p).ι G.toZero) =
          (c.strands.strand p).vac) ∧
          ∀ a b, (cutDagger c.strands).adjoint (c.strands.strand p).A.mul ≫
              ((c.strands.strand p).proj a ⊗ₘ (c.strands.strand p).proj b) ≫ (c.strands.strand p).A.mul =
            (((c.strands.strand p).s : ℂ))⁻¹ • (c.strands.strand p).proj
              (@HAdd.hAdd (c.strands.strand p).ι (c.strands.strand p).ι (c.strands.strand p).ι
                (@instHAdd (c.strands.strand p).ι G.toAdd) a b)) ∧
      ((0 : (c.strands.strand p).ι) = (c.strands.strand p).vac ∧
        ∀ a b, (cutDagger c.strands).adjoint (c.strands.strand p).A.mul ≫
            ((c.strands.strand p).proj a ⊗ₘ (c.strands.strand p).proj b) ≫ (c.strands.strand p).A.mul =
          (((c.strands.strand p).s : ℂ))⁻¹ • (c.strands.strand p).proj (a + b)) ∧
      (c.strands.strand p).A.unit ≫ (c.strands.strand p).proj 0 = (c.strands.strand p).A.unit ∧
      ∀ a b : (c.strands.strand p).ι, a + b ≠ 0 →
        ((c.strands.strand p).A.unit ≫ (cutDagger c.strands).adjoint (c.strands.strand p).A.mul) ≫
          ((c.strands.strand p).proj a ⊗ₘ (c.strands.strand p).proj b) = 0) ∧
    ∀ (p p' : Bool) (a : (c.strands.strand p).ι) (b : (c.strands.strand p').ι),
      ((c.strands.strand p).proj a ⊗ₘ (c.strands.strand p').proj b) ≫
          c.crossings.pass p (c.strands.strand p').A.obj =
        c.crossings.pass p (c.strands.strand p').A.obj ≫
          ((c.strands.strand p').proj b ⊗ₘ (c.strands.strand p).proj a) := by
  refine ⟨fun p => ?_, fineCut_pass_keeps_grades c⟩
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := SymPlGH.Paper.ComponentGrades.StrandComponent.grades (c.strands.strand p)
  exact ⟨h1, ⟨h2, h3⟩, h4, h5⟩

end Grades

/-! ### Lemmas 15.39 to 15.55 -/

section PartD

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.Section15Steps
  SymPlGH.Paper.Section15Steps.NumberedCalculus
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **Lemma 15.39 ((7h) The other numbering, the other side, and both sides)**, as printed, at every cell: with the lists of both coarse label wires adjoined
and `c = (𝔩, 𝔯)` a place (the numbers `𝔩` of the left kind and `𝔯` of the right kind carrying the distinguished
classes), the fine classes of rows and of columns pass every string `T^c` returning to the place (`FinePasses`: by
realisable passages on the range of `T^c` with self-adjoint blocks, commuting with the two actions of the list
algebra, satisfying the Yang–Baxter relation with the passage of the fine classes through each other of Step 1, with
a seed in `T^c` that is not zero and transparent for both passages); the fine classes are carried through the lists
of their own side by the inverse of the passage of those lists (`ρ_L`, `ρ_R`), the seed is `w̃_T`, and for `V Vᵛ` the
passage of the rows is that of the host, whose unit is transparent (`FinePassesSeedHost`). -/
theorem lemma_15_39_printed (cell : RNatCell S C finite) {N : ℕ} (sort : Fin N → Bool) :
    ∀ (lnum rnum : Fin N) (_ : sort lnum = false) (_ : sort rnum = true)
      (a : (outerCodeFamily _ _ cell.M.hL cell.M.hR).X (sort lnum))
      (b : (outerCodeFamily _ _ cell.M.hL cell.M.hR).X (sort rnum)),
      HEq a S.charts.left.referenceClass → HEq b S.charts.right.referenceClass →
        ∃ FPc : ∀ T : List Bool,
            FinePasses (shoreKindCharts cell.M) sort (shoreFineWires cell.M cell.d) (place _ sort lnum rnum a b) T,
          Corner.FinePassesSeedHost cell.M cell.d sort (place _ sort lnum rnum a b) FPc :=
  Corner.bothSidesSeedHost cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d sort

/-- **Lemma 15.40 ((7i) Strings that do not return; the padding is faithful)**, as printed, at all matrices of the shores and every place `p_c`:
on `𝒩 ⊗ V` and on `𝒩 ⊗ Vᵛ`, `tr(l(p_c) r(k)) = m τ(k)` for every `k` of the list algebra, and with left and right
exchanged, `m = |rsup| |csup| / n` and `τ(k)` the trace of the left multiplication by `k`; consequently a map between
strings with lists that commutes with the two actions and whose padding at the place vanishes is zero. -/
theorem lemma_15_40_printed {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
    (M : pair.ShoreMatrices C finite charts) {N : ℕ} {sort : Fin N → Bool}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc) :
    (∀ (b : Bool) (k : CodeFamily.Tup (shoreFamily M) sort → ℂ),
      (adjLeft (Y := Fin q) (shoreFamily M) sort pc *
          adjRight (shoreFamily M) sort ((shoreKindCharts M).legCarrier b) k).trace =
        ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) *
          (listLeft (shoreFamily M) sort k).trace ∧
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).legCarrier b) pc *
          adjLeft (Y := Fin q) (shoreFamily M) sort k).trace =
        ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) *
          (listLeft (shoreFamily M) sort k).trace) ∧
    ∀ (T T' : List Bool) (f : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T')
        (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ),
      (∀ η, f * adjLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * f) →
      (∀ η, f * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η =
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') η * f) →
      padMap (shoreKindCharts M) sort pc f = 0 → f = 0 := by
  refine ⟨?_, paddingFaithful_place M hpc⟩
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  exact placesFull_shore M sort lnum rnum hl hr a b ha hb

/-- **Lemma 15.44 (Step 9: symmetry, and signed coordinates)**, as printed, at every cell and every place `p_c` of a list of numbers of both kinds,
for the objects of grade zero:
(i) if a wire `T^c` is passed by the fine classes in two ways `W₁`, `W₂` (each as in Lemma 15.39, or each on the
range `Q` of a realisable projection on `T^c`) with a common nonzero vector transparent for both ways, the two
passages of every object of grade zero through it agree;
(ii) for two objects `X`, `X'` of grade zero the passage of `X` through `X'` is the inverse of the passage of `X'`
through `X`;
(iii) with the numbering of the joined family adjoined, for a set `𝔉'` of maps between the objects of grade zero
containing the maps `𝔉₀` that have lifts, each commuting with the two actions and with the passages of the objects
of grade zero (`PrintedMaps`), a nonzero central projection `e` acting alike from the left and from the right on
every object of grade zero (`NumCut`), and the closed diagrams built from `𝔉'` scalars on `e`, the objects of grade
zero cut by `e`, with the linear combinations of the maps of `𝔉'`, are a scalar calculus (the pair criterion `U`
with the passages of the letters as central symmetric letters) and have signed coordinates. -/
theorem lemma_15_44_printed (cell : RNatCell S C finite) :
    -- (i)
    (∀ {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily cell.M).Tup sort → ℂ} (hpc : IsPlace cell.M sort pc)
      (X : GradeZeroRange cell.M cell.d sort pc (fun T => Corner.bothSidesFP cell.M cell.xfer cell.roots cell.conj
        cell.keep cell.positive cell.d sort hpc (padded T))),
      (∀ (T : List Bool) (W₁ W₂ : FinePasses (shoreKindCharts cell.M) sort (shoreFineWires cell.M cell.d) pc T)
          (y : (shoreFamily cell.M).Tup sort × strType q T → ℂ),
          returning (shoreKindCharts cell.M) sort pc T *ᵥ y = y → y ≠ 0 →
          (∀ b, Transparent (finePassOf W₁ b) y) → (∀ b, Transparent (finePassOf W₂ b) y) →
          X.passAt W₂ = X.passAt W₁) ∧
      ∀ (T : List Bool) (Q : Matrix ((shoreFamily cell.M).Tup sort × strType q T)
          ((shoreFamily cell.M).Tup sort × strType q T) ℂ)
          (W₁ W₂ : FinePassesOn (shoreKindCharts cell.M) sort (shoreFineWires cell.M cell.d) pc T Q)
          (y : (shoreFamily cell.M).Tup sort × strType q T → ℂ),
          Q *ᵥ y = y → y ≠ 0 →
          (∀ b, Transparent (finePassOfOn W₁ b) y) → (∀ b, Transparent (finePassOfOn W₂ b) y) →
          X.passAtOn W₂ = X.passAtOn W₁) ∧
    -- (ii)
    (∀ {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily cell.M).Tup sort → ℂ} (hpc : IsPlace cell.M sort pc)
      (X X' : GradeZeroRange cell.M cell.d sort pc (fun T => Corner.bothSidesFP cell.M cell.xfer cell.roots
        cell.conj cell.keep cell.positive cell.d sort hpc (padded T))),
      X.cross X' * X'.cross X = 1) ∧
    -- (iii)
    ∀ {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily cell.M) sort → ℂ}
      {FP : ∀ T : List Bool, FinePasses (shoreKindCharts cell.M) sort (shoreFineWires cell.M cell.d) pc (padded T)}
      {n : ℕ} {srt : Fin (n + 2) → Bool ⊕ Bool} {k : ℕ} {R : (joinedFamily cell.M cell.d).SlotResolution srt k}
      {E : NumCut (joinedNumFactor cell.M cell.xfer cell.conj cell.keep cell.d srt R)}
      (Φ : PrintedMaps (joinedNumFactor cell.M cell.xfer cell.conj cell.keep cell.d srt R) E)
      (hF0 : ∀ U V f, IsF0WordMap cell.M cell.d sort pc FP U V f → f ∈ Φ.maps U V) (he : E.e ≠ 0)
      (hcl : ClosedScalars (printedCalc Φ)),
      type_of% (lemma15_44_iii_joinedNumbering cell.M cell.xfer cell.conj cell.keep cell.d Φ hF0 he hcl) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N sort pc hpc X
    refine ⟨?_, fun T Q W₁ W₂ y hyQ hy0 hy₁ hy₂ => X.passAtOn_twoWays cell.lxfer W₁ W₂ y hyQ hy0 hy₁ hy₂⟩
    intro T W₁ W₂ y hyQ hy0 hy₁ hy₂
    have h := X.passAtOn_twoWays cell.lxfer
      (Corner.placeOn cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d sort hpc W₁)
      (Corner.placeOn cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d sort hpc W₂) y hyQ hy0
      (by rw [Corner.finePassOfOn_placeOn]; exact hy₁) (by rw [Corner.finePassOfOn_placeOn]; exact hy₂)
    unfold GradeZeroRange.passAtOn at h
    rw [Corner.finePassOfOn_placeOn, Corner.finePassOfOn_placeOn] at h
    exact h
  · intro N sort pc hpc X X'
    exact GradeZeroRange.cross_symm cell.lxfer X X'
  · intro N sort pc FP n srt k R E Φ hF0 he hcl
    exact lemma15_44_iii_joinedNumbering cell.M cell.xfer cell.conj cell.keep cell.d Φ hF0 he hcl

/-- **Lemma 15.45 ((10a) Places and cups pass every lift)**, as printed, at every cell: let `X` be an object of grade
zero, lifted at a place `c` (`Y`). Every realisable central projection `y` of the list algebra acts in the same way
from the left and from the right on `X^♮_c`; so `R^c_{X,T}` commutes with the action of `y` at every junction of
every string `T`, in particular with that of `p_{c'}` for every place `c'`; and the lift passes the two cups of a leg,
with no junction cut, and their adjoint caps. -/
theorem lemma_15_45_printed (cell : RNatCell S C finite) {N : ℕ} {sort : Fin (N + 1) → Bool}
    {pc : (shoreFamily cell.M).Tup sort → ℂ} (hpc : IsPlace cell.M sort pc)
    {X : GradeZeroRange cell.M cell.d sort pc (fun T => Corner.bothSidesFP cell.M cell.xfer cell.roots cell.conj
      cell.keep cell.positive cell.d sort hpc (padded T))} (Y : Lifted X) :
    (∀ y, RealisableCentralProjection cell.M sort y → Y.Λ.bim.l y = Y.Λ.bim.r y) ∧
    (∀ y, RealisableCentralProjection cell.M sort y → ∀ T T' : List Bool,
      relRule Y (T ++ T') (junctionAction (shoreKindCharts cell.M) sort T T' y)) ∧
    (∀ pc' : (shoreFamily cell.M).Tup sort → ℂ, IsPlace cell.M sort pc' → ∀ T T' : List Bool,
      relRule Y (T ++ T') (junctionAction (shoreKindCharts cell.M) sort T T' pc')) ∧
    LiftPassesUnchanged Y [false, true] (cupMap (shoreFamily cell.M) sort) ∧
    LiftPassesUnchanged Y [true, false] (cupMap' (shoreFamily cell.M) sort) ∧
    anchorRule Y [false, true] [] (cap cell.M sort) ∧ anchorRule Y [true, false] [] (cap' cell.M sort) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    Corner.bothSides_placesCups cell.M cell.lxfer cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d hpc Y
  exact ⟨h1, h2, fun pc' hpc' => h2 pc' (realisableCentralProjection_place cell.M cell.xfer cell.roots cell.conj
    cell.keep cell.positive hpc'), h3, h4, h5, h6⟩

/-- **Lemma 15.48 ((10d) The two passages are inverse to each other)**, as printed, at every cell: for any two objects `X`, `X'` of grade zero, lifted at any two
places `c` and `c'` (`Y₁`, `Y₂`), with the realisations of the lifts read out of their strings by the readouts at
the places (Lemma 15.46), `c_{X',X} c_{X,X'} = 1` on `X^♮_c ⊗_𝒩 X'^♮_{c'}` (15.liftsymm). -/
theorem lemma_15_48_printed (cell : RNatCell S C finite) {N : ℕ} {sort : Fin (N + 1) → Bool}
    {pc pc' : (shoreFamily cell.M).Tup sort → ℂ} (hpc : IsPlace cell.M sort pc) (hpc' : IsPlace cell.M sort pc')
    {X : GradeZeroRange cell.M cell.d sort pc (fun T => Corner.bothSidesFP cell.M cell.xfer cell.roots cell.conj
      cell.keep cell.positive cell.d sort hpc (padded T))}
    {X' : GradeZeroRange cell.M cell.d sort pc' (fun T => Corner.bothSidesFP cell.M cell.xfer cell.roots cell.conj
      cell.keep cell.positive cell.d sort hpc' (padded T))}
    (Y₁ : Lifted X) (Y₂ : Lifted X') :
    liftCross Y₂ Y₁ (wordLen X.word) (realOf (placeReadout cell.M cell.d sort pc (Corner.bothSidesFP cell.M cell.xfer
        cell.roots cell.conj cell.keep cell.positive cell.d sort hpc)) Y₁) (placeScale pair X.word) *
      liftCross Y₁ Y₂ (wordLen X'.word) (realOf (placeReadout cell.M cell.d sort pc' (Corner.bothSidesFP cell.M
        cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d sort hpc')) Y₂) (placeScale pair X'.word) =
    balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l :=
  Corner.bothSides_liftCross_inverse_holds cell.M cell.lxfer cell.xfer cell.roots cell.conj cell.keep cell.positive
    cell.d hpc hpc' Y₁ Y₂ hpc hpc'
    (Corner.bothSides_realisations cell.M cell.lxfer cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d
      hpc).1
    (Corner.bothSides_realisations cell.M cell.lxfer cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d
      hpc').1

/-- **Lemma 15.51 ((10g) Every place survives)**, as printed, at every cell: let `D` be `F_L` or `F_R` (`b`), lifted
at a place `c` (`Pw`), and `c₁` any place. The action of `p_{c₁}` at the inner junction of the host at `c` commutes
with the passage of `D` through the host; hence `l(p_{c₁}) = r(p_{c₁})` on the lift `D^♮_c`, and `R^c_{D,T}` commutes
with the action of `p_{c₁}` at every junction of every string `T` of legs. -/
theorem lemma_15_51_printed (cell : RNatCell S C finite) {N : ℕ} {sort : Fin (N + 1) → Bool}
    {pc : (shoreFamily cell.M).Tup sort → ℂ} (hpc : IsPlace cell.M sort pc) (b : Bool)
    (Pw : LiftedString (M := cell.M) (d := cell.d) (sort := sort) (pc := pc)
      (FP := fun T => Corner.bothSidesFP cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d sort hpc
        (padded T)) [(b, false)]) :
    ∀ y : (shoreFamily cell.M).Tup sort → ℂ, IsPlace cell.M sort y →
      paddedFinePass cell.M cell.d sort pc (fun T => Corner.bothSidesFP cell.M cell.xfer cell.roots cell.conj
          cell.keep cell.positive cell.d sort hpc (padded T)) [] b *
          ((1 : Matrix (fineWire cell.d b) (fineWire cell.d b) ℂ) ⊗ₖ
            junctionAt (shoreKindCharts cell.M) sort [true] [false] (T := padded []) rfl y) =
        (junctionAt (shoreKindCharts cell.M) sort [true] [false] (T := padded []) rfl y ⊗ₖ
            (1 : Matrix (fineWire cell.d b) (fineWire cell.d b) ℂ)) *
          paddedFinePass cell.M cell.d sort pc (fun T => Corner.bothSidesFP cell.M cell.xfer cell.roots cell.conj
            cell.keep cell.positive cell.d sort hpc (padded T)) [] b ∧
      Pw.Λ.bim.l y = Pw.Λ.bim.r y ∧
      ∀ T T' : List Bool, relRule Pw (T ++ T') (junctionAction (shoreKindCharts cell.M) sort T T' y) :=
  Corner.bothSides_everyPlace cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d hpc b Pw

/-- **Lemma 15.53 ((10i) The range rule for a single wire)**, as printed, at every cell: let `D` be `F_L` or `F_R`
(`b`), lifted at a place `c` (`Pw`), `T` a string of legs, `J` a realisable orthogonal projection of `𝒩 ⊗ T` that
commutes with the two actions, and `g : 𝒩 → 𝒩 ⊗ T` a nonzero map that commutes with the two actions, with `J g = g`
and `R^c_{D,T} (1 ⊗ g) = g ⊗ 1`. Then `R^c_{D,T} (1 ⊗ J) = (J ⊗ 1) R^c_{D,T}` (15.rangerule). -/
theorem lemma_15_53_printed (cell : RNatCell S C finite) {N : ℕ} {sort : Fin (N + 1) → Bool}
    {pc : (shoreFamily cell.M).Tup sort → ℂ} (hpc : IsPlace cell.M sort pc) (b : Bool)
    (Pw : LiftedString (M := cell.M) (d := cell.d) (sort := sort) (pc := pc)
      (FP := fun T => Corner.bothSidesFP cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d sort hpc
        (padded T)) [(b, false)]) :
    ∀ (T : List Bool) (J : Matrix ((shoreFamily cell.M).Tup sort × strType q T)
        ((shoreFamily cell.M).Tup sort × strType q T) ℂ)
      (g : Matrix ((shoreFamily cell.M).Tup sort × strType q T) ((shoreFamily cell.M).Tup sort) ℂ),
      (shoreKindCharts cell.M).Realisable sort T T J → Jᴴ = J → J * J = J → ActsCommute cell.M sort T T J →
      g ≠ 0 → (∀ η, g * listLeft (shoreFamily cell.M) sort η = adjLeft (shoreFamily cell.M) sort η * g) →
      (∀ η, g * listRight (shoreFamily cell.M) sort η =
        adjRight (shoreFamily cell.M) sort ((shoreKindCharts cell.M).strCarrier T) η * g) →
      J * g = g → LiftPassesUnchanged Pw T g → relRule Pw T J :=
  Corner.bothSides_rangeRule cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d hpc b Pw

end PartD

/-! ### Lemma 15.55 -/

section SingleWires

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.Section15Steps
  SymPlGH.Paper.Section15Steps.Corner
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **Lemma 15.55 ((10k) Single wires and the lifts of grade zero)**, as printed, at every cell: let `Y` be an
object of grade zero, lifted at any place `c`, the single wires being lifted at any places `c'` with their
realisations (Lemma 15.46). Its lift passes every fine string, letter by letter (L1: `R_{X,T T'}` is `R_{X,T'}`
after `R_{X,T}`, the passage through a fine string being that through its string of legs), and:
(K1) the projection rule: the passage commutes with every realisable idempotent of the fine string that commutes
with the two actions;
(K2) the anchor rule: the passages commute with every realisable map between fine strings that carries one map
which is passed unchanged to a nonzero map which is passed unchanged;
(K3) the lift passes unchanged the cups and caps of the legs, the realised units of the places, the lifted units,
products and cups of the single wires, and the seed with the unit of the numbering;
(K4) the passages of the lift commute with the passages of the single wires through one another and through the
legs;
(K5) the lifted fusion identity `s (1 ⊗ μ^♮)(Π^♮ ⊗ 1)(1 ⊗ (μ^♮)^*) = 1` on `P ⊗_𝒩 P`, `Π` the projection of `D ⊗ D`
onto its part of grade zero and `s` the number of the grades of the side;
(K6) a string of lifts of single wires between the legs `V` and `Vᵛ`, cut at a place `c₁`, is that string beside the
doubled wire at `c₁`, by a unitary that commutes with the two actions and with the passages of the lift (and the same
with `Vᵛ` and `V` exchanged). -/
theorem lemma_15_55_printed (cell : RNatCell S C finite) {N : ℕ} {sort : Fin (N + 1) → Bool}
    {pc : (shoreFamily cell.M).Tup sort → ℂ} (hpc : IsPlace cell.M sort pc)
    {X : GradeZeroRange cell.M cell.d sort pc (fun T => bothSidesFP cell.M cell.xfer cell.roots cell.conj
      cell.keep cell.positive cell.d sort hpc (padded T))} (Y : Lifted X) :
    rule_L1 Y ∧
      -- (K1)
      (∀ (F : List (FineComp cell.M cell.d sort)) (E : Matrix ((shoreFamily cell.M).Tup sort × strType q (fineLegs F)) ((shoreFamily cell.M).Tup sort × strType q (fineLegs F)) ℂ),
        FineLawful F → (shoreKindCharts cell.M).Realisable sort (fineLegs F) (fineLegs F) E → E * E = E →
        ActsCommute cell.M sort (fineLegs F) (fineLegs F) E → E * fineProj F = E → fineProj F * E = E →
        relRule Y (fineLegs F) E) ∧
      -- (K2)
      (∀ (F F' : List (FineComp cell.M cell.d sort)) (f : Matrix ((shoreFamily cell.M).Tup sort × strType q (fineLegs F')) ((shoreFamily cell.M).Tup sort × strType q (fineLegs F)) ℂ)
          (g : Matrix ((shoreFamily cell.M).Tup sort × strType q (fineLegs F)) ((shoreFamily cell.M).Tup sort) ℂ),
        FineLawful F → FineLawful F' → (shoreKindCharts cell.M).Realisable sort (fineLegs F) (fineLegs F') f →
        ActsCommute cell.M sort (fineLegs F) (fineLegs F') f → f * fineProj F = f → fineProj F' * f = f →
        (∀ η, g * listLeft (shoreFamily cell.M) sort η = adjLeft (shoreFamily cell.M) sort η * g) →
        (∀ η, g * listRight (shoreFamily cell.M) sort η =
          adjRight (shoreFamily cell.M) sort ((shoreKindCharts cell.M).strCarrier (fineLegs F)) η * g) →
        fineProj F * g = g → f * g ≠ 0 → LiftPassesUnchanged Y (fineLegs F) g →
        LiftPassesUnchanged Y (fineLegs F') (f * g) → anchorRule Y (fineLegs F) (fineLegs F') f) ∧
      -- (K3)
      (LiftPassesUnchanged Y [false, true] (cupMap (shoreFamily cell.M) sort) ∧
        LiftPassesUnchanged Y [true, false] (cupMap' (shoreFamily cell.M) sort) ∧
        anchorRule Y [false, true] [] (cap cell.M sort) ∧ anchorRule Y [true, false] [] (cap' cell.M sort) ∧
        (∀ y : (shoreFamily cell.M).Tup sort → ℂ, IsPlace cell.M sort y → LiftPassesUnchanged Y realString (realUnit (shoreKindCharts cell.M) sort y)) ∧
        (∀ (b : Bool) (pc' : (shoreFamily cell.M).Tup sort → ℂ) (hpc' : IsPlace cell.M sort pc')
            (Pw : LiftedString (M := cell.M) (d := cell.d) (sort := sort) (pc := pc')
              (FP := fun T => bothSidesFP cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d sort hpc' (padded T)) [(b, false)])
            (P2 : LiftedString (M := cell.M) (d := cell.d) (sort := sort) (pc := pc')
              (FP := fun T => bothSidesFP cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d sort hpc' (padded T)) [(b, false), (b, false)])
            (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) (u : Matrix Pw.Λ.L ((shoreFamily cell.M).Tup sort) ℂ),
          IsProductLift Pw Pw P2 (stringJuxt cell.d [(b, false)] [(b, false)]) U → IsLiftOf P2 Pw (strMul cell.d b) μl →
          IsLiftedVector Pw (fun _ => 1) u →
          let ρ := wireRealisation cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d hpc' Pw
          LiftPassesUnchanged Y (realPow 1) (ρ * u) ∧
          anchorRule Y (realPow 1 ++ realPow 1) (realPow 1) (realisedProduct ρ U μl) ∧
          anchorRule Y (realPow 1) (realPow 1 ++ realPow 1) (realisedProduct ρ U μl)ᴴ ∧
          LiftPassesUnchanged Y (realPow 1 ++ realPow 1) (realisedPair ρ ρ * U * μlᴴ * u) ∧
          anchorRule Y (realPow 1 ++ realPow 1) []
            (emptyIns (M := cell.M) (sort := sort) (q := q) * (realisedPair ρ ρ * U * μlᴴ * u)ᴴ)) ∧
        LiftPassesUnchanged Y [true] (seedUnitIns cell.M sort)) ∧
      -- (K4)
      (∀ (b b' : Bool) (pc₁ pc₂ : (shoreFamily cell.M).Tup sort → ℂ) (hpc₁ : IsPlace cell.M sort pc₁) (hpc₂ : IsPlace cell.M sort pc₂)
          (Pw : LiftedString (M := cell.M) (d := cell.d) (sort := sort) (pc := pc₁)
            (FP := fun T => bothSidesFP cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d sort hpc₁ (padded T)) [(b, false)])
          (Qw : LiftedString (M := cell.M) (d := cell.d) (sort := sort) (pc := pc₂)
            (FP := fun T => bothSidesFP cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d sort hpc₂ (padded T)) [(b', false)]),
        anchorRule Y (realPow 1 ++ realPow 1) (realPow 1 ++ realPow 1)
          (realisedWireCross (wireRealisation cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d hpc₁ Pw)
            (wireRealisation cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d hpc₂ Qw)
            (liftCross Pw Qw 1 (wireRealisation cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d hpc₂ Qw) (placeScale pair [(b', false)]))) ∧
        ∀ T : List Bool, anchorRule Y (realPow 1 ++ T) (T ++ realPow 1)
          (realisedLegPass T (wireRealisation cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d hpc₁ Pw) (Pw.R T))) ∧
      -- (K5)
      (∀ (b : Bool) (Pw : LiftedString (M := cell.M) (d := cell.d) (sort := sort) (pc := pc)
            (FP := fun T => bothSidesFP cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d sort hpc (padded T)) [(b, false)])
          (P2 : LiftedString (M := cell.M) (d := cell.d) (sort := sort) (pc := pc)
            (FP := fun T => bothSidesFP cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d sort hpc (padded T)) [(b, false), (b, false)])
          (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) (Pil : Matrix P2.Λ.L P2.Λ.L ℂ),
        IsProductLift Pw Pw P2 (stringJuxt cell.d [(b, false)] [(b, false)]) U → IsLiftOf P2 Pw (strMul cell.d b) μl →
        IsLiftOf P2 P2 (gradeZeroProj cell.d [(b, false), (b, false)]) Pil →
        ((fineCount cell.d b : ℕ) : ℂ) •
            (((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (μl * Uᴴ)) *
              ((U * Pil * Uᴴ) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
                (Equiv.prodAssoc _ _ _).symm *
              ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (μl * Uᴴ)ᴴ)) =
          balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l) ∧
      -- (K6)
      (∀ (F : List (FineComp cell.M cell.d sort)) (y : (shoreFamily cell.M).Tup sort → ℂ),
        (∀ c ∈ F, ∃ (b : Bool) (pc' : (shoreFamily cell.M).Tup sort → ℂ) (hpc' : IsPlace cell.M sort pc')
          (Pw : LiftedString (M := cell.M) (d := cell.d) (sort := sort) (pc := pc')
            (FP := fun T => bothSidesFP cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d sort hpc' (padded T)) [(b, false)]),
          c = wireComp cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d hpc' b Pw) → IsPlace cell.M sort y → ∀ v : Bool,
        ∃ Ψ : Matrix ((shoreFamily cell.M).Tup sort × strType q (fineLegs F ++ [v, !v])) ((shoreFamily cell.M).Tup sort × strType q (v :: (fineLegs F ++ [!v]))) ℂ,
          let dom := returning (shoreKindCharts cell.M) sort y (v :: (fineLegs F ++ [!v])) *
            (strConcatTo (shoreKindCharts cell.M) sort [v] (fineLegs F ++ [!v]) (v :: (fineLegs F ++ [!v])) rfl *
              ((1 : Matrix ((shoreFamily cell.M).Tup sort × strType q [v]) ((shoreFamily cell.M).Tup sort × strType q [v]) ℂ) ⊗ₖ
                (strConcat (shoreKindCharts cell.M) sort (fineLegs F) [!v] *
                  (fineProj F ⊗ₖ (1 : Matrix ((shoreFamily cell.M).Tup sort × strType q [!v]) ((shoreFamily cell.M).Tup sort × strType q [!v]) ℂ)) *
                  (strConcat (shoreKindCharts cell.M) sort (fineLegs F) [!v])ᴴ)) *
              (strConcatTo (shoreKindCharts cell.M) sort [v] (fineLegs F ++ [!v]) (v :: (fineLegs F ++ [!v])) rfl)ᴴ)
          let cod := strConcat (shoreKindCharts cell.M) sort (fineLegs F) [v, !v] *
            (fineProj F ⊗ₖ returning (shoreKindCharts cell.M) sort y [v, !v]) *
            (strConcat (shoreKindCharts cell.M) sort (fineLegs F) [v, !v])ᴴ
          Ψᴴ * Ψ = dom ∧ Ψ * Ψᴴ = cod ∧
          ActsCommute cell.M sort (v :: (fineLegs F ++ [!v])) (fineLegs F ++ [v, !v]) Ψ ∧
          anchorRule Y (v :: (fineLegs F ++ [!v])) (fineLegs F ++ [v, !v]) Ψ) :=
  ⟨(bothSides_rules cell.M cell.lxfer cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d hpc Y Y).1,
    gradeZeroFine_places cell.M cell.lxfer cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d hpc Y⟩

end SingleWires

end SymPlGH.Paper.PrintedFirstB
