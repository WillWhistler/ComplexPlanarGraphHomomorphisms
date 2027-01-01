module

public import SymPlGH.Paper.Section31SeveralArgumentsQuery
public import SymPlGH.Paper.Section37ComponentNoMirror
public import SymPlGH.Paper.Section21IsingPointsFull
public import SymPlGH.Hardness.Ordinary.BlockFrame
public import SymPlGH.Problem.TruthTableAdaptiveEmbedding
public import SymPlGH.Problem.StructuredOracleOutputSize

/-!
# Lemma 31.7 (component test: on one part), as printed

The setting of Section 31: the problem of `D` (the presentation `P` with the twin classes `L`),
matrices `Y₁, …, Y_r` on the indices, insertable (the list of their pullbacks to the colours is
insertable, in the form of Lemma 31.6), vanishing between different parts of a partition of the
indices, and a bijection of one part with `𝔽₂ᵉ`. The list `𝓕` of the restrictions of the `Yᵢ` to
the part, read as matrices on `𝔽₂ᵉ`, is a signature set on `𝔽₂ᵉ` (`restrictionAtoms`); its gadget
values are those of Section 27 (products on consecutive legs, closings of adjacent legs, rotations,
numbers, with the equality on three legs), and the limits of its gadget values with two legs are
the members of their closure (`IsingFamilies.gadgetClosure`, complex matrices, Section 21).

* `atomAccessNM_of_part`: the plane Holant problems of the members of a set of functions read on
  the part by gadgets over the list, of the ternary equality and of the zero binary reduce to the
  problem of `D`; no conjugate mirror images are taken.
* `isTuringHard_of_atomPaletteAccess`: a plane Holant problem that reduces to the problem of `D`
  is not `#P`-hard when that problem is not.
* `lemma_31_7_printed_full`: **Lemma 31.7**: (i) the limits of gadget values of `𝓕` with two legs
  contain a tied Ising family to which every such limit of nonzero trace belongs; (ii) a limit
  `u u*` with `u ≠ 0` has `u` a multiple of a character; (iii) a limit `uᵀ u` with `u` nonzero,
  real and nonnegative has `u` constant.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.ComponentTestPrinted

open PlanarCounting.Statement SymPlGH.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Paper.SeveralArguments SymPlGH.Paper.IsingFamilies SymPlGH.Paper.Standalone.CSPHard
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.Core SymPlGH
open scoped Classical BigOperators Matrix ComplexConjugate

local notation "Cube" => PlanarHom.Boolean.Cube

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-! ### Atom access from a part, without conjugate mirror images -/

section Access

variable {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation}

/-- **Atom access from gadgets on a part, without mirrors.** Let `S` be a part of an insertable
list with a bijection of its indices with the cube `𝔽₂ᵉ`, `e ≥ 1`, and let `pal` be a set of
functions of several bit vectors each of which is read on the part by a plane gadget over the
list. Then the plane Holant problems of the members of `pal`, the ternary equality and the zero
binary, with the identity on the right, reduce to the host. -/
theorem atomAccessNM_of_part (S : PartSetting host F e) (he : 0 < e) (pal : ℕ → Set (Cycles.Tensor e))
    (reads : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∃ G : RawDrawing S.b n, S.Reads f G)
    {d : ℕ} (cube : Fin d ≃ Cube e) : AtomAccessNM host F pal cube := by
  intro pal' hleft hright
  choose f hf hfv using fun i : Fin pal'.left.length => hleft _ (List.get_mem _ i)
  have hr : ∀ j : Fin pal'.right.length, (pal'.right.get j).arity = 2 :=
    fun j => (hright _ (List.get_mem _ j)).1
  have hR : ∀ σ ∈ pal'.right, IsEqSig σ := fun σ hσ =>
    isEqSig_binary σ (hright σ hσ).1 (hright σ hσ).2
  have member : ∀ i, ¬ IsEqRow pal' f i → ¬ IsZeroRow pal' f i → f i ∈ pal (pal'.left.get i).arity := by
    intro i hE hZ
    rcases hf i with h | h | h
    · exact h
    · exact absurd h hE
    · exact absurd ⟨hE, h⟩ hZ
  let G : ∀ i : Fin pal'.left.length, RawDrawing S.b (pal'.left.get i).arity := fun i =>
    if hm : f i ∈ pal (pal'.left.get i).arity then (reads hm).choose else RawDrawing.edgeless _ _ 0
  let lam : Fin pal'.left.length → F.K := fun i =>
    if hm : f i ∈ pal (pal'.left.get i).arity then (reads hm).choose_spec.choose else 1
  have spec : ∀ i, ¬ IsEqRow pal' f i → ¬ IsZeroRow pal' f i → lam i ≠ 0 ∧
      ∀ x : Fin (pal'.left.get i).arity → S.Col,
        f i (List.ofFn fun j => S.κ (x j)) = F.complexEmbedding (lam i * (G i).value S.Mp x) := by
    intro i hE hZ
    have hm := member i hE hZ
    simp only [G, lam, dite_pos' hm]
    exact (reads hm).choose_spec.choose_spec
  have hc : ∀ s i, scales pal' f lam s i ≠ 0 := by
    intro s i
    cases s
    · show scaleOf pal' f lam i ≠ 0
      unfold scaleOf
      split_ifs with h
      · exact one_ne_zero
      · push Not at h
        exact inv_ne_zero (spec i h.1 h.2).1
    · exact one_ne_zero
  obtain ⟨A⟩ := S.accessL
  exact atomPaletteAccess_of_scaled host (exactPresentation F pal') (scales pal' f lam) hc
    ⟨A.comp (partQuery S cube pal' f G lam hr (fun i l hl => hfv i l hl) hR spec he)⟩

end Access

/-! ### Hardness of a plane Holant problem with access to the host -/

/-- **Hardness passes to the host along an access.** If the plane Holant problem of a palette over
an exact field is `#P`-hard and is evaluated by one costed finite query of the public problem
`host`, then `host` is `#P`-hard. -/
theorem isTuringHard_of_atomPaletteAccess {h d : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (F : ExactFieldPresentation) (pal : Palette F.K d)
    (access : AtomPaletteAccess host (exactPresentation F pal))
    (hard : SymPlGH.Statement.IsTuringHard (exactPresentation F pal)) :
    SymPlGH.GHStatement.IsTuringHard host := by
  let Q := exactPresentation F pal
  obtain ⟨query⟩ := access
  have pub := SymPlGH.Paper.FieldChange.publicHard_of_isTuringHard F pal hard
  apply (SymPlGH.GHStatement.isTuringHard_iff_structuredGHAdaptive host).mpr
  intro problem
  obtain ⟨outer⟩ := SymPlGH.Paper.structuredAdaptive_of_isTuringHard (encodePlaneInput Q)
    (encodePlaneInput_injective Q) (SymPlGH.Paper.FieldChange.holantPlaneInputList_injective Q)
    (wrapped_encodePlaneInput Q) F pub problem
  let inner := query.postprocessSource
    (SymPlGH.Paper.FieldChange.answerProgram F F (AlgHom.id ℚ F.K) pal)
  exact ⟨outer.compOfOracleOutputSize inner ([] : List Bool)
    (SymPlGH.GHStatement.ghFieldValue_polynomialOutputSize host)⟩

/-! ### The list of the restrictions -/

/-- The numbering of the bit vectors of `𝔽₂ᵉ`. -/
def cubeNumbering (e : ℕ) : Fin (Fintype.card (Cube e)) ≃ Cube e := (Fintype.equivFin (Cube e)).symm

/-- **The list `𝓕` of the restrictions** of the matrices `Yᵢ` on the indices to the part `β` of
the partition `part`, read as matrices on `𝔽₂ᵉ` through the bijection `cubeOf`: binary signatures
on the numbered bit vectors. -/
def restrictionAtoms {F : ExactFieldPresentation} {m r : ℕ} (Y : Fin r → Matrix (Fin m) (Fin m) F.K)
    {ι : Type} (part : Fin m → ι) (β : ι) {e : ℕ} (cubeOf : {a : Fin m // part a = β} ≃ Cube e) :
    List (SymPlGH.Statement.Signature F.K (Fintype.card (Cube e))) :=
  List.ofFn fun l => ⟨2, fun s => Y l (cubeOf.symm (cubeNumbering e (s 0))).val
    (cubeOf.symm (cubeNumbering e (s 1))).val⟩

/-! ### The trace and the characters on a tied Ising family -/

section Family

variable {e m : ℕ}

/-- A member of a tied Ising family is diagonal in the Walsh basis. -/
theorem binaryFourier_offDiag_of_mem {grp : Fin e → Fin m} {Z : CubeMatrix e ℂ}
    (hZ : Z ∈ tiedIsingFamily grp) : ∀ a b, a ≠ b → binaryFourier Z a b = 0 := by
  obtain ⟨c, w, rfl⟩ := (mem_tiedIsingFamily_iff grp Z).mp hZ
  exact diagonal_offDiag grp _ (isTiedProductDiagonal_binaryFourier_tiedTwoWeightMatrix grp c w)

/-- The trace of `u u*` is the squared norm of `u`. -/
theorem trace_rankOne_ne_zero (U : Cube e → ℂ) (hU : U ≠ 0) :
    (Matrix.of fun x y : Cube e => U x * conj (U y)).trace ≠ 0 := by
  intro zero
  rw [Matrix.trace] at zero
  simp only [Matrix.diag, Matrix.of_apply, Complex.mul_conj] at zero
  have real : (∑ x, Complex.normSq (U x) : ℝ) = 0 := by exact_mod_cast zero
  apply hU
  funext x
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg (U y))).mp
    real x (Finset.mem_univ x)
  simpa using each

/-- A member `u u*` of a tied Ising family with `u ≠ 0` has `u` a multiple of a character. -/
theorem character_of_mem {grp : Fin e → Fin m} (U : Cube e → ℂ) (hU : U ≠ 0)
    (hZ : (Matrix.of fun x y : Cube e => U x * conj (U y)) ∈ tiedIsingFamily grp) :
    ∃ (a : Cube e) (c : ℂ), ∀ x, U x = c * booleanCharacter a x :=
  eq_smul_character_of_rankOne U hU (binaryFourier_offDiag_of_mem hZ)

end Family

/-! ### Lemma 31.7 -/

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q}

/-- **Lemma 31.7 (component test: on one part)**, as printed. Suppose that the problem of `D` (the
presentation `P`, with twin classes `L`) is not `#P`-hard. Let `Y₁, …, Y_r` be insertable matrices
on the indices (the list of their pullbacks `Yᵢ(a_x, a_y)` to the colours is insertable) that
vanish between different parts of a partition `part` of the indices, let a bijection `cubeOf` of the
part `β` with `𝔽₂ᵉ` be given, and let `𝓕` be the list of the restrictions of the `Yᵢ` to this
part, read as matrices on `𝔽₂ᵉ`. Suppose that some limit of gadget values of `𝓕` with two legs is
an Ising product `∏ⱼ κⱼ^[xⱼ ≠ yⱼ]` with algebraic couplings strictly between `0` and `1`. Then:

* (i) the limits of gadget values of `𝓕` with two legs contain a tied Ising family, for a
  partition of the bits into groups (the fibres of `grp`), to which every such limit of nonzero
  trace belongs;
* (ii) if `u u*` is such a limit for a nonzero vector `u` on `𝔽₂ᵉ`, then `u` is a multiple of a
  character of `𝔽₂ᵉ`;
* (iii) if `uᵀ u` is such a limit for a nonzero vector `u` with nonnegative real entries, then `u`
  is constant. -/
theorem lemma_31_7_printed_full (L : OrdLift P) (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard P)
    (F : ExactFieldPresentation) {r : ℕ} (Y : Fin r → Matrix (Fin L.order) (Fin L.order) F.K)
    (insertable : BinaryPaletteAccessOn (AllPlane r) P F
      (fun l x y => Y l (L.rowClass x) (L.rowClass y)))
    {ι : Type} (part : Fin L.order → ι) (vanish : ∀ l a b, part a ≠ part b → Y l a b = 0)
    (β : ι) {e : ℕ} (cubeOf : {a : Fin L.order // part a = β} ≃ Cube e)
    (κ : Fin e → ℝ) (strict : ∀ j, 0 < κ j ∧ κ j < 1) (alg : ∀ j, IsAlgebraic ℚ (κ j))
    (ising : (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) ∈
      gadgetClosure F (atomTensors F (cubeNumbering e) (restrictionAtoms Y part β cubeOf))) :
    (∃ (m : ℕ) (grp : Fin e → Fin m), Function.Surjective grp ∧
      tiedIsingFamily grp ⊆
        gadgetClosure F (atomTensors F (cubeNumbering e) (restrictionAtoms Y part β cubeOf)) ∧
      ∀ Z ∈ gadgetClosure F (atomTensors F (cubeNumbering e) (restrictionAtoms Y part β cubeOf)),
        Z.trace ≠ 0 → Z ∈ tiedIsingFamily grp) ∧
    (∀ u : Cube e → ℂ, u ≠ 0 →
      (Matrix.of fun x y => u x * conj (u y)) ∈
        gadgetClosure F (atomTensors F (cubeNumbering e) (restrictionAtoms Y part β cubeOf)) →
      ∃ (a : Cube e) (c : ℂ), ∀ x, u x = c * booleanCharacter a x) ∧
    (∀ u : Cube e → ℝ, (∀ x, 0 ≤ u x) → u ≠ 0 →
      (Matrix.of fun x y => ((u x * u y : ℝ) : ℂ)) ∈
        gadgetClosure F (atomTensors F (cubeNumbering e) (restrictionAtoms Y part β cubeOf)) →
      ∀ x y, u x = u y) := by
  set atoms := restrictionAtoms Y part β cubeOf with hatoms
  set closure := gadgetClosure F (atomTensors F (cubeNumbering e) atoms) with hclosure
  -- (i), from the tied Ising family of the closure
  have first : ∃ (m : ℕ) (grp : Fin e → Fin m), Function.Surjective grp ∧
      tiedIsingFamily grp ⊆ closure ∧ ∀ Z ∈ closure, Z.trace ≠ 0 → Z ∈ tiedIsingFamily grp := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · -- no bits: the family is the set of all matrices of order one
      refine ⟨0, Fin.elim0, fun g => g.elim0, fun Z hZ => ?_, fun Z _ _ => ?_⟩
      · obtain ⟨c, α, β', hZ⟩ := hZ
        have hZ' : Z = c • (frameOnes : CubeMatrix 0 ℂ) := by
          ext x y
          rw [hZ x y]
          simp [frameOnes]
        rw [hZ']
        exact subset_polynomialClosure _
          ⟨_, ⟨c, fun _ => 1, NoMirror.genPal_ones, fun _ _ => by simp [frameOnes]⟩, rfl⟩
      · refine ⟨Z (fun i => i.elim0) (fun i => i.elim0), fun _ => 0, fun _ => 0, fun x y => ?_⟩
        have hx : x = fun i => i.elim0 := funext fun i => i.elim0
        have hy : y = fun i => i.elim0 := funext fun i => i.elim0
        subst hx hy
        simp
    · -- the part, with its twin classes
      let S : PartSetting P F e :=
        { C := Fin q
          b := r
          M := fun l x y => Y l (L.rowClass x) (L.rowClass y)
          I := Fin L.order
          P := ι
          idx := L.rowClass
          part := part
          β := β
          insertable := insertable
          vanish := fun l x y hxy => vanish l _ _ hxy
          cubeOf := cubeOf
          t := L.rowSize
          t_pos := L.rowSize_pos
          twins := fun i => by rw [Nat.card_eq_fintype_card]; exact L.row_card i.val }
      have reads : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ atomTensors F (cubeNumbering e) atoms n →
          ∃ G : RawDrawing S.b n, S.Reads f G := by
        intro n f hf
        obtain ⟨σ, hσ, har, rfl⟩ := hf
        obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hσ
        subst har
        refine ⟨RawDrawing.edge l, 1, one_ne_zero, fun x => ?_⟩
        rw [one_mul, RawDrawing.edge_value]
        simp [signatureTensor, PartSetting.κ, PartSetting.Mp, MixedRootedClass.supportComponentTables, PartSetting.blk, S,
          List.ofFn_succ]
      have access := atomAccessNM_of_part S he _ reads (cubeNumbering e)
      have cspAccess : AtomPaletteAccess P (cspPresentation F atoms) := by
        apply access (cspPalette atoms)
        · intro σ hσ
          rcases List.mem_append.mp hσ with hσ | hσ
          · exact ⟨_, Or.inl ⟨σ, hσ, rfl, rfl⟩, fun _ _ => rfl⟩
          · rw [List.mem_singleton.mp hσ]
            exact ⟨eq3, Or.inr (Or.inl ⟨rfl, rfl⟩), fun l hl =>
              (signatureTensor_eqSig F (cubeNumbering e) l hl).symm⟩
        · intro σ hσ
          rw [List.mem_singleton.mp hσ]
          exact ⟨rfl, fun _ => rfl⟩
      have notHard : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms) := fun hard =>
        nonhard (isTuringHard_of_atomPaletteAccess P F (cspPalette atoms) cspAccess hard)
      obtain ⟨m, grp, onto, eq, absorb, -, -⟩ :=
        theorem_21_isingFamilies_algebraic F (cubeNumbering e) atoms notHard κ strict alg ising
      refine ⟨m, grp, onto, ?_, fun Z hZ live => ?_⟩
      · rw [← eq]
        exact matrixAllOnesComponent_subset _ _
      · rw [← eq]
        exact absorb Z hZ live
  refine ⟨first, ?_, ?_⟩
  · intro u hu hZ
    obtain ⟨m, grp, -, -, absorb⟩ := first
    exact character_of_mem u hu (absorb _ hZ (trace_rankOne_ne_zero u hu))
  · intro u nonneg hu hZ
    obtain ⟨m, grp, -, -, absorb⟩ := first
    have hUc : (fun x => (u x : ℂ)) ≠ 0 := by
      intro zero
      apply hu
      funext x
      have := congrFun zero x
      simpa using this
    have same : (Matrix.of fun x y => ((u x * u y : ℝ) : ℂ)) =
        Matrix.of fun x y => (u x : ℂ) * conj (u y : ℂ) := by
      ext x y
      simp
    rw [same] at hZ
    obtain ⟨a, c, form⟩ := character_of_mem (fun x => (u x : ℂ)) hUc
      (absorb _ hZ (trace_rankOne_ne_zero _ hUc))
    exact const_of_nonneg_character u hu nonneg a c form

/-- **Lemma 31.7 (component test: on one part).** The printed statement: `SymPlGH.Paper.ComponentTestPrinted.lemma_31_7_printed_full`. -/
alias _root_.SymPlGH.Hardness.Ordinary.blockFrame := SymPlGH.Paper.ComponentTestPrinted.lemma_31_7_printed_full

end SymPlGH.Paper.ComponentTestPrinted
