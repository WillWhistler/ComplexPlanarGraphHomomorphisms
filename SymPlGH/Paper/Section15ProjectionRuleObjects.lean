module

public import SymPlGH.Paper.Section15GradeZeroBothSides
public import SymPlGH.Paper.Section15StepsSymmetryPassages

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.41 (Step 8): the projection rule and the map rule for every object of grade zero

An object of grade zero is (O1) the part of grade zero of a string of fine classes and their duals, or (O2) the
range of a realisable projection below such a part that commutes with the passages of the letters of the string
through every wire that the fine classes pass with a nonzero transparent vector. The passages of an object are
those of the letters of its string, restricted to it: with an isometry `ι` onto the range, the passage of the object
through a wire `𝒯` is `c_X = (1 ⊗ ι^*) c_L (ι ⊗ 1)`.

* `FineGradeZeroObject`: the objects of grade zero, (O1) and (O2), with an isometry onto the range;
* `FineGradeZeroObject.objPass`: the passage `c_X` of an object through a wire that the fine classes pass;
* `FineGradeZeroObject.objProjRule`: **(15.projrule)** `c_X (1 ⊗ E) = (E ⊗ 1) c_X` for every realisable idempotent `E`;
* `FineGradeZeroObject.objMapRule`: **(15.maprule)** `c_X^{(2)} (1 ⊗ f) = (f ⊗ 1) c_X^{(1)} (U_f ⊗ 1)` for a realisable map
  `f : 𝒯₁ → 𝒯₂`, with a unitary `U_f` of `X`, and `U_f = 1` as soon as `f` carries one vector that is transparent
  for `X` to a nonzero vector that is transparent for `X`;
* `projection_rule_objects`: Lemma 15.41 as printed, both rules for every object of grade zero.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}

/-- **An object of grade zero** (Section 15.fine), given with an isometry `incl` onto it: (O1) the part of grade
zero of a string of fine classes and their duals, or (O2) the range of a realisable projection below that part
which commutes with the passages of the letters of the string through every wire that the fine classes pass with a
nonzero transparent vector. -/
structure FineGradeZeroObject (d : FineCodeData X CR CL) where
  /-- The string of fine classes and their duals. -/
  word : List FineLetter
  /-- The index type of the object. -/
  Xo : Type
  [fin : Fintype Xo]
  [dec : DecidableEq Xo]
  /-- An isometry of the object into the string. -/
  incl : Matrix (stringWire d word) Xo ℂ
  iso : inclᴴ * incl = 1
  /-- The part of grade zero of the string. -/
  part : GradeZeroString d word
  /-- (O1) the range is the part of grade zero, or (O2) a realisable projection below it that commutes with the
  passages of the string through every wire that the fine classes pass with a nonzero transparent vector. -/
  admitted : incl * inclᴴ = part.P ∨
    (part.P * (incl * inclᴴ) = incl * inclᴴ ∧
      incl * inclᴴ ∈ X.palette.currentCodeMapBank (stringWord d word) (stringWord d word) 0 0 (stringChart d word)
        (stringChart d word) ∧
      ∀ W : FinePassedWire d, W.BothSides d → KeepsPart (incl * inclᴴ) (stringPass d W.pass word))

attribute [instance] FineGradeZeroObject.fin FineGradeZeroObject.dec

namespace FineGradeZeroObject

variable {d : FineCodeData X CR CL} (Y : FineGradeZeroObject d)

/-- **The passage of an object of grade zero** through a wire that the fine classes pass: the passage of the letters
of its string, restricted to it, `c_X = (1 ⊗ ι^*) c_L (ι ⊗ 1)`. -/
def objPass (W : FinePassedWire d) : Matrix (W.Tw × Y.Xo) (Y.Xo × W.Tw) ℂ :=
  ((1 : Matrix W.Tw W.Tw ℂ) ⊗ₖ Y.inclᴴ) * stringPass d W.pass Y.word * (Y.incl ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ))

/-- **A vector transparent for the object**: the passage of the object carries `x ⊗ v` to `v ⊗ x` for every `x`. -/
def ObjPassesUnchanged (W : FinePassedWire d) (v : W.Tw → ℂ) : Prop :=
  ∀ x : Y.Xo → ℂ, Y.objPass W *ᵥ (fun r => x r.1 * v r.2) = fun p => v p.1 * x p.2

/-- The projection onto the object. -/
def objProj : Matrix (stringWire d Y.word) (stringWire d Y.word) ℂ := Y.incl * Y.inclᴴ

theorem objProj_incl : Y.objProj * Y.incl = Y.incl := by
  rw [objProj, Matrix.mul_assoc, Y.iso, Matrix.mul_one]

theorem objProj_herm : Y.objProjᴴ = Y.objProj := by
  rw [objProj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem objProj_idem : Y.objProj * Y.objProj = Y.objProj := by
  rw [objProj, Matrix.mul_assoc, ← Matrix.mul_assoc Y.inclᴴ, Y.iso, Matrix.one_mul]

/-- The object lies below the part of grade zero. -/
theorem part_objProj : Y.part.P * Y.objProj = Y.objProj := by
  rcases Y.admitted with h | h
  · rw [objProj, h, Y.part.idem]
  · exact h.1

theorem objProj_part : Y.objProj * Y.part.P = Y.objProj := by
  have h := congrArg Matrix.conjTranspose Y.part_objProj
  rwa [Matrix.conjTranspose_mul, Y.objProj_herm, Y.part.herm] at h

theorem part_incl : Y.part.P * Y.incl = Y.incl := by
  rw [← Y.objProj_incl, ← Matrix.mul_assoc, Y.part_objProj]

/-- The passages of the string keep the object, at every wire that the fine classes pass with a nonzero
transparent vector: for (O1) by (15.keeps), for (O2) by definition. -/
theorem keeps (W : FinePassedWire d) (hW : W.BothSides d) : KeepsPart Y.objProj (stringPass d W.pass Y.word) := by
  rcases Y.admitted with h | h
  · obtain ⟨-, t₀, h0, hf, htr⟩ := hW
    have hside : ∀ b : Bool, Transparent (W.pass b) t₀ := fun b => by cases b; exacts [hf, htr]
    have k := keeps_gradeZero W Y.word Y.part h0 fun l _ => hside l.1
    rwa [objProj, h]
  · exact h.2.2 W hW

end FineGradeZeroObject

/-! ### Kronecker products of matrices and of vectors -/

section Kron

private theorem kk' {I J K I' J' K' : Type} [Fintype J] [Fintype J'] (a : Matrix I J ℂ) (a' : Matrix J K ℂ)
    (b : Matrix I' J' ℂ) (b' : Matrix J' K' ℂ) : (a ⊗ₖ b) * (a' ⊗ₖ b') = (a * a') ⊗ₖ (b * b') :=
  (Matrix.mul_kronecker_mul a a' b b').symm

private theorem kronVec {α β γ δ : Type} [Fintype β] [Fintype δ] (M : Matrix α β ℂ) (N : Matrix γ δ ℂ)
    (u : β → ℂ) (v : δ → ℂ) :
    (M ⊗ₖ N) *ᵥ (fun p => u p.1 * v p.2) = fun p => (M *ᵥ u) p.1 * (N *ᵥ v) p.2 := by
  funext ⟨x, z⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A product vector `v ⊗ x` with `v ≠ 0` determines `x`. -/
private theorem prodVec_cancel {α β : Type} {v : α → ℂ} (hv : v ≠ 0) {x y : β → ℂ}
    (h : (fun p : α × β => v p.1 * x p.2) = fun p => v p.1 * y p.2) : x = y := by
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra hh; push Not at hh; exact hv (funext hh)
  funext b
  exact mul_left_cancel₀ ha (congrFun h (a, b))

private theorem ext_mulVec {α β : Type} [Fintype β] [DecidableEq β] {A B : Matrix α β ℂ}
    (h : ∀ y : β → ℂ, A *ᵥ y = B *ᵥ y) : A = B := by
  ext i j
  have e := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using e

end Kron

namespace FineGradeZeroObject

variable {d : FineCodeData X CR CL} (Y : FineGradeZeroObject d)

/-- **The projection rule (15.projrule) for an object of grade zero**: let `𝒯` be a wire that the fine classes
pass and that has a nonzero vector transparent for their passages, `X` an object of grade zero and `E` a realisable
idempotent on `𝒯`. Then `c_X (1 ⊗ E) = (E ⊗ 1) c_X`. -/
theorem objProjRule (W : FinePassedWire d) (hW : W.BothSides d) {E : Matrix W.Tw W.Tw ℂ}
    (hE : E ∈ X.palette.currentCodeMapBank W.word W.word 0 0 W.chart W.chart) (hEE : E * E = E) :
    Y.objPass W * ((1 : Matrix Y.Xo Y.Xo ℂ) ⊗ₖ E) = (E ⊗ₖ (1 : Matrix Y.Xo Y.Xo ℂ)) * Y.objPass W := by
  have h := projRule_wire W hW hE hEE Y.word Y.part
  have e1 : (Y.incl ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ)) * ((1 : Matrix Y.Xo Y.Xo ℂ) ⊗ₖ E) =
      ((1 : Matrix (stringWire d Y.word) (stringWire d Y.word) ℂ) ⊗ₖ E) *
        (Y.part.P ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ)) * (Y.incl ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ)) := by
    simp only [kk', Matrix.one_mul, Matrix.mul_one, Y.part_incl]
  have e2 : ((1 : Matrix W.Tw W.Tw ℂ) ⊗ₖ Y.inclᴴ) * (E ⊗ₖ (1 : Matrix (stringWire d Y.word) (stringWire d Y.word) ℂ)) =
      (E ⊗ₖ (1 : Matrix Y.Xo Y.Xo ℂ)) * ((1 : Matrix W.Tw W.Tw ℂ) ⊗ₖ Y.inclᴴ) := by
    simp only [kk', Matrix.one_mul, Matrix.mul_one]
  calc Y.objPass W * ((1 : Matrix Y.Xo Y.Xo ℂ) ⊗ₖ E)
      = ((1 : Matrix W.Tw W.Tw ℂ) ⊗ₖ Y.inclᴴ) * (stringPass d W.pass Y.word * ((1 : Matrix (stringWire d Y.word) (stringWire d Y.word) ℂ) ⊗ₖ E) *
          (Y.part.P ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ))) * (Y.incl ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ)) := by
        rw [objPass, Matrix.mul_assoc _ (Y.incl ⊗ₖ _), e1]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix W.Tw W.Tw ℂ) ⊗ₖ Y.inclᴴ) * ((E ⊗ₖ (1 : Matrix (stringWire d Y.word) (stringWire d Y.word) ℂ)) *
          stringPass d W.pass Y.word * (Y.part.P ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ))) * (Y.incl ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ)) := by rw [h]
    _ = (E ⊗ₖ (1 : Matrix Y.Xo Y.Xo ℂ)) * Y.objPass W := by
        have e3 : (Y.part.P ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ)) * (Y.incl ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ)) =
            Y.incl ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ) := by rw [kk', Y.part_incl, Matrix.one_mul]
        rw [objPass]
        simp only [Matrix.mul_assoc]
        rw [e3, ← Matrix.mul_assoc ((1 : Matrix W.Tw W.Tw ℂ) ⊗ₖ Y.inclᴴ), e2]
        simp only [Matrix.mul_assoc]

/-- **The map rule (15.maprule) for an object of grade zero**: for a realisable map `f : 𝒯₁ → 𝒯₂` between two wires
that the fine classes pass, each with a nonzero vector transparent for their passages,
`c_X^{(2)} (1 ⊗ f) = (f ⊗ 1) c_X^{(1)} (U_f ⊗ 1)` with a unitary `U_f` of the object `X`, and `U_f = 1` as soon as
`f` carries one vector that is transparent for `X` to a nonzero vector that is transparent for `X`. -/
theorem objMapRule (W₁ W₂ : FinePassedWire d) (h₁ : W₁.BothSides d) (h₂ : W₂.BothSides d) (f : Matrix W₂.Tw W₁.Tw ℂ)
    (real : f ∈ X.palette.currentCodeMapBank W₁.word W₂.word 0 0 W₁.chart W₂.chart) :
    ∃ U : Matrix Y.Xo Y.Xo ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Y.objPass W₂ * ((1 : Matrix Y.Xo Y.Xo ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Y.Xo Y.Xo ℂ)) * Y.objPass W₁ *
        (U ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) ∧
      ∀ v : W₁.Tw → ℂ, Y.ObjPassesUnchanged W₁ v → Y.ObjPassesUnchanged W₂ (f *ᵥ v) → f *ᵥ v ≠ 0 → U = 1 := by
  -- the rule on the object, with the unit clause, from a rule with a unitary
  have unit : ∀ U : Matrix Y.Xo Y.Xo ℂ,
      Y.objPass W₂ * ((1 : Matrix Y.Xo Y.Xo ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Y.Xo Y.Xo ℂ)) * Y.objPass W₁ *
        (U ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) →
      ∀ v : W₁.Tw → ℂ, Y.ObjPassesUnchanged W₁ v → Y.ObjPassesUnchanged W₂ (f *ᵥ v) → f *ᵥ v ≠ 0 → U = 1 := by
    intro U hr v hv1 hv2 hne
    refine ext_mulVec fun x => ?_
    have e := congrArg (fun M => M *ᵥ (fun r : Y.Xo × W₁.Tw => x r.1 * v r.2)) hr
    simp only at e
    rw [← Matrix.mulVec_mulVec, kronVec, Matrix.one_mulVec, hv2 x, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, kronVec, Matrix.one_mulVec, hv1, kronVec, Matrix.one_mulVec] at e
    rw [Matrix.one_mulVec]
    exact (prodVec_cancel hne e).symm
  by_cases hf0 : f = 0
  · refine ⟨1, by simp, by simp, ?_, unit 1 ?_⟩ <;>
    · subst hf0; simp
  -- the neutral relation at the wire `𝒯₂ ⊗ 𝒯̄₁` for the bent vector of `f`
  have hboth := FinePassedWire.pair_bothSides W₂ W₁ h₁ h₂
  have hv : bentVec f ≠ 0 := by
    intro h
    apply hf0
    ext i j
    exact congrFun h (i, j)
  obtain ⟨yb, t, ht, htL, htR⟩ := hboth
  have neutral := ((fineNeutralPrinted (FinePassedWire.pair W₂ W₁) (bentVec f))
    (FinePassedWire.pair_bentVec_mem W₂ W₁ hf0 real) hv).2 yb ⟨t, ht, htL, htR⟩ Y.word Y.part
  obtain ⟨-, U, hUP, hUU, hU⟩ := neutral
  -- the unitary commutes with the projection onto the object
  have hk := Y.keeps (FinePassedWire.pair W₂ W₁) ⟨yb, t, ht, htL, htR⟩
  have hUe : U * Y.objProj = Y.objProj * U := by
    have key : ∀ y, (U * Y.objProj) *ᵥ y = (Y.objProj * U * Y.part.P) *ᵥ y := by
      intro y
      have hx : Y.part.P *ᵥ (Y.objProj *ᵥ y) = Y.objProj *ᵥ y := by rw [Matrix.mulVec_mulVec, Y.part_objProj]
      have hpy : Y.part.P *ᵥ (Y.part.P *ᵥ y) = Y.part.P *ᵥ y := by rw [Matrix.mulVec_mulVec, Y.part.idem]
      have a1 := hU (Y.objProj *ᵥ y) hx
      have a2 := hU (Y.part.P *ᵥ y) hpy
      set w : stringWire d Y.word × (FinePassedWire.pair W₂ W₁).Tw → ℂ := fun r => (Y.part.P *ᵥ y) r.1 * bentVec f r.2 with hw
      have a3 : stringPass d (FinePassedWire.pair W₂ W₁).pass Y.word *ᵥ
          ((Y.objProj ⊗ₖ (1 : Matrix (FinePassedWire.pair W₂ W₁).Tw (FinePassedWire.pair W₂ W₁).Tw ℂ)) *ᵥ w) =
          ((1 : Matrix (FinePassedWire.pair W₂ W₁).Tw (FinePassedWire.pair W₂ W₁).Tw ℂ) ⊗ₖ Y.objProj) *ᵥ
            (stringPass d (FinePassedWire.pair W₂ W₁).pass Y.word *ᵥ w) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        exact congrArg (fun M => M *ᵥ w) hk
      have l1 : (Y.objProj ⊗ₖ (1 : Matrix (FinePassedWire.pair W₂ W₁).Tw (FinePassedWire.pair W₂ W₁).Tw ℂ)) *ᵥ w =
          fun r => (Y.objProj *ᵥ y) r.1 * bentVec f r.2 := by
        rw [hw]
        refine (kronVec Y.objProj (1 : Matrix (FinePassedWire.pair W₂ W₁).Tw (FinePassedWire.pair W₂ W₁).Tw ℂ)
          (Y.part.P *ᵥ y) (bentVec f)).trans ?_
        erw [Matrix.one_mulVec]
        rw [show Y.objProj *ᵥ (Y.part.P *ᵥ y) = Y.objProj *ᵥ y by rw [Matrix.mulVec_mulVec, Y.objProj_part]]
      have r1 : ((1 : Matrix (FinePassedWire.pair W₂ W₁).Tw (FinePassedWire.pair W₂ W₁).Tw ℂ) ⊗ₖ Y.objProj) *ᵥ
          (fun p : (FinePassedWire.pair W₂ W₁).Tw × stringWire d Y.word => bentVec f p.1 * (U *ᵥ (Y.part.P *ᵥ y)) p.2) =
          fun p => bentVec f p.1 * (Y.objProj *ᵥ (U *ᵥ (Y.part.P *ᵥ y))) p.2 := by
        refine (kronVec (1 : Matrix (FinePassedWire.pair W₂ W₁).Tw (FinePassedWire.pair W₂ W₁).Tw ℂ) Y.objProj
          (bentVec f) (U *ᵥ (Y.part.P *ᵥ y))).trans ?_
        erw [Matrix.one_mulVec]
      rw [l1, a2, r1] at a3
      rw [a1] at a3
      have := prodVec_cancel hv a3
      rw [← Matrix.mulVec_mulVec, this]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have e := ext_mulVec key
    rw [e, Matrix.mul_assoc, hUP, ← Matrix.mul_assoc, Y.objProj_part]
  -- the map rule on the part of grade zero
  have hU' := hU
  rw [FinePassedWire.pair_stringPass, ← objectPassPair_eq] at hU'
  have hcup := passesVector_wireCup_of_cupRel (W₁.string_cupRel Y.word)
  have hPV := passesVectorOn_of_neutral Y.part.idem hU'
  have rule := map_rule (stringPass d W₁.pass Y.word) (stringPass d W₁.mate Y.word) (stringPass d W₂.pass Y.word)
    hcup f Y.part.P hPV
  -- the unitary of the object
  set V : Matrix Y.Xo Y.Xo ℂ := Y.inclᴴ * U * Y.incl with hVdef
  have hUi : U * Y.incl = Y.objProj * U * Y.incl := by
    rw [← Y.objProj_incl, ← Matrix.mul_assoc, hUe, Matrix.mul_assoc, Matrix.mul_assoc, Y.objProj_incl]
  have h_vv : Vᴴ * V = 1 := by
    have hUUe : Uᴴ * U * Y.objProj = Y.objProj := by rw [← Y.part_objProj, ← Matrix.mul_assoc, hUU]
    have hi2 : Uᴴ * U * Y.incl = Y.incl := by rw [← Y.objProj_incl, ← Matrix.mul_assoc, hUUe]
    have hei : Y.objProj * (U * Y.incl) = U * Y.incl := by
      rw [← Matrix.mul_assoc, ← hUe, Matrix.mul_assoc, Y.objProj_incl]
    calc Vᴴ * V = Y.inclᴴ * (Uᴴ * (Y.objProj * (U * Y.incl))) := by
          rw [hVdef]
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, objProj, Matrix.mul_assoc]
      _ = 1 := by rw [hei, ← Matrix.mul_assoc Uᴴ, hi2, Y.iso]
  -- `c₂ (1 ⊗ f) (ι ⊗ 1) = (f ⊗ 1) c₁ (U ι ⊗ 1) = (f ⊗ 1) c₁ (ι V ⊗ 1)`
  have e1 : (Y.incl ⊗ₖ (1 : Matrix W₂.Tw W₂.Tw ℂ)) * ((1 : Matrix Y.Xo Y.Xo ℂ) ⊗ₖ f) =
      ((1 : Matrix (stringWire d Y.word) (stringWire d Y.word) ℂ) ⊗ₖ f) *
        (Y.part.P ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) * (Y.incl ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) := by
    simp only [kk', Matrix.one_mul, Matrix.mul_one, Y.part_incl]
  have e2 : ((1 : Matrix W₂.Tw W₂.Tw ℂ) ⊗ₖ Y.inclᴴ) *
      (f ⊗ₖ (1 : Matrix (stringWire d Y.word) (stringWire d Y.word) ℂ)) =
      (f ⊗ₖ (1 : Matrix Y.Xo Y.Xo ℂ)) * ((1 : Matrix W₁.Tw W₁.Tw ℂ) ⊗ₖ Y.inclᴴ) := by
    simp only [kk', Matrix.one_mul, Matrix.mul_one]
  have e3 : ((U * Y.part.P) ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) * (Y.incl ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) =
      (Y.incl ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) * (V ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) := by
    simp only [kk', Matrix.one_mul]
    rw [Matrix.mul_assoc, Y.part_incl, hUi, hVdef, objProj]
    simp only [Matrix.mul_assoc]
  have hrule : Y.objPass W₂ * ((1 : Matrix Y.Xo Y.Xo ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Y.Xo Y.Xo ℂ)) * Y.objPass W₁ *
      (V ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) := by
    calc Y.objPass W₂ * ((1 : Matrix Y.Xo Y.Xo ℂ) ⊗ₖ f)
        = ((1 : Matrix W₂.Tw W₂.Tw ℂ) ⊗ₖ Y.inclᴴ) * (stringPass d W₂.pass Y.word *
            ((1 : Matrix (stringWire d Y.word) (stringWire d Y.word) ℂ) ⊗ₖ f) *
            (Y.part.P ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ))) * (Y.incl ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) := by
          rw [objPass, Matrix.mul_assoc _ (Y.incl ⊗ₖ _), e1]
          simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix W₂.Tw W₂.Tw ℂ) ⊗ₖ Y.inclᴴ) * ((f ⊗ₖ (1 : Matrix (stringWire d Y.word) (stringWire d Y.word) ℂ)) *
            stringPass d W₁.pass Y.word * ((U * Y.part.P) ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ))) *
            (Y.incl ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) := by rw [rule]
      _ = (f ⊗ₖ (1 : Matrix Y.Xo Y.Xo ℂ)) * Y.objPass W₁ * (V ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) := by
          rw [objPass]
          simp only [Matrix.mul_assoc]
          rw [e3, ← Matrix.mul_assoc ((1 : Matrix W₂.Tw W₂.Tw ℂ) ⊗ₖ Y.inclᴴ), e2]
          simp only [Matrix.mul_assoc]
  exact ⟨V, h_vv, mul_eq_one_comm.mp h_vv, hrule, unit V hrule⟩

end FineGradeZeroObject

/-- **Lemma 15.41 (Step 8): the projection rule**, as printed, for every object of grade zero `X`: (15.projrule)
for a wire `𝒯` that the fine classes pass and that has a nonzero vector transparent for their passages, and a
realisable idempotent `E` on `𝒯`, `c_X (1 ⊗ E) = (E ⊗ 1) c_X`; and (15.maprule) for a realisable map
`f : 𝒯₁ → 𝒯₂` between two such wires, `c_X (1 ⊗ f) = (f ⊗ 1) c_X (U_f ⊗ 1)` with a unitary `U_f` of `X`, and
`U_f = 1` as soon as `f` carries one vector that is transparent for `X` to a nonzero vector that is transparent
for `X`. -/
theorem projection_rule_objects {d : FineCodeData X CR CL} (Y : FineGradeZeroObject d) :
    (∀ (W : FinePassedWire d), W.BothSides d → ∀ E : Matrix W.Tw W.Tw ℂ,
      E ∈ X.palette.currentCodeMapBank W.word W.word 0 0 W.chart W.chart → E * E = E →
      Y.objPass W * ((1 : Matrix Y.Xo Y.Xo ℂ) ⊗ₖ E) = (E ⊗ₖ (1 : Matrix Y.Xo Y.Xo ℂ)) * Y.objPass W) ∧
    (∀ (W₁ W₂ : FinePassedWire d), W₁.BothSides d → W₂.BothSides d → ∀ f : Matrix W₂.Tw W₁.Tw ℂ,
      f ∈ X.palette.currentCodeMapBank W₁.word W₂.word 0 0 W₁.chart W₂.chart →
      ∃ U : Matrix Y.Xo Y.Xo ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        Y.objPass W₂ * ((1 : Matrix Y.Xo Y.Xo ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Y.Xo Y.Xo ℂ)) * Y.objPass W₁ *
          (U ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) ∧
        ∀ v : W₁.Tw → ℂ, Y.ObjPassesUnchanged W₁ v → Y.ObjPassesUnchanged W₂ (f *ᵥ v) → f *ᵥ v ≠ 0 → U = 1) :=
  ⟨fun W hW _ hE hEE => Y.objProjRule W hW hE hEE, fun W₁ W₂ h₁ h₂ f real => Y.objMapRule W₁ W₂ h₁ h₂ f real⟩

end SymPlGH.Paper.Section15Steps
