module

public import SymPlGH.Paper.Section15GradeZeroNeutralBank
public import SymPlGH.Paper.Section15StepsListBanksRange
public import SymPlGH.Paper.Section15GradeZeroOnes

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.31, (15.keeps): the passage of a string keeps its part of grade zero

For a wire `T` that the fine classes pass with a nonzero vector `t₀` transparent for the passages of the
letters of a string `X`, the passage `c_X` of `X` through `T` commutes with every realisable projection
`P` on `X` that fixes the vector `𝟙` which is `𝟙` on every letter (`keeps_of_transparent`): by the
mirror form of the range lemma (`RangeTransport.range_eq_kronecker`), applied to `c_X^*` with the anchor
`𝟙`, `c_X^* (1 ⊗ P) c_X = P' ⊗ 1`, and the transparent vector `t₀` gives `P' = P`
(`RangeTransport.projection_eq_of_anchor`).

* `passage_unit_anchor`, `passage_transparent_anchor`: the two anchors of a passage, from the unit law
  `∑_b c_{ab} = 1` and from transparency, in vector form.
* `stringPass_rowSum`, `stringPass_transparent`: the unit law and transparency for a string, letter by
  letter.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator SymPlGH.Evaluation.Frames
open scoped Classical Matrix Kronecker

section Anchors

variable {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- **The unit law of a passage in vector form**: if `∑_b c_{ab} = 1` for every `a`, then
`c (𝟙 ⊗ x) = x ⊗ 𝟙`. -/
theorem passage_unit_anchor {c : Matrix (Y × U) (U × Y) ℂ} (h : ∀ a, ∑ b, passageBlock c a b = 1)
    (x : Y → ℂ) : c *ᵥ tensorVec (fun _ : U => (1 : ℂ)) x = tensorVec x (fun _ : U => (1 : ℂ)) := by
  funext ⟨y, a⟩
  have e := congrFun (congrFun (h a) y)
  simp only [Matrix.sum_apply, Matrix.one_apply, passageBlock] at e
  simp only [Matrix.mulVec, dotProduct, tensorVec, Fintype.sum_prod_type, one_mul, mul_one]
  rw [Finset.sum_comm]
  calc ∑ z, ∑ b, c (y, a) (b, z) * x z = ∑ z, (∑ b, c (y, a) (b, z)) * x z := by
        simp only [Finset.sum_mul]
    _ = ∑ z, (if y = z then 1 else 0) * x z := by simp only [e]
    _ = x y := by simp

/-- **Transparency of a passage in vector form**: if `c_{ab} t₀ = [a = b] t₀`, then
`c (u ⊗ t₀) = t₀ ⊗ u`. -/
theorem passage_transparent_anchor {c : Matrix (Y × U) (U × Y) ℂ} {t₀ : Y → ℂ} (h : Transparent c t₀)
    (u : U → ℂ) : c *ᵥ tensorVec u t₀ = tensorVec t₀ u := by
  funext ⟨y, a⟩
  simp only [Matrix.mulVec, dotProduct, tensorVec, Fintype.sum_prod_type]
  have e : ∀ b, ∑ z, c (y, a) (b, z) * (u b * t₀ z) = u b * (passageBlock c a b *ᵥ t₀) y := by
    intro b
    simp only [Matrix.mulVec, dotProduct, passageBlock, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e]
  rw [Finset.sum_congr rfl fun b _ => by rw [h a b]]
  simp [mul_comm, apply_ite (fun f : Y → ℂ => f y)]

end Anchors

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  {d : FineCodeData X CR CL}

namespace FineSidesWire

variable {B : Bool → Prop} (W : FineSidesWire d B)

theorem stringPass_nil_passageBlock (a b : stringWire d []) : passageBlock (stringPass d W.pass []) a b = 1 := by
  ext t t'
  simp [passageBlock, stringPass, Matrix.one_apply]

/-- **The unit law for a string**: its passage carries `𝟙` across. -/
theorem stringPass_rowSum : ∀ (L : List FineLetter), (∀ l ∈ L, B l.1) → ∀ (a : stringWire d L),
    ∑ b, passageBlock (stringPass d W.pass L) a b = 1
  | [], _, a => by simp [W.stringPass_nil_passageBlock]
  | l :: L, hL, ⟨u, s⟩ => by
    have hl := hL l List.mem_cons_self
    show ∑ b, passageBlock (successiveCablePassage (letterPass d W.pass l) (stringPass d W.pass L)) (u, s) b = 1
    rw [W.letterPass_pass l hl, Fintype.sum_prod_type]
    simp only [passageBlock_successiveCablePassage, ← Finset.mul_sum,
      stringPass_rowSum L (fun l' h' => hL l' (List.mem_cons_of_mem _ h')) s, Matrix.mul_one]
    exact W.pass_rowSum l.1 hl u

/-- **Transparency for a string**: a vector transparent for the passages of its letters is transparent
for its passage. -/
theorem stringPass_transparent {t₀ : W.Tw → ℂ} : ∀ (L : List FineLetter), (∀ l ∈ L, B l.1) →
    (∀ l ∈ L, Transparent (W.pass l.1) t₀) → Transparent (stringPass d W.pass L) t₀
  | [], _, _ => fun a b => by simp [W.stringPass_nil_passageBlock, Subsingleton.elim a b]
  | l :: L, hL, h => fun ⟨u, s⟩ ⟨u', s'⟩ => by
    show passageBlock (successiveCablePassage (letterPass d W.pass l) (stringPass d W.pass L)) (u, s) (u', s')
      *ᵥ t₀ = _
    rw [W.letterPass_pass l (hL l List.mem_cons_self), passageBlock_successiveCablePassage,
      ← Matrix.mulVec_mulVec, stringPass_transparent L (fun l' hl' => hL l' (List.mem_cons_of_mem _ hl'))
        (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))]
    by_cases hs : s = s'
    · subst hs
      simp only [ite_true]
      rw [h l List.mem_cons_self u u']
      by_cases hu : u = u' <;> simp [hu]
      all_goals intro hh
      · exact absurd rfl hh
      · exact absurd (congrArg (fun p : fineWire d l.1 × stringWire d L => p.1) hh) hu
    · simp [hs]
      intro hh
      exact absurd (congrArg (fun p : fineWire d l.1 × stringWire d L => p.2) hh) hs

end FineSidesWire

namespace FinePassedWire

variable (W : FinePassedWire d)

theorem stringPass_nil_passageBlock (a b : stringWire d []) : passageBlock (stringPass d W.pass []) a b = 1 :=
  FineSidesWire.stringPass_nil_passageBlock W.toSides a b

/-- **The unit law for a string**: its passage carries `𝟙` across. -/
theorem stringPass_rowSum (L : List FineLetter) (a : stringWire d L) :
    ∑ b, passageBlock (stringPass d W.pass L) a b = 1 :=
  FineSidesWire.stringPass_rowSum W.toSides L (fun _ _ => trivial) a

/-- **Transparency for a string**: a vector transparent for the passages of its letters is transparent
for its passage. -/
theorem stringPass_transparent {t₀ : W.Tw → ℂ} (L : List FineLetter) (h : ∀ l ∈ L, Transparent (W.pass l.1) t₀) :
    Transparent (stringPass d W.pass L) t₀ :=
  FineSidesWire.stringPass_transparent W.toSides L (fun _ _ => trivial) h

end FinePassedWire

theorem stringWire_nonempty (d : FineCodeData X CR CL) : ∀ L : List FineLetter, Nonempty (stringWire d L)
  | [] => ⟨()⟩
  | l :: L => ⟨((SymPlGH.Evaluation.Odd.Fine.FineCodeData.nonempty d l.1).some, (stringWire_nonempty d L).some)⟩

/-- The adjoint data of the palette of the fine classes. -/
def adjointDataOf (X : SupportFinePalette Hc S T) : BankAdjointData X.palette :=
  ⟨X.mirror, X.edge, X.left, X.right, X.conj, X.keep⟩

/-- **(15.keeps)** from a transparent vector: let `t₀ ≠ 0` be transparent for the passages of the letters of
the string `L` through `T`, and let `P` be a realisable orthogonal projection on the string that fixes the
vector `𝟙` which is `𝟙` on every letter, the letters being of the sides `B`. Then `c_X (P ⊗ 1) = (1 ⊗ P) c_X`. -/
theorem FineSidesWire.keeps_of_transparent {B : Bool → Prop} (W : FineSidesWire d B) (L : List FineLetter)
    (hL : ∀ l ∈ L, B l.1) {P : Matrix (stringWire d L) (stringWire d L) ℂ}
    (hPh : Pᴴ = P) (hPi : P * P = P)
    (hPr : P ∈ X.palette.currentCodeMapBank (stringWord d L) (stringWord d L) 0 0 (stringChart d L) (stringChart d L))
    (hP1 : P *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) {t₀ : W.Tw → ℂ} (ht₀ : t₀ ≠ 0)
    (ht : ∀ l ∈ L, Transparent (W.pass l.1) t₀) : KeepsPart P (stringPass d W.pass L) := by
  set C := stringPass d W.pass L with hC
  have hU := W.string_unitary L hL
  have : Nonempty W.Tw := by
    obtain ⟨t, -⟩ := Function.ne_iff.mp ht₀
    exact ⟨t⟩
  have one_ne : (fun _ : stringWire d L => (1 : ℂ)) ≠ 0 := by
    intro h
    obtain ⟨s⟩ := stringWire_nonempty d L
    exact one_ne_zero (congrFun h s)
  have hrow := passage_unit_anchor (W.stringPass_rowSum L hL)
  have htr := passage_transparent_anchor (W.stringPass_transparent L hL ht)
  have back : ∀ v w, C *ᵥ v = w → Cᴴ *ᵥ w = v := fun v w h => by
    rw [← h, Matrix.mulVec_mulVec, hU.1, Matrix.one_mulVec]
  have TR : RangeTransport Cᴴ (fun _ : stringWire d L => (1 : ℂ)) (fun _ => 1) P :=
    { unitaryLeft := by rw [Matrix.conjTranspose_conjTranspose]; exact hU.2
      unitaryRight := by rw [Matrix.conjTranspose_conjTranspose]; exact hU.1
      anchor := fun x => back _ _ (hrow x)
      projection := ⟨hPi, hPh⟩
      fixed := hP1 }
  have hmem := (adjointDataOf X).adjoint_mem (W.stringPass_mem L hL)
  rw [← append_zero_zero (a := W.len) (b := stringLen L), ← append_zero_zero (a := stringLen L) (b := W.len)] at hmem
  have fin := finitePowerRays_transportedProjection_of_passage (adjointDataOf X) W.iso (stringChart_isometry d L)
    (stringChart_isometry d L) (X.finite _) hmem W.wire hPr
  have hrange := TR.range_eq_kronecker one_ne fin
  have hP' := RangeTransport.projection_eq_of_anchor TR one_ne fin ht₀ (fun a => back _ _ (htr a))
  rw [hP'] at hrange
  unfold transportedRange at hrange
  rw [Matrix.conjTranspose_conjTranspose] at hrange
  unfold KeepsPart
  calc C * (P ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ)) = C * (Cᴴ * ((1 : Matrix W.Tw W.Tw ℂ) ⊗ₖ P) * C) := by rw [hrange]
    _ = (C * Cᴴ) * ((1 : Matrix W.Tw W.Tw ℂ) ⊗ₖ P) * C := by simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix W.Tw W.Tw ℂ) ⊗ₖ P) * C := by rw [hU.2, Matrix.one_mul]

/-- **(15.keeps)** for the part of grade zero: if `t₀ ≠ 0` is transparent for the passages of the letters
of `L`, the passage of `L` through `T` commutes with `P_X`. -/
theorem FineSidesWire.keeps_gradeZero {B : Bool → Prop} (W : FineSidesWire d B) (L : List FineLetter)
    (hL : ∀ l ∈ L, B l.1) (Pz : GradeZeroString d L)
    {t₀ : W.Tw → ℂ} (ht₀ : t₀ ≠ 0) (ht : ∀ l ∈ L, Transparent (W.pass l.1) t₀) :
    KeepsPart Pz.P (stringPass d W.pass L) :=
  W.keeps_of_transparent L hL Pz.herm Pz.idem Pz.actual (by rw [Pz.eq]; exact gradeZeroProj_ones d L) ht₀ ht

/-- **(15.keeps)** from a transparent vector (`FineSidesWire.keeps_of_transparent`). -/
theorem keeps_of_transparent (W : FinePassedWire d) (L : List FineLetter) {P : Matrix (stringWire d L) (stringWire d L) ℂ}
    (hPh : Pᴴ = P) (hPi : P * P = P)
    (hPr : P ∈ X.palette.currentCodeMapBank (stringWord d L) (stringWord d L) 0 0 (stringChart d L) (stringChart d L))
    (hP1 : P *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) {t₀ : W.Tw → ℂ} (ht₀ : t₀ ≠ 0)
    (ht : ∀ l ∈ L, Transparent (W.pass l.1) t₀) : KeepsPart P (stringPass d W.pass L) :=
  FineSidesWire.keeps_of_transparent W.toSides L (fun _ _ => trivial) hPh hPi hPr hP1 ht₀ ht

/-- **(15.keeps)** for the part of grade zero: if `t₀ ≠ 0` is transparent for the passages of the letters
of `L`, the passage of `L` through `T` commutes with `P_X`. -/
theorem keeps_gradeZero (W : FinePassedWire d) (L : List FineLetter) (Pz : GradeZeroString d L)
    {t₀ : W.Tw → ℂ} (ht₀ : t₀ ≠ 0) (ht : ∀ l ∈ L, Transparent (W.pass l.1) t₀) :
    KeepsPart Pz.P (stringPass d W.pass L) :=
  FineSidesWire.keeps_gradeZero W.toSides L (fun _ _ => trivial) Pz ht₀ ht

end SymPlGH.Paper.Section15Steps
