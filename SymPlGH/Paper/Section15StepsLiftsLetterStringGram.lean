module

public import SymPlGH.Paper.Section15StepsLiftsLetterGramFinal
public import SymPlGH.Paper.Section15StepsLiftsTwistedLeft
public import SymPlGH.Paper.Section15StepsLiftsLetterString

/-!
# Section 15.11, group D8: the Gram of the realisation of the string of one letter (Lemma 15.46, (J2))

For the string `[l]` of one fine letter or its dual, at a place, with the passages of Lemma 15.39 with their
seeds and host (`FinePassesSeedHost`), the passage of the letter through the host commutes with the left
action of `𝒩`, the lists passing the letter by the passage `(P_{D})^†` of the carrier of the fine wire
(`letterString_hostCommutes`). Hence the padding of every lift of `[l]` carries the twisted left action to the
left action (`phi_twistLeft`), and the realisation `ρ = J_{[l]} A` has `ρ^† ρ = k λ₀` (`letterString_gram`).

* `passageBlock_mul_kron_cut`, `passageBlock_stringNil`: blocks of a cut passage and of the passage of `∅`.
* `returning_leftActMap`: the cut of the place commutes with the left action, the place being central.
* `letterPassAt_unitary`: the passage of the lists through the letter is unitary.
* `letterString_hostCommutes`, `letterString_twist`, `letterString_gram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Blocks

variable {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- The blocks of a passage followed by a cut of the passed wire. -/
theorem passageBlock_mul_kron_cut (A : Matrix (Y × U) (U × Y) ℂ) (Rt : Matrix Y Y ℂ) (a b : U) :
    passageBlock (A * ((1 : Matrix U U ℂ) ⊗ₖ Rt)) a b = passageBlock A a b * Rt := by
  ext y z
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Blocks

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin (N + 1) → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Fs" => shoreFamily M
local notation "Ks" => shoreKindCharts M

/-- **The cut of the place commutes with the left action**, the place being central:
`E ℓ(e) = ℓ(e) E` on the left action as a map. -/
theorem returning_leftActMap (hc : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc)
    (T : List Bool) :
    returning Ks sort pc T * leftActMap (F := Fs) sort (strType q T) =
      leftActMap (F := Fs) sort (strType q T) * ((1 : Matrix G G ℂ) ⊗ₖ returning Ks sort pc T) := by
  have hcomm : ∀ w : G, returning Ks sort pc T * adjLeft (Y := strType q T) Fs sort (Pi.single w 1) =
      adjLeft (Y := strType q T) Fs sort (Pi.single w 1) * returning Ks sort pc T := by
    intro w
    rw [returning, returnProj, Matrix.mul_assoc, ← adjLeft_adjRight_comm, ← Matrix.mul_assoc, ← adjLeft_mul, hc,
      adjLeft_mul, Matrix.mul_assoc]
  ext x ⟨w, y⟩
  have h1 : (returning Ks sort pc T * leftActMap (F := Fs) sort (strType q T)) x (w, y) =
      (returning Ks sort pc T * adjLeft (Y := strType q T) Fs sort (Pi.single w 1)) x y := by
    simp only [Matrix.mul_apply, leftActMap, Matrix.of_apply]
  have h2 : (leftActMap (F := Fs) sort (strType q T) * ((1 : Matrix G G ℂ) ⊗ₖ returning Ks sort pc T)) x (w, y) =
      (adjLeft (Y := strType q T) Fs sort (Pi.single w 1) * returning Ks sort pc T) x y := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single w (fun w' _ hw => Finset.sum_eq_zero fun _ _ => by
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hw, zero_mul, mul_zero]) (by simp)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, leftActMap, Matrix.of_apply, Matrix.mul_apply]
  rw [h1, h2, hcomm]

/-- **The passage of the lists through the letter is unitary.** -/
theorem letterPassAt_unitary {Xo : Type} [Fintype Xo] [DecidableEq Xo] (l : FineLetter) (e : Xo ≃ fineWire d l.1) :
    letterPassAt M d sort l e * (letterPassAt M d sort l e)ᴴ = 1 := by
  have hu := (CodeFamily.cablePass_unitary (fun k => (fineCarrier M d l.1).pass (sort k))
    fun k => (fineCarrier M d l.1).magic _).2
  have e1 : letterPassAt M d sort l e = (((shoreFamily M).framePassage (fineCarrier M d l.1) sort)ᴴ).submatrix
      (Equiv.prodCongr (Equiv.refl G) e) (Equiv.prodCongr e (Equiv.refl G)) := rfl
  rw [e1, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.bijective _),
    Matrix.conjTranspose_conjTranspose]
  erw [hu]
  exact Matrix.submatrix_one_equiv _

/-- **The blocks of the passages of the fine classes are self-adjoint.** -/
theorem finePassOf_blocks_herm {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (finePassOf W b) a a')ᴴ = passageBlock (finePassOf W b) a a'
  | false, a, a' => W.blocks_hermL a a'
  | true, a, a' => W.blocks_hermR a a'

variable {M d sort pc}

/-- **The passage of a letter through the host commutes with the left action** : the lists
pass the letter by the passage `(P_D)^†` of the carrier of its fine wire, as fixed by Lemma 15.39 with its
seeds and host. -/
theorem letterString_hostCommutes
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)
    (hSH : letI : Nonempty pair.rightSupport := M.nonemptyS; Corner.FinePassesSeedHost M d sort pc FPc)
    (hc : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc)
    (l : FineLetter) :
    CommutesPass (successiveCarrierPassage (letterPassAt M d sort (Xo := stringWire d [l]) l (Equiv.prodPUnit (fineWire d l.1)))
        (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) [] [l]))
      (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) [] [l])
      (leftActMap (F := Fs) sort (strType q (padded []))) := by
  set f := leftActMap (F := Fs) sort (strType q (padded [])) with hf
  set Ret := returning Ks sort pc (padded []) with hRet
  have hRf := returning_leftActMap M sort pc hc (padded [])
  set c := paddedFinePass M d sort pc (fun T => FPc (padded T)) [] l.1 with hcdef
  -- the passage of the letter through the lists, as fixed by Lemma 15.39
  have hfact : CommutesPass (successiveCarrierPassage (((shoreFamily M).framePassage (fineCarrier M d l.1) sort)ᴴ) c)
      c f := by
    obtain ⟨b, du⟩ := l
    obtain ⟨-, hρ, -⟩ := hSH
    cases b with
    | false =>
      have h := (FPc (padded [])).actionsL.1
      rw [(hρ (padded [])).1] at h
      exact h
    | true =>
      have h := (FPc (padded [])).actionsR.1
      rw [(hρ (padded [])).2] at h
      exact h
  have hb : ∀ x y : stringWire d [l], passageBlock (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) [] [l]) x y =
      passageBlock c x.1 y.1 * Ret := by
    intro x y
    have e1 : passageBlock (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc)
        (FP := fun T => FPc (padded T)) [] [l]) x y =
        passageBlock (stringThrough M d sort pc (fun T => FPc (padded T)) [] [l]) x y * Ret :=
      passageBlock_mul_kron_cut _ _ x y
    rw [e1]
    congr 1
    have e2 : passageBlock (stringThrough M d sort pc (fun T => FPc (padded T)) [] [l]) x y =
        passageBlock (letterPass d (paddedFinePass M d sort pc (fun T => FPc (padded T)) []) l) x.1 y.1 *
          passageBlock (stringPass d (paddedFinePass M d sort pc (fun T => FPc (padded T)) []) []) x.2 y.2 := rfl
    have e3 : passageBlock (stringPass d (paddedFinePass M d sort pc (fun T => FPc (padded T)) []) []) x.2 y.2 = 1 := by
      ext u v
      simp [passageBlock, stringPass, Matrix.one_apply]
    have herm : ∀ (a a' : fineWire d l.1), (passageBlock c a a')ᴴ = passageBlock c a a' :=
      finePassOf_blocks_herm M d sort pc (FPc (padded [])) l.1
    rw [e2, e3, Matrix.mul_one, letterPass]
    split_ifs with hdu
    · have hd : passageBlock (letterPassDual (paddedFinePass M d sort pc (fun T => FPc (padded T)) [] l.1)) x.1 y.1 =
          (passageBlock c x.1 y.1)ᴴ := by
        ext u v
        simp [passageBlock, letterPassDual, Matrix.conjTranspose_apply, hcdef]
      rw [hd, herm]
    · rfl
  rw [commutesPass_iff_block]
  intro x y
  obtain ⟨φ, u⟩ := x
  obtain ⟨φ', u'⟩ := y
  have h1 := (commutesPass_iff_block _ _ _).1 hfact φ φ'
  rw [passageBlock_successiveCarrierPassage] at h1
  have hsum : ∀ F : stringWire d [l] → Matrix ((CodeFamily.Tup (shoreFamily M) sort ×
      (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))))
      ((CodeFamily.Tup (shoreFamily M) sort × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])))) ℂ,
      ∑ h, F h = ∑ φ : fineWire d l.1, F (φ, ()) := fun F =>
    (Fintype.sum_prod_type (f := F)).trans (Finset.sum_congr rfl fun φ _ => Fintype.sum_unique _)
  erw [passageBlock_successiveCarrierPassage, hb]
  rw [Matrix.mul_assoc, hRf, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, Matrix.sum_mul]
  erw [hsum]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  erw [hb (φ, u) (h, ())]
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rfl

/-- **The padding of a lift of `[l]` carries the twisted left action to the left action** . -/
theorem letterString_twist
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)
    (hSH : letI : Nonempty pair.rightSupport := M.nonemptyS; Corner.FinePassesSeedHost M d sort pc FPc)
    (hpc : IsPlace M sort pc) (l : FineLetter)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) [l]) (i : G) :
    Y.Λ.φ * twistLeft M sort (letterPassAt M d sort (Xo := stringWire d [l]) l (Equiv.prodPUnit (fineWire d l.1))) i =
      (adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single i 1) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        Y.Λ.φ := by
  obtain ⟨hp, hc, hQh, hQ, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  obtain ⟨lnum, rnum, hl', hr, a, b, ha, hb, hpe⟩ := hpc
  have hgram := (legCap_gram_shore M sort lnum rnum hl' hr a b ha hb)
  rw [← hpe] at hgram
  have hlam : ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hgram.2.ne'
  exact phi_twistLeft Y _ (letterString_hostCommutes FPc hSH hc l) (letterPassAt_unitary M d sort (Xo := stringWire d [l]) l _) _ hlam
    hgram.1 hP hQ i

/-- **Lemma 15.46 ((J2)) for the string of one letter**: the realisation `ρ = J_{[l]} A` of every lift of `[l]`
 has `ρ^† ρ = k λ₀`. -/
theorem letterString_gram
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)
    (hSH : letI : Nonempty pair.rightSupport := M.nonemptyS; Corner.FinePassesSeedHost M d sort pc FPc)
    (had : (core D.presentation).IsHadamard) (positive : 0 < q)
    (hpc : IsPlace M sort pc) (l : FineLetter)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) [l]) :
    (letterString M d sort pc l * liftEncoding Y)ᴴ * (letterString M d sort pc l * liftEncoding Y) =
      ((((fineSize pair l.1 : ℕ) : ℝ) * ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) : ℝ) : ℂ) •
        1 :=
  letterReal_gram d Y l (Equiv.prodPUnit (fineWire d l.1)) had positive hpc
    (letterString_twist FPc hSH hpc l Y)

end SymPlGH.Paper.Section15Steps
