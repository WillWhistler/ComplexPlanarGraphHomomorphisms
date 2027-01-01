module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyCutCaps
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinState
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The transported pins of the points read at position pairs, beside a word (Section 15)

Lemma 15.16 (the pins of the points of positive rank in a word of `V` and `Vᵛ`; the
passage of `X^c` through this object uses its passage through `A` and then through `T`), Lemma 15.17
(the passage through a juxtaposition is the cable of the passages), Lemma 13.25 (the tensor rules).

* `ltensorMat_unitPass`: the left tensor rule through a passage with identity blocks (the passage of the unit carrier)
  only relabels the coordinates;
* `realize_realWireState`: a state of the realization word of a word of the letters `W`, `Wᵛ` realizes as itself;

at the cell of a support pair (`RNatCell`), with `T` the transport to the openings of the base words:

* `copyTransport_copyPinState`: **the transported pin state is the transport of the tensor product of the cut caps**,
  identified with the carried word;
* `copyTransport_state_beside`: **a transported state of a word `U` beside a word `X` is the right tensor rule of the
  transported state after the transported identity of `X`**, `T(λ⁻¹ ≫ (s ▷ X)) = rtensor (T s) · T(1_X)` on the pairs
  of coordinates (`copyTransport_state_beside_one`: `rtensor (T s)` when `T(1_X) = 1`); with `s` the pin state this
  is the transported state `σ` of `copyOld_pinState`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors

universe u' v'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)

/-- **A state of the realization word of a word of the letters `W`, `Wᵛ` realizes as itself.** -/
theorem realize_realWireState (w : AWords (lobj X))
    (hw : AllLetters (fun l : Bool ⊕ (Pk ⊕ Ξ) => l.isLeft = true) w)
    (v : 𝟙_ C ⟶ D.wordObj ((liftAlphabet real ru X hru fix).rword w)) :
    (liftAlphabet real ru X hru fix).realize (realWireState real ru X hru fix w v).hom = v := by
  have hp := (liftAlphabet real ru X hru fix).rproj_eq_id
    (liftAlphabet_ι_coiso_of_isLeft real ru X hru fix) w hw
  change d.adjoint (𝟙 (𝟙_ C)) ≫ (v ≫ d.adjoint ((liftAlphabet real ru X hru fix).rincl w)) ≫
    (liftAlphabet real ru X hru fix).rincl w = v
  rw [d.adjoint_id, Category.id_comp, Category.assoc]
  exact (congrArg (v ≫ ·) hp).trans (Category.comp_id v)

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y']

/-- **The left tensor rule through a passage with identity blocks only relabels the coordinates.** -/
theorem ltensorMat_unitPass (c : Matrix (Unit × X) (X × Unit) ℂ)
    (hc : ∀ a b : X, c ((), a) (b, ()) = if a = b then 1 else 0) (g : Matrix (X × Y') (X × Y) ℂ) :
    ltensorMat c g = g.submatrix (fun r => (r.1, r.2.2)) (fun r => (r.1, r.2.2)) := by
  ext ⟨a, u, y'⟩ ⟨b, v, y⟩
  have hu : u = () := rfl
  have hv : v = () := rfl
  subst hu hv
  simp only [ltensorMat, passInMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Fintype.sum_prod_type, hc, Matrix.one_apply, apply_ite star,
    star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.univ_unique, Finset.sum_singleton]


/-- **The entries of a matrix read on regrouped coordinates as a right tensor rule after a left tensor rule through
a passage with identity blocks**: `T (p, r) ((), z) = Σ_t₁ G (t, p) (t₁, ()) H (t₁, r) (t₀, z)`. -/
theorem entry_of_rtensor_ltensorUnit {A P2 R Uc Zc : Type} [Fintype P2] [DecidableEq P2] [Fintype R] [DecidableEq R]
    [Fintype Zc] [DecidableEq Zc] (eA : A ≃ P2 × R) (eU : Uc ≃ Unit × Zc) (Tm : Matrix (X × A) (X × Uc) ℂ)
    (G : Matrix (X × P2) (X × Unit) ℂ) (H : Matrix (X × R) (X × Zc) ℂ) (c : Matrix (Unit × X) (X × Unit) ℂ)
    (hc : ∀ a b : X, c ((), a) (b, ()) = if a = b then 1 else 0)
    (h : Tm.submatrix (Prod.map id eA.symm) (Prod.map id eU.symm) = rtensorMat G R * ltensorMat c H)
    (t : X) (p : P2) (r : R) (t₀ : X) (z : Zc) :
    Tm (t, eA.symm (p, r)) (t₀, eU.symm ((), z)) = ∑ t₁, G (t, p) (t₁, ()) * H (t₁, r) (t₀, z) := by
  have e := congrFun (congrFun h (t, (p, r))) (t₀, ((), z))
  rw [ltensorMat_unitPass c hc] at e
  refine e.trans ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  simp only [rtensorMat, Matrix.of_apply, Matrix.submatrix_apply, Fintype.sum_prod_type, Finset.univ_unique,
    Finset.sum_singleton, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.PPY Notation.FYw_2

/-- **The transported pin state is the transport of the tensor product of the cut caps at the position pairs**,
identified with the carried word `(W Wᵛ)^n`. -/
theorem copyTransport_copyPinState (cs : List PPY) :
    copyTransport Y (copyPinState Y cs) = copyTransportE Y ((FExtY).pinCaps (copyPinCuts Y cs) ≫
      eqToHom (congrArg (FExtY).wordObj (copyPinWord_rword Y cs).symm)) :=
  congrArg (copyTransportE Y) (Detectors.Alpha.realize_realWireState (D := FExtY) (S := FSidesY) (side := id)
    (fun k => ((FUnitY) k).toReal) (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract)
    (FFixY) (copyPinWord Y cs) (copyPinWord_letters Y cs) _)

/-- The passage of the reference past the base word of the empty word has identity blocks. -/
theorem copy_compPass_unit (a b : Fin Y.O.k) :
    S.outer.compPass (Fine.wordCar (PcY) (copyBase Y (𝟙_ (Detectors.Alpha.AWords (FObjY))))) Y.O.sort Y.O.res.ι
      ((), a) (b, ()) = if a = b then 1 else 0 := by
  have h := compPass_block_unit Y.O.res (Carrier.unitC S.outer) (Carrier.Hom.id _) a b
  rw [Matrix.mul_one] at h
  refine (congrFun (congrFun h ()) ()).trans ?_
  split_ifs <;> simp

/-- **A transported state of a word beside a word** is the right tensor rule of the transported state after the
transported identity of the word, on the pairs of coordinates Lemmas 15.17 and 13.25. -/
theorem copyTransport_state_beside {U : Detectors.Alpha.AWords (FObjY)}
    (s : 𝟙_ (Detectors.Alpha.AWords (FObjY)) ⟶ U) (X : Detectors.Alpha.AWords (FObjY)) :
    (copyTransport Y ((λ_ X).inv ≫ (s ▷ X))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y U X).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (FObjY))) X).symm) =
      rtensorMat (copyTransport Y s) FYw[X] *
        (copyTransport Y (𝟙 X)).submatrix (fun r => (r.1, r.2.2)) (fun r => (r.1, r.2.2)) := by
  have e : (λ_ X).inv ≫ (s ▷ X) = (λ_ X).inv ≫ (s ⊗ₘ 𝟙 X) :=
    congrArg ((λ_ X).inv ≫ ·) (MonoidalCategory.tensorHom_id s X).symm
  exact (congrArg (fun M => M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y U X).symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (FObjY))) X).symm))
      ((congrArg (copyTransport Y) e).trans (copyTransport_leftUnitor_inv_comp Y X (U ⊗ X) (s ⊗ₘ 𝟙 X)))).trans
    ((copyTransport_tensorHom_mats' Y s (𝟙 X)).trans (congrArg (rtensorMat (copyTransport Y s) FYw[X] * ·)
      (ltensorMat_unitPass _ (copy_compPass_unit Y) _)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
