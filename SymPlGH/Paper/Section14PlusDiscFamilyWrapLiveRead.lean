module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2
public import SymPlGH.Paper.Section14PlusDiscFrontVarsReads
public import SymPlGH.Even.Direct.Typed.TypedWordNodes

/-! # Reader values along the typed wrap gate -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

section Heq

variable {n : ℕ} {S : CouponSignature n}

theorem labelVals_castExpr {G : Type} {readers : Fin n → ℕ}
    {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : OExpr S u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels G readers (Bend.castExpr hu hv e)) :
    labelVals (Bend.castExpr hu hv e) ℓ =
      labelVals e (castExprLabels (G := G) readers hu hv e ℓ) := by
  subst hu hv
  rfl

end Heq

section Coordinates

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)


/-- Passing to the twisted alphabet keeps the values at the reader positions. -/
theorem labelVals_typedLabel {G : Type} (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels G readers e),
      labelVals (LiftedLetters.typedImage I ρ e h)
          (LiftedLetters.typedLabel I readers hreaders ρ e h ℓ) =
        labelVals e ℓ
  | ρ, _, _, .coupon k, _, ℓ => by
      show labelVals (Bend.castExpr (I.input ρ k) (I.output ρ k)
          (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k)))
          ((castExprLabels (G := G) R.readerCount (I.input ρ k) (I.output ρ k)
            (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k))).symm ℓ) = [0]
      rw [labelVals_castExpr, Equiv.apply_symm_apply]
      rfl
  | _, _, _, .id _, _, _ => rfl
  | _, _, _, .read _, _, _ => rfl
  | ρ, _, _, .comp f g, h, ℓ => by
      show 0 :: (labelVals (LiftedLetters.typedImage I ρ f h.1)
          (LiftedLetters.typedLabel I readers hreaders ρ f h.1 ℓ.2.1) ++
        labelVals (LiftedLetters.typedImage I ρ g h.2)
          (LiftedLetters.typedLabel I readers hreaders ρ g h.2 ℓ.2.2)) = _
      rw [labelVals_typedLabel readers hreaders ρ f h.1,
        labelVals_typedLabel readers hreaders ρ g h.2]
      rfl
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h, ℓ => by
      show labelVals (Bend.castExpr
          (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ) (T.word_tensor_out v v' ρ)
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1)
            (LiftedLetters.typedImage I ρ g h.2)))
          ((castExprLabels (G := G) R.readerCount (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ)
            (T.word_tensor_out v v' ρ) (SymPlGH.Evaluation.Odd.Record.Expr.tensor
              (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1) (LiftedLetters.typedImage I ρ g h.2))).symm
            (ℓ.1, LiftedLetters.typedLabel I readers hreaders (leftLift T.σ v' ρ) f h.1 ℓ.2.1,
              LiftedLetters.typedLabel I readers hreaders ρ g h.2 ℓ.2.2)) = _
      rw [labelVals_castExpr, Equiv.apply_symm_apply]
      show 0 :: (labelVals
          (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1)
          (LiftedLetters.typedLabel I readers hreaders (leftLift T.σ v' ρ) f h.1 ℓ.2.1) ++
        labelVals (LiftedLetters.typedImage I ρ g h.2)
          (LiftedLetters.typedLabel I readers hreaders ρ g h.2 ℓ.2.2)) = _
      rw [labelVals_typedLabel readers hreaders _ f h.1,
        labelVals_typedLabel readers hreaders ρ g h.2]
      rfl

end Coordinates

section Gate

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (readers : Fin n → ℕ) (act : H → R.Perms → R.Perms)

/-- The first arm has the same reader values after reassociating the gate. -/
theorem valsAt_assocGateLabels (ρ : H) {P Q Mw w : List (Fin n)} (G₁ : Expr S P Q) (G₂ : Expr S Q Mw) (W : Expr S Mw w)
    (μ : Expr.Labels R.Perms readers (Expr.comp G₁ (Expr.comp G₂ W))) (j : ℕ) (hj : j < Expr.arity G₁) :
    valsAt (Expr.comp G₁ G₂) (assocGateLabels T readers act ρ G₁ G₂ W μ) (j + 1) =
      valsAt (Expr.comp G₁ (Expr.comp G₂ W)) μ (j + 1) :=
  ((labShift_comp_left G₁ G₂ (assocGateLabels T readers act ρ G₁ G₂ W μ)).2 j hj).trans
    ((labShift_comp_left G₁ (Expr.comp G₂ W) μ).2 j hj).symm

theorem arity_wordCup_single (lo : Letter → Fin R.letters) (hd : ∀ a, lo (dualLetter a) = R.dual (lo a))
    (x : Letter) : Expr.arity (wordCup lo (letterCupOf lo hd) [x]) = 7 := by
  simp [wordCup, letterCupOf, Expr.arity]

theorem arity_mirrorCup_single (lo : Letter → Fin R.letters) (hd : ∀ a, lo (dualLetter a) = R.dual (lo a))
    (x : Letter) : Expr.arity (R.toMirrors (readCup lo (letterCupOf lo hd) [x])) = 15 := by
  refine (Expr.arity_mapSig R.embedIdx R.input_embedIdx R.output_embedIdx (readCup lo (letterCupOf lo hd) [x])).trans ?_
  rw [readCup, Expr.arity, arity_wordCup_single]
  rfl

end Gate

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)


theorem arity_plusWrap1G₁ (x : Letter) : Expr.arity (plusWrap1G₁ X R ex x) = 17 := by
  change 1 + 1 + Expr.arity ((plusRD X R ex).toMirrors (plusRC X R ex x)) = 17
  exact congrArg (fun n => 1 + 1 + n) (arity_mirrorCup_single (R := plusRD X R ex) (plusLo X R ex)
    ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K)) x)


end SymPlGH.Paper.Section14Record
