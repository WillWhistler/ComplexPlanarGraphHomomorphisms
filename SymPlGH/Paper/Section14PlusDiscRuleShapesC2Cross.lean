module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Base

/-!
# Rule 2 at the crossing wraps of the discs of `D⁺` (Lemma 14.51, in the proof of Lemma 14.36)

A construction (C2) of the family of discs of `D⁺` with a port `p` and a composite `χ` of crossings has the term
`(1_p ⊗ cup of X) ∘ (χ ⊗ 1_{X^∨}) ∘ (1_X ⊗ T_{Δ'} ⊗ 1_{X^∨})`: the wraps of a rotation by a port crossed by the colour
wires of its sides, and a string crossing the branch of a subtree. For a string `X = x` of one letter its expansion is
the composite of the read cup of `x` beside the identity of the port, the expansion of `χ` beside the identity of
`x^∨`, and the identities of the two ends of the letter around the expansion of `Δ'`; the composed words are matched
along the associativity of the words (`castSource`). Regrouping the first two maps as the gate of the letter, the value
of the disc at a station is `Ω` of the value of `Δ'` at the image of the station under the matching of the letter at
its right end (Lemma 14.51).

* `plusWrapXE`, `plusWrapXEM`: the expansion of a crossing wrap by one letter, and its regrouped reading in the
  signature with mirrors (`toMirrors_plusWrapXE`);
* `plusWrapX_rule2`: **the value of a crossing wrap by one letter in the form of Rule 2**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.Evaluation.Odd.Record (Expr CouponSignature)

variable {n : ℕ} {S : CouponSignature n}

/-- **An expression along a map of coupon types, at a composite whose second arm is a cast composite**: the cast
moves to the first arm of the second composite. -/
theorem mapSig_comp_castSource_comp {S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
    (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
    {u a b v w : List (Fin n)} (h : a = b) (e : OExpr S u b) (e₁ : OExpr S a v) (e₂ : OExpr S v w) :
    SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout (SymPlGH.Evaluation.Odd.Record.Expr.comp e (castSource h (SymPlGH.Evaluation.Odd.Record.Expr.comp e₁ e₂))) =
      SymPlGH.Evaluation.Odd.Record.Expr.comp (SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout e)
        (SymPlGH.Evaluation.Odd.Record.Expr.comp (castSource h (SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout e₁)) (SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout e₂)) := by
  subst h
  rfl

end SymPlGH.Record.Direct

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

section Dichotomy

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {act : H → R.Perms → R.Perms}

/-- **The selected words read by the tensor steps of a wrap**: the far letter at its number moved back by the list
`g`, then anything, then the dual letter at its number. -/
def WrapSelP (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
    (ρ : H) (uX wX : List (Fin n)) (fa da : Fin n) (i : Fin (readers fa)) (j : Fin (readers da)) (g : R.Perms)
    (s : SelOver R (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))) : Prop :=
  ∃ σ : SelWord R, s.1 = T.selWord readers hreaders (T.moveSel readers hreaders g⁻¹
    (leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ)) [⟨fa, i⟩]) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ++
    (σ ++ [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j])

/-- **`Ω` of a wrap is injective or zero on the space `𝓜` of the station, from the range or the kill of the typed
image of its gate** (Lemma 14.51): when the summed readers of the selected words read by the tensor steps of the wrap
factor through the value at the unit of the typed image of the gate, `Ω` is injective on `𝓜`; when they kill it, `Ω`
vanishes on `𝓜`. -/
theorem wrapMap_injOn_or_zero_of_typed (I : LiftedLetters.CouponImage T mat) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders) (ρ : H) {P uX wX : List (Fin n)}
    (fa da : Fin n) (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX)
    (g : R.Perms) (gate : Expr S P ([fa] ++ (uX ++ [da]))) (hu : Expr.Untwisted T.σ gate)
    (ℓ : Expr.Labels R.Perms readers gate)
    (hd : (∃ Z : Matrix (R.Reg × WordIdx R.letterDim (T.word P (leftLift T.σ P ρ)))
        (R.Reg × WordIdx R.letterDim (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))) L.K,
        R.selOn laws _ (WrapSelP T readers hreaders ρ uX wX fa da i j g) *
          (R.unitOf laws (LiftedLetters.typedImage I ρ gate hu)
            (LiftedLetters.typedLabel I readers hreaders ρ gate hu ℓ) * Z) =
        R.selOn laws _ (WrapSelP T readers hreaders ρ uX wX fa da i j g)) ∨
      R.selOn laws _ (WrapSelP T readers hreaders ρ uX wX fa da i j g) *
          R.unitOf laws (LiftedLetters.typedImage I ρ gate hu)
            (LiftedLetters.typedLabel I readers hreaders ρ gate hu ℓ) = 0)
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ),
      M.isLine x.1)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin (R.readerCount b)) c, ∃ c', 0 < M.mult b i c c') (c c₂ : Fin M.blocks)
    (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j] c = some c₂) :
    Set.InjOn (wrapMap ML T mat A readers hreaders
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ P ρ * 1) ρ gate ℓ 1 1))
        ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂)
      (stationSpace ML T A readers hreaders (leftLift T.σ [da] ρ) uX wX tX htX g c₂) ∨
    ∀ y ∈ stationSpace ML T A readers hreaders (leftLift T.σ [da] ρ) uX wX tX htX g c₂,
      wrapMap ML T mat A readers hreaders
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ P ρ * 1) ρ gate ℓ 1 1))
        ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂ y = 0 := by
  rcases hd with hZ | hK
  · exact Or.inl (wrapMap_injOn hA hT hR ρ fa da i j tX htX g _
      (fun G hG h0 => T.compProgram_typedVal_eq_zero_of_range ML I hA ρ gate hu ℓ _ hZ _ 1 1 G hG h0)
      hl hrow c c₂ hc₂)
  · refine Or.inr fun y _ => ?_
    rw [wrapMap_apply]
    exact T.compProgram_typedVal_eq_zero_of_kill ML I hA ρ gate hu ℓ _ hK _ 1 1 _
      (fun r o q hne => wrapOuter_support hA hT hR ρ _ g fa da uX i j c c₂ y ⟨_, r⟩ o q hne)

end Dichotomy

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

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

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

/-- The middle word of a crossing wrap by one letter: the word of the port and the letter, beside its dual. -/
theorem plusWrapX_mid (pw : List (Fin (plusRD X R ex).letters)) (x : Letter) :
    (pw ++ [plusLo X R ex x]) ++ [plusLo X R ex (dualLetter x)] =
      pw ++ [plusLo X R ex x, plusLo X R ex (dualLetter x)] := by
  simp

/-- **The expansion of a crossing wrap by one letter** with the port `pw`, the expansion `chiE` of the crossings and
the expansion `ed` of the wrapped disc: the read cup of the letter beside the identity of the port, then the crossings
beside the identity of the dual letter, then the identities of the two ends of the letter around `ed`, the composed
words matched along their associativity. -/
abbrev plusWrapXE (pw : List (Fin (plusRD X R ex).letters)) (x : Letter) {up vd : List (Fin (plusRD X R ex).letters)}
    (chiE : OExpr (plusRD X R ex).signature (pw ++ [plusLo X R ex x]) ([plusLo X R ex x] ++ up))
    (ed : OExpr (plusRD X R ex).signature up vd) :
    OExpr (plusRD X R ex).signature (pw ++ []) ([plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)])) :=
  Expr.comp (Expr.tensor (Expr.id pw) (plusRC X R ex x))
    (castSource (plusWrapX_mid X R ex pw x)
      (Expr.comp (Expr.tensor chiE (Expr.id [plusLo X R ex (dualLetter x)]) :
          OExpr (plusRD X R ex).signature ((pw ++ [plusLo X R ex x]) ++ [plusLo X R ex (dualLetter x)])
            (([plusLo X R ex x] ++ up) ++ [plusLo X R ex (dualLetter x)]))
        (castSource (rfl : [plusLo X R ex x] ++ (up ++ [plusLo X R ex (dualLetter x)]) =
            ([plusLo X R ex x] ++ up) ++ [plusLo X R ex (dualLetter x)])
          (Expr.tensor (Expr.id [plusLo X R ex x]) (Expr.tensor ed (Expr.id [plusLo X R ex (dualLetter x)]))))))

/-- The first arm of the gate of a crossing wrap by one letter, in the signature with mirrors: the read cup of the
letter beside the identity of the port. -/
abbrev plusWrapXG₁ (pw : List (Fin (plusRD X R ex).letters)) (x : Letter) :
    Expr (plusRD X R ex).withMirrors.signature (pw ++ []) (pw ++ [plusLo X R ex x, plusLo X R ex (dualLetter x)]) :=
  Expr.tensor (Expr.id pw) ((plusRD X R ex).toMirrors (plusRC X R ex x))

/-- The second arm of the gate of a crossing wrap by one letter, in the signature with mirrors: the crossings beside
the identity of the dual letter. -/
abbrev plusWrapXG₂ (pw : List (Fin (plusRD X R ex).letters)) (x : Letter) {up : List (Fin (plusRD X R ex).letters)}
    (chiE : OExpr (plusRD X R ex).signature (pw ++ [plusLo X R ex x]) ([plusLo X R ex x] ++ up)) :
    Expr (plusRD X R ex).withMirrors.signature (pw ++ [plusLo X R ex x, plusLo X R ex (dualLetter x)])
      ([plusLo X R ex x] ++ (up ++ [plusLo X R ex (dualLetter x)])) :=
  castSource (plusWrapX_mid X R ex pw x)
    (Expr.tensor ((plusRD X R ex).toMirrors chiE) (Expr.id [plusLo X R ex (dualLetter x)]) :
      Expr (plusRD X R ex).withMirrors.signature ((pw ++ [plusLo X R ex x]) ++ [plusLo X R ex (dualLetter x)])
        (([plusLo X R ex x] ++ up) ++ [plusLo X R ex (dualLetter x)]))

/-- **The expansion of a crossing wrap by one letter in the signature with mirrors**: the two arms of the gate, then
the identities of the two ends of the letter around the wrapped disc. -/
abbrev plusWrapXEM (pw : List (Fin (plusRD X R ex).letters)) (x : Letter) {up vd : List (Fin (plusRD X R ex).letters)}
    (chiE : OExpr (plusRD X R ex).signature (pw ++ [plusLo X R ex x]) ([plusLo X R ex x] ++ up))
    (ed : OExpr (plusRD X R ex).signature up vd) :
    Expr (plusRD X R ex).withMirrors.signature (pw ++ [])
      ([plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)])) :=
  Expr.comp (plusWrapXG₁ X R ex pw x) (Expr.comp (plusWrapXG₂ X R ex pw x chiE)
    (Expr.tensor (Expr.id [plusLo X R ex x])
      (Expr.tensor ((plusRD X R ex).toMirrors ed) (Expr.id [plusLo X R ex (dualLetter x)]))))

/-- The expansion of a crossing wrap by one letter read in the signature with mirrors is its regrouped reading. -/
theorem toMirrors_plusWrapXE (pw : List (Fin (plusRD X R ex).letters)) (x : Letter)
    {up vd : List (Fin (plusRD X R ex).letters)}
    (chiE : OExpr (plusRD X R ex).signature (pw ++ [plusLo X R ex x]) ([plusLo X R ex x] ++ up))
    (ed : OExpr (plusRD X R ex).signature up vd) :
    (plusRD X R ex).toMirrors (plusWrapXE X R ex pw x chiE ed) = plusWrapXEM X R ex pw x chiE ed := by
  unfold RecordDatum.toMirrors
  exact mapSig_comp_castSource_comp _ _ _ _ _ _ _

/-- **The value of a crossing wrap (C2) of `D⁺` by one letter in the form of Rule 2** (Lemma 14.51): at consistent
labels `μ` in the signature with mirrors, the letters of the front being lines, the value at the station `c` is `Ω` of
the value of the wrapped disc (at its labels `μ.2.2.2.2.2.2.2.1`, the part of `μ` at its position) at the image `c₂` of
`c` under the matching of the dual letter at the right end, `Ω` the map of the wrap with the gate
`plusWrapXG₁ pw x ; plusWrapXG₂ pw x chiE`. -/
theorem plusWrapX_rule2 (pw : List (Fin (plusRD X R ex).letters)) (x : Letter)
    {up vd : List (Fin (plusRD X R ex).letters)}
    (chiE : OExpr (plusRD X R ex).signature (pw ++ [plusLo X R ex x]) ([plusLo X R ex x] ++ up))
    (ed : OExpr (plusRD X R ex).signature up vd) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (plusWrapXEM X R ex pw x chiE ed))
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
      (plusWrapXEM X R ex pw x chiE ed) μ)
    (i : Fin ((𝐫𝐝) (plusLo X R ex x))) (j : Fin ((𝐫𝐝) (plusLo X R ex (dualLetter x)))) (tX : TSel (𝐫𝐝))
    (htX : tX.letters = vd)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ([⟨plusLo X R ex x, i⟩] ++ (tX ++ [⟨plusLo X R ex (dualLetter x), j⟩]))
      (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)])) ρ), (plusML X R ex).isLine y.1)
    (c c₂ : Fin (plusML X R ex).blocks)
    (hc₂ : (plusML X R ex).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) (plusLo X R ex (dualLetter x)) j] c = some c₂) :
    stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
        (plusWrapXEM X R ex pw x chiE ed) μ
        ([⟨plusLo X R ex x, i⟩] ++ (tX ++ [⟨plusLo X R ex (dualLetter x), j⟩]))
        (wrapFront_letters (𝐫𝐝) _ _ i j tX htX) c =
      wrapMap (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
        ((plusMLs X R ex).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
          (leftLift (𝐓𝐋𝐔).σ (pw ++ []) ρ * 1) ρ
          (Expr.comp (plusWrapXG₁ X R ex pw x) (plusWrapXG₂ X R ex pw x chiE))
          (assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X R ex) ρ _ _ _ μ) 1 1))
        ρ (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)
        (Expr.top ((plusRD X R ex).toMirrors ed) μ.2.2.2.2.2.2.2.1) (plusLo X R ex x)
        (plusLo X R ex (dualLetter x)) up i j c c₂
        (stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
          (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) ((plusRD X R ex).toMirrors ed) μ.2.2.2.2.2.2.2.1 tX htX
          c₂) :=
  stationRow_assoc_rule2 (plusTwist_lawsAct X R ex) (plus_twistsLettersU X R ex) ρ _ _ _ _ _ μ hc i j tX htX hl c c₂
    hc₂

/-- **The expansion of a crossing wrap by one letter with the identity of the port as an expression** `eP` (the
identities of the leaves of the port, a value `1`): the read cup `rc` of the letter beside `eP`, then the crossings
beside the identity of the dual letter, then the identities of the two ends of the letter around `ed`. -/
abbrev plusWrapPE {wP wP' : List (Fin (plusRD X R ex).letters)} (x : Letter) {up vd : List (Fin (plusRD X R ex).letters)}
    (eP : OExpr (plusRD X R ex).signature wP wP')
    (rc : OExpr (plusRD X R ex).signature [] [plusLo X R ex x, plusLo X R ex (dualLetter x)])
    (chiE : OExpr (plusRD X R ex).signature (wP' ++ [plusLo X R ex x]) ([plusLo X R ex x] ++ up))
    (ed : OExpr (plusRD X R ex).signature up vd) :
    OExpr (plusRD X R ex).signature (wP ++ []) ([plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)])) :=
  Expr.comp (Expr.tensor eP rc)
    (castSource (List.append_assoc wP' [plusLo X R ex x] [plusLo X R ex (dualLetter x)])
      (Expr.comp (Expr.tensor chiE (Expr.id [plusLo X R ex (dualLetter x)]) :
          OExpr (plusRD X R ex).signature ((wP' ++ [plusLo X R ex x]) ++ [plusLo X R ex (dualLetter x)])
            (([plusLo X R ex x] ++ up) ++ [plusLo X R ex (dualLetter x)]))
        (castSource (rfl : [plusLo X R ex x] ++ (up ++ [plusLo X R ex (dualLetter x)]) =
            ([plusLo X R ex x] ++ up) ++ [plusLo X R ex (dualLetter x)])
          (Expr.tensor (Expr.id [plusLo X R ex x]) (Expr.tensor ed (Expr.id [plusLo X R ex (dualLetter x)]))))))

/-- The first arm of the gate of `plusWrapPE`, in the signature with mirrors. -/
abbrev plusWrapPG₁ {wP wP' : List (Fin (plusRD X R ex).letters)} (x : Letter)
    (eP : OExpr (plusRD X R ex).signature wP wP')
    (rc : OExpr (plusRD X R ex).signature [] [plusLo X R ex x, plusLo X R ex (dualLetter x)]) :
    Expr (plusRD X R ex).withMirrors.signature (wP ++ []) (wP' ++ [plusLo X R ex x, plusLo X R ex (dualLetter x)]) :=
  Expr.tensor ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors rc)

/-- The second arm of the gate of `plusWrapPE`, in the signature with mirrors. -/
abbrev plusWrapPG₂ {wP' : List (Fin (plusRD X R ex).letters)} (x : Letter) {up : List (Fin (plusRD X R ex).letters)}
    (chiE : OExpr (plusRD X R ex).signature (wP' ++ [plusLo X R ex x]) ([plusLo X R ex x] ++ up)) :
    Expr (plusRD X R ex).withMirrors.signature (wP' ++ [plusLo X R ex x, plusLo X R ex (dualLetter x)])
      ([plusLo X R ex x] ++ (up ++ [plusLo X R ex (dualLetter x)])) :=
  castSource (List.append_assoc wP' [plusLo X R ex x] [plusLo X R ex (dualLetter x)])
    (Expr.tensor ((plusRD X R ex).toMirrors chiE) (Expr.id [plusLo X R ex (dualLetter x)]) :
      Expr (plusRD X R ex).withMirrors.signature ((wP' ++ [plusLo X R ex x]) ++ [plusLo X R ex (dualLetter x)])
        (([plusLo X R ex x] ++ up) ++ [plusLo X R ex (dualLetter x)]))

/-- **`plusWrapPE` in the signature with mirrors, regrouped**: the two arms of the gate, then the identities of the two
ends of the letter around the wrapped disc. -/
abbrev plusWrapPEM {wP wP' : List (Fin (plusRD X R ex).letters)} (x : Letter)
    {up vd : List (Fin (plusRD X R ex).letters)} (eP : OExpr (plusRD X R ex).signature wP wP')
    (rc : OExpr (plusRD X R ex).signature [] [plusLo X R ex x, plusLo X R ex (dualLetter x)])
    (chiE : OExpr (plusRD X R ex).signature (wP' ++ [plusLo X R ex x]) ([plusLo X R ex x] ++ up))
    (ed : OExpr (plusRD X R ex).signature up vd) :
    Expr (plusRD X R ex).withMirrors.signature (wP ++ [])
      ([plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)])) :=
  Expr.comp (plusWrapPG₁ X R ex x eP rc) (Expr.comp (plusWrapPG₂ X R ex x chiE)
    (Expr.tensor (Expr.id [plusLo X R ex x])
      (Expr.tensor ((plusRD X R ex).toMirrors ed) (Expr.id [plusLo X R ex (dualLetter x)]))))

/-- `plusWrapPE` read in the signature with mirrors is its regrouped reading. -/
theorem toMirrors_plusWrapPE {wP wP' : List (Fin (plusRD X R ex).letters)} (x : Letter)
    {up vd : List (Fin (plusRD X R ex).letters)} (eP : OExpr (plusRD X R ex).signature wP wP')
    (rc : OExpr (plusRD X R ex).signature [] [plusLo X R ex x, plusLo X R ex (dualLetter x)])
    (chiE : OExpr (plusRD X R ex).signature (wP' ++ [plusLo X R ex x]) ([plusLo X R ex x] ++ up))
    (ed : OExpr (plusRD X R ex).signature up vd) :
    (plusRD X R ex).toMirrors (plusWrapPE X R ex x eP rc chiE ed) = plusWrapPEM X R ex x eP rc chiE ed := by
  unfold RecordDatum.toMirrors
  exact mapSig_comp_castSource_comp _ _ _ _ _ _ _

/-- **The value of a crossing wrap of `D⁺` by one letter, with the identity of its port as an expression, in the form
of Rule 2** (Lemma 14.51): as `plusWrapX_rule2`, with the gate `plusWrapPG₁ x eP rc ; plusWrapPG₂ x chiE`. -/
theorem plusWrapP_rule2 {wP wP' : List (Fin (plusRD X R ex).letters)} (x : Letter)
    {up vd : List (Fin (plusRD X R ex).letters)} (eP : OExpr (plusRD X R ex).signature wP wP')
    (rc : OExpr (plusRD X R ex).signature [] [plusLo X R ex x, plusLo X R ex (dualLetter x)])
    (chiE : OExpr (plusRD X R ex).signature (wP' ++ [plusLo X R ex x]) ([plusLo X R ex x] ++ up))
    (ed : OExpr (plusRD X R ex).signature up vd) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (plusWrapPEM X R ex x eP rc chiE ed))
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
      (plusWrapPEM X R ex x eP rc chiE ed) μ)
    (i : Fin ((𝐫𝐝) (plusLo X R ex x))) (j : Fin ((𝐫𝐝) (plusLo X R ex (dualLetter x)))) (tX : TSel (𝐫𝐝))
    (htX : tX.letters = vd)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ([⟨plusLo X R ex x, i⟩] ++ (tX ++ [⟨plusLo X R ex (dualLetter x), j⟩]))
      (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)])) ρ), (plusML X R ex).isLine y.1)
    (c c₂ : Fin (plusML X R ex).blocks)
    (hc₂ : (plusML X R ex).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) (plusLo X R ex (dualLetter x)) j] c = some c₂) :
    stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
        (plusWrapPEM X R ex x eP rc chiE ed) μ
        ([⟨plusLo X R ex x, i⟩] ++ (tX ++ [⟨plusLo X R ex (dualLetter x), j⟩]))
        (wrapFront_letters (𝐫𝐝) _ _ i j tX htX) c =
      wrapMap (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
        ((plusMLs X R ex).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
          (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) ρ
          (Expr.comp (plusWrapPG₁ X R ex x eP rc) (plusWrapPG₂ X R ex x chiE))
          (assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X R ex) ρ _ _ _ μ) 1 1))
        ρ (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)
        (Expr.top ((plusRD X R ex).toMirrors ed) μ.2.2.2.2.2.2.2.1) (plusLo X R ex x)
        (plusLo X R ex (dualLetter x)) up i j c c₂
        (stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
          (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) ((plusRD X R ex).toMirrors ed) μ.2.2.2.2.2.2.2.1 tX htX
          c₂) :=
  stationRow_assoc_rule2 (plusTwist_lawsAct X R ex) (plus_twistsLettersU X R ex) ρ _ _ _ _ _ μ hc i j tX htX hl c c₂
    hc₂

end SymPlGH.Paper.Section14Record
