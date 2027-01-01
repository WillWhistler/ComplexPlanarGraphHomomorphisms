module

public import SymPlGH.Paper.Section14PlusWrapBandRule2
public import SymPlGH.Paper.Section14PlusWrapBandTop

/-!
# The slots at the two ends of every letter of a band from facts about the whole band (Lemma 14.51, Lemma 14.36)

Rule 2 along a band (`plusBand_ne_zero_iff`) asks at every letter, from the outside in, for the slots `PlusBandSlots`:
the matching of the dual letter defined at the station reached so far, the number of the left end moved back by the top
label of the disc inside equal to the number `j` of the right end, and the two readers of the read cup of the letter in
its gate reading `j`. Regrouping the band at its outer letter (`bandNext`) keeps the labels of the nested read cups and
of the wrapped disc; so these slots follow from facts about the labels of the whole band (`plusBandSlots_of_letters`):

* the matchings of the right letters are defined along the way (`BandChain`);
* the top labels of the nested cups of the rests of the band are `1` (`BandCupsTop`), so that the top label of the wrap
  by each rest is the top label of the wrapped disc (`top_bandNext`);
* at the letter numbered `i` the number of the left end moved back by the top label of the wrapped disc, at the lift
  past the left letters from the `i`-th on, the wrapped disc and all the right letters, is the number of the right end;
* at the letter numbered `i` the two readers of its read cup in the nested cups (`bandCupLetterVals`, the coordinates
  `10` and `13` of the read cup) read the number of the right end.

* `BandCupsTop`, `bandCupLetterVals`: the tops of the nested cups and the values of the labels of the read cups;
* `valsAt_bandG`: the values of the labels of a gate past its first three labels are those of its read cup;
* `plusBandSlots_of_letters`: **the slots of a band from the facts of the whole band**;
* `plusBandChain_of_lines`: the matchings of the right letters are defined along the way when they are lines.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record

section Cups

variable {n : ℕ} {S : CouponSignature n} {G : Type} [One G] {readers : Fin n → ℕ} {ι : Type} {fa fb : ι → Fin n}
  (rc : ∀ x, Expr S [] [fa x, fb x])

/-- **The top labels of the nested cups of the rests of a band are `1`**: at labels `ν` of the nested cups of a band,
the top label of the nested cups of the rest of the band inside the read cup of each letter is `1`. -/
def BandCupsTop : (Xs : List ι) → Expr.Labels G readers (bandCupE rc Xs) → Prop
  | [], _ => True
  | [_], _ => True
  | _ :: x' :: X, ν => Expr.top (bandCupE rc (x' :: X)) ν.2.2.2.2.2.1 = 1 ∧ BandCupsTop (x' :: X) ν.2.2.2.2.2.1

/-- **The values of the labels of the read cup of the letter numbered `i`** of a band, read off labels `ν` of its
nested cups (from the outside in). -/
def bandCupLetterVals : (Xs : List ι) → Expr.Labels G readers (bandCupE rc Xs) → ℕ → List ℕ
  | [], _, _ => []
  | [x], ν, _ => labelVals (rc x) ν
  | x :: _ :: _, ν, 0 => labelVals (rc x) ν.2.1
  | _ :: x' :: X, ν, i + 1 => bandCupLetterVals (x' :: X) ν.2.2.2.2.2.1 i

omit [One G] in
/-- **The values of the labels of a gate past its first three labels are those of its read cup.** -/
theorem valsAt_bandG {a b : Fin n} (RC : Expr S [] [a, b]) (ℓ : Expr.Labels G readers (bandG RC)) (j : ℕ) :
    valsAt (bandG RC) ℓ (j + 3) = valsAt RC ℓ.2.1.2.2 j := by
  unfold valsAt
  change (0 :: ((0 :: ([0] ++ labelVals RC ℓ.2.1.2.2)) ++ (0 :: ([0] ++ [0])))).getD (j + 3) 0 = _
  simp only [List.getD_eq_getElem?_getD, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  by_cases hj : j < (labelVals RC ℓ.2.1.2.2).length
  · rw [List.getElem?_append_left hj]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := labelVals RC ℓ.2.1.2.2) (by omega)]
    generalize j - (labelVals RC ℓ.2.1.2.2).length = k
    rcases k with _ | _ | _ | k <;> simp

end Cups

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
/-- The left letter of a band. -/
local notation "𝐟𝐚" => plusLo X R ex
/-- The right letter of a band. -/
local notation "𝐟𝐛" => fun x => plusLo X R ex (dualLetter x)
/-- The typed datum. -/
local notation "𝐓𝐃" => plusTDatum X R ex
/-- The wrap by a band in the signature with mirrors. -/
local notation "𝐁" => bandX (fa := plusLo X R ex) (fb := fun x => plusLo X R ex (dualLetter x)) (plusBandRC X R ex)

/-- **The left lift at the left end of the letter numbered `i` of a band** round a disc with list `w`, at the right
lift `ρ` of the band: past the left letters from the `i`-th on, the disc and all the right letters. -/
abbrev plusBandLetterLift (Xs : List Letter) (i : ℕ) (w : List (Fin (plusRD X R ex).letters))
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) : Equiv.Perm (ClassVariant D DL DR C) :=
  leftLift (𝐓𝐋𝐔).σ ((Xs.drop i).map (𝐟𝐚)) (leftLift (𝐓𝐋𝐔).σ (w ++ bandRightW (𝐟𝐛) Xs) ρ)

/-- The statement of the diagonal slot relation at one letter, at a lift `L` of the left end. -/
theorem band_diag_congr (g : (𝐓𝐃).Perms) (a : Fin (plusRD X R ex).letters) (i : Fin ((𝐫𝐝) a)) (j : ℕ)
    {L L' : Equiv.Perm (ClassVariant D DL DR C)} (h : L = L') :
    (((𝐓𝐃).readerAct g⁻¹ ((𝐓𝐋𝐔).lo L a) (finCongr ((𝐡𝐫) L a).symm i)).val = j) =
      (((𝐓𝐃).readerAct g⁻¹ ((𝐓𝐋𝐔).lo L' a) (finCongr ((𝐡𝐫) L' a).symm i)).val = j) := by
  subst h; rfl

set_option maxHeartbeats 8000000 in
/-- **The slots at the two ends of every letter of a band from the facts of the whole band** (Lemma 14.51 at each
letter from the outside in, proof of Lemma 14.36): at labels `μ` of the wrap by a band `Xs` round `Y`, at the right lift
`ρ`, the numbers of the left letters at `fL` and of the right letters at `fR` (from the outside in) and the station `c`,
when the matchings of the right letters are defined along the way, the top labels of the nested cups of the rests of
the band are `1`, at every letter numbered `i` the number of its left end moved back by the top label of the wrapped
disc at the left lift of its left end is the number of its right end, and the two readers of its read cup (the
coordinates `10` and `13` of the read cup) read the number of its right end, the slots `PlusBandSlots` hold. -/
theorem plusBandSlots_of_letters {w : List (Fin (plusRD X R ex).letters)}
    (Y : Expr (plusRD X R ex).withMirrors.signature [] w) :
    ∀ (Xs : List Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (fL fR : ℕ → ∀ a, Fin ((𝐫𝐝) a))
      (c : Fin (plusML X R ex).blocks) (μ : Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (𝐁 Xs Y)),
      BandChain (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := plusML X R ex) (frontOfNums (Xs.map (𝐟𝐛)) fR) ρ c →
      BandCupsTop (plusBandRC X R ex) Xs μ.2.1.2.2 →
      (∀ (i : ℕ) (x : Letter), Xs[i]? = some x →
        ((𝐓𝐃).readerAct (Expr.top Y (bandInner (plusBandRC X R ex) Xs Y μ))⁻¹
            ((𝐓𝐋𝐔).lo (plusBandLetterLift X R ex Xs i w ρ) (𝐟𝐚 x))
            (finCongr ((𝐡𝐫) (plusBandLetterLift X R ex Xs i w ρ) (𝐟𝐚 x)).symm (fL i (𝐟𝐚 x)))).val = (fR i (𝐟𝐛 x)).val) →
      (∀ (i : ℕ) (x : Letter), Xs[i]? = some x →
        (bandCupLetterVals (plusBandRC X R ex) Xs μ.2.1.2.2 i).getD 10 0 = (fR i (𝐟𝐛 x)).val ∧
        (bandCupLetterVals (plusBandRC X R ex) Xs μ.2.1.2.2 i).getD 13 0 = (fR i (𝐟𝐛 x)).val) →
      PlusBandSlots X R ex Y Xs ρ fL fR c μ
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | [x], ρ, fL, fR, c, μ, hch, _, hdiag, hvals => by
      refine ⟨hch.1, ?_, ?_, ?_⟩
      · have h := hdiag 0 x rfl
        rwa [band_diag_congr X R ex _ _ _ _ (show (plusBandLetterLift X R ex [x] 0 w ρ) =
          leftLift (𝐓𝐋𝐔).σ [𝐟𝐚 x] (leftLift (𝐓𝐋𝐔).σ (w ++ [𝐟𝐛 x]) ρ) by
            simp [plusBandLetterLift, bandRightW])] at h
      · exact (valsAt_bandG _ _ 10).trans (hvals 0 x rfl).1
      · exact (valsAt_bandG _ _ 13).trans (hvals 0 x rfl).2
  | x :: x' :: Xs, ρ, fL, fR, c, μ, hch, htop, hdiag, hvals => by
      have hnext := plusBandSlots_of_letters Y (x' :: Xs) (leftLift (𝐓𝐋𝐔).σ [𝐟𝐛 x] ρ) (fun k => fL (k + 1))
        (fun k => fR (k + 1))
        (bandNextStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := plusML X R ex) ρ ⟨𝐟𝐛 x, fR 0 (𝐟𝐛 x)⟩ c)
        (bandNext (laws := plusTD_laws X R ex) (mat := 𝐦) (A := plusTwist X R ex) (𝐓𝐋𝐔) (plusAct X R ex)
          (plusBandRC X R ex) ρ x x' Xs Y μ) hch.2 htop.2
        (fun i y hy => by
          have h := hdiag (i + 1) y hy
          erw [bandInner_bandNext (n := (plusRD X R ex).letters) (S := (plusRD X R ex).withMirrors.signature) (laws := plusTD_laws X R ex) (mat := 𝐦) (A := plusTwist X R ex) (T := 𝐓𝐋𝐔)
            (act := plusAct X R ex)]
          rwa [band_diag_congr X R ex _ _ _ _ (show (plusBandLetterLift X R ex (x :: x' :: Xs) (i + 1) w ρ) =
            (plusBandLetterLift X R ex (x' :: Xs) i w (leftLift (𝐓𝐋𝐔).σ [𝐟𝐛 x] ρ)) by
              simp only [plusBandLetterLift, List.drop_succ_cons, bandRightW, ← List.append_assoc,
                leftLift_append])] at h)
        (fun i y hy => hvals (i + 1) y hy)
      refine ⟨hch.1, ?_, ?_, ?_, hnext⟩
      · erw [top_bandNext (n := (plusRD X R ex).letters) (S := (plusRD X R ex).withMirrors.signature) (laws := plusTD_laws X R ex) (mat := 𝐦) (A := plusTwist X R ex) (T := 𝐓𝐋𝐔)
          (act := plusAct X R ex) (plusBandRC X R ex) (plusTwist_lawsAct X R ex) ρ x x' Xs Y μ htop.1]
        have h := hdiag 0 x rfl
        rwa [band_diag_congr X R ex _ _ _ _ (show (plusBandLetterLift X R ex (x :: x' :: Xs) 0 w ρ) =
          leftLift (𝐓𝐋𝐔).σ [𝐟𝐚 x] (leftLift (𝐓𝐋𝐔).σ
            ((bandLeftW (𝐟𝐚) (x' :: Xs) ++ (w ++ bandRightW (𝐟𝐛) (x' :: Xs))) ++ [𝐟𝐛 x]) ρ) by
            simp only [plusBandLetterLift, List.drop_zero, bandLeftW, bandRightW, List.map_cons, ← leftLift_append,
              List.append_assoc, List.cons_append, List.nil_append])] at h
      · exact (valsAt_bandG _ _ 10).trans (hvals 0 x rfl).1
      · exact (valsAt_bandG _ _ 13).trans (hvals 0 x rfl).2

/-- **The matchings of the right letters of a band are defined along the way**, when the right letters are lines at
every lift (the matching of a line letter is defined at every block). -/
theorem plusBandChain_of_lines : ∀ (Xs : List Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (fR : ℕ → ∀ a, Fin ((𝐫𝐝) a)) (c : Fin (plusML X R ex).blocks),
    (∀ x ∈ Xs, ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐟𝐛 x))) →
    BandChain (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := plusML X R ex) (frontOfNums (Xs.map (𝐟𝐛)) fR) ρ c
  | [], _, _, _, _ => trivial
  | x :: Xs, ρ, fR, c, hl => by
      obtain ⟨b, hb⟩ := leftOf_lines_total (plusML_row X R ex)
        [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐟𝐛 x] ρ) (𝐟𝐛 x) (fR 0 (𝐟𝐛 x))]
        (fun y hy => by
          rw [List.mem_singleton] at hy
          subst hy
          exact hl x List.mem_cons_self _) c
      exact ⟨by rw [hb]; rfl, plusBandChain_of_lines Xs _ (fun k => fR (k + 1)) _
        (fun y hy => hl y (List.mem_cons_of_mem _ hy))⟩

end SymPlGH.Paper.Section14Record
