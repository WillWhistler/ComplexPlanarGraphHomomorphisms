module

public import SymPlGH.Paper.Section14PlusWrapBandDrop
public import SymPlGH.Paper.Section14PlusDiscWrapIdentityBand
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPosOn
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapKinds
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapRead
public import SymPlGH.Paper.Section14PlusKeyInnerAt
public import SymPlGH.Paper.Section14PlusClosedTextOn
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFeedBase
public import SymPlGH.Paper.Section14PlusWrapBandSlotsOf

/-!
# The readers of the cups of the letters of a band (Lemma 14.51 along a band, proof of Lemma 14.36, Rule 2)

In the expansion `bandX rc Xs Y` of a wrap by a band the nested read cups `bandCupE rc Xs` stand beside the empty
identity; the read cup of the outer letter is the first arm of the nested cups, the cups of the rest of the band stand
inside it between the identities of the letter and its dual. Regrouping the band at its outer letter (`bandFull`,
`bandNext`, `bandGate1`) keeps the labels of the cups: the values of the labels of the cups of the rest, and of the read
cup in the gate of the letter, are those of the labels of the band at the corresponding place (`BandCupVals`,
`bandCupVals_next`, `bandGate_vals_full`, `bandGate_vals_one`).

At a closed text, the nested cups of a wrap by a band stand in the closed expression at a position and a coordinate
(`PlusBandCupsAt`), and so does the read cup of each letter (`PlusBandLetterAt`), in the expansion and in the
compressed expression alike. At the read cup of a letter `x`, standing at the coordinate `O`:

* the labels of the two readers of the cup are the numbers prescribed at `O + 10` and `O + 13`
  (`plusBandLetter_vals`);
* the kinds at `O + 10` and `O + 13` of the closed expression are the readers of the typed letters of `x` and of its
  dual (`plusBandLetter_kinds`);
* the two coordinates are consecutive turn coordinates of the closed expression, carried by the leaf of the cup
  (`plusBandLetter_cup_positions`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record

/-! ## The values of the labels of the cups of a band -/

section Vals

variable {n : ℕ} {S₀ S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- The values of the labels of a composite split into those of its arms, when the first arms have equal arities. -/
theorem labelVals_comp_split {u v w u' v' w' : List (Fin n)} {f : Expr S u v} {g : Expr S v w} {f' : Expr S₀ u' v'}
    {g' : Expr S₀ v' w'} {ℓ : Expr.Labels G readers (Expr.comp f g)} {ℓ' : Expr.Labels G readers (Expr.comp f' g')}
    (ha : Expr.arity f = Expr.arity f') (h : labelVals (Expr.comp f g) ℓ = labelVals (Expr.comp f' g') ℓ') :
    labelVals f ℓ.2.1 = labelVals f' ℓ'.2.1 ∧ labelVals g ℓ.2.2 = labelVals g' ℓ'.2.2 := by
  simp only [labelVals, List.cons.injEq, true_and] at h
  exact List.append_inj h (by rw [length_labelVals, length_labelVals, ha])

/-- The values of the labels of a juxtaposition split into those of its arms, when the left arms have equal
arities. -/
theorem labelVals_tensor_split {u v u₂ v₂ u' v' u₂' v₂' : List (Fin n)} {f : Expr S u v} {g : Expr S u₂ v₂}
    {f' : Expr S₀ u' v'} {g' : Expr S₀ u₂' v₂'} {ℓ : Expr.Labels G readers (Expr.tensor f g)}
    {ℓ' : Expr.Labels G readers (Expr.tensor f' g')}
    (ha : Expr.arity f = Expr.arity f') (h : labelVals (Expr.tensor f g) ℓ = labelVals (Expr.tensor f' g') ℓ') :
    labelVals f ℓ.2.1 = labelVals f' ℓ'.2.1 ∧ labelVals g ℓ.2.2 = labelVals g' ℓ'.2.2 := by
  simp only [labelVals, List.cons.injEq, true_and] at h
  exact List.append_inj h (by rw [length_labelVals, length_labelVals, ha])

/-- The nested cups of a band have the same arity in two signatures when the read cups do. -/
theorem arity_bandCupE {ι : Type} {fa fb : ι → Fin n} (RC : ∀ x, Expr S [] [fa x, fb x])
    (rc : ∀ x, Expr S₀ [] [fa x, fb x]) (harity : ∀ x, Expr.arity (RC x) = Expr.arity (rc x)) :
    ∀ Xs : List ι, Expr.arity (bandCupE RC Xs) = Expr.arity (bandCupE rc Xs)
  | [] => rfl
  | [x] => harity x
  | x :: x' :: X => by
      change 1 + Expr.arity (RC x) + (1 + 1 + (1 + Expr.arity (bandCupE RC (x' :: X)) + 1)) =
        1 + Expr.arity (rc x) + (1 + 1 + (1 + Expr.arity (bandCupE rc (x' :: X)) + 1))
      rw [harity x, arity_bandCupE RC rc harity (x' :: X)]

end Vals

section Rule

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ}
  {H : Type} [Group H] {T : LiftedLetters R n H} {S₀ S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {ι : Type} {fa fb : ι → Fin n} (RC : ∀ x, Expr S [] [fa x, fb x]) (rc : ∀ x, Expr S₀ [] [fa x, fb x])

/-- **The labels of the cups of a band have the values of labels of the cups in another signature**: the labels of
the nested cups of `bandX RC Xs Y` at `μ` have the values of the labels `ν` of the nested cups `bandCupE rc Xs`. -/
def BandCupVals (Xs : List ι) {w : List (Fin n)} (Y : Expr S [] w) (μ : Expr.Labels R.Perms readers (bandX RC Xs Y))
    (ν : Expr.Labels R.Perms readers (bandCupE rc Xs)) : Prop :=
  labelVals (bandCupE RC Xs) μ.2.1.2.2 = labelVals (bandCupE rc Xs) ν

variable {RC rc}

/-- **The labels of the cups of the rest of a band**, regrouped from the labels of the band (`bandNext`), have the
values of the labels of the cups of the rest inside the cups of the band. -/
theorem bandCupVals_next (harity : ∀ x, Expr.arity (RC x) = Expr.arity (rc x)) (ρ : H) (x x' : ι) (X : List ι)
    {w : List (Fin n)} (Y : Expr S [] w) (μ : Expr.Labels R.Perms readers (bandX RC (x :: x' :: X) Y))
    (ν : Expr.Labels R.Perms readers (bandCupE rc (x :: x' :: X))) (h : BandCupVals RC rc (x :: x' :: X) Y μ ν) :
    BandCupVals RC rc (x' :: X) Y (bandNext (laws := laws) (mat := mat) (A := A) T act RC ρ x x' X Y μ)
      ν.2.2.2.2.2.1 := by
  have h₁ := (labelVals_comp_split (harity x) h).2
  have h₂ := (labelVals_tensor_split (f := Expr.id (S := S) [fa x]) (f' := Expr.id (S := S₀) [fa x]) rfl h₁).2
  exact (labelVals_tensor_split (arity_bandCupE RC rc harity (x' :: X)) h₂).1

/-- **The read cup of the outer letter in its gate** (`bandFull`): its values are those of the read cup of the letter
in the nested cups of the band. -/
theorem bandGate_vals_full (harity : ∀ x, Expr.arity (RC x) = Expr.arity (rc x)) (ρ : H) (x x' : ι) (X : List ι)
    {w : List (Fin n)} (Y : Expr S [] w) (μ : Expr.Labels R.Perms readers (bandX RC (x :: x' :: X) Y))
    (ν : Expr.Labels R.Perms readers (bandCupE rc (x :: x' :: X))) (h : BandCupVals RC rc (x :: x' :: X) Y μ ν)
    (j : ℕ) (hj : j < Expr.arity (rc x)) :
    valsAt (bandG (RC x)) (bandFull (laws := laws) (mat := mat) (A := A) T act RC ρ x x' X Y μ).2.1 (j + 3) =
      valsAt (rc x) ν.2.1 j := by
  have h₁ := (labelVals_comp_split (harity x) h).1
  have hs := (labShift_comp_left (Expr.tensor (Expr.id []) (RC x)) _
    (bandFull (laws := laws) (mat := mat) (A := A) T act RC ρ x x' X Y μ).2.1).trans
    (labShift_tensor_right (Expr.id []) (RC x) _)
  refine (hs.2 j (by rw [harity x]; exact hj)).trans ?_
  unfold valsAt
  exact congrArg (fun l => List.getD l j 0) h₁

/-- **The read cup of the last letter in its gate** (`bandGate1`): its values are those of the read cup of the
letter, the nested cups of the band. -/
theorem bandGate_vals_one (ρ : H) (x : ι) {w : List (Fin n)} (Y : Expr S [] w)
    (μ : Expr.Labels R.Perms readers (bandX RC [x] Y)) (ν : Expr.Labels R.Perms readers (bandCupE rc [x]))
    (h : BandCupVals RC rc [x] Y μ ν) (j : ℕ) (hj : j < Expr.arity (RC x)) :
    valsAt (bandG (RC x)) (bandGate1 T act RC ρ x Y μ) (j + 3) = valsAt (rc x) ν j := by
  have hs := (labShift_comp_left (Expr.tensor (Expr.id []) (RC x)) _ (bandGate1 T act RC ρ x Y μ)).trans
    (labShift_tensor_right (Expr.id []) (RC x) _)
  refine (hs.2 j hj).trans ?_
  unfold valsAt
  exact congrArg (fun l => List.getD l j 0) h

end Rule

section Mirror

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S S' : CouponSignature n}
  {readers : Fin n → ℕ}

/-- The values of the labels of the nested cups beside the empty identity, read along a map of coupon types, when the
expression read along the map is written again with nested cups `C'`. -/
theorem cups_labelsMap_cast (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) {m v : List (Fin n)} (Cu : Expr S [] m) (B : Expr S ([] ++ m) v)
    (C' : Expr S' [] m) (B' : Expr S' ([] ++ m) v)
    (h : Expr.mapSig f hin hout (Expr.comp (Expr.tensor (Expr.id []) Cu) B) = Expr.comp (Expr.tensor (Expr.id []) C') B')
    (μ : Expr.Labels R.Perms readers (Expr.comp (Expr.tensor (Expr.id []) Cu) B)) :
    labelVals C' (h ▸ Expr.labelsMap R.Perms readers f hin hout _ μ :
        Expr.Labels R.Perms readers (Expr.comp (Expr.tensor (Expr.id []) C') B')).2.1.2.2 =
      labelVals Cu μ.2.1.2.2 := by
  cases h
  exact labelVals_labelsMap (G := R.Perms) (readers := readers) f hin hout Cu μ.2.1.2.2

/-- **The labels of the cups of a band read along a map of coupon types** have the values of the labels of the cups. -/
theorem bandCupVals_labelsMap (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])
    (Xs : List ι) {w : List (Fin n)} (Y : Expr S [] w) (μ : Expr.Labels R.Perms readers (bandX rc Xs Y)) :
    BandCupVals (fun x => Expr.mapSig f hin hout (rc x)) rc Xs (Expr.mapSig f hin hout Y)
      (labEq (mapSig_bandX f hin hout rc Xs Y) (Expr.labelsMap R.Perms readers f hin hout _ μ)) μ.2.1.2.2 :=
  cups_labelsMap_cast f hin hout (bandCupE rc Xs) _ _ _ (mapSig_bandX f hin hout rc Xs Y) μ

end Mirror

section LetterVals

variable {n : ℕ} {S₀ S : CouponSignature n} {G : Type} [One G] {readers : Fin n → ℕ}
  {ι : Type} {fa fb : ι → Fin n} {RC : ∀ x, Expr S [] [fa x, fb x]} {rc : ∀ x, Expr S₀ [] [fa x, fb x]}

omit [One G] in
/-- **The values of the read cup of each letter** agree for labels of the nested cups with the same values, when the
read cups have the same arities in the two signatures. -/
theorem bandCupLetterVals_eq (harity : ∀ x, Expr.arity (RC x) = Expr.arity (rc x)) :
    ∀ (Xs : List ι) (ℓ : Expr.Labels G readers (bandCupE RC Xs)) (ℓ' : Expr.Labels G readers (bandCupE rc Xs)),
      labelVals (bandCupE RC Xs) ℓ = labelVals (bandCupE rc Xs) ℓ' →
      ∀ i, bandCupLetterVals RC Xs ℓ i = bandCupLetterVals rc Xs ℓ' i
  | [], _, _, _, _ => rfl
  | [_], _, _, h, _ => h
  | x :: _ :: _, _, _, h, 0 => (labelVals_comp_split (harity x) h).1
  | x :: x' :: X, ℓ, ℓ', h, i + 1 => by
      have h₁ := (labelVals_comp_split (harity x) h).2
      have h₂ := (labelVals_tensor_split (f := Expr.id (S := S) [fa x]) (f' := Expr.id (S := S₀) [fa x]) rfl h₁).2
      have h₃ := (labelVals_tensor_split (arity_bandCupE RC rc harity (x' :: X)) h₂).1
      exact bandCupLetterVals_eq harity (x' :: X) _ _ h₃ i

end LetterVals

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite SymPlGH.Paper.WalkTransport
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## A read cup of one letter -/

section ReadCup

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {σ : Fin n → H} {G : Type} [Group G]
  {d : ℕ} {code : G ↪ Fin d} {readers : Fin n → ℕ} {hpos : ∀ a, 0 < readers a} {act : H → G → G}

/-- **The two readers of a read cup of one letter, at a completion**, carry the slots decoded from the labels
prescribed at the coordinates `10` and `13`. -/
theorem readCup_read_filled (pres : ℕ → Option (Fin d)) (ρ : H) {a b : Fin n} (f : Expr S [] [a, b])
    (hf : Expr.arity f = 7) :
    valsAt (Expr.comp f (readsOn [a, b])) (fillL σ code hpos act pres ρ (Expr.comp f (readsOn [a, b]))) 10 =
        (((pres 10).map (decSlot hpos a)).getD ⟨0, hpos a⟩).val ∧
      valsAt (Expr.comp f (readsOn [a, b])) (fillL σ code hpos act pres ρ (Expr.comp f (readsOn [a, b]))) 13 =
        (((pres 13).map (decSlot hpos b)).getD ⟨0, hpos b⟩).val := by
  have h := labShift_comp_right f (readsOn [a, b]) (fillL σ code hpos act pres ρ (Expr.comp f (readsOn [a, b])))
  rw [hf] at h
  refine ⟨(h.2 2 (by change 2 < 7; decide)).trans ?_, (h.2 5 (by change 5 < 7; decide)).trans ?_⟩
  · change (((pres (1 + 1 + (1 + Expr.arity f))).map (decSlot hpos a)).getD ⟨0, hpos a⟩).val = _
    rw [hf]
  · change (((pres (1 + 1 + (1 + 2) + (1 + Expr.arity f))).map (decSlot hpos b)).getD ⟨0, hpos b⟩).val = _
    rw [hf]

variable {L : ExactFieldPresentation} {RD : RecordDatum L} (TL : LiftedLetters RD n H)

/-- **The kinds of the two readers of a read cup of one letter** at the coordinates `10` and `13`. -/
theorem readCup_kinds (ρ : H) {a b : Fin n} (f : Expr S [] [a, b]) (hf : Expr.arity f = 7) :
    13 < Expr.arity (Expr.comp f (readsOn [a, b])) ∧
    TL.kindAt ρ (Expr.comp f (readsOn [a, b])) 10 = .reader (TL.lo (leftLift TL.σ [a] (leftLift TL.σ [b] ρ)) a) ∧
    TL.kindAt ρ (Expr.comp f (readsOn [a, b])) 13 = .reader (TL.lo (leftLift TL.σ [b] ρ) b) := by
  have h := kindShift_comp_right (TL := TL) ρ f (readsOn [a, b])
  rw [hf] at h
  refine ⟨lt_of_lt_of_le (by change 13 < 8 + 7; decide) h.1, (h.2 2 (by change 2 < 7; decide)).trans rfl,
    (h.2 5 (by change 5 < 7; decide)).trans ?_⟩
  change (LabShape.reader (TL.lo (leftLift TL.σ [b] (leftLift TL.σ [] ρ)) b)) = _
  rw [leftLift_nil]

end ReadCup

section Paths

variable {n : ℕ} {S : CouponSignature n}

/-- The empty path locates the whole expression. -/
theorem compressedSub_nil' (c : CExpr S) : compressedSub c [] = some c := by
  cases c <;> rfl

/-- The empty path starts at the offset. -/
theorem compressedBase_nil' (c : CExpr S) (o : ℕ) : compressedBase c [] o = o := by
  cases c <;> rfl

/-- Concatenation of two valid compressed paths. -/
theorem compressedSub_append_of {c x : CExpr S} {p : List Step} (q : List Step)
    (hp : compressedSub c p = some x) : compressedSub c (p ++ q) = compressedSub x q := by
  induction p generalizing c with
  | nil =>
      simp only [compressedSub, Option.some.injEq] at hp
      subst x
      rfl
  | cons s p ih =>
      cases s <;> cases c <;> simp only [compressedSub, reduceCtorEq] at hp <;> exact ih hp

end Paths

section Carrier

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {X : CompressedExpansion R.signature} {ws : WordProgram}

/-- **The two turn coordinates of a cup of one letter at a position of a compressed expression**: consecutive in the
list of turns, at the coordinate of the position plus `10` and `13`, both carried by the first leaf of the cup. -/
theorem compressedSub_cup_single (hd : ∀ a, X.letterOf (dualLetter a) = R.dual (X.letterOf a))
    (tab : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) {c : CExpr R.signature} {q : ℕ × Bool} {x : Letter}
    {p : List Step} {E : Σ a b, OExpr R.signature a b} {ps : List ℕ}
    (hx : portWordAt ws q = [x]) (hp : compressedSub c p = some (.cup q))
    (he : CExpr.expandVars X ws c = some (E, ps)) :
    (wordCoords ws X (turnCoords X (letterCupOf (R := R) X.letterOf hd) ws) c)[compressedTurnBase
        (nTurns X ws (letterCupOf (R := R) X.letterOf hd)) c p]? = some (offAt E.2.2 p + 10) ∧
      (wordCoords ws X (turnCoords X (letterCupOf (R := R) X.letterOf hd) ws) c)[compressedTurnBase
        (nTurns X ws (letterCupOf (R := R) X.letterOf hd)) c p + 1]? = some (offAt E.2.2 p + 13) ∧
      ((compressedBase c p 0, 0), compressedTurnBase (nTurns X ws (letterCupOf (R := R) X.letterOf hd)) c p) ∈
        turnLetters X ws (letterCupOf (R := R) X.letterOf hd) tab c 0 0 ∧
      ((compressedBase c p 0, 0), compressedTurnBase (nTurns X ws (letterCupOf (R := R) X.letterOf hd)) c p + 1) ∈
        turnLetters X ws (letterCupOf (R := R) X.letterOf hd) tab c 0 0 := by
  let cu := letterCupOf (R := R) X.letterOf hd
  have hw : wordCoords ws X (turnCoords X cu ws) (.cup q) = [10, 13] := cupPos_wordCoords hd hx
  have h0 : (wordCoords ws X (turnCoords X cu ws) (.cup q))[0]? = some 10 := by rw [hw]; rfl
  have h1 : (wordCoords ws X (turnCoords X cu ws) (.cup q))[1]? = some 13 := by rw [hw]; rfl
  have ht (tb o : ℕ) : ((o + 0, 0), tb + 0) ∈ turnLetters X ws cu tab (.cup q) tb o ∧
      ((o + 0, 0), tb + 1) ∈ turnLetters X ws cu tab (.cup q) tb o := by
    rw [cupPos_letters cu tab hx]
    exact ⟨.head _, .tail _ (.head _)⟩
  refine ⟨compressedSub_wordCoord hp he h0, compressedSub_wordCoord hp he h1, ?_, ?_⟩
  · simpa only [Nat.zero_add, Nat.add_zero] using compressedSub_turnLetter hp (fun b o => (ht b o).1) 0 0
  · simpa only [Nat.zero_add, Nat.add_zero] using compressedSub_turnLetter hp (fun b o => (ht b o).2) 0 0

end Carrier

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The read cups of the letters. -/
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
/-- The read cups of the letters with mirrors. -/
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
    (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐰𝐜" => wordCoords ws (𝐗) (plusWp X (routeTyping X) (concExtra X) ws) c
local notation "𝐓𝐬" => turnLetters (𝐗) ws (𝐜𝐮) plusTabTurns c 0 0
local notation "𝐇𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
/-- The nested cups of a band. -/
local notation "𝐂𝐔𝐏" Xs => bandCupE (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (plusRC X (routeTyping X) (concExtra X)) Xs

/-- The read cup of a letter has the arity `15`: the cup of the letter, of arity `7`, then the two readers. -/
theorem plusRC_arity (x : Letter) : Expr.arity (𝐫𝐜 x) = 15 := by
  let f := wordCup (𝐥𝐨) (letterCupOf (𝐥𝐨) (𝐇𝐝)) [x]
  have hf : Expr.arity f = 7 := by simp [f, wordCup, letterCupOf, Expr.arity]
  change 1 + Expr.arity f + 7 = 15
  rw [hf]

/-- The read cup of a letter has the same arity read with mirrors. -/
theorem plusRC_arity_mirrors (x : Letter) : Expr.arity ((𝐔).toMirrors (𝐫𝐜 x)) = Expr.arity (𝐫𝐜 x) :=
  mapSig_arity (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (𝐫𝐜 x)

/-! ## The cups of a band at a closed text -/

/-- **The labels of the cups of the wrap by a band at the labels of the key**, read with mirrors and with the readers
of the wrapped disc at `Q` replaced, have the values of the labels of the cups of the band. -/
theorem plusBandCupVals_init (Xs : List Letter) {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature [] vd)
    (Q : ℕ → Bool) (μ : Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed)) :
    BandCupVals (𝐑𝐂) (𝐫𝐜) Xs ((𝐔).toMirrors (dropReads Q ed))
      (plusBandLab Xs (dropReads Q ed) ((𝐔).labelsToMirrors _ (bandDropLab (𝐫𝐜) Xs ed Q μ))) μ.2.1.2.2 :=
  bandCupVals_labelsMap (R := 𝐓𝐃) _ _ _ (𝐫𝐜) Xs (dropReads Q ed) (bandDropLab (𝐫𝐜) Xs ed Q μ)

/-- The step of `bandCupVals_next` for the read cups of the letters. -/
theorem plusBandCupVals_next (ρ : Equiv.Perm 𝐕) (x x' : Letter) (Xs : List Letter) {w : List (Fin (𝐔).letters)}
    (Y : Expr (𝐔).withMirrors.signature [] w)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (bandX (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (𝐑𝐂) (x :: x' :: Xs) Y))
    (ν : Expr.Labels 𝐏 (𝐫𝐝) (𝐂𝐔𝐏 (x :: x' :: Xs))) (h : BandCupVals (𝐑𝐂) (𝐫𝐜) (x :: x' :: Xs) Y μ ν) :
    BandCupVals (𝐑𝐂) (𝐫𝐜) (x' :: Xs) Y
      (bandNext (laws := plusTD_laws X (routeTyping X) (concExtra X))
        (mat := routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜)
        (A := plusTwist X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (plusAct X (routeTyping X) (concExtra X))
        (𝐑𝐂) ρ x x' Xs Y μ) ν.2.2.2.2.2.1 :=
  bandCupVals_next (fun x => plusRC_arity_mirrors X x) ρ x x' Xs Y μ ν h

variable {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}

/-- **The nested cups of a wrap by a band stand at a position of the closed text**: at the position `p` at the
coordinate `O` and the right lift `r`, with the labels `ν`, in the expansion, and as the cups of the leaves of the
band, with first leaf `B`, in the compressed expression. -/
def PlusBandCupsAt (r₀ : Record) (t : ClosedTextOn X ws c) (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
    (Xs : List Letter) (ν : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (𝐂𝐔𝐏 Xs)) (p : List Step) (O B : ℕ) (r : Equiv.Perm 𝐕) :
    Prop :=
  (∃ W, DiscAt (𝐓𝐋𝐔).σ (𝐂𝐔𝐏 Xs) ν 1 t.E (plusRootLab ws t.hE hidt) p W O r) ∧
    compressedSub c p = some ((concreteCat X).cupPorts r₀.program
      (Section14Composite.leafPorts (concreteCat X) r₀.program Xs)) ∧ compressedBase c p 0 = B

/-- **The read cup of a letter stands at a position of the closed text**: at the position `p` at the coordinate `O`
and the right lift `r`, with the labels `ν`, in the expansion, and as the cup of the leaf of the letter, with first
leaf `B`, in the compressed expression. -/
def PlusBandLetterAt (r₀ : Record) (t : ClosedTextOn X ws c) (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
    (x : Letter) (ν : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (𝐫𝐜 x)) (p : List Step) (O B : ℕ) (r : Equiv.Perm 𝐕) : Prop :=
  (∃ W, DiscAt (𝐓𝐋𝐔).σ (𝐫𝐜 x) ν 1 t.E (plusRootLab ws t.hE hidt) p W O r) ∧
    compressedSub c p = some (.cup ((concreteCat X).leafAddr r₀.program x, false)) ∧ compressedBase c p 0 = B

set_option maxHeartbeats 4000000 in
/-- **The nested cups of the wrap by a band of a key stand past the empty identity**: at the position of the key
followed by `compL, tens_r`, at the coordinate of the key plus `3`, at its right lift, with first leaf the first leaf
of the key plus `1`. -/
theorem plusBandCupsAt_key {r₀ : Record} (t : ClosedTextOn X ws c) (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
    {k : PlusDiscKey X} {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {Xs : List Letter} (hk : k.1 = .wrap [] Xs (.ident Xs) da)
    (hp : compressedSub c k.2.1 = some (plusKeyFlat X r₀ k))
    {vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature [] vd}
    {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed)}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r : Equiv.Perm 𝐕}
    (hdisc : DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 t.E
      (plusRootLab ws t.hE hidt) k.2.1 W o r) :
    PlusBandCupsAt X r₀ t hidt Xs (fun z => (lab z).2.1.2.2) (k.2.1 ++ [Step.compL, Step.tens_r]) (o + 3)
      (compressedBase c k.2.1 0 + 1) r := by
  refine ⟨⟨[] ++ W, ?_⟩, ?_, ?_⟩
  · have h := (DiscAt.compL (DiscAt.tensR (DiscAt.here r))).trans hdisc
    have he : 0 + (1 + Expr.arity (Expr.id (S := (𝐔).signature) [])) + 1 + o = o + 3 := by
      simp only [Expr.arity]; omega
    rw [← he]
    exact h
  · rw [compressedSub_append_of _ hp]
    unfold plusKeyFlat
    rw [hk]
    show compressedSub (.comp (.tensor _ ((concreteCat X).cupPorts r₀.program
      (Section14Composite.leafPorts (concreteCat X) r₀.program Xs))) _) [Step.compL, Step.tens_r] = _
    simp only [compressedSub]
  · rw [compressedBase_append_at _ hp]
    unfold plusKeyFlat
    rw [hk]
    show compressedBase (.comp (.tensor ((concreteCat X).idPorts r₀.program
      (Section14Composite.leafPorts (concreteCat X) r₀.program [])) _) _) [Step.compL, Step.tens_r] _ = _
    simp [compressedBase, Section14Composite.leafPorts, PlusCatalogue.idPorts, leafCount]

set_option maxHeartbeats 4000000 in
/-- **The cups of the rest of a band stand inside the cups of the band**: at the position followed by
`compR, tens_r, tens_l`, at the coordinate plus `19`, at the right lift moved by the dual of the outer letter, with
first leaf two further. -/
theorem plusBandCupsAt_next {r₀ : Record} {t : ClosedTextOn X ws c} {hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)}
    {x x' : Letter} {Xs : List Letter} {ν : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (𝐂𝐔𝐏 (x :: x' :: Xs))} {p : List Step}
    {O B : ℕ} {r : Equiv.Perm 𝐕} (h : PlusBandCupsAt X r₀ t hidt (x :: x' :: Xs) ν p O B r) :
    PlusBandCupsAt X r₀ t hidt (x' :: Xs) (fun z => (ν z).2.2.2.2.2.1) (p ++ [Step.compR, Step.tens_r, Step.tens_l])
      (O + 19) (B + 2) (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] r) := by
  obtain ⟨⟨W, hD⟩, hc, hB⟩ := h
  refine ⟨⟨([] ++ [𝐥𝐨 (dualLetter x)]) ++ W, ?_⟩, ?_, ?_⟩
  · have hq : DiscAt (𝐓𝐋𝐔).σ (𝐂𝐔𝐏 (x' :: Xs)) (fun z => (ν z).2.2.2.2.2.1) r (𝐂𝐔𝐏 (x :: x' :: Xs)) ν
        [Step.compR, Step.tens_r, Step.tens_l] ([] ++ [𝐥𝐨 (dualLetter x)])
        (0 + 1 + (1 + Expr.arity (Expr.id (S := (𝐔).signature) [𝐥𝐨 x])) + (1 + Expr.arity (𝐫𝐜 x)))
        (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] r) :=
      DiscAt.compR (DiscAt.tensR (DiscAt.tensL (DiscAt.here _)))
    have h := hq.trans hD
    have he : 0 + 1 + (1 + Expr.arity (Expr.id (S := (𝐔).signature) [𝐥𝐨 x])) + (1 + Expr.arity (𝐫𝐜 x)) + O =
        O + 19 := by
      rw [plusRC_arity]; simp only [Expr.arity]; omega
    rw [← he]
    exact h
  · rw [compressedSub_append_of _ hc]
    simp only [Section14Composite.leafPorts, List.map_cons, PlusCatalogue.cupPorts, compressedSub]
    exact compressedSub_nil' _
  · rw [compressedBase_append_at _ hc, hB]
    simp only [Section14Composite.leafPorts, List.map_cons, PlusCatalogue.cupPorts, compressedBase, leafCount]
    exact compressedBase_nil' _ _

/-- **The read cup of the outer letter stands first in the nested cups of a band**: at the position followed by
`compL`, at the coordinate plus `1`, at the same right lift and first leaf. -/
theorem plusBandLetterAt_cons {r₀ : Record} {t : ClosedTextOn X ws c} {hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)}
    {x x' : Letter} {Xs : List Letter} {ν : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (𝐂𝐔𝐏 (x :: x' :: Xs))} {p : List Step}
    {O B : ℕ} {r : Equiv.Perm 𝐕} (h : PlusBandCupsAt X r₀ t hidt (x :: x' :: Xs) ν p O B r) :
    PlusBandLetterAt X r₀ t hidt x (fun z => (ν z).2.1) (p ++ [Step.compL]) (O + 1) B r := by
  obtain ⟨⟨W, hD⟩, hc, hB⟩ := h
  refine ⟨⟨[] ++ W, ?_⟩, ?_, ?_⟩
  · have h := (DiscAt.compL (DiscAt.here r)).trans hD
    rw [Nat.zero_add, Nat.add_comm] at h
    exact h
  · rw [compressedSub_append_of _ hc]
    simp only [Section14Composite.leafPorts, List.map_cons, PlusCatalogue.cupPorts, compressedSub]
    rfl
  · rw [compressedBase_append_at _ hc, hB]
    simp only [Section14Composite.leafPorts, List.map_cons, PlusCatalogue.cupPorts, compressedBase]

/-- **The nested cups of a band of one letter are its read cup.** -/
theorem plusBandLetterAt_one {r₀ : Record} {t : ClosedTextOn X ws c} {hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)}
    {x : Letter} {ν : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (𝐂𝐔𝐏 [x])} {p : List Step} {O B : ℕ} {r : Equiv.Perm 𝐕}
    (h : PlusBandCupsAt X r₀ t hidt [x] ν p O B r) : PlusBandLetterAt X r₀ t hidt x ν p O B r :=
  h

/-! ## The readers of the read cup of a letter -/

set_option maxHeartbeats 4000000 in
/-- **The labels of the two readers of the read cup of a letter** are the numbers prescribed at its coordinate plus
`10` and `13`. -/
theorem plusBandLetter_vals {r₀ : Record} {t : ClosedTextOn X ws c} {hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)}
    {x : Letter} {ν : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (𝐫𝐜 x)} {p : List Step} {O B : ℕ} {r : Equiv.Perm 𝐕}
    (h : PlusBandLetterAt X r₀ t hidt x ν p O B r) (z : t.Tuple) :
    valsAt (𝐫𝐜 x) (ν z) 10 = (plusPresNum ws t.hE hidt z (O + 10) (𝐥𝐨 x)).val ∧
      valsAt (𝐫𝐜 x) (ν z) 13 = (plusPresNum ws t.hE hidt z (O + 13) (𝐥𝐨 (dualLetter x))).val := by
  obtain ⟨⟨W, hD⟩, -⟩ := h
  have hl := hD.fillL (plusRootPres ws t.hE hidt) rfl
  rw [hl, Nat.add_comm O 10, Nat.add_comm O 13]
  let f := wordCup (𝐥𝐨) (letterCupOf (𝐥𝐨) (𝐇𝐝)) [x]
  have hf : Expr.arity f = 7 := by simp [f, wordCup, letterCupOf, Expr.arity]
  exact readCup_read_filled (σ := (𝐓𝐋𝐔).σ) (code := textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
    (hpos := plusRD_readerCount_pos X (routeTyping X) (concExtra X)) (act := plusAct X (routeTyping X) (concExtra X))
    (fun i => plusRootPres ws t.hE hidt z (i + O)) r (a := 𝐥𝐨 x) (b := 𝐥𝐨 (dualLetter x)) f hf

set_option maxHeartbeats 4000000 in
/-- **The kinds at the two readers of the read cup of a letter** (as `plusWrap1_root_kinds_at`): below the arity of the
closed expression, the readers of the typed letters of the letter and of its dual at the lifts past the dual and past
nothing. -/
theorem plusBandLetter_kinds {r₀ : Record} {t : ClosedTextOn X ws c} {hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)}
    {x : Letter} {ν : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (𝐫𝐜 x)} {p : List Step} {O B : ℕ} {r : Equiv.Perm 𝐕}
    (h : PlusBandLetterAt X r₀ t hidt x ν p O B r) :
    O + 10 < Expr.arity t.E ∧ O + 13 < Expr.arity t.E ∧
    (𝐓𝐋𝐔).kindAt 1 t.E (O + 10) =
      .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 x] (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] r)) (𝐥𝐨 x)) ∧
    (𝐓𝐋𝐔).kindAt 1 t.E (O + 13) =
      .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] r) (𝐥𝐨 (dualLetter x))) := by
  obtain ⟨⟨W, hD⟩, -⟩ := h
  let f := wordCup (𝐥𝐨) (letterCupOf (𝐥𝐨) (𝐇𝐝)) [x]
  have hf : Expr.arity f = 7 := by simp [f, wordCup, letterCupOf, Expr.arity]
  obtain ⟨hlt, h₁, h₂⟩ := readCup_kinds (𝐓𝐋𝐔) r (a := 𝐥𝐨 x) (b := 𝐥𝐨 (dualLetter x)) f hf
  have hb := hD.arity_le
  change 13 < Expr.arity (𝐫𝐜 x) at hlt
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [Nat.add_comm O 10, DiscAt.kindAt (𝐓𝐋𝐔) hD 10 (by omega)]
    exact h₁
  · rw [Nat.add_comm O 13, DiscAt.kindAt (𝐓𝐋𝐔) hD 13 hlt]
    exact h₂

set_option maxHeartbeats 4000000 in
/-- **The two readers of the read cup of a letter are consecutive turns carried by its leaf** (as
`plusWrap1_cup_positions_on`): at the coordinates `O + 10` and `O + 13` of the closed expression, consecutive in the
list of the turn coordinates, both carried by the first leaf `B` of the cup. -/
theorem plusBandLetter_cup_positions {r₀ : Record} {t : ClosedTextOn X ws c}
    {hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)} (hws : ws = (concreteCat X).plusProgram r₀.program)
    {x : Letter} (hx : x ∈ (concreteCat X).letters) {ν : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (𝐫𝐜 x)} {p : List Step}
    {O B : ℕ} {r : Equiv.Perm 𝐕} (h : PlusBandLetterAt X r₀ t hidt x ν p O B r) :
    ∃ m : ℕ, (𝐰𝐜)[m]? = some (O + 10) ∧ (𝐰𝐜)[m+1]? = some (O + 13) ∧
      ((B, 0), m) ∈ (𝐓𝐬) ∧ ((B, 0), m+1) ∈ (𝐓𝐬) := by
  obtain ⟨⟨W, hD⟩, hc, hB⟩ := h
  have ho : offAt t.E p = O := by
    simpa only [List.append_nil, offAt_nil, Nat.add_zero] using (hD.offAt_append []).1
  have hw : portWordAt ws ((concreteCat X).leafAddr r₀.program x, false) = [x] := by
    rw [hws]
    simp [portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) r₀.program x hx]
  have H := compressedSub_cup_single (X := 𝐗) (𝐇𝐝) plusTabTurns hw hc t.hE
  rw [ho, hB] at H
  exact ⟨_, H⟩

/-! ## The read cups in the gates of the letters -/

set_option maxHeartbeats 4000000 in
/-- **The labels of the two readers of the gate of the outer letter of a band** (`bandFull`; the readers at `13` and
`16` of the gate), at labels whose cups have the values of the labels of the cups standing at the coordinate `O`, are
the numbers prescribed at `O + 1 + 10` and `O + 1 + 13`. -/
theorem plusBand_vals_of_gate_full {r₀ : Record} {t : ClosedTextOn X ws c}
    {hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)} (ρ : Equiv.Perm 𝐕) {x x' : Letter} {Xs : List Letter}
    {w : List (Fin (𝐔).letters)} (Y : Expr (𝐔).withMirrors.signature [] w)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (bandX (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (𝐑𝐂) (x :: x' :: Xs) Y))
    {ν : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (𝐂𝐔𝐏 (x :: x' :: Xs))} {p : List Step} {O B : ℕ} {r : Equiv.Perm 𝐕}
    (hcups : PlusBandCupsAt X r₀ t hidt (x :: x' :: Xs) ν p O B r) (z : t.Tuple)
    (hv : BandCupVals (𝐑𝐂) (𝐫𝐜) (x :: x' :: Xs) Y μ (ν z)) :
    valsAt (Expr.comp (plusWrap1G₁ X (routeTyping X) (concExtra X) x) (plusWrap1G₂ X (routeTyping X) (concExtra X) x))
        (bandFull (laws := plusTD_laws X (routeTyping X) (concExtra X))
          (mat := routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜)
          (A := plusTwist X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (plusAct X (routeTyping X) (concExtra X))
          (𝐑𝐂) ρ x x' Xs Y μ).2.1 13 = (plusPresNum ws t.hE hidt z (O + 1 + 10) (𝐥𝐨 x)).val ∧
      valsAt (Expr.comp (plusWrap1G₁ X (routeTyping X) (concExtra X) x)
          (plusWrap1G₂ X (routeTyping X) (concExtra X) x))
        (bandFull (laws := plusTD_laws X (routeTyping X) (concExtra X))
          (mat := routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜)
          (A := plusTwist X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (plusAct X (routeTyping X) (concExtra X))
          (𝐑𝐂) ρ x x' Xs Y μ).2.1 16 = (plusPresNum ws t.hE hidt z (O + 1 + 13) (𝐥𝐨 (dualLetter x))).val := by
  obtain ⟨h10, h13⟩ := plusBandLetter_vals X (plusBandLetterAt_cons X hcups) z
  have harity := fun y => plusRC_arity_mirrors X y
  refine ⟨(bandGate_vals_full harity ρ x x' Xs Y μ (ν z) hv 10 (lt_of_lt_of_eq (by decide) (plusRC_arity X x).symm)).trans h10,
    (bandGate_vals_full harity ρ x x' Xs Y μ (ν z) hv 13 (lt_of_lt_of_eq (by decide) (plusRC_arity X x).symm)).trans h13⟩

set_option maxHeartbeats 4000000 in
/-- **The labels of the two readers of the gate of the last letter of a band** (`bandGate1`; the readers at `13` and
`16` of the gate), at labels whose cup has the values of the labels of the cup standing at the coordinate `O`, are the
numbers prescribed at `O + 10` and `O + 13`. -/
theorem plusBand_vals_of_gate_one {r₀ : Record} {t : ClosedTextOn X ws c}
    {hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)} (ρ : Equiv.Perm 𝐕) {x : Letter}
    {w : List (Fin (𝐔).letters)} (Y : Expr (𝐔).withMirrors.signature [] w)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (bandX (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (𝐑𝐂) [x] Y))
    {ν : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (𝐂𝐔𝐏 [x])} {p : List Step} {O B : ℕ} {r : Equiv.Perm 𝐕}
    (hcups : PlusBandCupsAt X r₀ t hidt [x] ν p O B r) (z : t.Tuple)
    (hv : BandCupVals (𝐑𝐂) (𝐫𝐜) [x] Y μ (ν z)) :
    valsAt (Expr.comp (plusWrap1G₁ X (routeTyping X) (concExtra X) x) (plusWrap1G₂ X (routeTyping X) (concExtra X) x))
        (bandGate1 (𝐓𝐋𝐔) (plusAct X (routeTyping X) (concExtra X)) (𝐑𝐂) ρ x Y μ) 13 =
        (plusPresNum ws t.hE hidt z (O + 10) (𝐥𝐨 x)).val ∧
      valsAt (Expr.comp (plusWrap1G₁ X (routeTyping X) (concExtra X) x)
          (plusWrap1G₂ X (routeTyping X) (concExtra X) x))
        (bandGate1 (𝐓𝐋𝐔) (plusAct X (routeTyping X) (concExtra X)) (𝐑𝐂) ρ x Y μ) 16 =
        (plusPresNum ws t.hE hidt z (O + 13) (𝐥𝐨 (dualLetter x))).val := by
  obtain ⟨h10, h13⟩ := plusBandLetter_vals X (plusBandLetterAt_one X hcups) z
  have ha : Expr.arity ((𝐔).toMirrors (𝐫𝐜 x)) = 15 := (plusRC_arity_mirrors X x).trans (plusRC_arity X x)
  refine ⟨(bandGate_vals_one ρ x Y μ (ν z) hv 10 (lt_of_lt_of_eq (by decide) ha.symm)).trans h10,
    (bandGate_vals_one ρ x Y μ (ν z) hv 13 (lt_of_lt_of_eq (by decide) ha.symm)).trans h13⟩


/-! ## The read cup of each letter of a band -/

set_option maxHeartbeats 4000000 in
/-- **The read cup of the letter numbered `i` of a band stands in the closed text**, with first leaf the first leaf of
the nested cups plus `2 i`, at labels whose values are those of the read cup of the letter in the nested cups. -/
theorem plusBandCupsAt_letter {r₀ : Record} {t : ClosedTextOn X ws c}
    {hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)} :
    ∀ (Xs : List Letter) (ν : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (𝐂𝐔𝐏 Xs)) (p : List Step) (O B : ℕ) (r : Equiv.Perm 𝐕),
      PlusBandCupsAt X r₀ t hidt Xs ν p O B r → ∀ (i : ℕ) (x : Letter), Xs[i]? = some x →
      ∃ (νx : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (𝐫𝐜 x)) (p' : List Step) (O' : ℕ) (r' : Equiv.Perm 𝐕),
        PlusBandLetterAt X r₀ t hidt x νx p' O' (B + 2 * i) r' ∧
        ∀ z, bandCupLetterVals (𝐫𝐜) Xs (ν z) i = labelVals (𝐫𝐜 x) (νx z)
  | [], _, _, _, _, _, _, i, x, hx => by simp at hx
  | [y], ν, p, O, B, r, h, 0, x, hx => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact ⟨ν, p, O, r, plusBandLetterAt_one X h, fun _ => rfl⟩
  | [_], _, _, _, _, _, _, i + 1, x, hx => by simp at hx
  | y :: y' :: Xs, ν, p, O, B, r, h, 0, x, hx => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact ⟨fun z => (ν z).2.1, p ++ [Step.compL], O + 1, r, plusBandLetterAt_cons X h, fun _ => rfl⟩
  | y :: y' :: Xs, ν, p, O, B, r, h, i + 1, x, hx => by
      obtain ⟨νx, p', O', r', hl, hv⟩ := plusBandCupsAt_letter (y' :: Xs) _ _ _ _ _ (plusBandCupsAt_next X h) i x hx
      have e : B + 2 + 2 * i = B + 2 * (i + 1) := by omega
      rw [e] at hl
      exact ⟨νx, p', O', r', hl, hv⟩

set_option maxHeartbeats 8000000 in
/-- **The readers of the read cup of the letter numbered `i` of the band of a key** (Lemma 14.51 along a band, proof
of Lemma 14.36): at a key whose disc is a wrap by a band `Xs` of listed letters, whose expansion `plusBandX Xs ed`
stands with labels `lab` at its position, there are reader coordinates `i₁ = O + 10` and `i₂ = O + 13` of the read
cup of the letter `x = Xs[i]` such that

* the values of the read cup of the letter at the labels of the band read with mirrors, with the readers of the wrapped
  disc at `Q` replaced, at `10` and `13` (`bandCupLetterVals`) are the numbers prescribed at `i₁` and `i₂`;
* the kinds at `i₁` and `i₂` of the closed expression are readers of the typed letters of `x` and of its dual;
* `i₁` and `i₂` are consecutive turn coordinates, carried by the leaf `compressedBase c k.2.1 0 + 1 + 2 i`. -/
theorem plusBand_letter_facts {r₀ : Record} (t : ClosedTextOn X ws c) (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
    (hws : ws = (concreteCat X).plusProgram r₀.program) {k : PlusDiscKey X}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {Xs : List Letter} (hk : k.1 = .wrap [] Xs (.ident Xs) da) (hXs : ∀ a ∈ Xs, a ∈ (concreteCat X).letters)
    (hp : compressedSub c k.2.1 = some (plusKeyFlat X r₀ k))
    {vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature [] vd}
    {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed)}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r : Equiv.Perm 𝐕}
    (hdisc : DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 t.E
      (plusRootLab ws t.hE hidt) k.2.1 W o r)
    (Q : ℕ → Bool) (z : t.Tuple) {i : ℕ} {x : Letter} (hx : Xs[i]? = some x) :
    ∃ O : ℕ,
      (bandCupLetterVals (plusBandRC X (routeTyping X) (concExtra X)) Xs
          (plusBandLab Xs (dropReads Q ed) ((𝐔).labelsToMirrors _ (bandDropLab (𝐫𝐜) Xs ed Q (lab z)))).2.1.2.2
          i).getD 10 0 = (plusPresNum ws t.hE hidt z (O + 10) (𝐥𝐨 x)).val ∧
      (bandCupLetterVals (plusBandRC X (routeTyping X) (concExtra X)) Xs
          (plusBandLab Xs (dropReads Q ed) ((𝐔).labelsToMirrors _ (bandDropLab (𝐫𝐜) Xs ed Q (lab z)))).2.1.2.2
          i).getD 13 0 = (plusPresNum ws t.hE hidt z (O + 13) (𝐥𝐨 (dualLetter x))).val ∧
      (∃ l₁, (𝐓𝐋𝐔).kindAt 1 t.E (O + 10) = .reader ((𝐓𝐋𝐔).lo l₁ (𝐥𝐨 x))) ∧
      (∃ l₂, (𝐓𝐋𝐔).kindAt 1 t.E (O + 13) = .reader ((𝐓𝐋𝐔).lo l₂ (𝐥𝐨 (dualLetter x)))) ∧
      ∃ m : ℕ, (𝐰𝐜)[m]? = some (O + 10) ∧ (𝐰𝐜)[m+1]? = some (O + 13) ∧
        ((compressedBase c k.2.1 0 + 1 + 2 * i, 0), m) ∈ (𝐓𝐬) ∧
        ((compressedBase c k.2.1 0 + 1 + 2 * i, 0), m+1) ∈ (𝐓𝐬) := by
  obtain ⟨νx, p', O', r', hl, hv⟩ :=
    plusBandCupsAt_letter X Xs _ _ _ _ _ (plusBandCupsAt_key X t hidt hk hp hdisc) i x hx
  have hxm : x ∈ (concreteCat X).letters := hXs x (List.mem_of_getElem? hx)
  have hinit := plusBandCupVals_init X Xs ed Q (lab z)
  have heq := bandCupLetterVals_eq (fun y => plusRC_arity_mirrors X y) Xs _ _ hinit i
  obtain ⟨h10, h13⟩ := plusBandLetter_vals X hl z
  obtain ⟨-, -, hk₁, hk₂⟩ := plusBandLetter_kinds X hl
  refine ⟨O', ?_, ?_, ⟨_, hk₁⟩, ⟨_, hk₂⟩, plusBandLetter_cup_positions X hws hxm hl⟩
  · erw [heq, hv z]
    exact h10
  · erw [heq, hv z]
    exact h13

end SymPlGH.Paper.Section14Record
