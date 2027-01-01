module

public import SymPlGH.Paper.Section14PermittedSupports
public import SymPlGH.Even.Direct.Route.RouteLines
public import SymPlGH.Even.Direct.Route.RouteSortsRead

/-!
# The graphs of the permitted lists are supports, with a label wire as probe (Section 14.10)

Lemma 14.53, part (b), probes the graph of the
permitted lists of a leaf with one wire of the family of label wires, led round the leaf. In the library the test of
the graph (`LoopCaps.agTestE`) probes with a letter `a` read below the coupon and beside it, and its converse
direction needs that every reader slot of the probe letter meets every block on the right.

A label wire of the family is a letter whose typed letter at every lift is a line of the Morita lines (the selected
piece at each of its slots is a partial Morita line between the blocks of the reference), and the lines of the
Morita lines at which the evaluation is read are total: at every slot of a line letter the selected piece meets every
block on the right. So for a label wire the hypothesis holds by construction (`totalReaders_of_lines`), and part (b)
holds in the paper's form:

* `actionGraph_iff_agTest_labelWire`: **both directions**: a list, a slot below and a slot beside the coupon are the
  codes of a labelling of the test with a nonzero record exactly when the list is permitted and the second slot is the
  image of the first, for every probe letter whose typed letters are lines, given only that the lines are total;
* `routeTD_actionGraph_preserved_labelWire`: **the preservation** at the typed datum of the route: the graph of the
  permitted lists of every coupon at every class is preserved at every sort, at Morita lines whose lines are the
  orientations of the typed names and total on the right; the probe letters are the old letters, whose typed letters
  are lines at every lift (`routeTD_lineTest_old`);
* `routeTD_actionGraph_iff_agTest_labelWire`: both directions at the route, for every old letter as probe.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PermittedSupports

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.CopyPartition
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) (Mr : LiftMirrors R T.dim S mat)
  {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  (M : MoritaLines R laws) {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **A label wire meets every block**: when the lines of the Morita lines are total on the right, every reader slot
of a probe letter whose typed letters are lines meets every block on the right, at every lift. -/
theorem totalReaders_of_lines (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c) {a : Fin n}
    (hline : ∀ l, M.isLine (T.lo l a)) :
    ∀ (l : H) (j : Fin (readers a)) (b : Fin M.blocks),
      ∃ b', 0 < M.mult (T.lo l a) (Fin.cast (hreaders l a).symm j) b' b :=
  fun l _ b => hcol _ (hline l) _ b

/-- **(b) with a label wire as probe** (Section 14.10, Lemma 14.53): for a probe letter `a` whose typed
letter at every lift is a line, the lines being total on the right, a list `g` and reader slots `i` (below the
coupon) and `j` (beside it) are the codes of a labelling of the test of the graph with a nonzero record exactly when
`g` is permitted and `j` is the image of `i` under `g`, read at the lift of the probe. -/
theorem actionGraph_iff_agTest_labelWire (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (hdim : ∀ a, 0 < T.dim a)
    (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c) (a : Fin n) (hline : ∀ l, M.isLine (T.lo l a))
    (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k) (X : List (Fin n))
    (hP : Mr.Good (K.agState a k w hw X)) (β : T.ExtClass M) (W : List (Fin n))
    (hW : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root T M) =
      LiftedLetters.ExtClass.word (S.input k) β)
    (g : R.Perms) (i j : Fin (readers a)) :
    (∃ ℓ : Expr.Labels R.Perms readers (K.agTestE Mr a k w hw X hP W),
      Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) ℓ (K.agCoordK Mr a k w hw X hP W) = code g ∧
      (Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) ℓ (K.agCoordR₁ Mr a k w hw X hP W)).val = i.val ∧
      (Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) ℓ (K.agCoordR₂ Mr a k w hw X hP W)).val = j.val ∧
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.agTestE Mr a k w hw X hP W)
        (Expr.twInvAt T.σ act 1 (K.agTestE Mr a k w hw X hP W) (K.agTestMask Mr a k w hw X hP W) ℓ) ≠ 0) ↔
    g ∈ T.permitted M mat A readers (T.liftedReader readers hreaders) k β ∧
      j = T.moveReader hreaders g (leftLift T.σ [a] (leftLift T.σ (X ++ (S.output k ++ w)) (leftLift T.σ W 1))) a
        i :=
  actionGraph_iff_agTest K Mr M code hr hA hT hR hdim a k w hw X hP β W hW
    (totalReaders_of_lines (hreaders := hreaders) M hcol hline) g i j

end Generic

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping}

/-- **The old letters of the route are label wires**: at Morita lines whose lines are the orientations of the typed
names, the typed letter of every old letter is a line at every lift. -/
theorem routeTD_isLine_old {f : ℂ → (routeLetters X).K.K} {conj : (routeLetters X).K.K →+* (routeLetters X).K.K}
    {laws : ((routeTD X R).datum f conj).Laws} (ML : MoritaLines ((routeTD X R).datum f conj) laws)
    (hML : ML.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)))
    (s : Letter → Equiv.Perm (ClassVariant D DL DR C)) (a : Fin (2 * (routeKeyData X R).names.length))
    (ha : (untypedLetter a).1 ∈ (routeTable X R).oldLetters) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    ML.isLine ((routeLifted (routeTD X R) f conj s).lo l a) :=
  (lineTest_eq_true.mp (routeTD_lineTest_old ML hML s l a ha)).1

/-- **(b) with a label wire as probe, at the route** (Section 14.10, Lemma 14.53): at Morita lines whose lines
are the orientations of the typed names and total on the right, for every loop caps of the lifted letters of the
route and every old letter `a` as probe, the codes of the labellings of the test of the graph with a nonzero record
are exactly the permitted lists with a slot below and its image beside the coupon. -/
theorem routeTD_actionGraph_iff_agTest_labelWire {f : ℂ → (routeLetters X).K.K}
    {conj : (routeLetters X).K.K →+* (routeLetters X).K.K} {s : Letter → Equiv.Perm (ClassVariant D DL DR C)}
    {laws : ((routeTD X R).datum f conj).Laws} {S : CouponSignature (2 * (routeKeyData X R).names.length)}
    {mat : ∀ k, Matrix (WordIdx (routeLifted (routeTD X R) f conj s).dim (S.output k))
      (WordIdx (routeLifted (routeTD X R) f conj s).dim (S.input k)) (routeLetters X).K.K}
    {A : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X R).datum f conj).Reg ((routeTD X R).datum f conj).Reg (routeLetters X).K.K}
    (K : LoopCaps ((routeTD X R).datum f conj) laws (routeLifted (routeTD X R) f conj s) S mat A)
    (Mr : LiftMirrors ((routeTD X R).datum f conj) (routeLifted (routeTD X R) f conj s).dim S mat)
    {act : Equiv.Perm (ClassVariant D DL DR C) → ((routeTD X R).datum f conj).Perms →
      ((routeTD X R).datum f conj).Perms}
    {readers : Fin (2 * (routeKeyData X R).names.length) → ℕ}
    {hreaders : ∀ l a, ((routeTD X R).datum f conj).readerCount ((routeLifted (routeTD X R) f conj s).lo l a) =
      readers a}
    (ML : MoritaLines ((routeTD X R).datum f conj) laws)
    (hML : ML.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)))
    (hcol : ∀ x, ML.isLine x → ∀ i c, ∃ b, 0 < ML.mult x i b c)
    {d : ℕ} (code : ((routeTD X R).datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
    (hA : TwistLaws ((routeTD X R).datum f conj) A act)
    (hT : TwistsLetters A (routeLifted (routeTD X R) f conj s) laws)
    (hR : TwistsReaders A (routeLifted (routeTD X R) f conj s) readers hreaders)
    (hdim : ∀ a, 0 < (routeLifted (routeTD X R) f conj s).dim a)
    (a : Fin (2 * (routeKeyData X R).names.length)) (ha : (untypedLetter a).1 ∈ (routeTable X R).oldLetters)
    (k : Fin S.coupons) (w : List (Fin (2 * (routeKeyData X R).names.length))) (hw : dualRev K.dual w = S.input k)
    (Xw : List (Fin (2 * (routeKeyData X R).names.length))) (hP : Mr.Good (K.agState a k w hw Xw))
    (β : (routeLifted (routeTD X R) f conj s).ExtClass ML) (W : List (Fin (2 * (routeKeyData X R).names.length)))
    (hW : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root (routeLifted (routeTD X R) f conj s) ML) =
      LiftedLetters.ExtClass.word (S.input k) β)
    (g : ((routeTD X R).datum f conj).Perms) (i j : Fin (readers a)) :
    (∃ ℓ : Expr.Labels ((routeTD X R).datum f conj).Perms readers (K.agTestE Mr a k w hw Xw hP W),
      Expr.codeTuple code hr (K.agTestE Mr a k w hw Xw hP W) ℓ (K.agCoordK Mr a k w hw Xw hP W) = code g ∧
      (Expr.codeTuple code hr (K.agTestE Mr a k w hw Xw hP W) ℓ (K.agCoordR₁ Mr a k w hw Xw hP W)).val = i.val ∧
      (Expr.codeTuple code hr (K.agTestE Mr a k w hw Xw hP W) ℓ (K.agCoordR₂ Mr a k w hw Xw hP W)).val = j.val ∧
      twRecord ((routeTD X R).datum f conj) laws (routeLifted (routeTD X R) f conj s) mat A readers
        ((routeLifted (routeTD X R) f conj s).liftedReader readers hreaders) (K.agTestE Mr a k w hw Xw hP W)
        (Expr.twInvAt (routeLifted (routeTD X R) f conj s).σ act 1 (K.agTestE Mr a k w hw Xw hP W)
          (K.agTestMask Mr a k w hw Xw hP W) ℓ) ≠ 0) ↔
    g ∈ (routeLifted (routeTD X R) f conj s).permitted ML mat A readers
        ((routeLifted (routeTD X R) f conj s).liftedReader readers hreaders) k β ∧
      j = (routeLifted (routeTD X R) f conj s).moveReader hreaders g
        (leftLift (routeLifted (routeTD X R) f conj s).σ [a]
          (leftLift (routeLifted (routeTD X R) f conj s).σ (Xw ++ (S.output k ++ w))
            (leftLift (routeLifted (routeTD X R) f conj s).σ W 1))) a i :=
  actionGraph_iff_agTest_labelWire K Mr ML code hr hA hT hR hdim hcol a (routeTD_isLine_old ML hML s a ha)
    k w hw Xw hP β W hW g i j

/-- **The graphs of the permitted lists of the route are preserved, with label wires as probes** (Section 14.10, the
conclusion of (b)): at Morita lines whose lines are the orientations of the typed names and total on the right, every
operation preserving the supports of the members of the family of the labelled frame preserves the action graph of
the permitted lists of every coupon at every class, at every sort. -/
theorem routeTD_actionGraph_preserved_labelWire (f : ℂ → (routeLetters X).K.K)
    (conj : (routeLetters X).K.K →+* (routeLetters X).K.K) (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (laws : ((routeTD X R).datum f conj).Laws)
    (A : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X R).datum f conj).Reg ((routeTD X R).datum f conj).Reg (routeLetters X).K.K)
    (readers : Fin (2 * (routeKeyData X R).names.length) → ℕ)
    (hreaders : ∀ l a, ((routeTD X R).datum f conj).readerCount ((routeLifted (routeTD X R) f conj s).lo l a) =
      readers a)
    (ML : MoritaLines ((routeTD X R).datum f conj) laws)
    (hML : ML.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)))
    (hcol : ∀ x, ML.isLine x → ∀ i c, ∃ b, 0 < ML.mult x i b c)
    (laws₀ : ((routeDatumAt X R).datum f conj).Laws) {q d : ℕ}
    (hq : ((routeTD X R).datum f conj).slotWidth ≤ q)
    {act : Equiv.Perm (ClassVariant D DL DR C) → ((routeTD X R).datum f conj).Perms →
      ((routeTD X R).datum f conj).Perms}
    (hA : TwistLaws ((routeTD X R).datum f conj) A act)
    (hT : TwistsLetters A (routeLifted (routeTD X R) f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hA1 : A 1 = 1) (hf₀ : ∀ z ∈ (routeDatumAt X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (H : TypedCouponsOf (routeTD X R) s (routeDatumAt X R)) (code : ((routeTD X R).datum f conj).Perms ↪ Fin d)
    (hrd : ∀ b, ((routeTD X R).datum f conj).readerCount b ≤ d)
    (hdim : ∀ a, 0 < (routeLifted (routeTD X R) f conj s).dim a)
    {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ x, Fin (((routeTD X R).datum f conj).slots x))}
    (hτ : SlotTwist (routeLifted (routeTD X R) f conj s) A act readers hreaders τ)
    {op : Fin q → Fin q → Fin q → Fin q}
    (hop : ∀ m (F : (Fin m → Fin q) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots ((routeTD X R).datum f conj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (k : Fin (routeSignature (routeDatumAt X R) f conj).coupons)
    (β : (routeLifted (routeTD X R) f conj s).ExtClass ML) (x : ((routeTD X R).datum f conj).sorts) :
    PreservesRelation op (ActionGraphRel ((routeTD X R).datum f conj) hq τ
      ((routeLifted (routeTD X R) f conj s).permitted ML (routeMat (routeDatumAt X R) f conj) A readers
        ((routeLifted (routeTD X R) f conj s).liftedReader readers hreaders) k β)
      (nodeTwist (routeLifted (routeTD X R) f conj s).σ ((routeSignature (routeDatumAt X R) f conj).input k)
        ((routeSignature (routeDatumAt X R) f conj).output k) β.lift) x) :=
  routeTD_actionGraph_preserved X R f conj s laws A readers hreaders ML laws₀ hq hA hT mate hA1 hf₀ hf H code hrd hdim
    hτ hop (fun l a ha _ c => routeTD_total_old ML hML hcol s l a ha _ c) k β x

end Route

end SymPlGH.Paper.PermittedSupports
