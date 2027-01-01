module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkRoute
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkDomain
public import SymPlGH.Even.Direct.TupleCodesP

/-!
# The walk of a text of the route with its facts, at the compressed program

See Lemmas 14.34, 14.36 and 14.37, read in the labelled frame of
Lemmas 13.25, 13.27, 14.36 and 14.37.

The walk of the supports at the text of the route (`RouteWalkAt`) on the compressed decorated program `P` and the
compressed expression `c` (`routeWalkAt`): the word program of `P`, the permutations of the port words, the layout of
the text with the twists and the permitted lists of its occurrences, its domain, the codes of its points
(`textDomain_decodes`), and at a point `z` the objects of the entry at the tuple of codes `Y z` of `z`: the selection
algebra `rwAL (Y z)`, the oracle values read through their selected words, the condition of the walk at the typed datum
(`TDWalkC'`). Its facts are read off the facts of the walk at the leaves at the tuples of codes of the domain of the
entry (`RouteWalkLeafFacts`), the turns of the oracle at the values of the group words (`turnsAtValuesK_route`), the
consistent completion of a tuple of codes of the domain (`exists_consistent_agrees`), the cover of the coordinates and
the facts of the layout.

* `forall₂_kinds_of_turnValuesAtK`: a turn tuple at the values of the group words, at the kinds of its coordinates, has
  every turn a slot of the untyped letter of the reader of its coordinate;
* `routeWalkAt`: the walk at the text with its facts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The kinds of the turns -/

section Kinds

variable {L : ExactFieldPresentation} {R RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R.letters H)
  {readers : Fin R.letters → ℕ} (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) {d : ℕ}

include hreaders in
/-- **The turns of a turn tuple at the kinds of its coordinates are slots of the untyped letters of their readers**:
the kind at the lifts of a coordinate is the reader of the typed letter of its letter at the lift of the coordinate. -/
theorem forall₂_kinds_of_turnValuesAtK {refOK : ℕ → Prop} (e : OExpr R.signature [] []) {wc ps : List ℕ}
    {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} {y t : List (Fin d)}
    (h : TurnValuesAtK refOK (fun j => (T.liftKinds 1 e).getD j .unit) wc ps sv V lit y t) :
    List.Forall₂ (fun p u => ∃ a, (Expr.kindIdx e)[p]? = some a.succ ∧ u.val < readers a) wc t := by
  refine List.forall₂_iff_get.mpr ⟨h.1.symm, fun m hm hm' => ?_⟩
  obtain ⟨u, x, i, hu, hk, hui, -, -⟩ := h.2 m hm
  simp only [List.get_eq_getElem]
  have hut : t[m] = u := Option.some.inj ((List.getElem?_eq_getElem hm').symm.trans hu)
  rw [hut]
  have hk2 : (T.liftKinds 1 e).getD wc[m] .unit = .reader x := hk
  have hzip := T.liftKinds_eq_zipWith 1 e
  have hlenK : (T.liftKinds 1 e).length = (Expr.kindIdx e).length := by
    rw [T.length_liftKinds, Expr.length_kindIdx]
  have hp : wc[m] < (T.liftKinds 1 e).length := by
    by_contra hn
    rw [List.getD_eq_default _ _ (by omega)] at hk2
    exact absurd hk2 (by simp)
  have hk' : (T.liftKinds 1 e)[wc[m]] = .reader x := by
    rw [← List.getD_eq_getElem _ LabShape.unit hp]
    exact hk2
  have hpK : wc[m] < (Expr.kindIdx e).length := hlenK ▸ hp
  have hpL : wc[m] < (T.liftLifts 1 e).length := by
    rw [T.length_liftLifts, ← Expr.length_kindIdx]
    exact hpK
  have e2 : (T.liftKinds 1 e)[wc[m]] = Fin.cases (motive := fun _ => LabShape RT.letters) .perm
      (fun a => .reader (T.lo ((T.liftLifts 1 e)[wc[m]]) a)) ((Expr.kindIdx e)[wc[m]]) := by
    simp only [hzip, List.getElem_zipWith]
  rw [e2] at hk'
  obtain ⟨κ, hκ⟩ : ∃ κ, (Expr.kindIdx e)[wc[m]] = κ := ⟨_, rfl⟩
  rw [hκ] at hk'
  cases κ using Fin.cases with
  | zero => exact absurd hk' (by simp)
  | succ a =>
      have hx : x = T.lo ((T.liftLifts 1 e)[wc[m]]) a := (LabShape.reader.inj hk').symm
      refine ⟨a, ?_, ?_⟩
      · rw [List.getElem?_eq_getElem hpK, hκ]
      · rw [hui, ← hreaders ((T.liftLifts 1 e)[wc[m]]) a, ← hx]
        exact i.isLt

end Kinds

/-! ## The walk at the text of the route -/

section Instance

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws)
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  {q : ℕ} (hq : (C.datum f conj).slotWidth ≤ q)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d)
  (hrL : ∀ a, readers a ≤ d) (M : MoritaLines (C.datum f conj) laws)
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  (X : CompressedExpansion (C₀.datum f conj).signature)
  (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Finset.univ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  (tl : Letter → Equiv.Perm V → Letter) (loT : Letter → Fin (C.datum f conj).letters)
  (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLiftedU C f conj s C₀).lo l a) = a)
  (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)
  (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
  (hreaders₀ : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) =
    (C₀.datum f conj).readerCount a)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (P : DecoProgram) (c : CExpr (C₀.datum f conj).signature) (mk : StartMarks)
  (Tm : List (ℕ × DecoSel (C₀.datum f conj) ℕ)) (Ws Wo : List GroupWordNode)
  (wp : CExpr (C₀.datum f conj).signature → List ℕ) (D₀ : List (Fin d) → DecoReading (C₀.datum f conj))
  {e₀ : OExpr (C₀.datum f conj).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X (eraseDecorated P) c = some (⟨[], [], e₀⟩, ps))

/-- **The sort maps of the twists of the occurrences of the text** (`SlotTwist.sort`). -/
def rwPi (g : Fin (Fintype.card ((routeLiftedU C f conj s C₀).OccVar e₀ (CExpr.selectOf X (eraseDecorated P) hE)))) :
    Equiv.Perm (C.datum f conj).sorts :=
  Classical.choose (hτ.sort (occTwist (routeLiftedU C f conj s C₀) X (eraseDecorated P)
    (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M g))

/-- The first component of the twist of the walk at an occurrence, applied to `x`, is `rwPi` at the
    first component of `x`. -/
theorem rwPi_spec
    (g : Fin (Fintype.card ((routeLiftedU C f conj s C₀).OccVar e₀ (CExpr.selectOf X (eraseDecorated P) hE))))
    (x : Σ t, Fin ((C.datum f conj).slots t)) :
    (τ (occTwist (routeLiftedU C f conj s C₀) X (eraseDecorated P)
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M g) x).1 =
        rwPi C f conj s laws C₀ A act readers hreaders M X hτ P c hE g x.1 :=
  Classical.choose_spec (hτ.sort (occTwist (routeLiftedU C f conj s C₀) X (eraseDecorated P)
    (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M g)) x

/-- **The domain of the text** (Lemma 14.36): the points whose occurrence blocks are slot blocks of
permitted lists at the twists of the occurrences and whose reader legs are slots of their sorts. -/
abbrev rwD : (Fin (∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq e₀
    (CExpr.selectOf X (eraseDecorated P) hE) j) → Fin q) → Prop :=
  (routeLiftedU C f conj s C₀).TextDomain laws hq e₀ (CExpr.selectOf X (eraseDecorated P) hE) Finset.univ τ
    (occTwist (routeLiftedU C f conj s C₀) X (eraseDecorated P)
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M)
    (rwPi C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
    (rwPi_spec C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
    (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
    (occPermitted (routeLiftedU C f conj s C₀) X (eraseDecorated P)
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M (routeMat C₀ f conj) A readers hreaders)
    (fun _ => Finset.mem_univ _) []

/-- **The codes of a point of the text**: every block of the point decoded with the kind of its variable
(`blockDecodeProgram`, as the program of the codes of a tuple reads it), the code of `1` at a block of no code. -/
def rwCz (z : Fin (∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq e₀
    (CExpr.selectOf X (eraseDecorated P) hE) j) → Fin q) : Fin ps.length → Fin d := fun j =>
  (blockDecodeProgram (kindBlockList (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) code)
    (kindWidthMax (RecordCodeLegs.ofSlots (C.datum f conj) hq laws)) (kindBits (C.datum f conj).letters)
    (code 1)).run
    (((routeLiftedU C f conj s C₀).liftKindAt 1 e₀ (CExpr.selectOf X (eraseDecorated P) hE j)).kindIndex,
      List.ofFn (blocksOf (LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq e₀
        (CExpr.selectOf X (eraseDecorated P) hE)) z j))

include hrd in
/-- **The codes of a point of the domain decode the point**: its blocks are the blocks of codes of the kinds of its
variables (`textDomain_decodes`), and a block of a code of a kind is the block of no other code of the kind. -/
theorem rwCz_decodes (z : Fin (∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq e₀
    (CExpr.selectOf X (eraseDecorated P) hE) j) → Fin q)
    (hz : rwD C f conj s laws C₀ A act readers hreaders hq M X hτ P c hE z) :
    Decodes (LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq e₀
      (CExpr.selectOf X (eraseDecorated P) hE))
      (fun j => (RecordCodeLegs.ofSlots (C.datum f conj) hq laws).kindBlocks code
        ((routeLiftedU C f conj s C₀).liftKindAt 1 e₀ (CExpr.selectOf X (eraseDecorated P) hE j)).kindIndex)
      (rwCz C f conj s laws C₀ hq code X P c hE z) z := by
  obtain ⟨cz, hcz, -⟩ := LiftedLetters.textDomain_decodes (routeLiftedU C f conj s C₀) laws hq e₀
    (CExpr.selectOf X (eraseDecorated P) hE) Finset.univ τ _ _ _ _ _ _ [] code hrd z hz
  have e : rwCz C f conj s laws C₀ hq code X P c hE z = cz := funext fun j => by
    have hc : kindBlockList (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) code
        ((routeLiftedU C f conj s C₀).liftKindAt 1 e₀ (CExpr.selectOf X (eraseDecorated P) hE j)).kindIndex (cz j) =
        some (List.ofFn (blocksOf (LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq e₀
          (CExpr.selectOf X (eraseDecorated P) hE)) z j)) := by
      have h := hcz j
      dsimp only at h
      unfold kindBlockList
      rw [h]
      rfl
    exact blockDecodeProgram_run (kindBlockList (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) code)
      (kindWidthMax (RecordCodeLegs.ofSlots (C.datum f conj) hq laws)) (kindBits (C.datum f conj).letters) (code 1)
      hc (fun c' hc' => kindBlockList_inj (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) code hc hc')
      (by
        rw [List.length_ofFn]
        exact Nat.le_succ_of_le (kindWidth_le_max (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) _))
  rw [e]
  exact hcz

/-- **A labelling with the list `1` at every node and the first slot at every reader.** -/
def rwLabelsOne {n : ℕ} {S : CouponSignature n} {G : Type} [One G] {readers' : Fin n → ℕ}
    (hpos : ∀ a, 0 < readers' a) : ∀ {u v : List (Fin n)} (e : SymPlGH.Evaluation.Odd.Record.Expr S u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels G readers' e
  | _, _, .coupon _ => (1 : G)
  | _, _, .id _ => (1 : G)
  | _, _, .read a => ((1 : G), ⟨0, hpos a⟩)
  | _, _, .comp f g => ((1 : G), rwLabelsOne hpos f, rwLabelsOne hpos g)
  | _, _, .tensor f g => ((1 : G), rwLabelsOne hpos f, rwLabelsOne hpos g)

variable
  (hlo : ∀ x l, loT (tl x l) = (routeLiftedU C f conj s C₀).lo l (X.letterOf x))
  (hdual : ∀ x l, tl (dualLetter x) ((routeLiftedU C f conj s C₀).σ (X.letterOf x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, (routeLiftedU C f conj s C₀).σ (X.letterOf (dualLetter x)) =
    ((routeLiftedU C f conj s C₀).σ (X.letterOf x))⁻¹)
  (Hout : (Y : List (Fin d)) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V →
      (rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual hmate
        Y).Sel →
      (rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual hmate
        Y).Sel)
  (Qw : CExpr (C₀.datum f conj).signature → SelWord (C.datum f conj) → Prop)
  (B : RouteWalkLeafFacts C f conj s laws C₀ A act readers hreaders code hrd hrL M X couponOutL carries island tl loT
    un hun hunlo hS hcount hreaders₀ hτ P c mk Tm Ws Wo wp D₀ hlo hdual hmate
    (fun Y => rwHO C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual
      hmate Y (Hout Y)) Qw)
  (dflt : (r : Fin (Fintype.card ((routeLiftedU C f conj s C₀).RdVar e₀ (CExpr.selectOf X (eraseDecorated P) hE)))) →
    Fin ((C.datum f conj).slots ((C.datum f conj).sortFrameSort Finset.univ
      ((C.datum f conj).sortFrameCode Finset.univ ((C.datum f conj).letterSort
        ((routeLiftedU C f conj s C₀).rdLetter e₀ (CExpr.selectOf X (eraseDecorated P) hE) r))
        (Finset.mem_univ _)))))
  (refOff : ℕ × DecoLetter → Bool)

/-- The tuple of codes of a point of the text. -/
abbrev rwY (z : Fin (∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq e₀
    (CExpr.selectOf X (eraseDecorated P) hE) j) → Fin q) : List (Fin d) :=
  List.ofFn (rwCz C f conj s laws C₀ hq code X P c hE z)

variable
  (hclosed : hop.Closed ((routeLiftedU C f conj s C₀).textLayout laws hq e₀ (CExpr.selectOf X (eraseDecorated P) hE)
    Finset.univ τ (occTwist (routeLiftedU C f conj s C₀) X (eraseDecorated P)
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M)
    (rwPi C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
    (rwPi_spec C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
    (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
    (occPermitted (routeLiftedU C f conj s C₀) X (eraseDecorated P)
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M (routeMat C₀ f conj) A readers hreaders)
    (fun _ => Finset.mem_univ _) []))
  (hD : PreservesRelation op (rwD C f conj s laws C₀ A act readers hreaders hq M X hτ P c hE))
  (hRD : ∀ z, rwD C f conj s laws C₀ A act readers hreaders hq M X hτ P c hE z →
    RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
      (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
      (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c
      (rwY C f conj s laws C₀ hq code X P c hE z))
  (hwb : ∀ g : CExpr (C₀.datum f conj).signature, IsWordNode g →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars X (eraseDecorated P) g = some (E, ps') →
      ∀ p ∈ wp g, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2)
  (hwn : ∀ g : CExpr (C₀.datum f conj).signature, IsWordNode g → (wp g).Nodup)
  (hpos : ∀ a, 0 < readers a)
  (htvY : ∀ Y, (RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
      (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
      (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y) →
    TurnValuesAtK (TurnRefOK refOff
        (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp))
      (fun j => ((routeLiftedU C f conj s C₀).liftKinds 1 e₀).getD j .unit) (wordCoords (eraseDecorated P) X wp c) ps
      (turnStartVar mk.1 (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp))
      (turnValue (Equiv.Perm V) τ Wo P
        (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp)
        (liftLeaf (routeLiftedU C f conj s C₀) code
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y))
      (turnLit (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp)) Y
      (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
          (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y))
        (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y) c 0))
  (hrailY : ∀ m (_hm : m < (wordCoords (eraseDecorated P) X wp c).length),
    turnLit (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp) m = none →
    ¬ TurnRefOK refOff (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp) m →
    ∃ (w : FreeGroup ℕ) (s₀ : Σ t, Fin ((C.datum f conj).slots t)), ∀ Y, (RouteDom readers code
      (fun k ρ => (C.datum f conj).LiftNatural laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
        ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A ρ k)
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y) →
      ∀ (t : Fin d) (x : Fin (C.datum f conj).letters) (i : Fin ((C.datum f conj).readerCount x)),
        (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
            (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y))
          (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y) c 0)[m]? = some t →
        (routeLiftedU C f conj s C₀).kindAt 1 e₀ (wordCoords (eraseDecorated P) X wp c)[m] = .reader x →
        t.val = i.val →
          (⟨(C.datum f conj).letterSort x, (C.datum f conj).readerSlot x i⟩ : Σ s, Fin ((C.datum f conj).slots s)) =
            FreeGroup.lift (fun j => twSlotList τ (liftLeaf (routeLiftedU C f conj s C₀) code
              (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y j).1
                (liftLeaf (routeLiftedU C f conj s C₀) code
                  (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y j).2) w s₀)
  (hfitY : ∀ Y, (RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
      (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
      (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y) →
    OracleFits wp (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y))
      (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y)
      (fun g σ => Qw g (DecoSel.den (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y) σ)) c 0)
  (hcover₀ : ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity e₀ →
    (j ∈ ps ∨ j ∈ wordCoords (eraseDecorated P) X wp c) ∨
      (routeLiftedU C f conj s C₀).FreeCoord laws (routeMat C₀ f conj) A 1 e₀ j)
  (hcover : ∀ (g : CExpr (C₀.datum f conj).signature) (ρ : Equiv.Perm V)
      {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
      CExpr.expandVars X (eraseDecorated P) g = some (E, qs) →
    ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 →
      (j ∈ qs ∨ j ∈ wordCoords (eraseDecorated P) X wp g) ∨
        (routeLiftedU C f conj s C₀).FreeCoord laws (routeMat C₀ f conj) A ρ E.2.2 j)
  (hcoup : ∀ (ρ : Equiv.Perm V) (k : Fin (C₀.datum f conj).signature.coupons)
    (ℓ : (Fin (∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq e₀
      (CExpr.selectOf X (eraseDecorated P) hE) j) → Fin q) →
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := (C₀.datum f conj).signature) k)),
    CExpr.CouponOccurs X (eraseDecorated P) c k →
    PosNodes (routeLiftedU C f conj s C₀) hreaders couponOutL τ
      (fun z => liftLeaf (routeLiftedU C f conj s C₀) code
        (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c
        (rwY C f conj s laws C₀ hq code X P c hE z))
      (LiftedLetters.textStart (routeLiftedU C f conj s C₀) laws hq e₀ (CExpr.selectOf X (eraseDecorated P) hE)
        Finset.univ τ (occTwist (routeLiftedU C f conj s C₀) X (eraseDecorated P)
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M)
        (rwPi C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
        (rwPi_spec C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
        (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
        (occPermitted (routeLiftedU C f conj s C₀) X (eraseDecorated P)
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M (routeMat C₀ f conj) A readers
          hreaders)
        (fun _ => Finset.mem_univ _) [] dflt)
      (rwD C f conj s laws C₀ A act readers hreaders hq M X hτ P c hE) ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) ℓ)

/-- **The walk of the supports at the text of the route with its facts**
(Lemmas 13.25, 13.27, 14.34, 14.36 and 14.37), on
the compressed program `P` and the compressed expression `c`: the layout of the text with the twists and the permitted
lists of its occurrences, its domain and the codes of its points, at every point the objects of the entry at its tuple
of codes with the condition of the walk at the typed datum, the oracle read through its selected words, the start
reading of the codes, the turns of the oracle at the values of the group words; its facts from the facts of the walk at
the leaves (`RouteWalkLeafFacts`), the consistent completion of the codes (`exists_consistent_agrees`) and the cover of
the coordinates. -/
def routeWalkAt :
    RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X (SelAlg.explicit (C.datum f conj))
      Finset.univ [] op hop couponOutL carries island where
  ws := eraseDecorated P
  wp := wp
  inProgram := EvenProg.inPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)
  outP := EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)
  hinP := fun c' _ _ hc => inPC_expandVars (routeLiftedU C f conj s C₀) X (eraseDecorated P) c' hc
  houtP := fun c' _ _ hc => outPC_expandVars (routeLiftedU C f conj s C₀) X (eraseDecorated P) c' hc
  c := c
  e₀ := e₀
  ps := ps
  hE := hE
  π := rwPi C f conj s laws C₀ A act readers hreaders M X hτ P c hE
  hτπ := rwPi_spec C f conj s laws C₀ A act readers hreaders M X hτ P c hE
  hπ := fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩
  G := occPermitted (routeLiftedU C f conj s C₀) X (eraseDecorated P)
    (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M (routeMat C₀ f conj) A readers hreaders
  hΦ := fun _ => Finset.mem_univ _
  closed := hclosed
  dflt := dflt
  D := rwD C f conj s laws C₀ A act readers hreaders hq M X hτ P c hE
  hD := hD
  hDt := fun _ h => h
  cz := rwCz C f conj s laws C₀ hq code X P c hE
  hdec := rwCz_decodes C f conj s laws C₀ A act readers hreaders hq code hrd M X hτ P c hE
  AL := fun z => rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo
    hdual
    hmate (rwY C f conj s laws C₀ hq code X P c hE z)
  HoutL := fun z => rwHO C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀
    hlo hdual hmate (rwY C f conj s laws C₀ hq code X P c hE z) (Hout (rwY C f conj s laws C₀ hq code X P c hE z))
  O := fun z off => (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
    (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀
      (rwY C f conj s laws C₀ hq code X P c hE z))).den
    (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp
      (rwY C f conj s laws C₀ hq code X P c hE z) off)
  Qo := Qw
  Q := fun z ρ g y off σ => TDWalkC' (routeLiftedU C f conj s C₀) readers hreaders un hun act
    (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
    (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀
      (rwY C f conj s laws C₀ hq code X P c hE z)) hunlo hS
    (rw_hc C f conj s C₀ A act readers hreaders code X tl loT un hunlo hcount hτ P c mk Ws D₀ hlo hdual hmate
      (rwY C f conj s laws C₀ hq code X P c hE z))
    X.letterOf P
    (rw_hr C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hcount hτ P c mk Ws D₀ hlo hdual
      (rwY C f conj s laws C₀ hq code X P c hE z)) X
    (eraseDecorated P) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P))
    (B.Qo (rwY C f conj s laws C₀ hq code X P c hE z)) g y off ρ σ
  hQc := fun z hz ρ g h y off σ hQ =>
    tdWalkC'_comp (code := code) (B.walkLaws (rwY C f conj s laws C₀ hq code X P c hE z) (hRD z hz)) hQ
  hQt := fun z hz ρ g h y off σ hQ =>
    tdWalkC'_tensor (B.walkLaws (rwY C f conj s laws C₀ hq code X P c hE z) (hRD z hz)) hQ _ _
  hQ1 := fun z _ ρ g y off l σ hQ => ⟨hQ.1, letIn_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1 l hQ.2⟩
  hcQ := fun z hz ρ g h y off σ hQ =>
    compRelift_tdWalkC' _ _ _ hτ _ _ _ _ _ _ _ _ _ _ _ hS _ _ code _ _ (Hout (rwY C f conj s laws C₀ hq code X P c hE
      z)) (B.walkLaws (rwY C f conj s laws C₀ hq code X P c hE z) (hRD z hz)) hQ
  htQ := fun z hz ρ g h y off σ hQ =>
    tensorMoves_tdWalkC' _ _ _ hτ _ _ _ _ _ _ _ _ _ _ _ hS _ _ code _ _ (B.walkLaws (rwY C f conj s laws C₀ hq code X
      P c hE z) (hRD z hz))
      (fun t => by rw [← actHom_apply hτ.act hτ.mul t 1, map_one]) (act_one_of hτ.act hτ.mul) hQ
  hwb := hwb
  hout := fun z hz g hg E ps' hgE ρ y off σ ℓ hQ hcons' hag hfit hagw hden => by
    have hfit' := (oracleFits_explicit (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀
          (rwY C f conj s laws C₀ hq code X P c hE z)))
      (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp
        (rwY C f conj s laws C₀ hq code X P c hE z)) wp Qw g off).mp hfit
    have hagw' := (oracleTurns_explicit hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀
          (rwY C f conj s laws C₀ hq code X P c hE z)))
      (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp
        (rwY C f conj s laws C₀ hq code X P c hE z)) g off) ▸ hagw
    exact B.hout (rwY C f conj s laws C₀ hq code X P c hE z) (hRD z hz) g hg hgE ρ ℓ y off hcons' hag hfit' hagw' σ
      hden hQ
  hcoup := hcoup
  hnat := fun g hg hk _ _ hgE => B.hnat g hg hk hgE
  hunt := fun g hg hk _ _ hgE => B.hunt g hg hk hgE
  off₀ := 0
  σ₀ := fun z => (rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo
    hdual
    hmate (rwY C f conj s laws C₀ hq code X P c hE z)).lit []
  hQ₀ := fun z hz => by
    refine ⟨NodesFitB.nodes_fit _ island (B.qtQo (rwY C f conj s laws C₀ hq code X P c hE z)) c _ 0 1
      (B.root (rwY C f conj s laws C₀ hq code X P c hE z) (hRD z hz)), fun {E'} {ps'} hE' => ?_⟩
    rw [hE] at hE'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE')
    exact congrArg (List.map Sigma.fst) (LiftSelAlg.den_lit _ [])
  hden₀ := fun z _ => by
    simp only [LiftSelAlg.den_lit, List.map_nil]
  hinC := fun _ _ => rfl
  hmm := fun z a l x => by
    rw [liftSelReliftTD_move_move_lift, inv_mul_cancel, act_one_of hτ.act hτ.mul, one_mul]
  h0 := fun _ _ => Subtype.ext rfl
  hfit₀ := fun z hz => (oracleFits_explicit (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀
          (rwY C f conj s laws C₀ hq code X P c hE z)))
      (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp
        (rwY C f conj s laws C₀ hq code X P c hE z)) wp Qw c 0).mpr
    (hfitY (rwY C f conj s laws C₀ hq code X P c hE z) (hRD z hz))
  ℓ₀ := fun z => if h : ∃ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers e₀,
      (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
        ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers 1 e₀ ℓ ∧
      Agrees code hrL e₀ ℓ ps (rwY C f conj s laws C₀ hq code X P c hE z) ∧
      Agrees code hrL e₀ ℓ (wordCoords (eraseDecorated P) X wp c)
        (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
            (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀
              (rwY C f conj s laws C₀ hq code X P c hE z)))
          (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp
            (rwY C f conj s laws C₀ hq code X P c hE z)) c 0)
    then Classical.choose h else rwLabelsOne hpos e₀
  hℓ₀ := fun z hz => by
    have hex : ∃ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers e₀,
        (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
          ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers 1 e₀ ℓ ∧
        Agrees code hrL e₀ ℓ ps (rwY C f conj s laws C₀ hq code X P c hE z) ∧
        Agrees code hrL e₀ ℓ (wordCoords (eraseDecorated P) X wp c)
          (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
              (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀
                (rwY C f conj s laws C₀ hq code X P c hE z)))
            (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp
              (rwY C f conj s laws C₀ hq code X P c hE z)) c 0) :=
      exists_consistent_agrees (C.datum f conj) laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
        ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers hpos code hrL X
        (eraseDecorated P) wp (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P))
        (fun g _ _ hg => outPC_expandVars (routeLiftedU C f conj s C₀) X (eraseDecorated P) g hg) hwb hwn hE
        (hRD z hz)
        (forall₂_kinds_of_turnValuesAtK (routeLiftedU C f conj s C₀) hreaders e₀
          (htvY (rwY C f conj s laws C₀ hq code X P c hE z) (hRD z hz)))
    simp only [dite_eq_left hex]
    rw [oracleTurns_explicit hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀
          (rwY C f conj s laws C₀ hq code X P c hE z)))
      (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp
        (rwY C f conj s laws C₀ hq code X P c hE z)) c 0]
    exact Classical.choose_spec hex
  sv := turnStartVar mk.1 (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp)
  Wm := turnWord (Equiv.Perm V) Wo P
    (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp)
  lit := turnLit (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp)
  refOK := TurnRefOK refOff (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp)
  htv := fun z hz => by
    have h := htvY (rwY C f conj s laws C₀ hq code X P c hE z) (hRD z hz)
    rw [oracleTurns_explicit hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀
          (rwY C f conj s laws C₀ hq code X P c hE z)))
      (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp
        (rwY C f conj s laws C₀ hq code X P c hE z)) c 0]
    have hv : (turnValue (Equiv.Perm V) τ Wo P
        (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp)
        (liftLeaf (routeLiftedU C f conj s C₀) code
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c
            (rwY C f conj s laws C₀ hq code X P c hE z))) =
      fun m => FreeGroup.lift (fun j => twSlotList τ (liftLeaf (routeLiftedU C f conj s C₀) code
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c
            (rwY C f conj s laws C₀ hq code X P c hE z) j).1
          (liftLeaf (routeLiftedU C f conj s C₀) code
            (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c
              (rwY C f conj s laws C₀ hq code X P c hE z) j).2)
        (turnWord (Equiv.Perm V) Wo P
          (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp) m) :=
      funext fun m => turnValue_eq_lift τ Wo P _ _ m
    rw [hv] at h
    exact h
  hrail := fun m hm hlit href => by
    obtain ⟨w, s₀, hw⟩ := hrailY m hm hlit href
    refine ⟨(w, .inr s₀), fun z hz t x i ht hx hti => ?_⟩
    rw [oracleTurns_explicit hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀
          (rwY C f conj s laws C₀ hq code X P c hE z)))
      (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp
        (rwY C f conj s laws C₀ hq code X P c hE z)) c 0] at ht
    exact hw (rwY C f conj s laws C₀ hq code X P c hE z) (hRD z hz) t x i ht hx hti
  hcover₀ := hcover₀
  hcover := hcover
  hleaf := fun v hv hl E qs hvE =>
    B.hleaf v.node (routeWalkNode_of_rowVisits carries island code act _ _ _ _ _ hv) hl hvE

end Instance

/-! ## The inputs of the walk that hold at every text -/

section Discharge

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws)
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  {q : ℕ} (hq : (C.datum f conj).slotWidth ≤ q)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d)
  (M : MoritaLines (C.datum f conj) laws)
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  (X : CompressedExpansion (C₀.datum f conj).signature)
  (tl : Letter → Equiv.Perm V → Letter) (loT : Letter → Fin (C.datum f conj).letters)
  (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hunlo : ∀ l a, un ((routeLiftedU C f conj s C₀).lo l a) = a)
  (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (P : DecoProgram) (c : CExpr (C₀.datum f conj).signature) (mk : StartMarks) (Ws : List GroupWordNode)
  (D₀ : List (Fin d) → DecoReading (C₀.datum f conj))
  {e₀ : OExpr (C₀.datum f conj).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X (eraseDecorated P) c = some (⟨[], [], e₀⟩, ps))

include hrd in
/-- **The tuple of codes of every point of the domain of the text lies in the domain of the entry**
(`routeDom_of_textDomain` at the twists and the permitted lists of the occurrences of the text). -/
theorem rw_hrd (hA : TwistLaws (C.datum f conj) A act) (hT : TwistsLetters A (routeLiftedU C f conj s C₀) laws)
    (z : Fin (∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq e₀
      (CExpr.selectOf X (eraseDecorated P) hE) j) → Fin q)
    (hz : rwD C f conj s laws C₀ A act readers hreaders hq M X hτ P c hE z) :
    RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
      (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
      (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c
      (rwY C f conj s laws C₀ hq code X P c hE z) :=
  routeDom_of_textDomain (routeLiftedU C f conj s C₀) X (eraseDecorated P)
    (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P))
    (fun g _ _ hg => outPC_expandVars (routeLiftedU C f conj s C₀) X (eraseDecorated P) g hg) hE M
    (routeMat C₀ f conj) readers hreaders hq Finset.univ τ _ _ _ _ [] code hA hT hrd hz
    (rwCz_decodes C f conj s laws C₀ A act readers hreaders hq code hrd M X hτ P c hE z hz)

end Discharge

end SymPlGH.Record.Direct
