module

public import SymPlGH.Paper.Section14WrapCrossGateCupTyped
public import SymPlGH.Paper.Section14PlusWrapCrossGateSplit
public import SymPlGH.Paper.Section14PlusCrossWrapInj
public import SymPlGH.Paper.Section14PlusCrossWrapChiDrop
public import SymPlGH.Paper.Section14RecordPlusEntryStrandInputs

/-!
# The typed cups of a crossing wrap of `D⁺` by a string factor at matched slots (Lemma 14.51)

In the proof of Lemma 14.51 the map `Ω` of a wrap is injective: the cup of a numbered letter between a summand and its
image under the matching is a nonzero multiple of an isometry. At a crossing wrap of `D⁺` by a string `x :: X'` the
cups of the gate are the nested read cups of the string (`plus_cupPorts_expand`), kept when the colour readers are
replaced (`dropReads_plus_bandCupE`). Their typed images are forced up to their reader layers and, the letters of the
string and their duals being lines, at labels whose readers of the letter numbered `k` read `ns k` the readers of their
output at the slots `ns` of the string and of its dual factor through them (`plusGateCupFac_band`): this is the law of
the typed cups of `PlusGatePieces`. The slots of the gate premise are then those of the string
(`plusGate_slots`).

* `plusRC_typed_forcedR`: the typed read cup of a letter is forced up to its reader layer;
* `plus_typed_bandCupE_fac`: **the typed nested read cups of a string factor at matched slots**;
* `dropReads_plus_bandCupE`, `sigma_dropReads_plus_bandCupE`: the nested read cups keep their readers;
* `plusGateCupFac_band`: **the law of the typed cups of the gate**;
* `plusGate_slots`: the slots of the gate premise from the numbers of the string.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

section ReadLetters

variable {n : ℕ} {S : CouponSignature n} {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])

/-- Every letter read in nested read cups is read in the read cup of a letter of the string. -/
theorem mem_readLettersOf_bandCupE : ∀ (Xs : List ι) (a : Fin n), a ∈ readLettersOf (bandCupE rc Xs) →
    ∃ x ∈ Xs, a ∈ readLettersOf (rc x)
  | [], a, h => by simp [bandCupE, readLettersOf] at h
  | [x], a, h => ⟨x, List.mem_cons_self, h⟩
  | x :: x' :: X, a, h => by
      change a ∈ readLettersOf (rc x) ++ (readLettersOf (Expr.id (S := S) [fa x]) ++
        (readLettersOf (bandCupE rc (x' :: X)) ++ readLettersOf (Expr.id (S := S) [fb x]))) at h
      simp only [readLettersOf, List.nil_append, List.append_nil, List.mem_append] at h
      rcases h with h | h
      · exact ⟨x, List.mem_cons_self, h⟩
      · obtain ⟨y, hy, hay⟩ := mem_readLettersOf_bandCupE (x' :: X) a h
        exact ⟨y, List.mem_cons_of_mem _ hy, hay⟩

end ReadLetters

/-- **The slots of the gate premise from the numbers of the string** (Lemma 14.51): with the slots `ns` of the string
(`pL = pIn`) and of its dual read from the inside out, when the number of the outer letter is the moved number `m` of
the left end and the number `j` of the right end, and `oL`, `oR` are the numbers of the inner letters, the slots are
those of `plus_wrapYGateRange`. -/
theorem plusGate_slots {ι : Type} (X' : List ι) (ns : ℕ → ℕ) (m j : ℕ) (oL oR : ℕ → Option ℕ) (h0 : ns 0 = m)
    (hj : ns 0 = j) (hoL : ∀ k < X'.length, oL k = some (ns (k + 1)))
    (hoR : ∀ k < X'.length, oR k = some (ns (X'.length - k))) :
    (∀ k < X'.length + 1, (fun k => some (ns k)) k = if k = 0 then some m else oL (k - 1)) ∧
      (∀ k < X'.length + 1, (fun k => some (ns (X'.length - k))) k = if k < X'.length then oR k else some j) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rcases k with _ | k
    · simp [h0]
    · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      exact (hoL k (by omega)).symm
  · show some (ns (X'.length - k)) = _
    by_cases h : k < X'.length
    · simp only [h, ite_true]
      exact (hoR k h).symm
    · simp only [h, ite_false]
      rw [show X'.length - k = 0 by omega, hj]

section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite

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

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐥𝐰" => plusTD_laws X R ex
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
local notation "𝐟𝐚" => plusLo X R ex
local notation "𝐟𝐛" => fun x => plusLo X R ex (dualLetter x)

/-- **The typed read cup of a letter is forced up to its reader layer.** -/
theorem plusRC_typed_forcedR (x : Letter) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    ForcedR (𝐓𝐃) (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) l (plusRC X R ex x)
      (untwisted_plusRC X R ex x)) :=
  LiftedLetters.forcedR_typedReadCup (R₀ := plusRD X R ex) (plusTypedImage X R ex) (plusTD_laws X R ex)
    (lo_routeTypedLetter (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X R ex))
    (routeLifted_σ_lo_dual (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite))
    (routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite))
    ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    (plusHcupT X R ex) (plusCupForced X R ex) [x] l (plusCupU X R ex [x])

set_option maxHeartbeats 4000000 in
/-- **The typed nested read cups of a string of `D⁺` factor at matched slots** (Lemma 14.51): the letters of the
string and their duals being lines at every lift, at consistent labels of the typed nested cups with the reader values
of labels `ν` whose readers of the letter numbered `k` read `ns k`, the readers of their output at the slots
`bandCupPos` factor through them. -/
theorem plus_typed_bandCupE_fac (ρ : Equiv.Perm (ClassVariant D DL DR C)) (Y : List Letter)
    (hY : ∀ a ∈ Y, ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐟𝐚 a)) ∧ (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐟𝐛 a)))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (bandCupE (fa := 𝐟𝐚) (fb := 𝐟𝐛) (plusRC X R ex) Y)) (ns : ℕ → ℕ)
    (ν : Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (bandCupE (fa := 𝐟𝐚) (fb := 𝐟𝐛) (plusRC X R ex) Y))
    (hr : BandCupsReads (plusRC X R ex) Y ns ν) :
    ∀ ℓc, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ
        (bandCupE (fa := 𝐟𝐚) (fb := 𝐟𝐛) (plusRC X R ex) Y) h) ℓc →
      labelVals (LiftedLetters.typedImage (plusTypedImage X R ex) ρ
        (bandCupE (fa := 𝐟𝐚) (fb := 𝐟𝐛) (plusRC X R ex) Y) h) ℓc =
          labelVals (bandCupE (fa := 𝐟𝐚) (fb := 𝐟𝐛) (plusRC X R ex) Y) ν →
      CrossFac ((𝐓𝐃).selAtO (𝐥𝐰) ((𝐓𝐋𝐔).word (bandCupW (𝐟𝐚) (𝐟𝐛) Y)
          (leftLift (𝐓𝐋𝐔).σ (bandCupW (𝐟𝐚) (𝐟𝐛) Y) ρ)) (bandCupPos Y.length ns))
        ((𝐓𝐃).unitOf (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ
          (bandCupE (fa := 𝐟𝐚) (fb := 𝐟𝐛) (plusRC X R ex) Y) h) ℓc) :=
  typed_bandCupE_fac (plusTypedImage X R ex) (plusRC X R ex) (untwisted_plusRC X R ex) (𝐥𝐰) (𝐫𝐝)
    (plus_σ_dual X R ex) (plusRC_typed_forcedR X R ex) Y
    (fun x hx l j ℓ hc hrd => plusRC_typed_crossFac X R ex x l (fun l => (hY x hx l).1) (fun l => (hY x hx l).2) j
      ℓ hc hrd)
    ρ h ns ν hr

/-- **The nested read cups of a string keep their readers** when the readers replaced agree with letters `P` missing
the letters of the string and their duals at the kinds. -/
theorem dropReads_plus_bandCupE (Y : List Letter) (Q : ℕ → Bool) (P : Fin (plusRD X R ex).letters → Bool)
    (hK : KindDrops Q P (bandCupE (fa := 𝐟𝐚) (fb := 𝐟𝐛) (plusRC X R ex) Y))
    (hP : ∀ a ∈ Y, P (𝐟𝐚 a) = false ∧ P (𝐟𝐛 a) = false) :
    dropReads Q (bandCupE (fa := 𝐟𝐚) (fb := 𝐟𝐛) (plusRC X R ex) Y) =
      bandCupE (fa := 𝐟𝐚) (fb := 𝐟𝐛) (plusRC X R ex) Y := by
  rw [dropReads_eq_readDropK Q P _ hK]
  refine readDropK_eq_self P _ fun a ha => ?_
  obtain ⟨x, hx, hax⟩ := mem_readLettersOf_bandCupE (plusRC X R ex) Y a ha
  rw [readLettersOf_plusRC] at hax
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hax
  rcases hax with rfl | rfl
  · exact (hP x hx).1
  · exact (hP x hx).2

/-- **The cups of the gate with their readers replaced are the nested read cups of the string**, the readers replaced
agreeing with letters `P` missing the letters of the string and their duals at the kinds. -/
theorem sigma_dropReads_plus_bandCupE (Y : List Letter) {Cw : List (Fin (plusRD X R ex).letters)}
    (cupE : OExpr (plusRD X R ex).signature [] Cw)
    (hsig : (⟨[], Cw, cupE⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) =
      ⟨[], _, bandCupE (fa := 𝐟𝐚) (fb := 𝐟𝐛) (plusRC X R ex) Y⟩) (Q : ℕ → Bool)
    (P : Fin (plusRD X R ex).letters → Bool) (hK : KindDrops Q P cupE)
    (hP : ∀ a ∈ Y, P (𝐟𝐚 a) = false ∧ P (𝐟𝐛 a) = false) :
    (⟨[], Cw, dropReads Q cupE⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) =
      ⟨[], _, bandCupE (fa := 𝐟𝐚) (fb := 𝐟𝐛) (plusRC X R ex) Y⟩ := by
  cases hsig
  rw [dropReads_plus_bandCupE X R ex Y Q P hK hP]

set_option maxHeartbeats 4000000 in
/-- **The law of the typed cups of the gate of a crossing wrap of `D⁺` by a string** (Lemma 14.51): for cups `cupE`
that are the nested read cups of the string `x :: X'` (with their words), the letters of the string and their duals
being lines at every lift, at labels `ν` of the cups whose readers of the letter numbered `k` read `ns k`, the typed
cups factor at the slots `ns` of the string and at the slots of its dual read from the inside out. -/
theorem plusGateCupFac_band (ρ : Equiv.Perm (ClassVariant D DL DR C)) (x : Letter) (X' : List Letter)
    (hY : ∀ a ∈ x :: X', ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐟𝐚 a)) ∧
      (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐟𝐛 a)))
    {Cw : List (Fin (plusRD X R ex).letters)} (cupE : OExpr (plusRD X R ex).signature [] Cw)
    (hcu : Expr.Untwisted (𝐓𝐋𝐔).σ cupE)
    (hsig : (⟨[], Cw, cupE⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) =
      ⟨[], _, bandCupE (fa := 𝐟𝐚) (fb := 𝐟𝐛) (plusRC X R ex) (x :: X')⟩)
    (ns : ℕ → ℕ) (ν : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) cupE)
    (hr : ∀ ν' : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
        (bandCupE (fa := 𝐟𝐚) (fb := 𝐟𝐛) (plusRC X R ex) (x :: X')), HEq ν' ν →
      BandCupsReads (plusRC X R ex) (x :: X') ns ν') :
    PlusGateCupFac X R ex ρ (bandLeftW (𝐟𝐚) (x :: X')) (bandRightW (𝐟𝐛) (x :: X')) cupE hcu
      (fun k => some (ns k)) (fun k => some (ns (X'.length - k))) ν := by
  cases hsig
  intro ℓc hc hv
  have key := plus_typed_bandCupE_fac X R ex ρ (x :: X') hY hcu ns ν (hr ν HEq.rfl) ℓc hc hv
  have hpos : (𝐓𝐃).selAtO (𝐥𝐰) ((𝐓𝐋𝐔).word (bandCupW (𝐟𝐚) (𝐟𝐛) (x :: X'))
        (leftLift (𝐓𝐋𝐔).σ (bandCupW (𝐟𝐚) (𝐟𝐛) (x :: X')) ρ))
        ((𝐓𝐃).appendPosO ((𝐓𝐋𝐔).word (bandLeftW (𝐟𝐚) (x :: X'))
          (leftLift (𝐓𝐋𝐔).σ (bandLeftW (𝐟𝐚) (x :: X')) (leftLift (𝐓𝐋𝐔).σ (bandRightW (𝐟𝐛) (x :: X')) ρ)))
          (fun k => some (ns k)) (fun k => some (ns (X'.length - k)))) =
      (𝐓𝐃).selAtO (𝐥𝐰) ((𝐓𝐋𝐔).word (bandCupW (𝐟𝐚) (𝐟𝐛) (x :: X'))
        (leftLift (𝐓𝐋𝐔).σ (bandCupW (𝐟𝐚) (𝐟𝐛) (x :: X')) ρ)) (bandCupPos (x :: X').length ns) := by
    refine (𝐓𝐃).selAtO_congr (𝐥𝐰) _ _ _ fun k hk => ?_
    rw [LiftedLetters.length_word, length_bandCupW] at hk
    simp only [List.length_cons] at hk
    simp only [RecordDatum.appendPosO, LiftedLetters.length_word, bandLeftW, List.length_map, List.length_cons,
      bandCupPos]
    by_cases h1 : k < X'.length + 1
    · simp [h1]
    · simp only [h1, ite_false, Option.some.injEq]
      exact congrArg ns (by omega)
  rw [hpos]
  exact key

local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)

set_option maxHeartbeats 16000000 in
/-- **The gate premise `WrapYGateRange` at a crossing wrap of `D⁺` by a string, from the nested read cups of the string**
(Lemma 14.51): as `plus_wrapYGateRange`, the cups `cupE` being the nested read cups of the string `x :: X'` (letters and
duals lines at every lift), the readers replaced agreeing with letters `P` missing them at the kinds, at the numbers
`ns` of the string (the outer one the moved number of the left end and the number `j` of the right end, the inner ones
those of `oL` and, from the inside out, of `oR`), when the readers of the read cup of the letter numbered `k` read
`ns k` and the typed crossings carry the slots `ns` of the string and factor (`PlusGateChi`). -/
theorem plus_wrapYGateRange_band (ρ : Equiv.Perm (ClassVariant D DL DR C)) {wP up Cw vd : List (Fin (plusRD X R ex).letters)}
    (x : Letter) (X' : List Letter) (Qd : ℕ → Bool) (eP : OExpr (plusRD X R ex).signature wP wP) (heP : Expr.IdOnly eP)
    (cupE : OExpr (plusRD X R ex).signature [] Cw)
    (chiE : OExpr (plusRD X R ex).signature (wP ++ bandLeftW (𝐟𝐚) (x :: X')) (bandLeftW (𝐟𝐚) (x :: X') ++ up))
    (ed : OExpr (plusRD X R ex).signature up vd)
    (h₁ : (wP ++ bandLeftW (𝐟𝐚) (x :: X')) ++ bandRightW (𝐟𝐛) (x :: X') = wP ++ Cw)
    (hQ : (bandLeftW (𝐟𝐚) (x :: X') ++ up) ++ bandRightW (𝐟𝐛) (x :: X') =
      [𝐟𝐚 x] ++ ((bandLeftW (𝐟𝐚) X' ++ (up ++ bandRightW (𝐟𝐛) X')) ++ [𝐟𝐛 x]))
    (hU : wordPerm (𝐓𝐋𝐔).σ up = 1) (hcu : Expr.Untwisted (𝐓𝐋𝐔).σ cupE) (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE)
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
      (wrapYE ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + 2)) eP))
        ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (2 + Expr.arity eP))) cupE))
        (idsE (bandLeftW (𝐟𝐚) (x :: X'))) (idsE (bandRightW (𝐟𝐛) (x :: X')))
        ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE))
        ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (6 + Expr.arity eP + Expr.arity cupE +
          Expr.arity chiE + Expr.arity (idsE (S := (plusRD X R ex).signature) (bandRightW (𝐟𝐛) (x :: X'))) +
          Expr.arity (idsE (S := (plusRD X R ex).signature) (bandLeftW (𝐟𝐚) (x :: X')))))) ed)) h₁))
    (hc : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (plusTwist X R ex)
      (plusAct X R ex) (𝐫𝐝) ρ
      (bandCastOut hQ (wrapYGate ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + 2)) eP))
        ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (2 + Expr.arity eP))) cupE))
        (idsE (bandRightW (𝐟𝐛) (x :: X')))
        ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE)) h₁))
      (wrapYLab (𝐓𝐋𝐔) (plusAct X R ex) ρ x X' _ _ _ _ h₁ hQ μ).2.1)
    (hY : ∀ a ∈ x :: X', ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐟𝐚 a)) ∧
      (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐟𝐛 a)))
    (hsig : (⟨[], Cw, cupE⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) =
      ⟨[], _, bandCupE (fa := 𝐟𝐚) (fb := 𝐟𝐛) (plusRC X R ex) (x :: X')⟩)
    (P : Fin (plusRD X R ex).letters → Bool) (hK : KindDrops (fun i => Qd (i + (2 + Expr.arity eP))) P cupE)
    (hP : ∀ a ∈ x :: X', P (𝐟𝐚 a) = false ∧ P (𝐟𝐛 a) = false) (ns : ℕ → ℕ)
    (hreads : ∀ μP : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
        (bandCastOut hQ (wrapYGate (dropReads (fun i => Qd (i + 2)) eP)
          (dropReads (fun i => Qd (i + (2 + Expr.arity eP))) cupE) (idsE (bandRightW (𝐟𝐛) (x :: X')))
          (dropReads (fun i => Qd (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE) h₁)),
      HEq (Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) (plusRD X R ex).embedIdx
        (plusRD X R ex).input_embedIdx (plusRD X R ex).output_embedIdx _ μP)
        (wrapYLab (𝐓𝐋𝐔) (plusAct X R ex) ρ x X' _ _ _ _ h₁ hQ μ).2.1 →
      ∀ ν' : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
        (bandCupE (fa := 𝐟𝐚) (fb := 𝐟𝐛) (plusRC X R ex) (x :: X')),
      HEq ν' (bandCastOutLabInv (𝐫𝐝) hQ (wrapYGate (dropReads (fun i => Qd (i + 2)) eP)
          (dropReads (fun i => Qd (i + (2 + Expr.arity eP))) cupE) (idsE (bandRightW (𝐟𝐛) (x :: X')))
          (dropReads (fun i => Qd (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE) h₁) μP).2.1.2.2 →
        BandCupsReads (plusRC X R ex) (x :: X') ns ν')
    (hχ : ∀ μP : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
        (bandCastOut hQ (wrapYGate (dropReads (fun i => Qd (i + 2)) eP)
          (dropReads (fun i => Qd (i + (2 + Expr.arity eP))) cupE) (idsE (bandRightW (𝐟𝐛) (x :: X')))
          (dropReads (fun i => Qd (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE) h₁)),
      HEq (Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) (plusRD X R ex).embedIdx
        (plusRD X R ex).input_embedIdx (plusRD X R ex).output_embedIdx _ μP)
        (wrapYLab (𝐓𝐋𝐔) (plusAct X R ex) ρ x X' _ _ _ _ h₁ hQ μ).2.1 →
      PlusGateChi X R ex ρ x X' (dropReads (fun i => Qd (i + 2)) eP)
        (dropReads (fun i => Qd (i + (2 + Expr.arity eP))) cupE)
        (dropReads (fun i => Qd (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE) h₁ hQ
        (untwisted_dropReads _ _ chiE hchi) (fun k => some (ns k)) (fun k => some (ns k)) μP)
    (i : Fin ((𝐫𝐝) (𝐟𝐚 x))) (j : Fin ((𝐫𝐝) (𝐟𝐛 x)))
    (mid Lt Ut : List (Fin (plusTDatum X R ex).letters)) (hmid : mid.length = X'.length + (up.length + X'.length))
    (hLt : Lt.length = X'.length) (hUt : Ut.length = up.length) (oL oR : ℕ → Option ℕ)
    (h0 : ns 0 = (((𝐓𝐋𝐔).moveSel (𝐫𝐝) (𝐡𝐫)
      (Expr.top _ (wrapYInner μ))⁻¹ (leftLift (𝐓𝐋𝐔).σ [𝐟𝐚 x]
        (leftLift (𝐓𝐋𝐔).σ ((bandLeftW (𝐟𝐚) X' ++ (vd ++ bandRightW (𝐟𝐛) X')) ++ [𝐟𝐛 x]) ρ)) [⟨𝐟𝐚 x, i⟩]).pos 0))
    (hj : ns 0 = j.val) (hoL : ∀ k < X'.length, oL k = some (ns (k + 1)))
    (hoR : ∀ k < X'.length, oR k = some (ns (X'.length - k))) :
    WrapYGateRange (𝐥𝐰) (𝐓𝐋𝐔) (𝐦𝐌) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) (𝐡𝐫) ρ x X'
      ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + 2)) eP))
      ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (2 + Expr.arity eP))) cupE))
      ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE))
      ((plusRD X R ex).toMirrors (dropReads (fun i => Qd (i + (6 + Expr.arity eP + Expr.arity cupE +
          Expr.arity chiE + Expr.arity (idsE (S := (plusRD X R ex).signature) (bandRightW (𝐟𝐛) (x :: X'))) +
          Expr.arity (idsE (S := (plusRD X R ex).signature) (bandLeftW (𝐟𝐚) (x :: X')))))) ed))
      h₁ hQ μ i j (CrossMidQ mid ((plusTDatum X R ex).appendPosO Lt oL
        ((plusTDatum X R ex).appendPosO Ut (fun _ => none) oR))) :=
  plus_wrapYGateRange X R ex ρ x X' Qd eP heP cupE chiE ed h₁ hQ hU hcu hchi μ hc (fun k => some (ns k))
    (fun k => some (ns k)) (fun k => some (ns (X'.length - k)))
    (fun μP hμ => plusGatePieces_of X R ex ρ x X' _ _ _ h₁ hQ _ _ _ _ _ μP
      (plusGateCupFac_band X R ex ρ x X' hY _ _
        (sigma_dropReads_plus_bandCupE X R ex (x :: X') cupE hsig _ P hK hP) ns _ (hreads μP hμ))
      (hχ μP hμ))
    i j mid Lt Ut hmid hLt hUt oL oR (plusGate_slots X' ns _ j.val oL oR h0 hj hoL hoR).1
    (plusGate_slots X' ns _ j.val oL oR h0 hj hoL hoR).2

end Plus

end SymPlGH.Paper.Section14Record
