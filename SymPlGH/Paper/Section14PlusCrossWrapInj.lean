module

public import SymPlGH.Paper.Section14WrapCrossReads
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLive
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesPlus
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Cross
public import SymPlGH.Paper.Section14PlusCrossWrapRange

/-!
# The gate of a crossing wrap by one letter covers its output at matched slots (Lemma 14.51)

In the proof of Lemma 14.51 the map `Ω` of a wrap is injective: the cup of a numbered letter between a summand and its
image under the matching is a nonzero multiple of an isometry, and the crossings of the letter with the colour wires
of the port are unitary and respect the numbered parts number by number. At a crossing wrap of `D⁺` by one letter
`x` (`plusWrapPEM x eP rc χ ed`, with the read cup `rc` of `x`), at labels whose readers in the gate all read the
number `j` of the right end, when the number of the left end moved back by the list `g` of the wrapped disc is `j`, the
typed identity of the port has the value `1` and the typed crossings carry the reader of the letter at `j` and factor,
the summed readers of the selected words of the output of the gate that read the two ends at their numbers factor
through its typed value (`plusWrapP_gate_range`), which is the hypothesis of `wrapMap_injOn_of_range` (and of
`wrapMap_injOn_rowsOn`): `Ω` is injective on the space `𝓜` of the station.

* `crossLastAt`, `crossFirstAt`: the positions of the letter at the end and at the start of a word;
* `crossEndPos`, `selAtO_crossEndPos`, `subPos_crossEndPos`: the readers of the two ends of a word;
* `plusRC_typed_crossFac`: the typed read cup of a letter factors at its own number;
* `plusWrapP_gate_range`: **the gate covers the readers of its output at matched slots**, for any selected words
  reading the two ends at their numbers (the forms `WrapSelP` of `wrapMap_injOn_of_range` and `WrapSelQ` of
  `wrapMap_injOn_rowsOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

/-- **The position of a letter at the end of a word**, read at `j`. -/
def crossLastAt {α : Type} (u : List α) (j : ℕ) : ℕ → Option ℕ := fun k => if k + 1 = u.length then some j else none

/-- **The position of a letter at the start of a word**, read at `j`. -/
def crossFirstAt (j : ℕ) : ℕ → Option ℕ := fun k => if k = 0 then some j else none

section EndSel

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- The reader of the first letter of a word at `j`. -/
theorem selAtO_crossFirstAt (laws : R.Laws) (a : Fin R.letters) (u : List (Fin R.letters)) (j : ℕ) :
    R.selAtO laws ([a] ++ u) (R.appendPosO [a] (optPos [some j]) (fun _ => none)) =
      R.selAtO laws ([a] ++ u) (crossFirstAt j) :=
  R.selAtO_congr laws _ _ _ (fun k _ => by
    rcases k with _ | k <;> simp [RecordDatum.appendPosO, optPos, crossFirstAt])

/-- The reader of the last letter of a word at `j`. -/
theorem selAtO_crossLastAt (laws : R.Laws) (w : List (Fin R.letters)) (a : Fin R.letters) (j : ℕ) :
    R.selAtO laws (w ++ [a]) (R.appendPosO w (fun _ => none) (optPos [some j])) =
      R.selAtO laws (w ++ [a]) (crossLastAt (w ++ [a]) j) :=
  R.selAtO_congr laws _ _ _ (fun k hk => by
    simp only [List.length_append, List.length_cons, List.length_nil] at hk
    simp only [RecordDatum.appendPosO, crossLastAt, List.length_append, List.length_cons, List.length_nil]
    by_cases h1 : k < w.length
    · simp only [h1, ite_true]
      rw [if_neg (by omega)]
    · have h2 : k = w.length := by omega
      subst h2
      simp [optPos])

/-- **The positions of the two ends of a word**, both read at `j`. -/
def crossEndPos {α : Type} (v : List α) (j : ℕ) : ℕ → Option ℕ :=
  fun k => if k = 0 then some j else if k + 1 = v.length then some j else none

/-- The readers of the two ends of `[y] ++ mid ++ [y']` at `j`. -/
theorem selAtO_crossEndPos (laws : R.Laws) (y y' : Fin R.letters) (mid : List (Fin R.letters)) (j : ℕ) :
    R.selAtO laws (([y] ++ mid) ++ [y'])
        (R.appendPosO ([y] ++ mid) (R.appendPosO [y] (optPos [some j]) (fun _ => none)) (optPos [some j])) =
      R.selAtO laws (([y] ++ mid) ++ [y']) (crossEndPos (([y] ++ mid) ++ [y']) j) :=
  R.selAtO_congr laws _ _ _ (fun k hk => by
    simp only [List.length_append, List.length_cons, List.length_nil] at hk
    simp only [RecordDatum.appendPosO, crossEndPos, List.length_append, List.length_cons, List.length_nil]
    by_cases h0 : k = 0
    · subst h0; simp [optPos]
    · by_cases h1 : k < 0 + 1 + mid.length
      · rw [if_pos h1, if_neg h0, if_neg (by omega)]
        rw [if_neg (by omega)]
      · have h2 : k = mid.length + 1 := by omega
        subst h2
        rw [if_neg h1, if_neg h0, if_pos (by omega)]
        simp [optPos])

/-- **A selected word with given end slots reads its two ends at them.** -/
theorem subPos_crossEndPos {v : List (Fin R.letters)} {y y' : Fin R.letters} (s : SelOver R v) (σ : SelWord R)
    (a : Fin (R.readerCount y)) (b : Fin (R.readerCount y')) (hs : s.1 = ⟨y, a⟩ :: (σ ++ [⟨y', b⟩])) (j : ℕ)
    (ha : a.val = j) (hb : b.val = j) : R.SubPos v (R.posOf s.1) (crossEndPos v j) := by
  have hlen : v.length = σ.length + 2 := by
    have h2 := congrArg List.length s.2
    rw [hs] at h2
    simp [SelWord.letters] at h2
    omega
  intro k hk
  by_cases h0 : k = 0
  · subst h0
    right
    simp [crossEndPos, RecordDatum.posOf, hs, ha]
  · by_cases hl : k + 1 = v.length
    · right
      have hk' : k = σ.length + 1 := by omega
      subst hk'
      simp [crossEndPos, RecordDatum.posOf, hs, hb, hl]
    · left
      simp [crossEndPos, h0, hl]

end EndSel

section Inj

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
/-- The typed datum. -/
local notation "𝐓𝐃" => plusTDatum X R ex
/-- The laws of the typed datum. -/
local notation "𝐥𝐰" => plusTD_laws X R ex

set_option maxHeartbeats 4000000 in
/-- **The typed read cup of a letter factors at its own number** (Lemma 14.51): at labels whose two readers read `j`,
the readers of its output at `j` factor through the typed read cup of the letter `x`, the typed letter and its dual
being lines. -/
theorem plusRC_typed_crossFac (x : Letter) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter x)))) (j : ℕ) :
    ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰)
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ (plusRC X R ex x) (untwisted_plusRC X R ex x)) ℓ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ (plusRC X R ex x)
        (untwisted_plusRC X R ex x)) ℓ →
      CrossFac ((𝐓𝐃).selAtO (𝐥𝐰) _ (optPos [some j, some j]))
        ((𝐓𝐃).unitOf (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ (plusRC X R ex x)
          (untwisted_plusRC X R ex x)) ℓ) := by
  have hlo : ∀ y l, (plusTD X R ex).lo (routeTypedLetter (routeKeyData X R).names (routePerm X) y l) =
      (𝐓𝐋𝐔).lo l (plusLo X R ex y) := fun y l =>
    lo_routeTypedLetter (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X R ex) y l
  have hdual : ∀ y l, routeTypedLetter (routeKeyData X R).names (routePerm X) (dualLetter y)
      ((𝐓𝐋𝐔).σ (plusLo X R ex y) * l) = dualLetter (routeTypedLetter (routeKeyData X R).names (routePerm X) y l) :=
    fun y l => routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) y l
  have hbl : (plusML X R ex).isLine
      ((plusTD X R ex).lo (routeTypedLetter (routeKeyData X R).names (routePerm X) x κ)) := by
    rw [hlo]; exact hx κ
  have hbl' : (plusML X R ex).isLine ((plusTDatum X R ex).dual
      ((plusTD X R ex).lo (routeTypedLetter (routeKeyData X R).names (routePerm X) x κ))) := by
    rw [← (plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K),
      ← hdual, hlo]
    exact hx' _
  refine transfer_sigma (fun u v e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → CrossAllReads j e ℓ →
      CrossFac ((𝐓𝐃).selAtO (𝐥𝐰) v (optPos [some j, some j])) ((𝐓𝐃).unitOf (𝐥𝐰) e ℓ))
    (sigma_typedImage_plusRC X R ex x κ).symm ?_
  intro ℓ hc hr
  have hF : ∀ n : ℕ, FactorProp (plusTDatum X R ex) (𝐥𝐰) (optPos [some n, some n]) _ _
      (wordCup (plusTD X R ex).lo (letterCupOf (R := plusTDatum X R ex) (plusTD X R ex).lo
        ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K)))
        [routeTypedLetter (routeKeyData X R).names (routePerm X) x κ]) := fun n =>
    factorProp_wordCup_single (𝐥𝐰) _ _ _ _
      (factorProp_datumCupE (plusTD X R ex) (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
        (𝐥𝐰) (plusMLs X R ex) _ hbl hbl' (plusML_row X R ex _ hbl) n)
  have hrs := (crossAllReads_comp hr).2
  exact crossFac_readCupT (𝐥𝐰) _ hF ℓ hc j (crossAllReads_readsPos _ ℓ.2.2 hrs 0 (Nat.zero_lt_succ _))
    (crossAllReads_readsPos _ ℓ.2.2 hrs 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)))


/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option maxHeartbeats 16000000 in
/-- **The gate of a crossing wrap by one letter covers the readers of its output at matched slots** (Lemma 14.51):
at consistent labels `μ` of
the crossing wrap `plusWrapPEM x eP rc χ ed` with the read cup `rc` of the letter, whose readers in the gate all read
the number `j` of the right end, when the number `i` of the left end moved back by `g` is `j`, the typed identity of
the port has the value `1`, and the typed crossings carry the reader of the letter at `j` from their last input letter
to their first output letter and factor (at labels reading `j`), the summed readers of any selected words of its output
that read the letter at `i` moved back by `g` and the dual letter at `j` factor through the typed value of the gate. -/
theorem plusWrapP_gate_range (x : Letter) {wP up vd : List (Fin (plusRD X R ex).letters)}
    (eP : OExpr (plusRD X R ex).signature wP wP)
    (chiE : OExpr (plusRD X R ex).signature (wP ++ [plusLo X R ex x]) ([plusLo X R ex x] ++ up))
    (ed : OExpr (plusRD X R ex).signature up vd) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (plusWrapPEM X R ex x eP (plusRC X R ex x) chiE ed))
    (hc : (plusTDatum X R ex).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
      (plusWrapPEM X R ex x eP (plusRC X R ex x) chiE ed) μ)
    (i : Fin ((𝐫𝐝) (plusLo X R ex x))) (j : Fin ((𝐫𝐝) (plusLo X R ex (dualLetter x))))
    (g : (plusTDatum X R ex).Perms)
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter x))))
    (hU : wordPerm (𝐓𝐋𝐔).σ up = 1) (heP : Expr.Untwisted (𝐓𝐋𝐔).σ eP) (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE)
    (hePv : ∀ ℓP, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex)
        (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x, plusLo X R ex (dualLetter x)] ρ) eP heP) ℓP →
      (𝐓𝐃).unitOf (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex)
        (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x, plusLo X R ex (dualLetter x)] ρ) eP heP) ℓP = 1)
    (hχ : ∀ ℓχ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex)
        (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) chiE hchi) ℓχ →
      CrossAllReads j.val (LiftedLetters.typedImage (plusTypedImage X R ex)
        (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) chiE hchi) ℓχ →
      CrossXFac (𝐥𝐰) (crossLastAt ((𝐓𝐋𝐔).word (wP ++ [plusLo X R ex x])
          (leftLift (𝐓𝐋𝐔).σ (wP ++ [plusLo X R ex x]) (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ))) j.val)
        (crossFirstAt j.val) (LiftedLetters.typedImage (plusTypedImage X R ex)
          (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) chiE hchi) ℓχ)
    (hreads : CrossAllReads j.val (Expr.comp (plusWrapPG₁ X R ex x eP (plusRC X R ex x)) (plusWrapPG₂ X R ex x chiE))
      (assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X R ex) ρ _ _ _ μ))
    (hdiag : ((plusTDatum X R ex).readerAct g⁻¹ ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x]
      (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)) (plusLo X R ex x))
      (finCongr ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x]
        (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)) (plusLo X R ex x)).symm i)).val = j.val)
    (P : SelOver (plusTDatum X R ex) ((𝐓𝐋𝐔).word ([plusLo X R ex x] ++ (up ++ [plusLo X R ex (dualLetter x)]))
      (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ (up ++ [plusLo X R ex (dualLetter x)])) ρ)) → Prop)
    (hP : ∀ s, P s → ∃ σ : SelWord (plusTDatum X R ex), s.1 = (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
      ((𝐓𝐋𝐔).moveSel (𝐫𝐝) (𝐡𝐫) g⁻¹ (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x]
        (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)) [⟨plusLo X R ex x, i⟩])
      (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ (up ++ [plusLo X R ex (dualLetter x)])) ρ) ++
      (σ ++ [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ)
        (plusLo X R ex (dualLetter x)) j])) :
    ∃ Z, (plusTDatum X R ex).selOn (𝐥𝐰) _ P * ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
          (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) ρ
          (Expr.comp (plusWrapPG₁ X R ex x eP (plusRC X R ex x)) (plusWrapPG₂ X R ex x chiE))
          (assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X R ex) ρ _ _ _ μ) 1 1 * Z) =
        (plusTDatum X R ex).selOn (𝐥𝐰) _ P := by
  have hcM := assocGateLabels_consistent ρ _ _ _ μ hc
  have hG : (plusRD X R ex).toMirrors (gateXE eP (plusRC X R ex x) chiE) =
      Expr.comp (plusWrapPG₁ X R ex x eP (plusRC X R ex x)) (plusWrapPG₂ X R ex x chiE) :=
    toMirrors_gateXE _ eP _ chiE
  suffices key : ∀ (E : Expr (plusRD X R ex).withMirrors.signature (wP ++ [])
      ([plusLo X R ex x] ++ (up ++ [plusLo X R ex (dualLetter x)])))
      (_ : (plusRD X R ex).toMirrors (gateXE eP (plusRC X R ex x) chiE) = E)
      (lE : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) E),
      (plusTDatum X R ex).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ E lE →
      CrossAllReads j.val E lE →
      ∃ Z, (plusTDatum X R ex).selOn (𝐥𝐰) _ P * ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
          (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) ρ E lE 1 1 * Z) = (plusTDatum X R ex).selOn (𝐥𝐰) _ P from
    key _ hG _ hcM hreads
  intro E hE lE hcM' hreads'
  subst hE
  obtain ⟨ℓU, hℓU⟩ := SymPlGH.Evaluation.Odd.Record.Expr.exists_labelsMap (plusRD X R ex).embedIdx
    (plusRD X R ex).input_embedIdx (plusRD X R ex).output_embedIdx (gateXE eP (plusRC X R ex x) chiE) lE
  have hcU := ((𝐓𝐋𝐔).cons_mapSig (plusRD X R ex).embedIdx (plusRD X R ex).input_embedIdx
    (plusRD X R ex).output_embedIdx (mat := routeMat (plusCore X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (mat' := 𝐦) (plusRD X R ex).signatureMat_embedIdx (plusTwist X R ex) ρ
    (gateXE eP (plusRC X R ex x) chiE) ℓU).mp (by rw [hℓU]; exact hcM')
  have hval : (𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) ρ ((plusRD X R ex).toMirrors (gateXE eP (plusRC X R ex x) chiE)) lE 1 1 =
    (𝐓𝐋𝐔).typedVal (𝐥𝐰) (routeMat (plusCore X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) ρ (gateXE eP (plusRC X R ex x) chiE) ℓU 1 1 := by
    have h := typedVal_toMirrors (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (𝐥𝐰) (plusCore X R ex) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) ρ
      (gateXE eP (plusRC X R ex x) chiE) ℓU 1 1
    erw [hℓU] at h
    exact h
  have hUn := untwisted_gateXE heP (untwisted_plusRC X R ex x) hchi
  have hcn := (LiftedLetters.liftConsistentNode_iff_typed (plusTypedImage X R ex) (𝐥𝐰) (𝐫𝐝) (𝐡𝐫)
    (plusTwist X R ex) (plusTwist_lawsAct X R ex).one (plusAct X R ex)
    (RecordDatum.one_act (𝐥𝐰) (plusTwist_lawsAct X R ex)) ρ _ hUn ℓU).mp hcU
  have hrT : CrossAllReads j.val (LiftedLetters.typedImage (plusTypedImage X R ex) ρ _ hUn)
      (LiftedLetters.typedLabel (plusTypedImage X R ex) (𝐫𝐝) (𝐡𝐫) ρ _ hUn ℓU) :=
    (crossAllReads_typedImage (plusTypedImage X R ex) (𝐫𝐝) (𝐡𝐫) ρ _ hUn ℓU).mpr
      ((crossAllReads_labelsMap (plusRD X R ex).embedIdx (plusRD X R ex).input_embedIdx
        (plusRD X R ex).output_embedIdx _ ℓU).mp (by rw [hℓU]; exact hreads'))
  have hρ : leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ = (𝐓𝐋𝐔).σ (plusLo X R ex x) * ρ := by
    rw [leftLift, wordPerm_cons, wordPerm_nil, one_mul, plus_σ_dual, inv_inv]
  have hL : leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ (up ++ [plusLo X R ex (dualLetter x)])) ρ = ρ := by
    rw [leftLift, wordPerm_append, wordPerm_append, hU, wordPerm_cons, wordPerm_nil, wordPerm_cons, wordPerm_nil,
      one_mul, one_mul, mul_one, plus_σ_dual, inv_mul_cancel, inv_one, one_mul]
  have hyF : (𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ (up ++ [plusLo X R ex (dualLetter x)])) ρ)
      (plusLo X R ex x) = (𝐓𝐋𝐔).lo ρ (plusLo X R ex x) := by rw [hL]
  have hyD : (𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) (plusLo X R ex (dualLetter x)) =
      (𝐓𝐋𝐔).lo ((𝐓𝐋𝐔).σ (plusLo X R ex x) * ρ) (plusLo X R ex (dualLetter x)) := by rw [hρ]
  obtain ⟨sf, sd, hsf, hsd, hsel⟩ := endSelP_of_eq hyF hyD
    (finCongr (plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ (up ++ [plusLo X R ex (dualLetter x)])) ρ)
      (plusLo X R ex x)).symm
      (finCongr ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x]
        (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)) (plusLo X R ex x))
        ((plusTDatum X R ex).readerAct g⁻¹ ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x]
          (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)) (plusLo X R ex x))
          (finCongr ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x]
            (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)) (plusLo X R ex x)).symm i))))
    (finCongr (plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) (plusLo X R ex (dualLetter x))).symm j)
  have hsj : sd.val = j.val := hsd
  have heq : sf.val = sd.val := hsf.trans (hdiag.trans hsj.symm)
  obtain ⟨ePS, rcS, chiES, h1, h2, h3, h4⟩ := exists_sigma_typedImage_gateXE_plus X R ex x eP (plusRC X R ex x)
    chiE ρ hU heP (untwisted_plusRC X R ex x) hchi
  have e1 : ePS = LiftedLetters.typedImage (plusTypedImage X R ex)
      (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x, plusLo X R ex (dualLetter x)] ρ) eP heP := by
    have h := h1
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact h
  have hePS : ∀ ℓP, (𝐓𝐃).ConsistentNode (𝐥𝐰) ePS ℓP → (𝐓𝐃).unitOf (𝐥𝐰) ePS ℓP = 1 := by
    subst e1; exact hePv
  have hrcS := transfer_sigma (fun u v e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → CrossAllReads j.val e ℓ →
      CrossFac ((𝐓𝐃).selAtO (𝐥𝐰) v (optPos [some j.val, some j.val])) ((𝐓𝐃).unitOf (𝐥𝐰) e ℓ)) h2.symm
    (plusRC_typed_crossFac X R ex x ρ hx hx' j.val)
  have hχS := transfer_sigma (fun u v e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → CrossAllReads j.val e ℓ →
      CrossXFac (𝐥𝐰) (crossLastAt u j.val) (crossFirstAt j.val) e ℓ) h3.symm hχ
  have hΦ := transfer_sigma (fun u v e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → CrossAllReads j.val e ℓ →
      CrossFac ((𝐓𝐃).selAtO (𝐥𝐰) v (crossEndPos v j.val)) ((𝐓𝐃).unitOf (𝐥𝐰) e ℓ)) h4.symm (by
    intro ℓ hcg hrg
    have hr1 := crossAllReads_comp hrg
    have hrc := (crossAllReads_tensor hr1.1).2
    have hF := gateXE_fac (𝐥𝐰) ePS rcS chiES hePS j.val j.val (fun _ => none) ℓ
      (hrcS _ hcg.1.2.1 hrc)
      (fun ℓe he hce => by
        have hre := (crossAllReads_tensor (crossAllReads_castSource _ hr1.2 ℓe he.symm)).1
        obtain ⟨hsq, hfac⟩ := hχS _ hce hre
        exact ⟨fun _ => none, by rw [selAtO_crossFirstAt, selAtO_crossLastAt]; exact hsq,
          by rw [selAtO_crossFirstAt]; exact hfac⟩)
      hcg
    rw [← selAtO_crossEndPos]
    exact hF)
  have hZ : ∃ Z, (𝐓𝐃).selOn (𝐥𝐰) _ P * ((𝐓𝐃).unitOf (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ _ hUn)
      (LiftedLetters.typedLabel (plusTypedImage X R ex) (𝐫𝐝) (𝐡𝐫) ρ _ hUn ℓU) * Z) = (𝐓𝐃).selOn (𝐥𝐰) _ P := by
    refine crossFac_of_absorb ((𝐓𝐃).selOn_mul_selAtO (𝐥𝐰) _ P _ (fun s hs => ?_)) (hΦ _ hcn hrT)
    obtain ⟨σ, hσ⟩ := hP s hs
    obtain ⟨σ', hσ'⟩ := hsel _ s ⟨σ, hσ⟩
    exact subPos_crossEndPos s σ' sf sd hσ' _ (heq.trans hsj) hsj
  obtain ⟨Z', hZ'⟩ := (𝐓𝐋𝐔).typedVal_range_of_typed (plusTypedImage X R ex) (plusTwist_lawsAct X R ex) ρ _ hUn ℓU P
    hZ (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) 1 1
  exact ⟨Z', by rw [hval]; exact hZ'⟩


set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at a crossing wrap by one letter at matched slots** (Lemma 14.51): under the hypotheses of
`plusWrapP_gate_range` with the list `g` of the wrapped disc, the letters of the front being lines and `c₂` the image
of the station `c` under the matching of the dual letter at `j`, the value of the wrap at `c` does not vanish exactly
when the value of the wrapped disc at the lift moved back by the dual letter and the station `c₂` does not. -/
theorem plusWrapP_ne_zero_iff_of_slots (x : Letter) {wP up vd : List (Fin (plusRD X R ex).letters)}
    (eP : OExpr (plusRD X R ex).signature wP wP)
    (chiE : OExpr (plusRD X R ex).signature (wP ++ [plusLo X R ex x]) ([plusLo X R ex x] ++ up))
    (ed : OExpr (plusRD X R ex).signature up vd) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (plusWrapPEM X R ex x eP (plusRC X R ex x) chiE ed))
    (hc : (plusTDatum X R ex).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
      (plusWrapPEM X R ex x eP (plusRC X R ex x) chiE ed) μ)
    (i : Fin ((𝐫𝐝) (plusLo X R ex x))) (j : Fin ((𝐫𝐝) (plusLo X R ex (dualLetter x)))) (tX : TSel (𝐫𝐝))
    (htX : tX.letters = vd)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ([⟨plusLo X R ex x, i⟩] ++ (tX ++ [⟨plusLo X R ex (dualLetter x), j⟩]))
      (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)])) ρ), (plusML X R ex).isLine y.1)
    (c c₂ : Fin (plusML X R ex).blocks)
    (hc₂ : (plusML X R ex).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) (plusLo X R ex (dualLetter x)) j] c = some c₂)
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter x))))
    (hU : wordPerm (𝐓𝐋𝐔).σ up = 1) (heP : Expr.Untwisted (𝐓𝐋𝐔).σ eP) (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE)
    (hePv : ∀ ℓP, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex)
        (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x, plusLo X R ex (dualLetter x)] ρ) eP heP) ℓP →
      (𝐓𝐃).unitOf (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex)
        (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x, plusLo X R ex (dualLetter x)] ρ) eP heP) ℓP = 1)
    (hχ : ∀ ℓχ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex)
        (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) chiE hchi) ℓχ →
      CrossAllReads j.val (LiftedLetters.typedImage (plusTypedImage X R ex)
        (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) chiE hchi) ℓχ →
      CrossXFac (𝐥𝐰) (crossLastAt ((𝐓𝐋𝐔).word (wP ++ [plusLo X R ex x])
          (leftLift (𝐓𝐋𝐔).σ (wP ++ [plusLo X R ex x]) (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ))) j.val)
        (crossFirstAt j.val) (LiftedLetters.typedImage (plusTypedImage X R ex)
          (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) chiE hchi) ℓχ)
    (hreads : CrossAllReads j.val (Expr.comp (plusWrapPG₁ X R ex x eP (plusRC X R ex x)) (plusWrapPG₂ X R ex x chiE))
      (assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X R ex) ρ _ _ _ μ))
    (hdiag : ((plusTDatum X R ex).readerAct (Expr.top ((plusRD X R ex).toMirrors ed) μ.2.2.2.2.2.2.2.1)⁻¹ ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x]
      (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)) (plusLo X R ex x))
      (finCongr ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x]
        (leftLift (𝐓𝐋𝐔).σ (vd ++ [plusLo X R ex (dualLetter x)]) ρ)) (plusLo X R ex x)).symm i)).val = j.val) :
    stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
        (plusWrapPEM X R ex x eP (plusRC X R ex x) chiE ed) μ
        ([⟨plusLo X R ex x, i⟩] ++ (tX ++ [⟨plusLo X R ex (dualLetter x), j⟩]))
        (wrapFront_letters (𝐫𝐝) _ _ i j tX htX) c ≠ 0 ↔
      stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) ((plusRD X R ex).toMirrors ed) μ.2.2.2.2.2.2.2.1 tX htX
        c₂ ≠ 0 :=
  plusWrapP_ne_zero_iff_of_range X R ex x eP (plusRC X R ex x) chiE ed ρ μ hc i j tX htX hl c c₂ hc₂
    (plusWrapP_gate_range X R ex x eP chiE ed ρ μ hc i j _ hx hx' hU heP hchi hePv hχ hreads hdiag _
      (fun _ hs => hs))

end Inj

end SymPlGH.Paper.Section14Record
