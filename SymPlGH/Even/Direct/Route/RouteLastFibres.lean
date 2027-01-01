module

public import SymPlGH.Even.Direct.Route.RouteLastSegment
public import SymPlGH.Evaluation.Odd.Record.Row.RowFLLabels

/-!
# The fibres of the labels of the last letters of the tokens

See Lemmas 14.36 and 14.37 (at the fixed local nodes of the transports the old current of a
transport is the last letter of its input), with Lemma 12.4.

Among the readings of the three segments whose third segment is the legs, then a segment of labels with one list of
values, then the further segments, the reading of the label `ℓ` of that segment has the list of values (`getElem?_
labelsRds_mid`), and the fibre of the label at the value at `k` is the part of the domain where the label is that value
(`foldRel_midFibre`). At the route the segment is the segment of the last letters: at the root token of a node of the
walk the fibre of the value `c` is the part of the domain where the reader index of the last letter of the input
selection of the node is `c` (`routeLastFibre_visit`). When the last letter of the input is the letter `xT` on the
domain, the fibre of the value `a` is the part of the domain where the last letter is the slot `a` of `xT`, and is
empty when `a` is not a reader of `xT` (`routeSlotFibre_visit`, `lastReaderIdx_eq_iff`). The fibre of a slot can also be
placed at the code of the slot (`slotFibreIdx`, `foldRel_slotFibreIdx`, `lastValue_eq_slotLegCode_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FoldDefs FoldRel)

section Mid

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ}
  (markersP : Program Context (List Unit) bits (listBitEncoding unitBitEncoding)) (V : List (Fin r))
  (lab : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Fin r)
  (queryP : Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r))
  (read : ∀ x ℓ (a : Fin (arity x) → Fin q), queryP.run ((x, ℓ), List.ofFn a) = lab x ℓ a)
  (W K Lg Dg Rt : LabelSegment bits q r arity)

set_option hygiene false in
/-- The legs, the segment with one list of values, the further segment, then the root. -/
local notation "𝔉" => (Lg.append ((uniformSegment markersP V lab queryP read).append Dg)).append Rt

/-- **The reading of the label `ℓ` of the middle segment** among the readings of the three segments. -/
theorem getElem?_labelsRds_mid (x : Context) {ℓ : ℕ} (hℓ : ℓ < (markersP.run x).length) :
    (labelsRds W K 𝔉 x)[(W.rdsProgram.run x).length + (K.rdsProgram.run x).length + ((Lg.rdsProgram.run x).length + ℓ)]? =
      some (W.lenP.run x + K.lenP.run x + (Lg.lenP.run x + ℓ), V) := by
  have hA : (W.rdsProgram.run x ++ shiftReadings (W.lenP.run x) (K.rdsProgram.run x)).length =
      (W.rdsProgram.run x).length + (K.rdsProgram.run x).length := by
    rw [List.length_append, length_shiftReadings]
  have hU : ((uniformSegment markersP V lab queryP read).rdsProgram.run x).length = (markersP.run x).length := by
    rw [uniformSegment_rdsP_run, List.length_map, List.length_range]
  unfold labelsRds
  rw [List.getElem?_append_right (by rw [hA]; omega), hA, Nat.add_sub_cancel_left, shiftReadings, List.getElem?_map,
    LabelSegment.append_rdsP_run, List.getElem?_append_left (by
      rw [LabelSegment.append_rdsP_run, List.length_append, length_shiftReadings, LabelSegment.append_rdsP_run,
        List.length_append, length_shiftReadings, hU]; omega),
    LabelSegment.append_rdsP_run, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, shiftReadings,
    List.getElem?_map, LabelSegment.append_rdsP_run, List.getElem?_append_left (by rw [hU]; exact hℓ),
    uniformSegment_rdsP_run, List.getElem?_map, List.getElem?_range hℓ]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
  omega

/-- **The relation of the fibre of the label `ℓ` of the middle segment at the value at `k`**: on the domain, the label
is that value. -/
theorem foldRel_midFibre (x : Context) (dom : (Fin (arity x) → Fin q) → Prop) (rest : FoldDefs r) {ℓ : ℕ}
    (hℓ : ℓ < (markersP.run x).length) {k : ℕ} (hk : k < V.length) (z : Fin (arity x) → Fin q) :
    FoldRel dom (fun _ _ => False) (labelsLab W K 𝔉 x) (fibreDefs id (labelsRds W K 𝔉 x) ++ rest)
        ((thirdFibreBaseProgram W K).run x + valueCount (Lg.rdsProgram.run x) + (ℓ * V.length + k)) z ↔
      dom z ∧ lab x ℓ z = V[k] := by
  obtain ⟨hlen, hget⟩ := List.getElem?_eq_some_iff.mp (getElem?_labelsRds_mid markersP V lab queryP read W K Lg Dg Rt
    x hℓ)
  have hj : k < ((labelsRds W K 𝔉 x)[(W.rdsProgram.run x).length + (K.rdsProgram.run x).length +
      ((Lg.rdsProgram.run x).length + ℓ)]'hlen).2.length := by
    rw [hget]
    exact hk
  have hU : ℓ ≤ ((uniformSegment markersP V lab queryP read).rdsProgram.run x).length := by
    rw [uniformSegment_rdsP_run, List.length_map, List.length_range]
    exact hℓ.le
  have hidx : fibreIdx (labelsRds W K 𝔉 x) ((W.rdsProgram.run x).length + (K.rdsProgram.run x).length +
      ((Lg.rdsProgram.run x).length + ℓ)) k =
      (thirdFibreBaseProgram W K).run x + valueCount (Lg.rdsProgram.run x) + (ℓ * V.length + k) := by
    rw [fibreIdx_last W K Lg (uniformSegment markersP V lab queryP read) Dg Rt x hU,
      valueCount_take_uniform markersP V lab queryP read x ℓ hℓ.le]
    omega
  have hlab : labelsLab W K 𝔉 x (W.lenP.run x + K.lenP.run x + (Lg.lenP.run x + ℓ)) z = lab x ℓ z := by
    rw [labelsLab_last W K Lg (uniformSegment markersP V lab queryP read) Dg Rt x
      (by rw [uniformSegment_lenP_run]; exact hℓ)]
    rfl
  have h := foldRel_fibreDefs id dom (fun _ _ => False) (labelsLab W K 𝔉 x) (labelsRds W K 𝔉 x) hlen hj z
  rw [hidx] at h
  simp only [hget, hlab, id] at h
  have hlt : (thirdFibreBaseProgram W K).run x + valueCount (Lg.rdsProgram.run x) + (ℓ * V.length + k) <
      (fibreDefs id (labelsRds W K 𝔉 x)).length := by
    have hget' := getElem?_fibreDefs id (labelsRds W K 𝔉 x) hlen hj
    rw [hidx] at hget'
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hget'
    simp at hget'
  rw [foldRel_append_of_lt dom _ _ _ rest hlt, h]

end Mid

section SlotFibre

variable {n q r N : ℕ} {readers : Fin n → ℕ} (hs : Fintype.card (Σ a : Fin n, Fin (readers a)) ≤ r)

/-- **The last leg of a selection of length `m + 1` is the code of a slot exactly when its letter at `m` is that
slot.** -/
theorem lastValue_eq_slotLegCode_iff (dl : Fin r) {tu : TSel readers} {m : ℕ} (hlen : tu.length = m + 1)
    (s : Σ a : Fin n, Fin (readers a)) : lastValue hs dl tu = slotLegCode hs s ↔ tu[m]? = some s := by
  have hm : m < tu.length := by omega
  have hl : tu.getLast? = tu[m]? := by
    rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel]
  rw [lastValue, hl, List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some, Option.some.injEq]
  exact ⟨fun h => slotLegCode_injective hs h, fun h => by rw [h]⟩

end SlotFibre

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  SmallToks ntok WRes wgRsBits)

section LastFibres

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (hq : (C.datum f conj).slotWidth ≤ q) {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d)
  (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (X : CompressedExpansion (C₀.datum f conj).signature) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  {Context : Type} (arity : Context → ℕ)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j)

set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island arity RW harity x

variable {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {lawsT : (C.datum f conj).Laws}
  {MT : MoritaLines (C.datum f conj) lawsT} {hsizeT : ∀ b, 0 < MT.size b} (Tb : EvenTables MT hsizeT Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (leafRP leafOP : Program (WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) d ×
      WFrame (LiftSt (Equiv.Perm V) (C.datum f conj).Perms)
        (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))))
    (WRes (Fin MT.blocks → Tb.Entry) (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))))
    (prodBitEncoding (wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d)
      (wgFrBits (liftStBits (C.datum f conj) (Equiv.Perm V)) (aToksBits (C.datum f conj) (Equiv.Perm V))))
    (wgRsBits (aToksBits (C.datum f conj) (Equiv.Perm V)) Tb LB))
  (islandColP : Program (WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) d ×
      (WFrame (LiftSt (Equiv.Perm V) (C.datum f conj).Perms)
        (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))) ×
      List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V)))) (Fin MT.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d)
      (prodBitEncoding (wgFrBits (liftStBits (C.datum f conj) (Equiv.Perm V))
        (aToksBits (C.datum f conj) (Equiv.Perm V))) (aToksBits (C.datum f conj) (Equiv.Perm V)))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (bits : BitEncoding Context)
  (envInP : Program (Context × List (Fin d))
    (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding bits (listBitEncoding (finBitEncoding d)))
    (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj) (d := d)))
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ}
  (code₀ : (C₀.datum f conj).Perms ↪ Fin d₀) (Cw ew By Kd r : ℕ) (hd : d ≤ r)
  (hs : Fintype.card (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a)) ≤ r) (dl : Fin r)
  (eSl : BitEncoding (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a)))
  (codesP : Program (Context × List (Fin q)) (List (Fin d)) (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    (listBitEncoding (finBitEncoding d)))


set_option hygiene false in
/-- The program of the last letter at the typed datum of the route. -/
local notation "𝕃" => tdLastP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) readers
  hreaders un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X letterP letter_run code code₀
  (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act) Cw ew r hs dl eSl

set_option hygiene false in
/-- The labels of the last letters. -/
local notation "𝕝" => routeLastLab C f conj s C₀ act readers hreaders code X carries arity Tb LB Gl un hun leafRP
  leafOP islandColP islandTokProgram bits envInP letterP letter_run code₀ Cw ew r hs dl eSl codesP

variable (hunlo : ∀ l a, un ((routeLiftedU C f conj s C₀).lo l a) = a)
  (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)

set_option hygiene false in
/-- The walk at the typed datum at every context. -/
local notation "𝕋𝔻" => ∀ x, RouteLegTD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island RW Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP letter_run
  code₀ Cw ew hunlo hS hτ x

set_option hygiene false in
/-- The selection algebras of the walk of the text at a context are those of the walk at the typed datum. -/
local notation "𝕙" x => funext (RouteLegTD.hAL (TD x))

set_option hygiene false in
/-- The visited nodes of the walk at the tuples of the route. -/
local notation "𝕌" x => RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
  (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (fun z => ((RW x).AL z).Sel) d

variable (W K Lg Dg Rt : LabelSegment bits q r arity)

/-- **The fibre of the value `c` of the label of the last letters at the root token of a node of the
walk** (Lemmas 12.4, 14.36 and 14.37): among the definitions of a fold starting with the fibres of
the readings of the three
segments, the third segment the legs, the last letters, a further segment and the root, it is the part of the domain
where the reader index of the last letter of the input selection of the node is `c`. -/
theorem routeLastFibre_visit (TD : 𝕋𝔻)
    (hcodes : ∀ x a, (𝔻 x) a → codesP.run (x, List.ofFn a) = List.ofFn ((RW x).cz ((𝕔 x) a)))
    {α : Type} {eα : BitEncoding α} (toksP : Program Context (List α) bits (listBitEncoding eα)) (x : Context)
    (rest : FoldDefs r) {v₁ : 𝕌 x} {t : ℕ}
    (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries island (RW x).root v₁
      t) (ht : EvenProg.rootAt t v₁.node < (toksP.run x).length) (c : Fin r) (z : Fin (arity x) → Fin q)
    (hz : (𝔻 x) z) :
    FoldRel (𝔻 x) (fun _ _ => False)
        (labelsLab W K ((Lg.append ((lastSeg C f conj s C₀ act readers hreaders code X carries arity Tb LB Gl un hun
          leafRP leafOP islandColP islandTokProgram bits envInP letterP letter_run code₀ Cw ew r hs dl eSl codesP
          toksP).append Dg)).append Rt) x)
        (fibreDefs id (labelsRds W K ((Lg.append ((lastSeg C f conj s C₀ act readers hreaders code X carries arity Tb LB
          Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP letter_run code₀ Cw ew r hs dl eSl codesP
          toksP).append Dg)).append Rt) x) ++ rest)
        ((thirdFibreBaseProgram W K).run x + valueCount (Lg.rdsProgram.run x) + (EvenProg.rootAt t v₁.node * r + c)) z ↔
      lastReaderIdx hs dl (((RW x).AL ((𝕔 x) z)).den (v₁.σ ((𝕔 x) z))) = c := by
  have hℓ : EvenProg.rootAt t v₁.node < ((legMarkersProgram 1 toksP).run x).length := by
    rw [length_legMarkersP_run, Nat.mul_one]
    exact ht
  have h := foldRel_midFibre (legMarkersProgram 1 toksP) (List.finRange r) (𝕝)
    ((ofFiniteDomain (finBitEncoding r) (finBitEncoding r) (slotReaderIdx hs dl)).comp (legQueryProgram 1 codesP (𝕃)))
    (fun x ℓ a => by rw [Program.comp_run, legQueryProgram_run, ofFiniteDomain_run]; rfl) W K Lg Dg Rt x (𝔻 x) rest hℓ
    (k := c) (by rw [List.length_finRange]; exact c.2) z
  simp only [List.length_finRange, List.getElem_finRange, Fin.cast_mk, Fin.eta] at h
  have hv' := RowVisitsAt.comap (𝕔 x) hv
  have e := routeLastLab_visit C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP
    letter_run code₀ Cw ew r hs dl eSl codesP hunlo hS hτ TD hcodes x hv' z hz
  unfold lastSeg
  rw [h]
  dsimp only [RowVisit.comap] at e
  rw [e]
  simp only [hz, true_and]

/-- **The fibre of a slot of the end letter at the root token of a node of the walk** (Lemmas 14.36 and 14.37,
at the fixed local nodes of the transports, the hypothesis `hFA` of `routeLeaves_tableT` at the slot bases
`base + t r`): when the last letter
of the input selection of the node is the letter `xT`, the fibre of the value `a` of the label of the token is the
part of the domain where `a` is a reader of `xT` and the last letter is the slot `a` of `xT` (`lastReaderIdx_eq_iff`).
-/
theorem routeSlotFibre_visit (TD : 𝕋𝔻)
    (hcodes : ∀ x a, (𝔻 x) a → codesP.run (x, List.ofFn a) = List.ofFn ((RW x).cz ((𝕔 x) a)))
    {α : Type} {eα : BitEncoding α} (toksP : Program Context (List α) bits (listBitEncoding eα)) (x : Context)
    (rest : FoldDefs r) {v₁ : 𝕌 x} {t : ℕ}
    (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries island (RW x).root v₁
      t) (ht : EvenProg.rootAt t v₁.node < (toksP.run x).length) (xT : Fin (C₀.datum f conj).letters)
    (a : ℕ) (ha : a < r) (z : Fin (arity x) → Fin q) (hz : (𝔻 x) z)
    (hlast : (((RW x).AL ((𝕔 x) z)).den (v₁.σ ((𝕔 x) z))).getLast?.map Sigma.fst = some xT) :
    FoldRel (𝔻 x) (fun _ _ => False)
        (labelsLab W K ((Lg.append ((lastSeg C f conj s C₀ act readers hreaders code X carries arity Tb LB Gl un hun
          leafRP leafOP islandColP islandTokProgram bits envInP letterP letter_run code₀ Cw ew r hs dl eSl codesP
          toksP).append Dg)).append Rt) x)
        (fibreDefs id (labelsRds W K ((Lg.append ((lastSeg C f conj s C₀ act readers hreaders code X carries arity Tb LB
          Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP letter_run code₀ Cw ew r hs dl eSl codesP
          toksP).append Dg)).append Rt) x) ++ rest)
        ((thirdFibreBaseProgram W K).run x + valueCount (Lg.rdsProgram.run x) + EvenProg.rootAt t v₁.node * r + a) z ↔
      ∃ h : a < readers xT,
        lastValue hs dl (((RW x).AL ((𝕔 x) z)).den (v₁.σ ((𝕔 x) z))) = slotLegCode hs ⟨xT, ⟨a, h⟩⟩ := by
  rw [Nat.add_assoc ((thirdFibreBaseProgram W K).run x + valueCount (Lg.rdsProgram.run x))]
  exact (routeLastFibre_visit (hs := hs) (dl := dl) (eSl := eSl) (W := W) (K := K) (Lg := Lg) (Dg := Dg) (Rt := Rt)
    (TD := TD) (hcodes := hcodes) (toksP := toksP) (x := x) (rest := rest) (hv := hv) (ht := ht) (c := ⟨a, ha⟩)
    (z := z) (hz := hz)).trans (lastReaderIdx_eq_iff hs dl hlast a ha)

end LastFibres

end SymPlGH.Record.Direct
