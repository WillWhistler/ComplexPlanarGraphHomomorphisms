module

public import SymPlGH.Even.Direct.Route.RouteHandleInst
public import SymPlGH.Even.Direct.Route.RouteHandleRep
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandLifted
public import SymPlGH.Even.Direct.Typed.TypedCoreNodes
public import SymPlGH.Even.Direct.Route.RouteWordLines
public import SymPlGH.Even.Direct.Route.RouteOccHandle
public import SymPlGH.Even.Direct.Route.RouteIslandHandle
public import SymPlGH.Even.Direct.RouteCore.RouteCoreTyped
public import SymPlGH.Even.Direct.RailCap
public import SymPlGH.Even.Direct.LabelledTextLifts
public import SymPlGH.Evaluation.Odd.Record.Row.RowBankLifted
public import SymPlGH.Evaluation.Odd.Record.LiftedReadRows
public import SymPlGH.Evaluation.Odd.Record.Row.RowIdentities

/-!
# The leaves of the walk at the lifts at the typed datum represent their rows

Lemma 14.37, at the lifts of the letters (Section 14): the leaf hypothesis of the evaluator at the lifts (`hleaf` of
`entry_value_at`) at the handle of the
blocks of the walk at the typed datum, with the handles of the occurrences (`routeOccH`), of the island cores
(`routeIH`) and of the readers (`routeRdH`), over the expansion with unread rail caps.

The walk reaches every leaf at a frame where its flow condition holds. A flow condition fit for the leaves
(`RouteLeafFlow`) gives there the selected parts kept and the line letters of the port words of the node
(`NodeLines`); at a word node outside the island cores its expansion over the datum, the untwisted expansion of line
letters of a table entry and the condition of the word handle (`WordBlockFacts`), the condition of the word handle on
the moved input and the typed letters of the input word on it; at an island core an untwisted expansion with one input
letter, the form of an island core and the probe words of its typed node (`CoreFacts`) and the typed letters of the
output word on its output; and the rows in the lines.

On such a frame every leaf represents its row (`routeHLeaf`, by `routeHL_rep`). An occurrence is represented by the
handle of the occurrences where its table holds the rows of the consistent occurrences keeping their selected parts with
line output letters (`routeOccOK`, `routeHL_occ`). A block read by the readers is represented by the handle of the
readers where the table of the occurrences read at their output holds the rows of the consistent ones with line output
letters (`routeOccROK`, `routeHL_rd`). A word node is represented by the word handle at the typed datum
(`routeHL_word`): its identities, read cups and read caps are untwisted by the mate law (`untwisted_readCup`,
`untwisted_readCap`), and a word node whose expansion is its expansion over the datum has the same turn coordinates
over the expansion with unread rail caps (`turnCoords_datumExpansionAt`). An island core is represented by its hook
(`routeHL_isl`). The tables hold these rows on every ledger paying the coefficients of the rows of the occurrences
(`route_occ_rep`) and of the occurrences read at their output (`route_occ_read_rep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The read cups and caps of the datum are untwisted -/

section Untwisted

variable {H : Type} [Group H]

variable {L : ExactFieldPresentation} {R : RecordDatum L} (τ : Fin R.letters → H) (lo' : Letter → Fin R.letters)
  (hdual : ∀ a, lo' (dualLetter a) = R.dual (lo' a)) (hτ : ∀ a, τ (lo' (dualLetter a)) = (τ (lo' a))⁻¹)

include hτ in
/-- **The cup of a letter of the datum is untwisted** under the mate law: the permutations of a letter and of its
dual are inverse. -/
theorem untwisted_letterCupOf (a : Letter) :
    SymPlGH.Evaluation.Odd.Record.Expr.Untwisted τ (letterCupOf lo' hdual a) := by
  unfold letterCupOf
  rw [untwisted_castTarget, untwisted_castSource]
  show wordPerm τ (R.signature.input (datumCup R (lo' a))) = wordPerm τ (R.signature.output (datumCup R (lo' a)))
  rw [datumCup_input, datumCup_output, ← hdual]
  simp only [wordPerm_nil, wordPerm_cons, one_mul, hτ, inv_mul_cancel]

include hτ in
/-- **The cap of a letter of the datum is untwisted** under the mate law. -/
theorem untwisted_letterCapOf (a : Letter) :
    SymPlGH.Evaluation.Odd.Record.Expr.Untwisted τ (letterCapOf lo' hdual a) := by
  unfold letterCapOf
  rw [untwisted_castTarget, untwisted_castSource]
  show wordPerm τ (R.signature.input (datumCap R (lo' a))) = wordPerm τ (R.signature.output (datumCap R (lo' a)))
  rw [datumCap_input, datumCap_output, ← hdual]
  simp only [wordPerm_nil, wordPerm_cons, one_mul, hτ, mul_inv_cancel]

include hτ in
/-- **The read cup of a word is untwisted** under the mate law. -/
theorem untwisted_readCup (w : Word) :
    SymPlGH.Evaluation.Odd.Record.Expr.Untwisted τ (readCup lo' (letterCupOf lo' hdual) w) :=
  ⟨untwisted_wordCup τ lo' _ (untwisted_letterCupOf τ lo' hdual hτ) w, untwisted_readsOn τ _⟩

include hτ in
/-- **The read cap of a word is untwisted** under the mate law. -/
theorem untwisted_readCap (w : Word) :
    SymPlGH.Evaluation.Odd.Record.Expr.Untwisted τ (readCap lo' (letterCapOf lo' hdual) w) :=
  ⟨untwisted_readsOn τ _, untwisted_wordCap τ lo' _ (untwisted_letterCapOf τ lo' hdual hτ) w⟩

variable (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo') (v.map lo'))) (ws : WordProgram)

include hτ in
/-- **An identity, a read cup or a read cap of the expansion over the datum is untwisted** under the mate law. -/
theorem untwisted_portNode {c : CExpr R.signature}
    (hc : (∃ w, c = .identity w) ∨ (∃ w, c = .cup w) ∨ (∃ w, c = .cap w)) {E : Σ u v, OExpr R.signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars (datumExpansion lo' hdual table) ws c = some (E, ps)) :
    SymPlGH.Evaluation.Odd.Record.Expr.Untwisted τ E.2.2 := by
  rcases hc with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · simp only [CExpr.expandVars, datumExpansion, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    trivial
  · simp only [CExpr.expandVars, datumExpansion, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    exact untwisted_readCup τ lo' hdual hτ _
  · simp only [CExpr.expandVars, datumExpansion, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    exact untwisted_readCap τ lo' hdual hτ _

/-- **Over the expansion with unread rail caps a word node with its expansion over the datum has its turn
coordinates**: only a cap of a rail word differs, and there the expansions differ. -/
theorem turnCoords_datumExpansionAt (rail : Letter → Bool) {c : CExpr R.signature} (hw : IsWordNode c)
    (hX : CExpr.expandVars (datumExpansionAt lo' hdual rail table) ws c =
      CExpr.expandVars (datumExpansion lo' hdual table) ws c) :
    turnCoords (datumExpansionAt lo' hdual rail table) (letterCupOf lo' hdual) ws c =
      turnCoords (datumExpansion lo' hdual table) (letterCupOf lo' hdual) ws c := by
  cases c with
  | cap q =>
      have he : wordCapAt lo' (letterCapOf lo' hdual) rail (portWordAt ws q) =
          readCap lo' (letterCapOf lo' hdual) (portWordAt ws q) := by
        simpa [CExpr.expandVars, datumExpansionAt, datumExpansion] using hX
      simp only [turnCoords, datumExpansionAt, datumExpansion, he]
  | identity _ => rfl
  | cup _ => rfl
  | table l s t =>
      simp only [turnCoords, datumExpansionAt, datumExpansion]
      cases table l (portWordAt ws s) (portWordAt ws t) <;> rfl
  | occ _ => exact hw.elim
  | read _ => exact hw.elim
  | select _ => exact hw.elim
  | comp _ _ => exact hw.elim
  | tensor _ _ => exact hw.elim

end Untwisted

/-! ## The coordinates and the turns at a word node -/

section Coords

variable {n : ℕ} {S : CouponSignature n}

/-- At a word node the coordinates fixed at the word nodes are its turn slots. -/
theorem wordCoords_of_word (ws : WordProgram) (X : CompressedExpansion S) (wp : CExpr S → List ℕ) {c : CExpr S}
    (hw : IsWordNode c) : wordCoords ws X wp c = wp c := by
  cases c <;> first | rfl | exact hw.elim

/-- At a word node the turn tuple read from an oracle is the slots of its value at the offset. -/
theorem oracleTurns_of_word {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ}
    (hr : ∀ a, R.readerCount a ≤ d) (A : SelAlg R) (O : ℕ → A.Sel) {c : CExpr S} (hw : IsWordNode c) (off : ℕ) :
    oracleTurns hr A O c off = selTurns hr (A.den (O off)) := by
  cases c <;> first | rfl | exact hw.elim

end Coords

/-! ## The facts of the leaves -/

section Facts

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} (M : MoritaLines RT laws)
  {R₀ : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (A : H → Matrix RT.Reg RT.Reg L.K) (act : H → RT.Perms → RT.Perms) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram)

variable (mat) in
/-- **The selected parts kept and the line letters of the port words of a node**: its expansion keeps the selected
parts at the lifts and the letters of its input and output words are lines at every lift. -/
def NodeLines (c : CExpr R₀.signature) : Prop :=
  ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    T.KeepsSelL readers hreaders couponOutL laws mat A act E.2.2 ∧ (∀ (l : H), ∀ a ∈ E.1, M.isLine (T.lo l a)) ∧
      ∀ (l : H), ∀ a ∈ E.2.1, M.isLine (T.lo l a)

variable (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a))
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))

/-- **The facts of a word node read by the word handle** at a right lift and an offset: its expansion is its expansion
over the datum, a table entry has an untwisted expansion whose letters are lines at every lift, and the condition `Qw`
of the word handle holds. -/
def WordBlockFacts (Qw : CExpr R₀.signature → H → ℕ → Prop) (c : CExpr R₀.signature) (ρ : H) (off : ℕ) : Prop :=
  IsWordNode c →
    CExpr.expandVars X ws c = CExpr.expandVars (datumExpansion lo₀ hd₀ table₀) ws c ∧
      (∀ (l : ℕ) (s t : ℕ × Bool), c = .table l s t → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
        CExpr.expandVars X ws c = some (E, ps) →
          SymPlGH.Evaluation.Odd.Record.Expr.Untwisted T.σ E.2.2 ∧ LineL M T E.2.2) ∧
      Qw c ρ off

variable [Fintype H] in
/-- **The facts of an island core** at a right lift: an untwisted expansion with one input letter, the form of an
island core and the probe words of its typed node. -/
def CoreFacts (I : T.CouponImage mat) (tl : Letter → H → Letter) (isIslandC : CExpr R₀.signature → Bool)
    (closeL localL stripL leafL : ℕ → Bool) (c : CExpr R₀.signature) (ρ : H) : Prop :=
  isIslandC c = true →
    (∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      SymPlGH.Evaluation.Odd.Record.Expr.Untwisted T.σ E.2.2 ∧ E.1.length = 1) ∧
    IslandCoreC closeL localL stripL leafL (typedCExpr T X.letterOf I ws (EvenProg.outPC T X ws) ρ c) ∧
    ProbeWords (typedProgram T X.letterOf tl ws) (isLocalC closeL localL) (isStripC stripL)
      (typedCExpr T X.letterOf I ws (EvenProg.outPC T X ws) ρ c)

end Facts

/-! ## The tables of the occurrences at the route -/

section Tables

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  {R₀ : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (W : WordLines M) (A : H → Matrix RT.Reg RT.Reg L.K) (act : H → RT.Perms → RT.Perms)

variable (M mat) in
/-- **The condition of the table of the occurrences at the route** (Lemma 14.37): the label of the coupon is
consistent at the right lift, the coupon keeps the selected parts at the lifts and the letters of its output word are
lines at every lift. -/
def routeOccOK (k : Fin R₀.signature.coupons) (g : RT.Perms) (ρ : H) (_h : RT.Perms) (_s : H)
    (_tu : List (Σ a : Fin R₀.letters, Fin (readers a))) : Prop :=
  RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R₀.signature) k) g ∧
    T.KeepsSelL readers hreaders couponOutL laws mat A act
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R₀.signature) k) ∧
    ∀ (l : H), ∀ a ∈ R₀.signature.output k, M.isLine (T.lo l a)

variable (M mat) in
/-- **The condition of the table of the occurrences read at their output at the route** (Lemma 14.37): the labels of
the composite are consistent at the right lift and the letters of its output word are lines at every lift. -/
def routeOccROK (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
    (ρ : H) (_tu : TSel readers) : Prop :=
  RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (occReadExpr k ls hv) ℓ ∧
    ∀ (l : H), ∀ a ∈ ls, M.isLine (T.lo l a)

variable (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders)
  {N : ℕ} (rep : Fin N → M.FullRow)
  (hbank : ∀ (g₁ : RT.Perms) (t₁ : H) (g₂ : RT.Perms) (t₂ : H) (x₀ z₀ x z : M.UnitIdx) (μ : L.K),
    InRowBank rep (μ • M.fullBankVecM (storedList RT A g₁ t₁) (storedList RT A g₂ t₂) x₀ z₀ x z))

include hA hT hR hbank in
/-- **The rows of the consistent occurrences with line output letters keeping their selected parts are in the
lines**, at every key of the table of the occurrences at the route (`inLines_fullRowOfL` at a coupon). -/
theorem routeOcc_inLines (k : Fin R₀.signature.coupons) (g : RT.Perms) (ρ : H) (h : RT.Perms) (s : H)
    (tu : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks)
    (eu : tu.map Sigma.fst = R₀.signature.input k)
    (ev : (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders couponOutL) k g ρ h
      tu).map Sigma.fst = R₀.signature.output k)
    (hok : routeOccOK M T readers hreaders couponOutL mat A act k g ρ h s tu) :
    InLines rep (W.fullRowOfL T readers hreaders mat A hsize ρ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h s tu
      (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders couponOutL) k g ρ h tu) eu ev
      col) := by
  obtain ⟨hc, hks, hl⟩ := hok
  have hlv := T.isLine_of_mem_selWord readers hreaders _ (fun a ha l => hl l a (ev ▸ ha))
    (leftLift T.σ (R₀.signature.output k) ρ)
  exact W.inLines_fullRowOfL T readers hreaders hsize hA hT hR rep hbank ρ
    (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h s tu _ eu ev col hc hks hlv rfl

variable {Tb} in
include hA hT hR in
/-- **The table of the occurrences at the route holds the rows of its keys** on every ledger paying the coefficients of
the rows of the occurrences (`EvenProg.occRep_of_couponScales`, by `routeOcc_inLines`): the hypothesis `hrep` of the
handle of the occurrences at the condition `routeOccOK`, at the full rows at the lifts. -/
theorem route_occ_rep
    (hrows : ∀ (g₁ : RT.Perms) (t₁ : H) (g₂ : RT.Perms) (t₂ : H) (x₀ z₀ x z : M.UnitIdx) (μ : L.K),
      InRowBank Tb.rep (μ • M.fullBankVecM (storedList RT A g₁ t₁) (storedList RT A g₂ t₂) x₀ z₀ x z))
    (hpay : ∀ c ∈ couponScales (fun ρ {_u _v} e ℓ h s tu tv eu ev col =>
        W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev col) Tb.rep,
      ∃ a : Λ, ((val a : L.Kˣ) : L.K) = c) :
    ∀ (k : Fin R₀.signature.coupons) (g : RT.Perms) (ρ : H) (h : RT.Perms) (s : H)
      (tu : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks)
      (eu : tu.map Sigma.fst = R₀.signature.input k)
      (ev : (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders couponOutL) k g ρ h
        tu).map Sigma.fst = R₀.signature.output k), routeOccOK M T readers hreaders couponOutL mat A act k g ρ h s tu →
      ∃ x : Tb.Entry, Tb.Represents x (W.fullRowOfL T readers hreaders mat A hsize ρ
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h s tu
        (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders couponOutL) k g ρ h tu) eu ev
        col) :=
  EvenProg.occRep_of_couponScales Tb T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders couponOutL) _
    (routeOccOK M T readers hreaders couponOutL mat A act) hpay
    (routeOcc_inLines T readers hreaders couponOutL W A act hA hT hR Tb.rep hrows)

variable {Tb} in
include hA hT hR in
/-- **The table of the occurrences read at their output at the route holds the rows of its keys** on every ledger
paying their coefficients (`occReadRep_of_scales`): the rows are in the lines (`inLines_fullRowOfL` at the composite,
which keeps the selected parts as a composite read by a layer of readers, `keepsSelL_comp_reads`); the hypothesis
`hrepR` of the handle of the readers at the condition `routeOccROK`, at the full rows at the lifts. -/
theorem route_occ_read_rep
    (hcl : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hrows : ∀ (g₁ : RT.Perms) (t₁ : H) (g₂ : RT.Perms) (t₂ : H) (x₀ z₀ x z : M.UnitIdx) (μ : L.K),
      InRowBank Tb.rep (μ • M.fullBankVecM (storedList RT A g₁ t₁) (storedList RT A g₂ t₂) x₀ z₀ x z))
    (hpay : ∀ c ∈ occReadScales (fun ρ {_u _v} e ℓ h s tu tv eu ev col =>
        W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev col) Tb.rep,
      ∃ a : Λ, ((val a : L.Kˣ) : L.K) = c) :
    ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
      (ρ : H) (tu : TSel readers) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k)
      (ev : (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls),
      routeOccROK M T readers mat A act k ls hv ℓ ρ tu →
      ∃ x : Tb.Entry, Tb.Represents x (W.fullRowOfL T readers hreaders mat A hsize ρ (occReadExpr k ls hv) ℓ 1 1 tu
        (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu) eu ev col) :=
  occReadRep_of_scales Tb R₀ T readers hreaders couponOutL _ (routeOccROK M T readers mat A act) hpay
    fun k ls hv ℓ ρ tu col eu ev hok =>
      W.inLines_fullRowOfL T readers hreaders hsize hA hT hR Tb.rep hrows ρ _ ℓ 1 1 tu _ eu ev col hok.1
        (T.keepsSelL_comp_reads hcl hA hT hR _ _ (by subst hv; exact isReads_readsOn _))
        (T.isLine_of_mem_selWord readers hreaders _ (fun a ha l => hok.2 l a (ev ▸ ha)) _)
        (by rw [LiftedLetters.moveSel_one])

end Tables

/-! ## The leaves at the typed datum -/

section Leaves

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOut k g su).letters = RT.signature.output k)
  (W : WordLines M) (A : H → Matrix RT.Reg RT.Reg L.K) (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons

/-- The coupon outputs at the lifts read from the coupon outputs of the typed datum. -/
local notation "OUTL" => (couponOutLOf T readers hreaders un hun I couponOut)

/-- The full rows at the lifts, the rows of the walk. -/
local notation "ROWL" => fun ρ {_u _v} e ℓ h s tu tv eu ev c =>
  W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev c

/-! ### The occurrences -/

section Occ

/-- **The handle of the occurrences represents the row at the lifts of an occurrence** at a consistent labelling
agreeing with the tuple of an expansion keeping its selected parts with line output letters (`routeOccH_rep`): the
table condition `routeOccOK` holds at the label decoded from the tuple, which is the label of the occurrence. -/
theorem routeHL_occ
    (hrep : ∀ (k : Fin R₀.signature.coupons) (g : RT.Perms) (ρ : H) (h : RT.Perms) (s : H)
      (tu : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks)
      (eu : tu.map Sigma.fst = R₀.signature.input k)
      (ev : (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders OUTL) k g ρ h
        tu).map Sigma.fst = R₀.signature.output k), routeOccOK M T readers hreaders OUTL mat A act k g ρ h s tu →
      ∃ x : Tb.Entry, Tb.Represents x (W.fullRowOfL T readers hreaders mat A hsize ρ
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h s tu
        (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders OUTL) k g ρ h tu) eu ev
        col))
    (X : CompressedExpansion R₀.signature) (ws : WordProgram) {c : CExpr R₀.signature}
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps)) (ρ : H)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2)
    (hcon : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ)
    (hs : T.KeepsSelL readers hreaders OUTL laws mat A act E.2.2)
    (hlv : ∀ (l : H), ∀ a ∈ E.2.1, M.isLine (T.lo l a)) (y : List (Fin d)) (hy : Agrees code hrL E.2.2 ℓ ps y)
    (off : ℕ) (h : RT.Perms) (s : H) (σ : (AL).Sel) (eu : ((AL).den σ).map Sigma.fst = E.1)
    (tv : List (Σ a : Fin R₀.letters, Fin (readers a))) (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks)
    (htv : tv = T.outSelL readers hreaders OUTL ρ E.2.2 ℓ
      (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) ((AL).den σ))) :
    ∀ k, c = .occ k →
      Tb.Represents (routeOccH Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons OUTL ROWL
          (routeOccOK M T readers hreaders OUTL mat A act) hrep code c y off ρ h s σ col)
        (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ h s ((AL).den σ) tv eu ev col) := by
  intro k hk
  subst hk
  refine routeOccH_rep Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons OUTL ROWL
    (routeOccOK M T readers hreaders OUTL mat A act) hrep code hrL X ws k hE ℓ y hy off ρ h s σ eu tv ev col htv ?_
  intro g hg
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, rfl⟩ := hE
  unfold Agrees at hy
  rcases hy with _ | ⟨hp, hrest⟩
  rcases hrest
  simp only [SymPlGH.Evaluation.Odd.Record.Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at hp
  subst hp
  simp only [List.head?_cons, Option.bind_some, SymPlGH.Evaluation.Odd.Record.Expr.decodePerm_code,
    Option.some.injEq] at hg
  subst hg
  exact ⟨hcon, hs, hlv⟩

end Occ

/-! ### The blocks read by the readers -/

section Read

variable (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  (couponSel : CouponSelL laws couponOut carries M.isLine)
  (hbankT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT)
    (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
    RT.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
    sv = outSel couponOut e ℓ (SelWord.move h su) → InLines Tb.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
  (hleafT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT)
    (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
    e.IsLeaf carries → RT.ConsistentNode laws e ℓ → LineExpr M e →
    sv = outSel couponOut e ℓ (SelWord.move h su) →
      Tb.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))

include couponLetters couponSel hbankT hleafT in
/-- **The handle of the readers represents the row at the lifts of a block read by the readers** at the label and the
twist `1` (`routeRdH_rep`), on an input of the input word, at a consistent labelling agreeing with the tuple of an
expansion with line letters on its port words: the output of a layer of readers is the output of its typed image at the
coupon outputs read from the typed datum, and the table condition `routeOccROK` holds at a block reading an occurrence
at its output, whose output word is the output word of the block. -/
theorem routeHL_rd
    (hrepR : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
      (ρ : H) (tu : TSel readers) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k)
      (ev : (T.outSelL readers hreaders OUTL ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls),
      routeOccROK M T readers mat A act k ls hv ℓ ρ tu →
      ∃ x : Tb.Entry, Tb.Represents x (W.fullRowOfL T readers hreaders mat A hsize ρ (occReadExpr k ls hv) ℓ 1 1 tu
        (T.outSelL readers hreaders OUTL ρ (occReadExpr k ls hv) ℓ tu) eu ev col))
    (X : CompressedExpansion R₀.signature) (ws : WordProgram)
    (carriesC : Fin R₀.signature.coupons → Bool) (isIslandC : CExpr R₀.signature → Bool) (hA : TwistLaws RT A act)
    (hact : ∀ g, act 1 g = g) {c : CExpr R₀.signature} (hrb : IsReaderBlock carriesC isIslandC c)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps)) (ρ : H)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2) (y : List (Fin d))
    (hy : Agrees code hrL E.2.2 ℓ ps y)
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ)
    (hlu : ∀ (l : H), ∀ a ∈ E.1, M.isLine (T.lo l a)) (hlv : ∀ (l : H), ∀ a ∈ E.2.1, M.isLine (T.lo l a))
    (off : ℕ) (τ : (AL).Sel) (eu : ((AL).den τ).map Sigma.fst = E.1)
    (ev : (T.outSelL readers hreaders OUTL ρ E.2.2 ℓ ((AL).den τ)).map Sigma.fst = E.2.1) (col : Fin M.blocks) :
    Tb.Represents (routeRdH Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons couponOut carries leaf I OUTL ROWL
        (routeOccROK M T readers mat A act) hrepR code c y off ρ τ col)
      (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ 1 1 ((AL).den τ) _ eu ev col) := by
  refine routeRdH_rep Tb R₀ T readers hreaders un hun act P D hunlo hS hcons couponOut carries leaf I OUTL W A
    (routeOccROK M T readers mat A act) hrepR code couponLetters couponSel hbankT hleafT X ws carriesC isIslandC hA hact
    hrL hrb hE ρ ℓ y hy hc hlu off τ eu ev ?_ ?_ col
  · intro ls ℓ' hls
    exact selWord_outSelL_couponOutLOf T readers hreaders un hun hunlo I couponOut couponLetters ρ (readsOn ls)
      (untwisted_readsOn T.σ ls) ℓ' ((AL).den τ) hls
  · intro k ls hv ℓ' hck hcl
    refine ⟨hcl, fun l a ha => hlv l a ?_⟩
    subst hck
    simp only [CExpr.expandVars] at hE
    split_ifs at hE
    simp only [Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    exact ha

end Read

/-! ### The word nodes -/

section Word

variable (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a))
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (rail : Letter → Bool)
  (ws : WordProgram) (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
  (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a)) (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  (letterH : Letter → RT.Perms → (decoAlg P D).Sel → Fin M.blocks → Tb.Entry)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) (gateE : Letter → ℕ → RT.Perms → Pt.LEntry)
  (idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry)
  (Or Ir : ℕ → DecoSel RT RT.Perms)

include couponLetters in
/-- **The word handle at the typed datum represents the row at the lifts of a word node** at the label and the twist
`1` (`tdBH_word_rep`), over the expansion with unread rail caps, where the word handle represents the typed images of
the word nodes: at a word node with the facts of the word handle (`WordBlockFacts`), consistent labels at the lifts
whose turn slots are read from the oracle, line letters on its port words, an input satisfying the condition of the
handle whose selected word has the typed letters of the input word from its left lift, and the output at the lifts
read from the coupon outputs of the typed datum. An identity, a read cup or a read cap is untwisted by the mate law
and has a typed image of line letters by the lines of its port words; a table entry has both by the facts of the
word node. -/
theorem routeHL_word {Qw : CExpr R₀.signature → H → ℕ → Prop}
    {Cw : CExpr R₀.signature → H → ℕ → RT.Perms → (decoAlg P D).Sel → Prop}
    (hHO : TypedHandleRepOn laws T I lo₀ hd₀ table₀ ws P D Tb couponOut hr code W Or Qw Cw
      (memoHOS laws T I lo₀ table₀ ws lo' hd' hF' P D Tb couponOut carries leaf letterH cl tr trLabel hr Pt Rd gateE
        idE Or Ir))
    (hA : TwistLaws RT A act) (hact : ∀ g, act 1 g = g) (hmate : ∀ a, T.σ (lo₀ (dualLetter a)) = (T.σ (lo₀ a))⁻¹)
    {c : CExpr R₀.signature} (hw : IsWordNode c) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws c = some (E, ps)) (ρ : H)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2)
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ)
    (hlu : ∀ (l : H), ∀ a ∈ E.1, M.isLine (T.lo l a)) (hlv : ∀ (l : H), ∀ a ∈ E.2.1, M.isLine (T.lo l a))
    (off : ℕ) (hwf : WordBlockFacts M T (datumExpansionAt lo₀ hd₀ rail table₀) ws lo₀ hd₀ table₀ Qw c ρ off)
    (hturn : Agrees code hrL E.2.2 ℓ
      (wordCoords ws (datumExpansionAt lo₀ hd₀ rail table₀)
        (turnCoords (datumExpansionAt lo₀ hd₀ rail table₀) (letterCupOf lo₀ hd₀) ws) c)
      (oracleTurns hr (decoAlg P D) Or c off))
    (τ : (AL).Sel) (hC : Cw c ρ off 1 τ.1)
    (hin : SelWord.letters (DecoSel.den P D τ.1) = T.word E.1 (leftLift T.σ E.1 ρ))
    (eu : ((AL).den τ).map Sigma.fst = E.1)
    (ev : (T.outSelL readers hreaders OUTL ρ E.2.2 ℓ ((AL).den τ)).map Sigma.fst = E.2.1) (col : Fin M.blocks) :
    Tb.Represents (memoHOS laws T I lo₀ table₀ ws lo' hd' hF' P D Tb couponOut carries leaf letterH cl tr trLabel hr Pt
        Rd gateE idE Or Ir c ρ off 1 τ.1 col)
      (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ 1 1 ((AL).den τ) _ eu ev col) := by
  obtain ⟨hX, htab, hQ⟩ := hwf hw
  have hE' : CExpr.expandVars (datumExpansion lo₀ hd₀ table₀) ws c = some (E, ps) := hX ▸ hE
  obtain ⟨hU, hline⟩ : ∃ hU : SymPlGH.Evaluation.Odd.Record.Expr.Untwisted T.σ E.2.2,
      LineExpr M (LiftedLetters.typedImage I ρ E.2.2 hU) := by
    cases c with
    | table l s t =>
        obtain ⟨hU, hL⟩ := htab l s t rfl hE
        exact ⟨hU, lineExpr_typedImage_of_lineL I ρ _ hU hL⟩
    | identity w =>
        have hp : (∃ w', CExpr.identity (S := R₀.signature) w = .identity w') ∨
            (∃ w', CExpr.identity (S := R₀.signature) w = .cup w') ∨
            (∃ w', CExpr.identity (S := R₀.signature) w = .cap w') := .inl ⟨w, rfl⟩
        have hU := untwisted_portNode T.σ lo₀ hd₀ hmate table₀ ws hp hE'
        exact ⟨hU, lineExpr_typedImage_portNode I lo₀ hd₀ table₀ ws hp hE' ρ hU hlu hlv⟩
    | cup w =>
        have hp : (∃ w', CExpr.cup (S := R₀.signature) w = .identity w') ∨
            (∃ w', CExpr.cup (S := R₀.signature) w = .cup w') ∨
            (∃ w', CExpr.cup (S := R₀.signature) w = .cap w') := .inr (.inl ⟨w, rfl⟩)
        have hU := untwisted_portNode T.σ lo₀ hd₀ hmate table₀ ws hp hE'
        exact ⟨hU, lineExpr_typedImage_portNode I lo₀ hd₀ table₀ ws hp hE' ρ hU hlu hlv⟩
    | cap w =>
        have hp : (∃ w', CExpr.cap (S := R₀.signature) w = .identity w') ∨
            (∃ w', CExpr.cap (S := R₀.signature) w = .cup w') ∨
            (∃ w', CExpr.cap (S := R₀.signature) w = .cap w') := .inr (.inr ⟨w, rfl⟩)
        have hU := untwisted_portNode T.σ lo₀ hd₀ hmate table₀ ws hp hE'
        exact ⟨hU, lineExpr_typedImage_portNode I lo₀ hd₀ table₀ ws hp hE' ρ hU hlu hlv⟩
    | occ _ => exact hw.elim
    | read _ => exact hw.elim
    | select _ => exact hw.elim
    | comp _ _ => exact hw.elim
    | tensor _ _ => exact hw.elim
  have hturn' : Agrees code hr (LiftedLetters.typedImage I ρ E.2.2 hU)
      (LiftedLetters.typedLabel I readers hreaders ρ E.2.2 hU ℓ)
      (turnCoords (datumExpansion lo₀ hd₀ table₀) (letterCupOf lo₀ hd₀) ws c)
      (selTurns hr (DecoSel.den P D (Or off))) := by
    rw [← turnCoords_datumExpansionAt lo₀ hd₀ table₀ ws rail hw hX]
    rw [wordCoords_of_word ws _ _ hw, oracleTurns_of_word hr (decoAlg P D) Or hw off] at hturn
    exact (agrees_typedLabel I code readers hreaders hrL hr ρ E.2.2 hU ℓ _ _).mpr hturn
  have hLU : SelWord.letters (DecoSel.den P D τ.1) =
      T.word ((SelWord.letters (DecoSel.den P D τ.1)).map un) (leftLift T.σ E.1 ρ) := by
    rw [hin, map_un_word T un hunlo]
  have key := tdBH_word_rep T readers hreaders un hun act P D hunlo hS hcons I lo₀ hd₀ table₀ ws lo' hd' hF' Tb
    couponOut carries leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir W A code OUTL hHO hA hact
    (fun _ _ _ _ _ _ => none) (datumExpansionAt lo₀ hd₀ rail table₀) hw hE hX ρ hU ℓ hc hline [] off hQ hturn' τ hC
    hLU eu ev (selWord_outSelL_couponOutLOf T readers hreaders un hun hunlo I couponOut couponLetters ρ E.2.2 hU ℓ
      ((AL).den τ) eu) col
  rwa [tdBH_word T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ ws lo' hd' hF' Tb couponOut carries
    leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir _ hw [] off ρ τ col] at key

end Word

/-! ### The island cores -/

section Island

variable (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a))
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (rail : Letter → Bool)
  (P₀ : DecoProgram) (tl : Letter → H → Letter)

/-- The expansion of the route, with unread rail caps. -/
local notation "XR" => datumExpansionAt lo₀ hd₀ rail table₀

/-- The word program of the route. -/
local notation "WS" => eraseDecorated P₀

end Island

/-! ### The leaf hypothesis of the evaluator at the route -/

section Leaf

variable (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a))
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (rail : Letter → Bool)
  (P₀ : DecoProgram) (tl : Letter → H → Letter)
  (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
  (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a)) (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  (letterH : Letter → RT.Perms → (decoAlg P D).Sel → Fin M.blocks → Tb.Entry)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) (gateE : Letter → ℕ → RT.Perms → Pt.LEntry)
  (idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry)
  (Or Ir : ℕ → DecoSel RT RT.Perms) (carriesC : Fin R₀.signature.coupons → Bool)
  (isIslandC : CExpr R₀.signature → Bool) (inProgram outP : CExpr R₀.signature → H)
  (HoutL : CExpr R₀.signature → List (Fin d) → ℕ → H →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel →
      (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel)
  (Qw : CExpr R₀.signature → H → ℕ → Prop) (Cw : CExpr R₀.signature → H → ℕ → RT.Perms → (decoAlg P D).Sel → Prop)
  (closeL localL stripL leafL : ℕ → Bool)

/-- The expansion of the route, with unread rail caps. -/
local notation "XR" => datumExpansionAt lo₀ hd₀ rail table₀

/-- The word program of the route. -/
local notation "WS" => eraseDecorated P₀

/-- **A flow condition of the walk at the typed datum fit for its leaves**: at the frames where the walk reaches a leaf
of the evaluator its expansion keeps the selected parts and has line letters on its port words (`NodeLines`), and its
rows at consistent labels are in the lines; at a word node the facts of the word handle (`WordBlockFacts`), the
condition `Cw` of the word handle on the moved input and the typed letters of the input word on it; at an island core
the facts of an island core (`CoreFacts`) and the typed letters of the output word on the output of the walk at the
core on the moved input. -/
structure RouteLeafFlow (Flow : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (AL).Sel → Prop) :
    Prop where
  lines : ∀ c y off ρ h s σ, IsEvalLeaf carriesC isIslandC c → Flow c y off ρ h s σ →
    NodeLines M T readers hreaders OUTL mat A act XR WS c
  bank : ∀ c y off ρ h s σ, IsEvalLeaf carriesC isIslandC c → Flow c y off ρ h s σ →
    ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars XR WS c = some (E, ps) →
    ∀ (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2)
      (tu tv : List (Σ a : Fin R₀.letters, Fin (readers a))) (eu : tu.map Sigma.fst = E.1)
      (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
      tv = T.outSelL readers hreaders OUTL ρ E.2.2 ℓ (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) tu) →
        InLines Tb.rep (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ h s tu tv eu ev col)
  word : ∀ c y off ρ h s σ, IsWordNode c → Flow c y off ρ h s σ →
    WordBlockFacts M T XR WS lo₀ hd₀ table₀ Qw c ρ off
  input : ∀ c y off ρ h s σ, IsWordNode c → Flow c y off ρ h s σ →
    Cw c ρ off 1 ((AL).move h (permLift (inProgram c) ρ) σ).1
  wordIn : ∀ c y off ρ h s σ, IsWordNode c → Flow c y off ρ h s σ →
    ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars XR WS c = some (E, ps) →
      SelWord.letters (DecoSel.den P D ((AL).move h (permLift (inProgram c) ρ) σ).1) = T.word E.1 (leftLift T.σ E.1 ρ)
  core : ∀ c y off ρ h s σ, isIslandC c = true → Flow c y off ρ h s σ →
    CoreFacts T XR WS I tl isIslandC closeL localL stripL leafL c ρ
  coreOut : ∀ c y off ρ h s σ, isIslandC c = true → Flow c y off ρ h s σ →
    ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars XR WS c = some (E, ps) →
      SelWord.letters (DecoSel.den P D (outOL code act inProgram outP WS (AL) HoutL c y off ρ
        ((AL).move h (permLift (inProgram c) ρ) σ)).1) = T.word E.2.1 (leftLift T.σ E.2.1 ρ)

end Leaf

end Leaves

end SymPlGH.Record.Direct
