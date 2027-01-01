module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreTwistLists
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLiftedRows

/-!
# The top labels and the twists of the visits of a core are label congruences

Lemma 14.36 (the direction fibres at a column are the fibres of
`z ↦ (r, τ, h)`, `r` the representative of `x_(v,γ)(z)`, `τ` the top label and `h` the twist, which are congruences
by the label rules; the same holds for the value `h(z)` in `G` of a group word, read coordinatewise),
Section 14, with the quotient lemma of Lemma 12.4.

At a visit of the walk of a core whose variables carry the stored lists of its occurrences from a base
(`CoreTwistLists`), the stored list of the top label of the visit at the twist of its node is the value of the root word
of the node at the stored lists (`CoreTwistLists.topLists`, from `twSlotList_topCL_eq_rootListAt`), as is that of its
twist. So, when the codes of the slots under the values of free words at the stored lists carry the combination of three
points to the combination of their codes, the twist and the top label of every visit reached from such a visit are
label congruences on the domain (`coreVisit_twTop_congruent`), and so on every part of the domain
(`labelCongruence_of_imp`), in particular on the support of the visit at a column (`coreVisit_twTop_entryNZ`).

At a consistent labelling of the expansion of the node of a visit agreeing with its codes at the variables, the top
label of the visit is the top label of the labelling (`CoreVisit.topOf_eq_top`, from `topCL_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)
open SymPlGH.Core (LabelCongruence)

section Restrict

variable {D' Q : Type} {N : ℕ} {op : D' → D' → D' → D'}

/-- **A label congruence on a domain is one on every part of it.** -/
theorem labelCongruence_of_imp {D D₁ : (Fin N → D') → Prop} (h : ∀ z, D₁ z → D z) {g : (Fin N → D') → Q}
    (hg : LabelCongruence op D g) : LabelCongruence op D₁ g :=
  fun a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃ =>
    hg a b c a' b' c' (h a ha) (h b hb) (h c hc) (h a' ha') (h b' hb') (h c' hc') e₁ e₂ e₃

end Restrict

section Lists

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  {Wk : CoreWalk R S H d mv Z} {T : LiftedLetters R n H} {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))}
  {leafV : Z → ℕ → R.Perms × H} {D : Z → Prop} {X : CompressedExpansion S}
  (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  (hact : ∀ t g, τ t * R.slotSigma g = R.slotSigma (Wk.act t g) * τ t)
  (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
    Wk.inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
    Wk.outP c = wordPerm T.σ E.2.1)
  (hleafU : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X Wk.ws c = some (E, ps) → wordPerm T.σ E.1 = wordPerm T.σ E.2.1)

include hmul hact hinP houtP hleafU in
/-- **The top label of a visit is the value of a free word at the stored lists** (Section 14): at a visit
whose node expands and whose variables carry the stored lists of its occurrences from a base, the stored list of its
top
label at the twist of its node is the value of the root word of the node at the stored lists. -/
theorem CoreTwistLists.topLists {w : CoreVisit.Of Wk} (hw : CoreTwistLists Wk T τ leafV D X w) :
    ∃ W : FreeGroup ℕ, ∀ z, D z →
      twSlotList τ (CoreVisit.topOf Wk w z) (permTwist (Wk.inProgram w.row.node) (Wk.outP w.row.node) w.row.ρ) =
        listValue τ leafV z W := by
  obtain ⟨vb, -, ⟨E, ps, hE⟩, hL, -⟩ := hw
  refine ⟨CExpr.rootListAt w.row.node FreeGroup.of vb, fun z hz => ?_⟩
  change twSlotList τ (topCL Wk.code Wk.act Wk.inProgram Wk.outP w.row.node (w.row.y z) w.row.ρ)
    (permTwist (Wk.inProgram w.row.node) (Wk.outP w.row.node) w.row.ρ) = _
  rw [twSlotList_topCL_eq_rootListAt Wk.code Wk.act Wk.inProgram Wk.outP τ hact hmul hinP houtP hleafU (leafV z)
    w.row.node hE w.row.ρ (w.row.y z) vb (fun i k ρ' h => hL z hz i k ρ' h), CExpr.rootListAt_eq_lift]

end Lists

section Congruence

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {T : LiftedLetters R n H}
  {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))} {leafV : (Fin N → Fin q) → ℕ → R.Perms × H}
  {D : (Fin N → Fin q) → Prop} {X : CompressedExpansion S} {op : Fin q → Fin q → Fin q → Fin q}
  (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  (hact : ∀ t g, τ t * R.slotSigma g = R.slotSigma (Wk.act t g) * τ t)
  (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
    Wk.inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
    Wk.outP c = wordPerm T.σ E.2.1)
  (hleafU : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X Wk.ws c = some (E, ps) → wordPerm T.σ E.1 = wordPerm T.σ E.2.1)
  (hD : PreservesRelation op D) (lab : (Σ s, Fin (R.slots s)) → Fin q) (hlab : Function.Injective lab)
  (hcomb : ∀ (W : FreeGroup ℕ) y z₁ z₂ z₃, D z₁ → D z₂ → D z₃ →
    lab (listValue τ leafV (fun x => op (z₁ x) (z₂ x) (z₃ x)) W y) =
      op (lab (listValue τ leafV z₁ W y)) (lab (listValue τ leafV z₂ W y)) (lab (listValue τ leafV z₃ W y)))

include hmul hact hinP houtP hleafU hD hlab hcomb in
/-- **The twist and the top label of every visit reached from a visit carrying the stored lists are label
congruences** (Sections 12 and 14, Lemma 14.36): along the walk the stored lists are kept
(`CoreTwistLists.reached`), so the stored lists of the twist and of the top label of a reached visit are values of
fixed free words at the stored lists (`CoreTwistLists.topLists`), whose slot codes combine. -/
theorem coreVisit_twTop_congruent {leafL : ℕ → Bool} {carries : Fin S.coupons → Bool} {u₀ w : CoreVisit.Of Wk}
    (h₀ : CoreTwistLists Wk T τ leafV D X u₀) (hw : CoreReached Wk leafL carries u₀ w) :
    LabelCongruence op D w.tw ∧ LabelCongruence op D (CoreVisit.topOf Wk w) := by
  have hl := CoreTwistLists.reached hmul hact hinP houtP hleafU h₀ hw
  obtain ⟨W, hW⟩ := hl.topLists hmul hact hinP houtP hleafU
  obtain ⟨-, W', -, -, hW'⟩ := hl
  exact ⟨labelCongruence_of_twSlotList τ hD w.tw w.s (fun a => listValue τ leafV a W') hW' lab hlab (hcomb W'),
    labelCongruence_of_twSlotList τ hD (CoreVisit.topOf Wk w) _ (fun a => listValue τ leafV a W) hW lab hlab
      (hcomb W)⟩

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* L.Kˣ} (Ev : CoreEval Wk M hsize Λ val) (ok : H → Fin M.blocks → Prop)

end Congruence

section Top

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ}
  {S : CouponSignature n} {H : Type} [Group H] (T : LiftedLetters R n H) {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {d : ℕ} {Z : Type}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
    (couponOutL ρ k g tu).letters = S.output k)
  {Wk : CoreWalk R S H d (T.moveSel readers hreaders) Z} (hact : Wk.act = act) (hrL : ∀ a, readers a ≤ d)
  {X : CompressedExpansion S}
  (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
    Wk.inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
    Wk.outP c = wordPerm T.σ E.2.1)
  (hleafTop : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X Wk.ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)

include hact couponLetters hinP houtP hleafTop in
/-- **The top label of a visit is the top label of a consistent labelling agreeing with its codes**
(Section 14 and Lemma 14.37): `topCL_spec` at the laws of the output selections at lifts (`liftedSelLaws_lift`). -/
theorem CoreVisit.topOf_eq_top (w : CoreVisit.Of Wk) {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X Wk.ws w.row.node = some (E, ps)) (ℓ : Expr.Labels R.Perms readers E.2.2) (z : Z)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers w.row.ρ E.2.2 ℓ)
    (hy : Agrees Wk.code hrL E.2.2 ℓ ps (w.row.y z)) :
    CoreVisit.topOf Wk w z = Expr.top E.2.2 ℓ := by
  subst hact
  exact topCL_spec Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws hrL
    (liftedSelLaws_lift T readers hreaders mat couponOutL couponLetters) hinP houtP hleafTop w.row.node hE w.row.ρ ℓ
    (w.row.y z) hc hy

end Top

end SymPlGH.Evaluation.Odd.Record
