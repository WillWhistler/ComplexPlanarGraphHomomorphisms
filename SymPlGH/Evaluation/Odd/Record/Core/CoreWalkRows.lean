module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly
public import SymPlGH.Evaluation.Odd.Record.Core.CoreValueCongruence
public import SymPlGH.Evaluation.Odd.Record.Row.RowWalkCongruence
public import SymPlGH.Evaluation.Odd.Record.KeyFibres

/-!
# The readings of the walk of an island core are label congruences

Lemma 14.36 (the position `p(z)` of a letter is a slot image of a
group word, commuting with the operation, so equality of its values is a congruence; the same holds for the value
`h(z)` in `G` of a group word; the readings at the local legs are positions and lists, whose fibres are
computed in the same way; the enlarged root row of a core read at the nodes of its enlarged tree, Lemma 14.37),
Section 14, with the quotient lemma of Lemma 12.4.

The walk of the text treats an island core as one leaf; the walk of the core continues from the second arm of the core
with the same arms. Read without islands, the walk of the text reaches every node of the walk of a core it reaches
(`rowVisits_of_coreReachedAt`), so the facts of the walk of the text at its nodes hold at the rows of the visits of the
core:

* the codes of the variables of every visit of a core are codes of the core at fixed places (`coreY_places`), and its
  output selected word at the lifts is read at fixed places of that of the core (`coreSv_places`: the first part at
  the left arm of a tensor product, the rest at its right arm);
* the turns of the oracle at every row are a segment of those of the core (`coreTurns_congruent`,
  `coreClosureTurns_congruent`);
* the label and the twist of every visit of a core form a pair of the semidirect product `G ⋊ H` of Section 14: the
  pair `(1, 1)` at the second arm of a composite, kept at the first arms and at the second arms of the tensor products,
  and multiplied on the left by the pair of the top label and the twist of the second arm at the first arm of a tensor
  product. The list of the pair read on the frame of a set of sorts (`frameListOf`, a homomorphism on the semidirect
  product) is then a product of top frame lists of nodes of the walk of the text, which commute with the operation
  (`topFrame_commutesOn_visits`); so does the list of the pair (`corePair_commutesOn`). On the frame of a set
  containing every sort the list of a pair determines its label (`frameListOf_injective`), and the label of every
  visit of a core is a label congruence (`coreTwist_congruent`).

The values of the readings of a core are then label congruences on the domain at every reached leaf and local
composite and at the closure (`CoreRootCongruent.leafValue`, `localValue`, `closureValue`), from the readings of the
core (`CoreRootCongruent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Core (LabelCongruence)

section CoreRows

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {leafL : ℕ → Bool} {nC : ℕ} {carries : Fin S.coupons → Bool}

/-- **The rows of the visits of the walk of a core are nodes of the walk of the text without islands**, when the row
of the core is one and its closure is no occurrence read at its outputs. -/
theorem rowVisits_of_coreReachedAt
    {v₀ : RowVisit S H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d} {v : CoreVisit.Of Wk} {cl U : CExpr S}
    (h₀ : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ v.row)
    (hcl : v.row.node = .comp cl U) (hocc : occReadNode carries cl U = false) {tq β : ℕ}
    {p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) p) :
    RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ p.1.row := by
  induction h with
  | root => exact RowVisits.compR h₀ hcl (by simp [hocc])
  | compL _ hc hni ih =>
      simp only [Bool.or_eq_false_iff] at hni
      exact RowVisits.compL ih hc (by simp [hni.2])
  | compR _ hc hni ih =>
      simp only [Bool.or_eq_false_iff] at hni
      exact RowVisits.compR ih hc (by simp [hni.2])
  | tensorL _ hc ih => exact RowVisits.tensorL ih hc
  | tensorR _ hc ih => exact RowVisits.tensorR ih hc

end CoreRows

/-! ## The labels of the visits of a core -/

section Twists

open SymPlGH.Record.Direct (TwistOperation CompressedExpansion OExpr WordProgram)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} (hq : R.slotWidth ≤ q)
  {H : Type} [Group H] (τ : H → Equiv.Perm (Σ s, Fin (R.slots s)))

variable (Φ : Finset R.sorts) (hτ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ) {act : H → R.Perms → R.Perms}
  (hact : ∀ t g, τ t * R.slotSigma g = R.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* L.Kˣ} {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {leafL : ℕ → Bool} {nC : ℕ} {carries : Fin S.coupons → Bool}
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (R.sortFrame hq Φ) op) {D : (Fin N → Fin q) → Prop}

end Twists

/-! ## The readings of the visits of a core from those of the core -/

section CoreReadings

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {leafL : ℕ → Bool} {nC : ℕ} {carries : Fin S.coupons → Bool}
  {op : Fin q → Fin q → Fin q → Fin q} {D : (Fin N → Fin q) → Prop}

/-- **The codes of every visit of the walk of a core are codes of the core at fixed places**: the second arm of the
core after the codes of the closure, the first arms of the composites and the tensor products at their first codes,
the second arms at the rest. -/
theorem coreY_places {v : CoreVisit.Of Wk} {cl U : CExpr S} {tq β : ℕ} {p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) p) :
    ∃ j : ℕ → Option ℕ, ∀ z (i : ℕ), (p.1.row.y z)[i]? = (j i).bind fun k => (v.row.y z)[k]? := by
  induction h with
  | root =>
      refine ⟨fun i => some (nVars cl + i), fun z i => ?_⟩
      show ((v.row.y z).drop (nVars cl))[i]? = (v.row.y z)[nVars cl + i]?
      exact List.getElem?_drop
  | @compL p f g _ _ _ ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨_, fun z i => places_take (hj z) (nVars f) i⟩
  | @compR p f g _ _ _ ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨_, fun z i => places_drop (hj z) (nVars f) i⟩
  | @tensorL p f g _ _ ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨_, fun z i => places_take (hj z) (nVars f) i⟩
  | @tensorR p f g _ _ ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨_, fun z i => places_drop (hj z) (nVars f) i⟩

/-- **The output selected word at the lifts of every visit of the walk of a core is read at fixed places of that of
the core**: its first part at the left arm of a tensor product, the rest at its right arm, unchanged at the arms of a
composite. -/
theorem coreSv_places {v : CoreVisit.Of Wk} {cl U : CExpr S} {tq β : ℕ} {p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) p) :
    ∃ j : ℕ → Option ℕ, ∀ z (i : ℕ),
      ((Wk.AL z).den (p.1.sv z))[i]? = (j i).bind fun k => ((Wk.AL z).den (v.sv z))[k]? := by
  induction h with
  | root => exact ⟨some, fun _ _ => rfl⟩
  | compL _ _ _ ih => exact ih
  | compR _ _ _ ih => exact ih
  | @tensorL p f g _ _ ih =>
      obtain ⟨j, hj⟩ := ih
      refine ⟨fun i => if i < outLenC Wk.ws f then j i else none, fun z i => ?_⟩
      show ((Wk.AL z).den ((Wk.AL z).take (outLenC Wk.ws f) (p.1.sv z)))[i]? = _
      rw [(Wk.AL z).den_take]
      exact places_take (hj z) _ i
  | @tensorR p f g _ _ ih =>
      obtain ⟨j, hj⟩ := ih
      refine ⟨fun i => j (outLenC Wk.ws f + i), fun z i => ?_⟩
      show ((Wk.AL z).den ((Wk.AL z).drop (outLenC Wk.ws f) (p.1.sv z)))[i]? = _
      rw [(Wk.AL z).den_drop]
      exact places_drop (hj z) _ i

/-- **The turns of the oracle at every visit of the walk of a core are label congruences** when those of the core
are, on a preserved domain where the oracle fits the core: the rows of the visits are nodes of the walk of the text
from the core read without islands (`rowVisits_of_coreReachedAt`), whose turns are segments of those of the core. -/
theorem coreTurns_congruent (hr : ∀ a, R.readerCount a ≤ d) {wp : CExpr S → List ℕ} {Asel : SelAlg R}
    {O : (Fin N → Fin q) → ℕ → Asel.Sel} {Qo : CExpr S → Asel.Sel → Prop} (hD : PreservesRelation op D)
    {v : CoreVisit.Of Wk} {cl U : CExpr S} (hcl : v.row.node = .comp cl U)
    (hocc : occReadNode carries cl U = false) (hfit : ∀ z, D z → OracleFits wp Asel (O z) Qo v.row.node v.row.off)
    (h₀ : ∀ i : ℕ, LabelCongruence op D fun z => (oracleTurns hr Asel (O z) v.row.node v.row.off)[i]?)
    {tq β : ℕ} {p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) p) (i : ℕ) :
    LabelCongruence op D fun z => (oracleTurns hr Asel (O z) p.1.row.node p.1.row.off)[i]? :=
  rowVisits_turns_congruent hr hD (rowVisits_of_coreReachedAt RowVisits.root hcl hocc h) hfit h₀ i

/-- **The value of every reached leaf of the walk of a core is a label congruence** (Section 12 and Lemma 14.36)
on a preserved domain, when the codes of the core and the letters of its output selected word at the lifts are, the
codes having the length of the variables of the core, and the turn tuple and the label of the leaf are label
congruences. -/
theorem coreLeafValue_congruent (code : R.Perms ↪ Fin d) {v : CoreVisit.Of Wk} {cl U : CExpr S} {tq β : ℕ}
    (hlen : ∀ z, D z → (v.row.y z).length = nVars (.comp cl U))
    (hy : ∀ k : ℕ, LabelCongruence op D fun z => (v.row.y z)[k]?)
    (hsv : ∀ k : ℕ, LabelCongruence op D fun z => ((Wk.AL z).den (v.sv z))[k]?) {p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) p)
    {τ : (Fin N → Fin q) → List (Fin d)} (hτ : ∀ i : ℕ, LabelCongruence op D fun z => (τ z)[i]?)
    (htw : LabelCongruence op D p.1.tw) :
    LabelCongruence op D fun z => coreLeafValue code p.1 (τ z) z := by
  obtain ⟨jy, hjy⟩ := coreY_places h
  obtain ⟨js, hjs⟩ := coreSv_places h
  exact labelCongruence_coreLeafValue code p.1 τ (coreReachedAt_y_length hlen h)
    (labelCongruence_of_getElem? (labelCongruence_of_places jy hjy hy))
    (labelCongruence_of_getElem? hτ) htw
    (labelCongruence_of_getElem? (labelCongruence_of_places js hjs hsv))

/-- **The value of every reached local composite of the walk of a core is a label congruence** (Lemma 14.36:
the readings at the local legs are positions and lists) on a preserved domain, when the codes of the core are, the
codes having the length of the variables of the core, and the turn tuple of its local coupon and its label are label
congruences. -/
theorem coreLocalValue_congruent (code : R.Perms ↪ Fin d) {v : CoreVisit.Of Wk} {cl U : CExpr S} {tq β : ℕ}
    (hlen : ∀ z, D z → (v.row.y z).length = nVars (.comp cl U))
    (hy : ∀ k : ℕ, LabelCongruence op D fun z => (v.row.y z)[k]?) {p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) p) {f g : CExpr S}
    (hc : p.1.row.node = .comp f g) {τ : (Fin N → Fin q) → List (Fin d)}
    (hτ : ∀ i : ℕ, LabelCongruence op D fun z => (τ z)[i]?) (htw : LabelCongruence op D p.1.tw) :
    LabelCongruence op D fun z => coreLocalValue code p.1 f (τ z) z := by
  obtain ⟨jy, hjy⟩ := coreY_places h
  have hl := coreReachedAt_y_length hlen h
  refine labelCongruence_coreLocalValue code p.1 f τ (k := nVars f) (fun z hz => ?_)
    (labelCongruence_of_getElem? (labelCongruence_of_places _ (fun z i => places_take (hjy z) (nVars f) i) hy))
    (labelCongruence_of_getElem? hτ) htw
  rw [List.length_take, hl z hz, hc, EvenProg.nVars_comp]
  omega

/-- **The readings of a core are label congruences at the core** (Section 12): its codes, of the
length of its variables, the turns of the oracle, which fits the core, and the letters of its output selected word at
the lifts. -/
structure CoreRootCongruent (hr : ∀ a, R.readerCount a ≤ d) (wp : CExpr S → List ℕ) (Asel : SelAlg R)
    (O : (Fin N → Fin q) → ℕ → Asel.Sel) (Qo : CExpr S → Asel.Sel → Prop) (op : Fin q → Fin q → Fin q → Fin q)
    (D : (Fin N → Fin q) → Prop) (v : CoreVisit.Of Wk) : Prop where
  lenY : ∀ z, D z → (v.row.y z).length = nVars v.row.node
  y : ∀ k : ℕ, LabelCongruence op D fun z => (v.row.y z)[k]?
  fit : ∀ z, D z → OracleFits wp Asel (O z) Qo v.row.node v.row.off
  turns : ∀ i : ℕ, LabelCongruence op D fun z => (oracleTurns hr Asel (O z) v.row.node v.row.off)[i]?
  sv : ∀ k : ℕ, LabelCongruence op D fun z => ((Wk.AL z).den (v.sv z))[k]?

variable {hr : ∀ a, R.readerCount a ≤ d} {wp : CExpr S → List ℕ} {Asel : SelAlg R}
  {O : (Fin N → Fin q) → ℕ → Asel.Sel} {Qo : CExpr S → Asel.Sel → Prop}

/-- **The value of every reached leaf of a core is a label congruence** (Lemma 14.36) on a preserved domain where
the readings of the core are, when its turn tuple is that of the oracle at the leaf and its label is a label
congruence. -/
theorem CoreRootCongruent.leafValue (code : R.Perms ↪ Fin d) (hD : PreservesRelation op D) {v : CoreVisit.Of Wk}
    (HC : CoreRootCongruent hr wp Asel O Qo op D v) {cl U : CExpr S} (hcl : v.row.node = .comp cl U)
    (hocc : occReadNode carries cl U = false) {tq β : ℕ} {p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) p)
    {τ : (Fin N → Fin q) → List (Fin d)}
    (hτ : ∀ z, D z → τ z = oracleTurns hr Asel (O z) p.1.row.node p.1.row.off) (htw : LabelCongruence op D p.1.tw) :
    LabelCongruence op D fun z => coreLeafValue code p.1 (τ z) z :=
  coreLeafValue_congruent code (fun z hz => (HC.lenY z hz).trans (by rw [hcl])) HC.y HC.sv h
    (fun i => labelCongruence_congr hD (fun z hz => by rw [hτ z hz])
      (coreTurns_congruent hr hD hcl hocc HC.fit HC.turns h i)) htw

/-- **The value of every reached local composite of a core is a label congruence** (Lemma 14.36) on a preserved
domain where the readings of the core are, when the turn tuple of its local coupon is that of the oracle at the
coupon, the coupon is no occurrence read at its outputs, and its label is a label congruence. -/
theorem CoreRootCongruent.localValue (code : R.Perms ↪ Fin d) (hD : PreservesRelation op D)
    {v : CoreVisit.Of Wk} (HC : CoreRootCongruent hr wp Asel O Qo op D v) {cl U : CExpr S}
    (hcl : v.row.node = .comp cl U) (hocc : occReadNode carries cl U = false) {tq β : ℕ}
    {p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) p) {f g : CExpr S}
    (hc : p.1.row.node = .comp f g) (hocc' : occReadNode carries f g = false) {τ : (Fin N → Fin q) → List (Fin d)}
    (hτ : ∀ z, D z → τ z = oracleTurns hr Asel (O z) f p.1.row.off) (htw : LabelCongruence op D p.1.tw) :
    LabelCongruence op D fun z => coreLocalValue code p.1 f (τ z) z :=
  coreLocalValue_congruent code (fun z hz => (HC.lenY z hz).trans (by rw [hcl])) HC.y h hc
    (fun i => labelCongruence_congr hD (g := fun z => (oracleTurns hr Asel (O z) f p.1.row.off)[i]?)
      (fun z hz => by rw [hτ z hz])
      (rowVisits_turns_congruent hr hD
        (RowVisits.compL (rowVisits_of_coreReachedAt RowVisits.root hcl hocc h) hc (by simp [hocc']))
        HC.fit HC.turns i)) htw

end CoreReadings

end SymPlGH.Evaluation.Odd.Record
