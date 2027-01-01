module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportClosed
public import SymPlGH.Evaluation.Odd.Record.Row.RowOutputs
public import SymPlGH.Evaluation.Odd.Record.LiftedStripNestRows
public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafInputs

/-!
# The output selected words of the visits of the walk of an island core

Lemma 14.37 (the enlarged recursion), Section 14 (the output selected word of a
node at a right lift), Lemma 14.36 (the enlarged root row of a core read at the nodes of its enlarged tree), read
in the labelled frame of Section 14.

A visit of the walk of a core reads its row on a domain when at its tuples its output selected word is the output of
the evaluator at the lifts on the input of its row moved by `1` (`CoreVisit.OutAt`). A node of the walk of the text
read as a visit reads its row (`CoreVisit.outAt_ofRow`). Reading the row passes from a composite to its second arm
and from a tensor product to its two arms (`CoreVisit.outAt_armCR`, `CoreVisit.outAt_armTL`, `CoreVisit.outAt_armTR`),
when the move by `1` is trivial, the action fixes `1`, and the output of the left arm of a tensor product has the
output length of its node. The first arm of a composite keeps the output of the composite; when the first arms of the
composites entered by the walk are table entries off the leaf labels, every visit reached from a root reading its row
reads its row or is such a first arm (`coreReached_outAt`), so does every reached visit whose kind is not `none`
(`coreReached_outAt_of_kind`).

At such a visit the facts of the outputs of the row give those of the visit (`CoreVisit.EvalFacts`): the output selected
word has the output letters of the expansion (`CoreVisit.ev_of_outAt`), its typed selected word at the left lift of the
output word is of line letters when these letters are lines at every lift (`CoreVisit.hl_of_ev`), and it is the output
selection at the lift of the input selected word of the visit (`coreInSel`, the input of the row moved back by the
label of the visit) moved by the label (`CoreVisit.hgh_of_outAt`, `letters_coreInSel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr OExpr)

section Reads

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (D : (Fin N → Fin q) → Prop)

namespace CoreVisit

/-- **A visit reads its row on a domain**: at every tuple of the domain its output selected word is the output of the
evaluator at the lifts on the input of its row moved by `1`. -/
def OutAt (v : CoreVisit.Of Wk) : Prop :=
  ∀ z, D z → (Wk.AL z).den (v.sv z) = v.row.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z

/-- **A node of the walk of the text read as a visit reads its row.** -/
theorem outAt_ofRow (v : RowVisit S H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d) :
    OutAt Wk D (CoreVisit.ofRow Wk v) :=
  fun z _ => CoreVisit.den_ofRow_sv Wk v z

variable {Wk D}

/-- **The second arm of a composite reads its row** when the composite does: the output of the composite is that of
its second arm on the output of the first, when the moves by `1` at the left lifts of the inputs keep the inputs of
the composite and of its two arms on the domain. -/
theorem outAt_armCR {v : CoreVisit.Of Wk} (hv : OutAt Wk D v) {f g : CExpr S} (hn : v.row.node = .comp f g)
    (h1 : ∀ z, D z → (Wk.AL z).move 1 (permLift (Wk.inProgram v.row.node) v.row.ρ) (v.row.σ z) = v.row.σ z)
    (hL : ∀ z, D z → (Wk.AL z).move 1 (permLift (Wk.inProgram (CoreVisit.armCL Wk v f g).row.node)
      (CoreVisit.armCL Wk v f g).row.ρ) ((CoreVisit.armCL Wk v f g).row.σ z) = (CoreVisit.armCL Wk v f g).row.σ z)
    (hR : ∀ z, D z → (Wk.AL z).move 1 (permLift (Wk.inProgram (CoreVisit.armCR Wk v f g).row.node)
      (CoreVisit.armCR Wk v f g).row.ρ) ((CoreVisit.armCR Wk v f g).row.σ z) = (CoreVisit.armCR Wk v f g).row.σ z) :
    OutAt Wk D (CoreVisit.armCR Wk v f g) := by
  intro z hz
  have h := hv z hz
  have hL' : (Wk.AL z).move 1 (permLift (Wk.inProgram f) v.row.ρ) (v.row.σ z) = v.row.σ z := hL z hz
  have hR' : (Wk.AL z).move 1 (permLift (Wk.inProgram g) v.row.ρ) (outOL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (Wk.AL z)
      (Wk.HoutL z) f ((v.row.y z).take (nVars f)) v.row.off v.row.ρ ((Wk.AL z).move 1 (permLift (Wk.inProgram f) v.row.ρ)
        (v.row.σ z))) = outOL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (Wk.AL z) (Wk.HoutL z) f
      ((v.row.y z).take (nVars f)) v.row.off v.row.ρ ((Wk.AL z).move 1 (permLift (Wk.inProgram f) v.row.ρ) (v.row.σ z)) :=
    hR z hz
  rw [RowVisit.outSel, h1 z hz, hn] at h
  show (Wk.AL z).den (v.sv z) = (Wk.AL z).den (outOL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (Wk.AL z) (Wk.HoutL z) g
    ((v.row.y z).drop (nVars f)) (v.row.off + nWord f) v.row.ρ ((Wk.AL z).move 1 (permLift (Wk.inProgram g) v.row.ρ)
      (outOL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (Wk.AL z) (Wk.HoutL z) f ((v.row.y z).take (nVars f)) v.row.off
        v.row.ρ ((Wk.AL z).move 1 (permLift (Wk.inProgram f) v.row.ρ) (v.row.σ z)))))
  rw [hR', hL', h]
  rfl

/-- **The left arm of a tensor product reads its row** when the tensor product does and the output of the left arm
has the output length of its node, when the moves by `1` at the left lifts of the inputs keep the inputs of the
tensor product and of its left arm on the domain. -/
theorem outAt_armTL (hact1 : ∀ t, Wk.act t 1 = 1) {v : CoreVisit.Of Wk} (hv : OutAt Wk D v) {f g : CExpr S}
    (hn : v.row.node = .tensor f g)
    (h1 : ∀ z, D z → (Wk.AL z).move 1 (permLift (Wk.inProgram v.row.node) v.row.ρ) (v.row.σ z) = v.row.σ z)
    (hL : ∀ z, D z → (Wk.AL z).move 1 (permLift (Wk.inProgram (CoreVisit.armTL Wk v f g).row.node)
      (CoreVisit.armTL Wk v f g).row.ρ) ((CoreVisit.armTL Wk v f g).row.σ z) = (CoreVisit.armTL Wk v f g).row.σ z)
    (hlen : ∀ z, D z → ((CoreVisit.armTL Wk v f g).row.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL
      z).length = outLenC Wk.ws f) :
    OutAt Wk D (CoreVisit.armTL Wk v f g) := by
  intro z hz
  have h := hv z hz
  have hl := hlen z hz
  rw [RowVisit.outSel, h1 z hz, hn] at h
  rw [RowVisit.outSel, hL z hz] at hl
  rw [RowVisit.outSel, hL z hz]
  simp only [outOL, (Wk.AL z).den_cat] at h
  simp only [CoreVisit.armTL, RowVisit.tensorL, hact1, mul_one] at hl ⊢
  rw [(Wk.AL z).den_take, h, List.take_left' hl]

/-- **The right arm of a tensor product reads its row** when the tensor product does and the output of the left arm
has the output length of its node, when the moves by `1` at the left lifts of the inputs keep the inputs of the
tensor product and of its arms on the domain. -/
theorem outAt_armTR (hact1 : ∀ t, Wk.act t 1 = 1) {v : CoreVisit.Of Wk} (hv : OutAt Wk D v) {f g : CExpr S}
    (hn : v.row.node = .tensor f g)
    (h1 : ∀ z, D z → (Wk.AL z).move 1 (permLift (Wk.inProgram v.row.node) v.row.ρ) (v.row.σ z) = v.row.σ z)
    (hL : ∀ z, D z → (Wk.AL z).move 1 (permLift (Wk.inProgram (CoreVisit.armTL Wk v f g).row.node)
      (CoreVisit.armTL Wk v f g).row.ρ) ((CoreVisit.armTL Wk v f g).row.σ z) = (CoreVisit.armTL Wk v f g).row.σ z)
    (hR : ∀ z, D z → (Wk.AL z).move 1 (permLift (Wk.inProgram (CoreVisit.armTR Wk v f g).row.node)
      (CoreVisit.armTR Wk v f g).row.ρ) ((CoreVisit.armTR Wk v f g).row.σ z) = (CoreVisit.armTR Wk v f g).row.σ z)
    (hlen : ∀ z, D z → ((CoreVisit.armTL Wk v f g).row.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL
      z).length = outLenC Wk.ws f) :
    OutAt Wk D (CoreVisit.armTR Wk v f g) := by
  intro z hz
  have h := hv z hz
  have hl := hlen z hz
  rw [RowVisit.outSel, h1 z hz, hn] at h
  rw [RowVisit.outSel, hL z hz] at hl
  simp only [outOL, (Wk.AL z).den_cat] at h
  simp only [CoreVisit.armTL, RowVisit.tensorL, hact1, mul_one] at hl
  rw [RowVisit.outSel, hR z hz]
  simp only [CoreVisit.armTR, RowVisit.tensorR]
  rw [(Wk.AL z).den_drop, h, List.drop_left' hl]

end CoreVisit

variable {Wk D} {leafL : ℕ → Bool} {carries : Fin S.coupons → Bool}

/-- **Every visit reached from a root reading its row reads its row or is a first arm off the leaf labels**: when the
first arm of every composite entered by the walk is a table entry off the leaf labels, the outputs of the left arms
of the reached tensor products have the output lengths of their nodes, and the moves by `1` at the left lifts of the
inputs of the reached visits keep their inputs on the domain. -/
theorem coreReached_outAt {u₀ : CoreVisit.Of Wk}
    (hmove1 : ∀ w, CoreReached Wk leafL carries u₀ w → ∀ z, D z →
      (Wk.AL z).move 1 (permLift (Wk.inProgram w.row.node) w.row.ρ) (w.row.σ z) = w.row.σ z)
    (hact1 : ∀ t, Wk.act t 1 = 1) (h₀ : CoreVisit.OutAt Wk D u₀)
    (hfirst : ∀ v f g, CoreReached Wk leafL carries u₀ v → v.row.node = .comp f g →
      isLeafC leafL (.comp f g) = false → ∃ l s t, f = .table l s t ∧ leafL l = false)
    (hlen : ∀ v f g, CoreReached Wk leafL carries u₀ v → v.row.node = .tensor f g → ∀ z, D z →
      ((CoreVisit.armTL Wk v f g).row.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z).length =
        outLenC Wk.ws f)
    {w : CoreVisit.Of Wk} (hw : CoreReached Wk leafL carries u₀ w) :
    CoreVisit.OutAt Wk D w ∨ ∃ l s t, w.row.node = .table l s t ∧ leafL l = false := by
  have notTable : ∀ v : CoreVisit.Of Wk,
      (CoreVisit.OutAt Wk D v ∨ ∃ l s t, v.row.node = .table l s t ∧ leafL l = false) →
      (∀ l s t, v.row.node ≠ .table l s t) → CoreVisit.OutAt Wk D v := by
    intro v h hne
    rcases h with h | ⟨l, s, t, he, -⟩
    · exact h
    · exact absurd he (hne l s t)
  induction hw with
  | root => exact Or.inl h₀
  | @compL v f g hv hn hni _ =>
      obtain ⟨l, s, t, hf, hl⟩ := hfirst v f g hv hn (Bool.or_eq_false_iff.mp hni).1
      exact Or.inr ⟨l, s, t, hf, hl⟩
  | @compR v f g hv hn hni ih =>
      have hn' : v.row.node = .comp f g := hn
      exact Or.inl (CoreVisit.outAt_armCR (notTable v ih (fun l s t h => by rw [hn'] at h; cases h)) hn'
        (hmove1 v hv) (hmove1 _ (WalkVisits.compL hv hn hni)) (hmove1 _ (WalkVisits.compR hv hn hni)))
  | @tensorL v f g hv hn ih =>
      have hn' : v.row.node = .tensor f g := hn
      exact Or.inl (CoreVisit.outAt_armTL hact1 (notTable v ih (fun l s t h => by rw [hn'] at h; cases h)) hn'
        (hmove1 v hv) (hmove1 _ (WalkVisits.tensorL hv hn)) (hlen v f g hv hn'))
  | @tensorR v f g hv hn ih =>
      have hn' : v.row.node = .tensor f g := hn
      exact Or.inl (CoreVisit.outAt_armTR hact1 (notTable v ih (fun l s t h => by rw [hn'] at h; cases h)) hn'
        (hmove1 v hv) (hmove1 _ (WalkVisits.tensorL hv hn)) (hmove1 _ (WalkVisits.tensorR hv hn)) (hlen v f g hv hn'))

/-- **Every reached visit whose kind is not `none` reads its row** (`coreReached_outAt`): a table entry off the leaf
labels has the kind `none`. -/
theorem coreReached_outAt_of_kind {u₀ : CoreVisit.Of Wk}
    (hmove1 : ∀ w, CoreReached Wk leafL carries u₀ w → ∀ z, D z →
      (Wk.AL z).move 1 (permLift (Wk.inProgram w.row.node) w.row.ρ) (w.row.σ z) = w.row.σ z)
    (hact1 : ∀ t, Wk.act t 1 = 1) (h₀ : CoreVisit.OutAt Wk D u₀)
    (hfirst : ∀ v f g, CoreReached Wk leafL carries u₀ v → v.row.node = .comp f g →
      isLeafC leafL (.comp f g) = false → ∃ l s t, f = .table l s t ∧ leafL l = false)
    (hlen : ∀ v f g, CoreReached Wk leafL carries u₀ v → v.row.node = .tensor f g → ∀ z, D z →
      ((CoreVisit.armTL Wk v f g).row.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z).length =
        outLenC Wk.ws f)
    {localL stripL : ℕ → Bool} {w : CoreVisit.Of Wk} (hw : CoreReached Wk leafL carries u₀ w)
    (hk : coreKind localL stripL leafL w.row.node ≠ .none) : CoreVisit.OutAt Wk D w := by
  rcases coreReached_outAt hmove1 hact1 h₀ hfirst hlen hw with h | ⟨l, s, t, he, hl⟩
  · exact h
  · rw [he] at hk
    simp [coreKind, hl] at hk


/-- **The rows of the visits of the walk of a core are nodes of the walk of the text without islands**, when the row
of the visit read as the core is one: the arms of the composites entered by the walk off the leaves and the
occurrences read at their outputs, and of the tensor products, are arms of the walk without islands. -/
theorem rowVisits_of_coreReached {v₀ : RowVisit S H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d} {v : CoreVisit.Of Wk}
    (h₀ : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ v.row)
    {cl U : CExpr S} (hn : v.row.node = .comp cl U) (hocc : occReadNode carries cl U = false)
    {w : CoreVisit.Of Wk} (hw : CoreReached Wk leafL carries (CoreVisit.armCR Wk v cl U) w) :
    RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ w.row := by
  induction hw with
  | root => exact RowVisits.compR h₀ hn (by simp [hocc])
  | @compL p f g _ hc hni ih =>
      exact RowVisits.compL ih hc (by simp [(Bool.or_eq_false_iff.mp hni).2])
  | @compR p f g _ hc hni ih =>
      exact RowVisits.compR ih hc (by simp [(Bool.or_eq_false_iff.mp hni).2])
  | @tensorL p f g _ hc ih => exact RowVisits.tensorL ih hc
  | @tensorR p f g _ hc ih => exact RowVisits.tensorR ih hc

/-- **The moves by `1` keep the inputs of a core, of its first arm and of the visits reached** on the domain, when
they keep the inputs of the nodes of the walk of the text without islands reached from a root whose walk reaches the
row of the core. -/
theorem coreMoveOne_of_rows {v₀ : RowVisit S H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d}
    (hmove1R : ∀ r, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ r →
      ∀ z, D z → (Wk.AL z).move 1 (permLift (Wk.inProgram r.node) r.ρ) (r.σ z) = r.σ z)
    {v : CoreVisit.Of Wk}
    (h₀ : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ v.row)
    {cl U : CExpr S} (hn : v.row.node = .comp cl U) (hocc : occReadNode carries cl U = false) :
    ∀ w, (w = v ∨ w = CoreVisit.armCL Wk v cl U ∨ CoreReached Wk leafL carries (CoreVisit.armCR Wk v cl U) w) →
      ∀ z, D z → (Wk.AL z).move 1 (permLift (Wk.inProgram w.row.node) w.row.ρ) (w.row.σ z) = w.row.σ z := by
  rintro w (rfl | rfl | hw)
  · exact hmove1R _ h₀
  · exact hmove1R _ (RowVisits.compL h₀ hn (by simp [hocc]))
  · exact hmove1R _ (rowVisits_of_coreReached h₀ hn hocc hw)

end Reads

section Facts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} {n : ℕ}
  {S : CouponSignature n} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {d N q : ℕ}
  (Wk : CoreWalk R S H d (T.moveSel readers hreaders) (Fin N → Fin q))

/-- **The input selected word of a visit**: the input of its row moved back by the label of the visit at the left lift
of the input of its node. -/
def coreInSel (w : CoreVisit.Of Wk) (z : Fin N → Fin q) : TSel readers :=
  T.moveSel readers hreaders (w.tw z)⁻¹ (permLift (Wk.inProgram w.row.node) w.row.ρ) ((Wk.AL z).den (w.row.σ z))

/-- **The input selected word of a visit has the letters of the input of its row.** -/
theorem letters_coreInSel (w : CoreVisit.Of Wk) (z : Fin N → Fin q) :
    (coreInSel T readers hreaders Wk w z).letters = TSel.letters ((Wk.AL z).den (w.row.σ z)) :=
  T.letters_moveSel readers hreaders _ _ _

variable {T readers hreaders Wk}

/-- A letter of the typed selected word of a selected word at a lift is the typed letter of one of its letters. -/
theorem mem_selWord_lo : ∀ (tw : TSel readers) (l : H) {x : Σ b : Fin R.letters, Fin (R.readerCount b)},
    x ∈ T.selWord readers hreaders tw l → ∃ a ∈ tw.letters, ∃ l' : H, x.1 = T.lo l' a
  | [], _, _, h => by cases h
  | ⟨a, i⟩ :: rest, l, x, h => by
      rcases List.mem_cons.mp h with h | h
      · exact ⟨a, List.mem_cons_self .., l, by rw [h]⟩
      · obtain ⟨b, hb, l', e⟩ := mem_selWord_lo rest (T.σ a * l) h
        exact ⟨b, List.mem_cons_of_mem _ hb, l', e⟩

namespace CoreVisit

/-- **The output selected word of a visit reading its row has the output letters of the expansion** when the output
of its row has them. -/
theorem ev_of_outAt {D : (Fin N → Fin q) → Prop} {w : CoreVisit.Of Wk} (hw : OutAt Wk D w)
    {E : Σ u v, OExpr S u v}
    (hlet : ∀ z, D z → (w.row.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z).map Sigma.fst =
      E.2.1) :
    ∀ z, D z → ((Wk.AL z).den (w.sv z)).map Sigma.fst = E.2.1 :=
  fun z hz => by rw [hw z hz]; exact hlet z hz

/-- **The typed selected word of the output of a visit is of line letters** when its letters are the output letters of
the expansion, lines at every lift. -/
theorem hl_of_ev {w : CoreVisit.Of Wk} {E : Σ u v, OExpr S u v} {z : Fin N → Fin q}
    (hev : ((Wk.AL z).den (w.sv z)).map Sigma.fst = E.2.1) (hlines : ∀ a ∈ E.2.1, ∀ l : H, M.isLine (T.lo l a)) :
    ∀ x ∈ T.selWord readers hreaders ((Wk.AL z).den (w.sv z)) (leftLift T.σ E.2.1 w.row.ρ), M.isLine x.1 := by
  intro x hx
  obtain ⟨a, ha, l', e⟩ := mem_selWord_lo _ _ hx
  rw [e]
  exact hlines a (by rw [← hev]; exact ha) l'

/-- **The output selected word of a visit reading its row is the output selection at the lift of its input selected
word moved by its label** (Section 14), when the output of its row is the output selection of the
expansion on the input of the row and the input word of its node has the permutation of the input of the expansion. -/
theorem hgh_of_outAt {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}
    {D : (Fin N → Fin q) → Prop} {w : CoreVisit.Of Wk} (hw : OutAt Wk D w) (z : Fin N → Fin q) (hz : D z)
    {E : Σ u v, OExpr S u v}
    (hinP : Wk.inProgram w.row.node = wordPerm T.σ E.1) (ℓ : Expr.Labels R.Perms readers E.2.2)
    (hspec : w.row.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z =
      T.outSelL readers hreaders couponOutL w.row.ρ E.2.2 ℓ
        ((Wk.AL z).den ((Wk.AL z).move 1 (permLift (Wk.inProgram w.row.node) w.row.ρ) (w.row.σ z)))) :
    (Wk.AL z).den (w.sv z) = T.outSelL readers hreaders couponOutL w.row.ρ E.2.2 ℓ
      (T.moveSel readers hreaders (w.tw z) (leftLift T.σ E.1 w.row.ρ) (coreInSel T readers hreaders Wk w z)) := by
  rw [hw z hz, hspec, (Wk.AL z).den_move, T.moveSel_one readers hreaders]
  unfold coreInSel
  rw [hinP, permLift_wordPerm]
  have h := T.moveSel_inv_moveSel readers hreaders (w.tw z)⁻¹ (leftLift T.σ E.1 w.row.ρ)
    ((Wk.AL z).den (w.row.σ z))
  rw [inv_inv] at h
  rw [h]

end CoreVisit

end Facts

end SymPlGH.Evaluation.Odd.Record
