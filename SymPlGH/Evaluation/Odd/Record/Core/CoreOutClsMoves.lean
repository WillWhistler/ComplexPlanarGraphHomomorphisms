module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreOutputClassesRoute

/-!
# The output classes of the walk of a core are output classes of the walk of the text

Lemma 14.36 (a relabelled table is the pullback of a native support and is
preserved), Lemma 14.37 (the enlarged recursion), with Section 12.

At every visit of the walk of an island core reached from its enlarged root, the node meets the enlarged form, the row
is a node of the walk of the text without islands, and either the node is a table entry off the leaf labels (the first
arm of a local composite or of a word subdivision) or the output selected word of the visit is the selected output
word of its node (`coreReached_rowFacts`). So the output class of every reached visit, at the leaves too, is the output
class of its row (`coreOutCls_eq_outCls_of_reached`), and the output classes of the reached visits are preserved when
those of the nodes of the walk of the text are (`coreOutCls_reached_preserved_text`), the premise `hoc` of
`segment_closed` and `preFacts_coreSeg`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr decoderExpr)

section Moves

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] {readers : Fin n → ℕ}
  {S : CouponSignature n} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}

/-- **The moves at the arms of a tensor product are those of the inputs of the arms** when the moves by `1` at the
left lifts of the inputs keep the inputs of the tensor product and of its two arms, and the action of the lifts keeps
the label `1`. -/
theorem RowVisit.tensorMoves_of_moveOne (hact1 : ∀ t, act t 1 = 1)
    {v : RowVisit S H Z (fun z => (AL z).Sel) d} {f g : CExpr S} (hn : v.node = .tensor f g) (z : Z)
    (h1 : (AL z).move 1 (permLift (inProgram v.node) v.ρ) (v.σ z) = v.σ z)
    (hL : (AL z).move 1 (permLift (inProgram (v.tensorL code act inProgram outP ws AL f g).node)
      (v.tensorL code act inProgram outP ws AL f g).ρ) ((v.tensorL code act inProgram outP ws AL f g).σ z) =
        (v.tensorL code act inProgram outP ws AL f g).σ z)
    (hR : (AL z).move 1 (permLift (inProgram (v.tensorR ws AL f g).node) (v.tensorR ws AL f g).ρ)
      ((v.tensorR ws AL f g).σ z) = (v.tensorR ws AL f g).σ z) :
    v.TensorMoves readers code act inProgram outP ws AL f g z := by
  rw [hn] at h1
  simp only [RowVisit.tensorL, hact1, mul_one] at hL
  refine ⟨?_, ?_⟩
  · rw [h1, hact1, mul_one, hL]
  · rw [h1]
    exact hR.symm

end Moves

section Walk

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} {n : ℕ} {H : Type}
  [Group H] {T : LiftedLetters R n H} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {S : CouponSignature n} {d N q : ℕ} {VC : WordClasses T M}
  {Wk : CoreWalk R S H d (T.moveSel readers hreaders) (Fin N → Fin q)}
  {D : (Fin N → Fin q) → Prop} {localL stripL leafL : ℕ → Bool} {carries : Fin S.coupons → Bool}
  {X : CompressedExpansion S} {v₀ vm : RowVisit S H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d} {cl U : CExpr S}
  (h₀ : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ vm)
  (hcl : vm.node = .comp cl U) (hocc : occReadNode carries cl U = false) (hU : EnlargedC localL stripL leafL U)
  (hroot : ∃ E ps, CExpr.expandVars X Wk.ws v₀.node = some (E, ps))
  (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
    Wk.inProgram c = wordPerm T.σ E.1)
  (hcR : ∀ v, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ v →
    ∀ f g, v.node = .comp f g → ∀ z, D z →
      v.CompRelift readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL f g z)
  (hTv : ∀ v, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ v →
    ∀ f g, v.node = .tensor f g → ∀ z, D z → v.TensorMoves readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL f g z)
  (hletv : ∀ v, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ v → ∀ z, D z →
    ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws v.node = some (E, ps) →
      TSel.letters (v.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z) = E.2.1)
  (hdisj : ∀ l, leafL l = true → localL l = false ∧ stripL l = false)

include h₀ hcl hocc hU hroot hinP hcR hTv hletv hdisj in
/-- **The facts of the visits of the walk of an island core** reached from its enlarged root: the node meets the
enlarged form, the row is a node of the walk of the text without islands, and either the node is a table entry off the
leaf labels (the first arm of a local composite or a word subdivision, whose coupon is no leaf coupon) or the output
selected word of the visit is the selected output word of its node (kept by the second arm of a composite, split at a
tensor product). -/
theorem coreReached_rowFacts {w : CoreVisit.Of Wk}
    (h : CoreReached Wk leafL carries (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) cl U) w) :
    CoreNodeOK localL stripL leafL w.row.node ∧
      RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ w.row ∧
      ((∃ l s t, w.row.node = .table l s t ∧ leafL l = false) ∨ CoreSvOut T readers hreaders Wk D w) := by
  induction h with
  | root =>
      refine ⟨Or.inl hU, RowVisits.compR h₀ hcl (by simp [hocc]), Or.inr ?_⟩
      exact CoreSvOut.armCR (w := CoreVisit.ofRow Wk vm) (fun z _ => CoreVisit.den_ofRow_sv Wk vm z) hcl
        (coreComp_inP hroot hinP h₀ hcl) (hcR vm h₀ cl U hcl)
  | @compL p f g _ hc hni ih =>
      obtain ⟨hok, hrw, -⟩ := ih
      have hni' := hni
      simp only [Bool.or_eq_false_iff] at hni'
      have hrw' := RowVisits.compL hrw hc (by simp [hni'.2])
      rw [hc] at hok
      rcases hok with he | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, he⟩ | ⟨_, _, _, he⟩
      · cases he with
        | @node l s t _ hl _ =>
            refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩))), hrw', Or.inl ⟨l, s, t, rfl, ?_⟩⟩
            cases hL : leafL l
            · rfl
            · rw [(hdisj l hL).1] at hl
              exact absurd hl Bool.false_ne_true
        | @strip l s t _ _ _ hl _ =>
            refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩))), hrw', Or.inl ⟨l, s, t, rfl, ?_⟩⟩
            cases hL : leafL l
            · rfl
            · rw [(hdisj l hL).2] at hl
              exact absurd hl Bool.false_ne_true
        | decLeaf hl => simp [isLeafC, decoderExpr, hl] at hni
      all_goals exact absurd he nofun
  | @compR p f g _ hc hni ih =>
      obtain ⟨hok, hrw, hsv⟩ := ih
      have hni' := hni
      simp only [Bool.or_eq_false_iff] at hni'
      have hrw' := RowVisits.compR hrw hc (by simp [hni'.2])
      have hsv' : CoreSvOut T readers hreaders Wk D (CoreVisit.armCR Wk p f g) := by
        rcases hsv with ⟨_, _, _, h, -⟩ | hsv
        · rw [hc] at h; cases h
        · exact CoreSvOut.armCR hsv hc (coreComp_inP hroot hinP hrw hc) (hcR _ hrw f g hc)
      refine ⟨?_, hrw', Or.inr hsv'⟩
      show CoreNodeOK localL stripL leafL g
      rw [hc] at hok
      rcases hok with he | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, he⟩ | ⟨_, _, _, he⟩
      · cases he with
        | node _ hg => exact Or.inl hg
        | strip _ hC => exact Or.inr (Or.inl ⟨_, _, _, rfl, hC⟩)
        | decLeaf hl => simp [isLeafC, decoderExpr, hl] at hni
      all_goals exact absurd he nofun
  | @tensorL p f g _ hc ih =>
      obtain ⟨hok, hrw, hsv⟩ := ih
      have hrw' := RowVisits.tensorL hrw hc
      have hsv' : CoreSvOut T readers hreaders Wk D (CoreVisit.armTL Wk p f g) := by
        rcases hsv with ⟨_, _, _, h, -⟩ | hsv
        · rw [hc] at h; cases h
        · exact (CoreSvOut.arm_t hsv hc (hTv _ hrw f g hc) (coreTensorL_outSel_length hroot hletv hrw hc)).1
      refine ⟨?_, hrw', Or.inr hsv'⟩
      show CoreNodeOK localL stripL leafL f
      rw [hc] at hok
      rcases hok with he | ⟨w₁, C, w₂, he, -⟩ | ⟨C, w₂, he, hC⟩ | ⟨_, he⟩ | ⟨_, _, _, he⟩
      · cases he with
        | tensor hf _ => exact Or.inl hf
      · obtain ⟨rfl, -⟩ := CExpr.tensor.inj he
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
      · obtain ⟨rfl, -⟩ := CExpr.tensor.inj he
        exact Or.inl hC
      all_goals exact absurd he nofun
  | @tensorR p f g _ hc ih =>
      obtain ⟨hok, hrw, hsv⟩ := ih
      have hrw' := RowVisits.tensorR hrw hc
      have hsv' : CoreSvOut T readers hreaders Wk D (CoreVisit.armTR Wk p f g) := by
        rcases hsv with ⟨_, _, _, h, -⟩ | hsv
        · rw [hc] at h; cases h
        · exact (CoreSvOut.arm_t hsv hc (hTv _ hrw f g hc) (coreTensorL_outSel_length hroot hletv hrw hc)).2
      refine ⟨?_, hrw', Or.inr hsv'⟩
      show CoreNodeOK localL stripL leafL g
      rw [hc] at hok
      rcases hok with he | ⟨w₁, C, w₂, he, hC⟩ | ⟨C, w₂, he, -⟩ | ⟨_, he⟩ | ⟨_, _, _, he⟩
      · cases he with
        | tensor _ hg => exact Or.inl hg
      · obtain ⟨-, rfl⟩ := CExpr.tensor.inj he
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, hC⟩))
      · obtain ⟨-, rfl⟩ := CExpr.tensor.inj he
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
      all_goals exact absurd he nofun

include h₀ hcl hocc hU hroot hinP hcR hTv hletv hdisj in
/-- **The output class of every visit of the walk of an island core is the output class of its row** (Lemma 14.36): off
the leaves by definition, and at a leaf, which is no table entry off the leaf labels, because its output selected word
is the selected output word of its node (`coreReached_rowFacts`). The kinds of the output classes may be read at any
local and strip labels: a table is a leaf by its label alone. -/
theorem coreOutCls_eq_outCls_of_reached {w : CoreVisit.Of Wk}
    (h : CoreReached Wk leafL carries (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vm) cl U) w)
    (localK stripK : ℕ → Bool) (col : Fin M.blocks) (K : Fin VC.classes) :
    coreOutCls T readers hreaders VC Wk D localK stripK leafL w col K =
      w.row.outCls T readers hreaders Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL VC D col K := by
  funext z
  rcases (coreReached_rowFacts (T := T) (hreaders := hreaders) (D := D) h₀ hcl hocc hU hroot hinP hcR hTv hletv hdisj
    h).2.2 with ⟨l, s, t, hn, hl⟩ | hsv
  · have hk : coreKind localK stripK leafL w.row.node ≠ .leaf := by
      rw [hn]
      simp [coreKind, hl]
    simp only [coreOutCls, hk, ↓reduceIte]
  · exact propext (coreOutCls_iff_of_svOut hsv col K z)

end Walk

end SymPlGH.Evaluation.Odd.Record
