module

public import SymPlGH.Evaluation.Odd.Record.Row.RowFields
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle

/-!
# The identities of the supports and the output classes at the nodes of the walk

Lemma 14.36, read at the lifts of the letters (Lemmas 13.25 and 13.27).

The nodes reached from a root (`RowVisits`) expand when the root does (`expands_of_rowVisits`). At every node of the
walk from a root that expands, with an invariant of the walk on the inputs (`Q`, holding at the root and passing to the
arms by `hQc`, `hQt`, so at every node, `rowVisits_Q`) on which the leaves read their output selections (`hout`), and an
oracle fitting the root (so every node, `rowVisits_oracleFits`), the evaluator at the lifts reads the output of every
node on its input moved by `1` at its consistent labellings agreeing with its codes and the turns of the oracle
(`RowVisit.outOL_moved_spec`, by `outOL_spec_on`). Every node of the walk keeps its selections and has port words of
line letters at every lift when its leaves do (`rowVisits_keepsLines`). So the outputs of the nodes have the output
letters of their expansions, the supports of the nodes are constant on the visible classes and the move by `1` is the
identity:

* `rowVisits_comp_supp`, `rowVisits_comp_outCls`: the support of a composite is those of its arms, the second on the
  output of the first, and its output class is that of its second arm;
* `rowVisits_tensor_supp`, `rowVisits_tensor_outCls`: the support of a tensor product at a reached column is the union
  over the output classes of its right arm at the column of the supports of the right arm at the column and of the left
  arm at the representative, and its output class is the union over the output classes of the right arm of the output
  class of the left arm at the representative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)

section Expands

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms)
  (inProgram outP : CExpr S → H) (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} (AL : Z → LiftSelAlg n readers R.Perms H mv)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (X : CompressedExpansion S)
  (v₀ : RowVisit S H Z (fun z => (AL z).Sel) d)

/-- **The nodes of the walk expand when the root does.** -/
theorem expands_of_rowVisits (hroot : ∃ E ps, CExpr.expandVars X ws v₀.node = some (E, ps)) :
    ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v →
      ∃ E ps, CExpr.expandVars X ws v.node = some (E, ps) := by
  intro v hv
  induction hv with
  | root => exact hroot
  | compL _ hc _ ih =>
      obtain ⟨E, ps, hE⟩ := ih
      rw [hc] at hE
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v' e pf v'' w e' pg hf hg
        exact ⟨_, _, hf⟩
      · exact absurd hE (by simp)
  | compR _ hc _ ih =>
      obtain ⟨E, ps, hE⟩ := ih
      rw [hc] at hE
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v' e pf v'' w e' pg hf hg
        exact ⟨_, _, hg⟩
      · exact absurd hE (by simp)
  | tensorL _ hc ih =>
      obtain ⟨E, ps, hE⟩ := ih
      rw [hc] at hE
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v' e pf u' v'' e' pg hf hg
        exact ⟨_, _, hf⟩
      · exact absurd hE (by simp)
  | tensorR _ hc ih =>
      obtain ⟨E, ps, hE⟩ := ih
      rw [hc] at hE
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v' e pf u' v'' e' pg hf hg
        exact ⟨_, _, hg⟩
      · exact absurd hE (by simp)

end Expands

section Walk

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ)
  (Asel : SelAlg R) {Z : Type} (O : Z → ℕ → Asel.Sel)
  (AL : Z → LiftSelAlg n readers R.Perms H (T.moveSel readers hreaders)) (D : Z → Prop) (inProgram outP : CExpr S → H)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (v₀ : RowVisit S H Z (fun z => (AL z).Sel) d)

variable (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
    (couponOutL ρ k g tu).letters = S.output k)
  (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    outP c = wordPerm T.σ E.2.1)
  (htop : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
  (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
  (Q : (z : Z) → H → CExpr S → List (Fin d) → ℕ → (AL z).Sel → Prop)
  (hQc : ∀ z, D z → ∀ (ρ : H) (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel),
    Q z ρ (.comp f g) y off σ → Q z ρ f (y.take (nVars f)) off σ ∧
      Q z ρ g (y.drop (nVars f)) (off + nWord f)
        (outOL code act inProgram outP ws (AL z) (HoutL z) f (y.take (nVars f)) off ρ σ))
  (hQt : ∀ z, D z → ∀ (ρ : H) (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel),
    Q z ρ (.tensor f g) y off σ →
      Q z (permLift (outP g) ρ) f (y.take (nVars f)) off ((AL z).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
        (permLift (inProgram f) (permLift (outP g) ρ)) ((AL z).take (inLen ws f) σ)) ∧
      Q z ρ g (y.drop (nVars f)) (off + nWord f) ((AL z).drop (inLen ws f) σ))
  (hQ1 : ∀ z, D z → ∀ (ρ : H) (c : CExpr S) (y : List (Fin d)) (off : ℕ) (l : H) (σ : (AL z).Sel),
    Q z ρ c y off σ → Q z ρ c y off ((AL z).move 1 l σ)) (hact1 : ∀ t, act t 1 = 1)
  (hcR : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → ∀ f g, v.node = .comp f g → ∀ z, D z →
    v.CompRelift readers code act inProgram outP ws AL HoutL f g z)
  (hTv : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → ∀ f g, v.node = .tensor f g → ∀ z, D z →
    v.TensorMoves readers code act inProgram outP ws AL f g z)
  (hQ₀ : ∀ z, D z → Q z v₀.ρ v₀.node (v₀.y z) v₀.off (v₀.σ z))
  (Qo : CExpr S → Asel.Sel → Prop)
  (hout : ∀ z, D z → ∀ c : CExpr S, IsLeafC c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel)
      (ℓ : Expr.Labels R.Perms readers E.2.2), Q z ρ c y off σ →
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps y → OracleFits wp Asel (O z) Qo c off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr Asel (O z) c off) →
      ((AL z).den σ).map Sigma.fst = E.1 →
      (AL z).den (HoutL z c y off ρ σ) = T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((AL z).den σ))
  (hfit₀ : ∀ z, D z → OracleFits wp Asel (O z) Qo v₀.node v₀.off)

include hfit₀ in
/-- **The oracle fits every node of the walk when it fits the root**: the oracle fits a composite or a tensor product
exactly when it fits its arms at their offsets. -/
theorem rowVisits_oracleFits : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → ∀ z, D z →
    OracleFits wp Asel (O z) Qo v.node v.off := by
  intro v hv
  induction hv with
  | root => exact hfit₀
  | compL _ hn _ ih =>
      intro z hz
      have h := ih z hz
      rw [hn] at h
      exact h.1
  | compR _ hn _ ih =>
      intro z hz
      have h := ih z hz
      rw [hn] at h
      exact h.2
  | tensorL _ hn ih =>
      intro z hz
      have h := ih z hz
      rw [hn] at h
      exact h.1
  | tensorR _ hn ih =>
      intro z hz
      have h := ih z hz
      rw [hn] at h
      exact h.2

include hQc hQt hQ1 hact1 hQ₀ in
/-- **The invariant of the walk holds at every node of the walk when it holds at the root** (it passes to the arms by
`hQc` and `hQt`): the second arm of a composite reads the output of the first on the input moved by `1`, and the left
arm of a tensor product its part of the input moved by the top label of the right arm with its twist at the label `1`;
the move by `1` and the action on `1` are trivial. -/
theorem rowVisits_Q : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → ∀ z, D z →
    Q z v.ρ v.node (v.y z) v.off (v.σ z) := by
  intro v hv
  induction hv with
  | root => exact hQ₀
  | @compL v f g _ hn _ ih =>
      intro z hz
      have h := ih z hz
      rw [hn] at h
      exact (hQc z hz _ f g _ _ _ h).1
  | @compR v f g _ hn _ ih =>
      intro z hz
      have h := ih z hz
      rw [hn] at h
      show Q z v.ρ g ((v.y z).drop (nVars f)) (v.off + nWord f) (outOL code act inProgram outP ws (AL z) (HoutL z) f
        ((v.y z).take (nVars f)) v.off v.ρ ((AL z).move 1 (permLift (inProgram f) v.ρ) (v.σ z)))
      exact (hQc z hz _ f g _ _ _ (hQ1 z hz _ _ _ _ _ _ h)).2
  | @tensorL v f g _ hn ih =>
      intro z hz
      have h := ih z hz
      rw [hn] at h
      show Q z (permLift (outP g) v.ρ) f ((v.y z).take (nVars f)) v.off ((AL z).move
        (topCL code act inProgram outP g ((v.y z).drop (nVars f)) v.ρ * act (permTwist (inProgram g) (outP g) v.ρ) 1)
        (permLift (inProgram f) (permLift (outP g) v.ρ)) ((AL z).take (inLen ws f) (v.σ z)))
      rw [hact1, mul_one]
      exact (hQt z hz _ f g _ _ _ h).1
  | @tensorR v f g _ hn ih =>
      intro z hz
      have h := ih z hz
      rw [hn] at h
      exact (hQt z hz _ f g _ _ _ h).2

include couponLetters hinP houtP htop hwb hQc hQt hQ1 hact1 hQ₀ hout hfit₀ in
/-- **The output of a node of the walk on its moved input** (Lemmas 14.34, 13.25 and 13.27): at every tuple of the
domain and every consistent labelling of its expansion at its lift agreeing with its codes and the turns of the oracle,
the evaluator at the lifts reads its output selection on its input moved by `1`, where the invariant of the walk holds
(`outOL_spec_on` with the invariant as the condition on the inputs). -/
theorem RowVisit.outOL_moved_spec {v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v) (z : Z) (hz : D z)
    {E : Σ u v, OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws v.node = some (E, ps))
    (ℓ : Expr.Labels R.Perms readers E.2.2)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ E.2.2 ℓ)
    (hy : Agrees code hrL E.2.2 ℓ ps (v.y z))
    (hτ : Agrees code hrL E.2.2 ℓ (wordCoords ws X wp v.node) (oracleTurns hr Asel (O z) v.node v.off))
    (tu : TSel readers) (htu : (AL z).den ((AL z).move 1 (permLift (inProgram v.node) v.ρ) (v.σ z)) = tu)
    (heu : tu.letters = E.1) :
    (AL z).den (outOL code act inProgram outP ws (AL z) (HoutL z) v.node (v.y z) v.off v.ρ
      ((AL z).move 1 (permLift (inProgram v.node) v.ρ) (v.σ z))) = T.outSelL readers hreaders couponOutL v.ρ E.2.2 ℓ tu :=
  outOL_spec_on code act inProgram outP ws (AL z) (HoutL z) hr hrL
    (liftedSelLaws_lift T readers hreaders mat couponOutL couponLetters) hinP houtP htop hwb
    (fun c y off ρ σ => Q z ρ c y off σ) (fun f g y off ρ σ h => hQc z hz ρ f g y off σ h)
    (fun f g y off ρ σ h => hQt z hz ρ f g y off σ h)
    (fun c hcl _ _ hE' ρ ℓ' y off hcn hy' hq hw σ tu' hσ heu' hOI => by
      subst hσ
      exact hout z hz c hcl hE' ρ y off σ ℓ' hOI hcn hy' hq hw heu')
    v.node hE v.ρ ℓ (v.y z) v.off hc hy
    (rowVisits_oracleFits T readers hreaders act code ws wp Asel O AL D inProgram outP HoutL carries island v₀ Qo hfit₀ v hv
      z hz) hτ _ tu htu heu
    (hQ1 z hz _ _ _ _ _ _ (rowVisits_Q T readers hreaders act code ws AL D inProgram outP HoutL carries island v₀ Q hQc hQt
      hQ1 hact1 hQ₀ v hv z hz))

variable (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders)

include couponLetters hA hT hR in
/-- **Every node of the walk keeps its selections and has port words of line letters at every lift when its leaves
do** (Lemmas 14.37, 14.36 and 13.25): through the arms of the composites off the island cores and the occurrences read
at their outputs, and of the tensor products (`keepsSelL_comp`, `keepsSelL_tensor`). -/
theorem rowVisits_keepsLines
    (hleaf : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → IsEvalLeaf carries island v.node →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws v.node = some (E, ps) →
        T.KeepsSelL readers hreaders couponOutL laws mat A act E.2.2 ∧ (∀ a ∈ E.1, ∀ l : H, M.isLine (T.lo l a)) ∧
          ∀ a ∈ E.2.1, ∀ l : H, M.isLine (T.lo l a))
    (v : RowVisit S H Z (fun z => (AL z).Sel) d) (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v)
    {E : Σ u v, OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws v.node = some (E, ps)) :
    T.KeepsSelL readers hreaders couponOutL laws mat A act E.2.2 ∧ (∀ a ∈ E.1, ∀ l : H, M.isLine (T.lo l a)) ∧
      ∀ a ∈ E.2.1, ∀ l : H, M.isLine (T.lo l a) := by
  suffices key : ∀ (c : CExpr S) (v : RowVisit S H Z (fun z => (AL z).Sel) d),
      RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → v.node = c →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
        T.KeepsSelL readers hreaders couponOutL laws mat A act E.2.2 ∧ (∀ a ∈ E.1, ∀ l : H, M.isLine (T.lo l a)) ∧
          ∀ a ∈ E.2.1, ∀ l : H, M.isLine (T.lo l a) by exact key v.node v hv rfl hE
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro v hv hn E ps hE
      by_cases hl : (island (.comp f g) || occReadNode carries f g) = true
      · exact hleaf v hv (by rw [hn]; exact hl) (by rw [hn]; exact hE)
      · have hg' : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hl
        obtain ⟨u, w₁, w₂, e, e', pf, pg, hf, hgE, rfl, -⟩ := expandVars_comp_inv hE
        obtain ⟨hsf, hlu, -⟩ := ihf _ (RowVisits.compL hv hn hg') rfl hf
        obtain ⟨hsg, -, hlw⟩ := ihg _ (RowVisits.compR hv hn hg') rfl hgE
        exact ⟨T.keepsSelL_comp couponLetters hA hsf hsg, hlu, hlw⟩
  | tensor f g ihf ihg =>
      intro v hv hn E ps hE
      obtain ⟨u, w₁, u', w₂, e, e', pf, pg, hf, hgE, rfl, -⟩ := expandVars_tensor_inv hE
      obtain ⟨hsf, hlu, hlv⟩ := ihf _ (RowVisits.tensorL hv hn) rfl hf
      obtain ⟨hsg, hlu', hlv'⟩ := ihg _ (RowVisits.tensorR hv hn) rfl hgE
      refine ⟨T.keepsSelL_tensor couponLetters hA hT hR hsf hsg, fun a ha => ?_, fun a ha => ?_⟩
      · rcases List.mem_append.mp ha with ha | ha
        · exact hlu a ha
        · exact hlu' a ha
      · rcases List.mem_append.mp ha with ha | ha
        · exact hlv a ha
        · exact hlv' a ha
  | occ k => intro v hv hn E ps hE; exact hleaf v hv (by rw [hn]; trivial) (by rw [hn]; exact hE)
  | read a => intro v hv hn E ps hE; exact hleaf v hv (by rw [hn]; trivial) (by rw [hn]; exact hE)
  | table l s t => intro v hv hn E ps hE; exact hleaf v hv (by rw [hn]; trivial) (by rw [hn]; exact hE)
  | identity w => intro v hv hn E ps hE; exact hleaf v hv (by rw [hn]; trivial) (by rw [hn]; exact hE)
  | cup w => intro v hv hn E ps hE; exact hleaf v hv (by rw [hn]; trivial) (by rw [hn]; exact hE)
  | cap w => intro v hv hn E ps hE; exact hleaf v hv (by rw [hn]; trivial) (by rw [hn]; exact hE)
  | select ls => intro v hv hn E ps hE; exact hleaf v hv (by rw [hn]; trivial) (by rw [hn]; exact hE)

variable (hroot : ∃ E ps, CExpr.expandVars X ws v₀.node = some (E, ps))
  (hKL : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v →
    ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws v.node = some (E, ps) →
      T.KeepsSelL readers hreaders couponOutL laws mat A act E.2.2 ∧ (∀ a ∈ E.1, ∀ l : H, M.isLine (T.lo l a)) ∧
        ∀ a ∈ E.2.1, ∀ l : H, M.isLine (T.lo l a))
  (hletv : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → ∀ z, D z →
    ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws v.node = some (E, ps) →
      TSel.letters (v.outSel readers code act inProgram outP ws AL HoutL z) = E.2.1)

include couponLetters hinP houtP htop hwb hQc hQt hQ1 hact1 hQ₀ hout hfit₀ hA hT hR hroot hKL in
/-- **The support of a composite of the walk at a reached column** (Lemma 14.36, the field `comp` of the fold):
at every tuple, that of its first arm there and of its second arm on the output of the first (`suppAt_comp_iff`, the
output of the first arm read on the moved input by `RowVisit.outOL_moved_spec`). -/
theorem rowVisits_comp_supp (v : RowVisit S H Z (fun z => (AL z).Sel) d) (f g : CExpr S)
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v) (hn : v.node = .comp f g)
    (hg : (island (.comp f g) || occReadNode carries f g) = false) (col : Fin M.blocks) (z : Z) :
    v.suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z ↔
      D z ∧ (v.compL AL f).suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D
          col z ∧
        (v.compR code act inProgram outP ws AL HoutL f g).suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL
          X ws wp Asel O AL D col z := by
  obtain ⟨E, ps, hE⟩ := expands_of_rowVisits code act inProgram outP ws AL HoutL carries island X v₀ hroot v hv
  rw [hn] at hE
  obtain ⟨u, w₁, w₂, ef, eg, pf, pg, hf, hgE, rfl, -⟩ := expandVars_comp_inv hE
  have hvL := RowVisits.compL hv hn hg
  have hvR := RowVisits.compR hv hn hg
  have hnf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
  obtain ⟨hsf, -, hlv⟩ := hKL _ hvL hf
  obtain ⟨hsg, -, hlw⟩ := hKL _ hvR hgE
  refine RowVisit.suppAt_comp_iff W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D
    inProgram outP HoutL v hA hT hR couponLetters (fun _ _ _ => rfl) hn hf hgE hsf hsg hlv hlw
    (wordCoords_lt ws hwb f hf) (hinP f hf)
    (fun z hz => rowVisits_oracleFits T readers hreaders act code ws wp Asel O AL D inProgram outP HoutL carries island v₀ Qo
      hfit₀ _ hvL z hz) ?_ col z
  intro z hz ℓf hc hy hτ tu htu heu
  rw [← hnf] at hy
  exact RowVisit.outOL_moved_spec T readers hreaders mat A act couponOutL code hr hrL X ws wp Asel O AL D inProgram outP
    HoutL carries island v₀ couponLetters hinP houtP htop hwb Q hQc hQt hQ1 hact1 hQ₀ Qo hout hfit₀ hvL z hz hf ℓf hc
    hy hτ tu htu heu

include hinP houtP hroot hcR in
/-- **The output class of a composite of the walk is that of its second arm** (Lemma 14.36, the field `compO` of the
fold; `RowVisit.outCls_comp`). -/
theorem rowVisits_comp_outCls (VC : WordClasses T M) (v : RowVisit S H Z (fun z => (AL z).Sel) d) (f g : CExpr S)
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v) (hn : v.node = .comp f g)
    (col : Fin M.blocks) (K : Fin VC.classes) (z : Z) :
    v.outCls T readers hreaders code act inProgram outP ws AL HoutL VC D col K z ↔
      D z ∧ (v.compR code act inProgram outP ws AL HoutL f g).outCls T readers hreaders code act inProgram outP ws AL HoutL VC D
        col K z := by
  obtain ⟨E, ps, hE⟩ := expands_of_rowVisits code act inProgram outP ws AL HoutL carries island X v₀ hroot v hv
  rw [hn] at hE
  obtain ⟨u, w₁, w₂, ef, eg, pf, pg, hf, hgE, rfl, -⟩ := expandVars_comp_inv hE
  exact RowVisit.outCls_comp T readers hreaders VC D v hn ((houtP _ hE).trans (houtP g hgE).symm)
    ((hinP _ hE).trans (hinP f hf).symm) (fun z hz => hcR v hv f g hn z hz) col K z

variable (hS : T.ActsOnSorts readers hreaders act) (VC : WordClasses T M)
  (hU3v : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → ∀ z, D z →
    ∀ (c c' : Fin M.blocks) (K : Fin VC.classes), VC.classOf v.ρ c = some K → VC.classOf v.ρ c' = some K →
      (v.supp W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D c z ↔
        v.supp W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D c' z))
  (hvis : ∀ l c, T.Reached M l c → (VC.classOf l c).isSome)
  (hrep : ∀ l c Kc, T.Reached M l c → VC.classOf l c = some Kc → T.Reached M (VC.rep Kc).1 (VC.rep Kc).2)

include couponLetters hinP houtP htop hwb hQc hQt hQ1 hact1 hQ₀ hout hfit₀ hA hT hR hroot hKL hletv hS hU3v hvis
  hrep in
/-- **The support of a tensor product of the walk at a reached column** (Lemma 14.36, with the visible classes
of Lemma 14.36, the field `tens` of the fold): at every tuple, the union over the classes `K` of the output class `K` of
the right arm at the column, its support at the column and the support of the left arm at the representative of `K`
(`suppAt_tensor_iff`; the top label of the right arm by `topCL_spec`, its output on the moved part of the input by
`RowVisit.outOL_moved_spec`). -/
theorem rowVisits_tensor_supp (v : RowVisit S H Z (fun z => (AL z).Sel) d) (f g : CExpr S)
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v) (hn : v.node = .tensor f g)
    (col : Fin M.blocks) (z : Z) :
    v.suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z ↔
      D z ∧ ∃ K, (v.tensorR ws AL f g).outCls T readers hreaders code act inProgram outP ws AL HoutL VC D col K z ∧
        (v.tensorR ws AL f g).suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D
          col z ∧
        (v.tensorL code act inProgram outP ws AL f g).suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X
          ws wp Asel O AL D (VC.rep K).2 z := by
  obtain ⟨E, ps, hE⟩ := expands_of_rowVisits code act inProgram outP ws AL HoutL carries island X v₀ hroot v hv
  rw [hn] at hE
  obtain ⟨u, w₁, u', w₂, ef, eg, pf, pg, hf, hgE, rfl, -⟩ := expandVars_tensor_inv hE
  have hvL := RowVisits.tensorL hv hn
  have hvR := RowVisits.tensorR hv hn
  have hnf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
  obtain ⟨hsf, hlu, hlv⟩ := hKL _ hvL hf
  obtain ⟨hsg, -, hlv'⟩ := hKL _ hvR hgE
  refine RowVisit.suppAt_tensor_iff W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D
    inProgram outP HoutL v hA hT hR hS couponLetters (fun _ _ _ => rfl) VC hn hf hgE hsf hsg hlu hlv hlv'
    (wordCoords_lt ws hwb f hf) (hinP f hf) (hinP g hgE) (houtP g hgE) (inLen_spec X ws f hf).symm
    (fun z hz => rowVisits_oracleFits T readers hreaders act code ws wp Asel O AL D inProgram outP HoutL carries island v₀ Qo
      hfit₀ _ hvL z hz) ?_ ?_ (fun z hz => hletv _ hvR z hz hgE) (fun z hz => hU3v _ hvL z hz) hvis hrep col z
  · intro z hz ℓg hc hy _
    rw [← hnf] at hy
    exact (topCL_spec code act inProgram outP ws hrL (liftedSelLaws_lift T readers hreaders mat couponOutL couponLetters)
      hinP houtP htop g hgE v.ρ ℓg _ hc hy).symm
  · intro z hz ℓg hc hy hτ tu htu heu
    rw [← hnf] at hy
    exact RowVisit.outOL_moved_spec T readers hreaders mat A act couponOutL code hr hrL X ws wp Asel O AL D inProgram outP
      HoutL carries island v₀ couponLetters hinP houtP htop hwb Q hQc hQt hQ1 hact1 hQ₀ Qo hout hfit₀ hvR z hz hgE ℓg
      hc hy hτ tu htu heu

include houtP hroot hKL hletv hTv hvis hrep in
/-- **The output class of a tensor product of the walk** (Lemma 14.36, the field `tensO` of the fold): the union over
the output classes `K'` of the right arm at the column of the output class of the left arm at the representative of
`K'` (`RowVisit.outCls_tensor`), the outputs of the arms having the output letters of their expansions. -/
theorem rowVisits_tensor_outCls (v : RowVisit S H Z (fun z => (AL z).Sel) d)
    (f g : CExpr S) (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v) (hn : v.node = .tensor f g)
    (col : Fin M.blocks) (K : Fin VC.classes) (z : Z) :
    v.outCls T readers hreaders code act inProgram outP ws AL HoutL VC D col K z ↔
      D z ∧ ∃ K', (v.tensorR ws AL f g).outCls T readers hreaders code act inProgram outP ws AL HoutL VC D col K' z ∧
        (v.tensorL code act inProgram outP ws AL f g).outCls T readers hreaders code act inProgram outP ws AL HoutL VC D
          (VC.rep K').2 K z := by
  obtain ⟨E, ps, hE⟩ := expands_of_rowVisits code act inProgram outP ws AL HoutL carries island X v₀ hroot v hv
  have hE₀ := hE
  rw [hn] at hE
  obtain ⟨u, w₁, u', w₂, ef, eg, pf, pg, hf, hgE, rfl, -⟩ := expandVars_tensor_inv hE
  have houtT : outP (.tensor f g) = outP g * outP f := by
    rw [houtP _ hE, houtP f hf, houtP g hgE]
    exact wordPerm_append T.σ w₁ w₂
  refine RowVisit.outCls_tensor T readers hreaders VC D v hn houtT (fun z hz => hTv v hv f g hn z hz)
    (fun z hz => by rw [hletv _ (RowVisits.tensorL hv hn) z hz hf, houtP f hf])
    (fun z hz => by rw [hletv _ (RowVisits.tensorR hv hn) z hz hgE, houtP g hgE])
    (fun z hz => T.isLine_of_mem_selWord readers hreaders _ (by rw [hletv v hv z hz hE₀]; exact (hKL v hv hE₀).2.2) _)
    hvis hrep col K z

end Walk

end SymPlGH.Evaluation.Odd.Record
