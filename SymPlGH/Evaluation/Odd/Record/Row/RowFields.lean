module

public import SymPlGH.Evaluation.Odd.Record.Row.RowIdentities
public import SymPlGH.Evaluation.Odd.Record.Row.RowMapSig

/-!
# The supports of the nodes of the walk at the reached columns

Lemma 12.9 (at every node `v` and every column `gamma` whose typed pair lies in `C_0`, the support
`R_(v,gamma)`; at a node of kind O and an arrow column `c` a composition is nonzero exactly when both children
are, and a tensor exactly when the second child is nonzero at `c` and, for the class `H` of `w(c)`, the first is
nonzero at `b_H`), Lemma 12.7 (whether a column of a native node is nonzero is constant on every visible class of
right blocks), read in the labelled frame of Lemma 13.27.

* `RowVisit.suppAt`: the support of a node of the walk at a column reached from the reading block at its lift;
* `RowVisit.suppAt_comp_iff`, `RowVisit.suppAt_tensor_iff`: **the identities of the supports of the composites and
  the tensor products at every tuple**, the facts of the walk holding on the domain;
* `RowVisit.supp_congr_class`: **the support of a node is constant on the visible classes of its columns** when its
  expansion keeps its selections and has words of line letters at every lift, through its image in a signature with
  mirrors (`LiftedLetters.cons_mapSig`, `WordLines.fullRowOfL_mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr readsOn)

section Fields

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ)
  (Asel : SelAlg R) {Z : Type} (O : Z → ℕ → Asel.Sel)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : Z → LiftSelAlg n readers R.Perms H mv) (D : Z → Prop) (inProgram outP : CExpr S → H)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)

namespace RowVisit

variable (v : RowVisit S H Z (fun z => (AL z).Sel) d)

/-- **The support of a node of the walk at a reached column** (Lemma 12.9: the columns whose pairs lie in `C_0`): the
support of its row at a column reached from the reading block at its lift. -/
def suppAt (col : Fin M.blocks) (z : Z) : Prop :=
  T.Reached M v.ρ col ∧ v.supp W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z

/-- **The support of a composite of the walk at a reached column** is that of its first arm there and of its second arm
on the output of the first (Lemma 12.9 at a node of kind O), at every tuple, when the arms expand, keep their
selections and have output words of line letters at every lift, and, on the domain, the oracle fits the first arm and
the evaluator at the lifts reads its output on the moved input of the composite at its consistent labellings agreeing
with the codes and the turns. -/
theorem suppAt_comp_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (hcl : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k → (couponOutL ρ k g tu).letters = S.output k)
    (hmv : ∀ g l w, mv g l w = T.moveSel readers hreaders g l w) {f g : CExpr S} (hv : v.node = .comp f g)
    {u w₁ w₂ : List (Fin n)} {ef : OExpr S u w₁} {eg : OExpr S w₁ w₂} {pf pg : List ℕ}
    (hf : CExpr.expandVars X ws f = some (⟨u, w₁, ef⟩, pf)) (hg : CExpr.expandVars X ws g = some (⟨w₁, w₂, eg⟩, pg))
    (hsf : T.KeepsSelL readers hreaders couponOutL laws mat A act ef)
    (hsg : T.KeepsSelL readers hreaders couponOutL laws mat A act eg)
    (hlv : ∀ a ∈ w₁, ∀ l : H, M.isLine (T.lo l a)) (hlw : ∀ a ∈ w₂, ∀ l : H, M.isLine (T.lo l a))
    (hwf : ∀ p ∈ wordCoords ws X wp f, p < Expr.arity ef) (hinPf : inProgram f = wordPerm T.σ u)
    {Q : CExpr S → Asel.Sel → Prop} (hfit : ∀ z, D z → OracleFits wp Asel (O z) Q f v.off)
    (hspec : ∀ z, D z → ∀ ℓf : Expr.Labels R.Perms readers ef,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ ef ℓf →
      Agrees code hrL ef ℓf pf ((v.y z).take pf.length) →
      Agrees code hrL ef ℓf (wordCoords ws X wp f) (oracleTurns hr Asel (O z) f v.off) →
      ∀ tu : TSel readers, (AL z).den ((AL z).move 1 (permLift (inProgram f) v.ρ) (v.σ z)) = tu → tu.letters = u →
        (AL z).den (outOL code act inProgram outP ws (AL z) (HoutL z) f ((v.y z).take (nVars f)) v.off v.ρ
          ((AL z).move 1 (permLift (inProgram f) v.ρ) (v.σ z))) = T.outSelL readers hreaders couponOutL v.ρ ef ℓf tu)
    (col : Fin M.blocks) (z : Z) :
    v.suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z ↔
      D z ∧ (v.compL AL f).suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D
          col z ∧
        (v.compR code act inProgram outP ws AL HoutL f g).suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL
          X ws wp Asel O AL D col z := by
  by_cases hz : D z
  · unfold suppAt
    rw [supp_comp_iff W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D inProgram outP HoutL
      hA hT hR hcl hmv v hv hf hg hsf hsg hlv hlw hwf hinPf z (hfit z hz) (hspec z hz) col]
    exact ⟨fun ⟨hc, hD, h1, h2⟩ => ⟨hD, ⟨hc, h1⟩, hc, h2⟩, fun ⟨hD, ⟨hc, h1⟩, _, h2⟩ => ⟨hc, hD, h1, h2⟩⟩
  · exact ⟨fun h => absurd h.2.1 hz, fun h => absurd h.1 hz⟩

/-- **The support of a tensor product of the walk at a reached column** (Lemma 12.9 at a node of kind O, with the
visible classes of Lemma 12.7) at every tuple: the union over the classes `K` of the image of the column under the
output of the right arm of the output class `K` of the right arm, its support at the column, and the support of the
left arm at the representative of `K`, under the hypotheses of `suppR_tensor_iff` holding on the domain. -/
theorem suppAt_tensor_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (hS : T.ActsOnSorts readers hreaders act)
    (hcl : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k → (couponOutL ρ k g tu).letters = S.output k)
    (hmv : ∀ g l w, mv g l w = T.moveSel readers hreaders g l w) (VC : WordClasses T M) {f g : CExpr S}
    (hv : v.node = .tensor f g) {u w₁ u' w₂ : List (Fin n)} {ef : OExpr S u w₁} {eg : OExpr S u' w₂}
    {pf pg : List ℕ} (hf : CExpr.expandVars X ws f = some (⟨u, w₁, ef⟩, pf))
    (hg : CExpr.expandVars X ws g = some (⟨u', w₂, eg⟩, pg))
    (hsf : T.KeepsSelL readers hreaders couponOutL laws mat A act ef)
    (hsg : T.KeepsSelL readers hreaders couponOutL laws mat A act eg)
    (hlu : ∀ a ∈ u, ∀ l : H, M.isLine (T.lo l a)) (hlv : ∀ a ∈ w₁, ∀ l : H, M.isLine (T.lo l a))
    (hlv' : ∀ a ∈ w₂, ∀ l : H, M.isLine (T.lo l a)) (hwf : ∀ p ∈ wordCoords ws X wp f, p < Expr.arity ef)
    (hinPf : inProgram f = wordPerm T.σ u) (hinPg : inProgram g = wordPerm T.σ u') (houtPg : outP g = wordPerm T.σ w₂)
    (hinLen : inLen ws f = u.length) {Q : CExpr S → Asel.Sel → Prop}
    (hfit : ∀ z, D z → OracleFits wp Asel (O z) Q f v.off)
    (htopspec : ∀ z, D z → ∀ ℓg : Expr.Labels R.Perms readers eg,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ eg ℓg →
      Agrees code hrL eg ℓg pg ((v.y z).drop pf.length) →
      Agrees code hrL eg ℓg (wordCoords ws X wp g) (oracleTurns hr Asel (O z) g (v.off + nWord f)) →
        Expr.top eg ℓg = topCL code act inProgram outP g ((v.y z).drop (nVars f)) v.ρ)
    (hspecG : ∀ z, D z → ∀ ℓg : Expr.Labels R.Perms readers eg,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ eg ℓg →
      Agrees code hrL eg ℓg pg ((v.y z).drop pf.length) →
      Agrees code hrL eg ℓg (wordCoords ws X wp g) (oracleTurns hr Asel (O z) g (v.off + nWord f)) →
      ∀ tu : TSel readers,
        (AL z).den ((AL z).move 1 (permLift (inProgram g) v.ρ) ((AL z).drop (inLen ws f) (v.σ z))) = tu → tu.letters = u' →
        (AL z).den (outOL code act inProgram outP ws (AL z) (HoutL z) g ((v.y z).drop (nVars f)) (v.off + nWord f) v.ρ
          ((AL z).move 1 (permLift (inProgram g) v.ρ) ((AL z).drop (inLen ws f) (v.σ z)))) =
            T.outSelL readers hreaders couponOutL v.ρ eg ℓg tu)
    (hletG : ∀ z, D z → TSel.letters ((v.tensorR ws AL f g).outSel readers code act inProgram outP ws AL HoutL z) = w₂)
    (hU3 : ∀ z, D z → ∀ (c c' : Fin M.blocks) (K : Fin VC.classes),
        VC.classOf (v.tensorL code act inProgram outP ws AL f g).ρ c = some K →
        VC.classOf (v.tensorL code act inProgram outP ws AL f g).ρ c' = some K →
      ((v.tensorL code act inProgram outP ws AL f g).supp W T readers hreaders mat A act couponOutL hsize code hr hrL X ws
          wp Asel O AL D c z ↔
        (v.tensorL code act inProgram outP ws AL f g).supp W T readers hreaders mat A act couponOutL hsize code hr hrL X ws
          wp Asel O AL D c' z))
    (hvis : ∀ l c, T.Reached M l c → (VC.classOf l c).isSome)
    (hrep : ∀ l c Kc, T.Reached M l c → VC.classOf l c = some Kc → T.Reached M (VC.rep Kc).1 (VC.rep Kc).2)
    (col : Fin M.blocks) (z : Z) :
    v.suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z ↔
      D z ∧ ∃ K, (v.tensorR ws AL f g).outCls T readers hreaders code act inProgram outP ws AL HoutL VC D col K z ∧
        (v.tensorR ws AL f g).suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D
          col z ∧
        (v.tensorL code act inProgram outP ws AL f g).suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X
          ws wp Asel O AL D (VC.rep K).2 z := by
  by_cases hz : D z
  · exact suppR_tensor_iff W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D inProgram outP
      HoutL hA hT hR hS hcl hmv VC v hv hf hg hsf hsg hlu hlv hlv' hwf hinPf hinPg houtPg hinLen z hz (hfit z hz)
      (htopspec z hz) (hspecG z hz) (hletG z hz) (hU3 z hz) hvis hrep col
  · exact ⟨fun h => absurd h.2.1 hz, fun h => absurd h.1 hz⟩

/-- **The support of a node of the walk is constant on the visible classes of its columns** (Section 12): when its
expansion keeps its selections and has words of line letters at every lift, read through a map of its coupon types
into a signature with genuine cups and caps and mirrors keeping the words, the matrices and the outputs, the bent
probes there being good and the dual letters an involution, the rows of the node at two columns of one visible class
at its lift are nonzero together at every consistent labelling (`WordLines.fullRowOfL_ne_zero_congr` at the image, the
input word bent back by the genuine cups). -/
theorem supp_congr_class [Finite H] (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) {S' : CouponSignature n} (φ : Fin S.coupons → Fin S'.coupons)
    (hin : ∀ k, S'.input (φ k) = S.input k) (hout : ∀ k, S'.output (φ k) = S.output k)
    {mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K}
    (hmat : ∀ k, HEq (mat' (φ k)) (mat k))
    {couponOutL' : H → Fin S'.coupons → R.Perms → TSel readers → TSel readers}
    (hco : ∀ ρ k g tu, couponOutL' ρ (φ k) g tu = couponOutL ρ k g tu) (K : LoopCaps R laws T S' mat' A)
    {dual : Fin n → Fin n} (hL : T.TotalLines M dual) (Mr : LiftMirrors R T.dim S' mat')
    (hdd : ∀ a, K.dual (K.dual a) = a)
    (hgood : ∀ (w : List (Fin n)) {v' : List (Fin n)} (e : Expr S' (dualRev K.dual w) v'),
      Mr.Good (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (S := S') (dualRev K.dual w)) e)))
    {E : Σ u v, OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws v.node = some (E, ps))
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act E.2.2)
    (hlu : ∀ a ∈ E.1, ∀ l : H, M.isLine (T.lo l a)) (hlv : ∀ a ∈ E.2.1, ∀ l : H, M.isLine (T.lo l a))
    (z : Z) {c c' : Fin M.blocks}
    (hcl : (K.visibleClasses readers hreaders M hA hT hL).classOf v.ρ c =
      (K.visibleClasses readers hreaders M hA hT hL).classOf v.ρ c') :
    v.supp W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D c z ↔
      v.supp W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D c' z := by
  obtain ⟨u, v', e⟩ := E
  dsimp only at hs hlu hlv
  obtain ⟨w, rfl⟩ : ∃ w, dualRev K.dual w = u := ⟨_, dualRev_dualRev K.dual hdd u⟩
  unfold RowVisit.supp
  refine and_congr_right fun _ => rowNZ_congr_col W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ?_
  intro E' ps' hE' ℓ eu ev hc
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hE'.symm.trans hE))
  obtain ⟨ν, hν⟩ := Expr.exists_isOnes (G := R.Perms) (readers := readers) (Bend.cupW K.dual K.cupE w)
    (Expr.forcedBy_cupW K.dual K.cupE K.forcedBy_cupE w)
  have hs' := T.keepsSelL_mapSig φ hin hout hmat A hreaders couponOutL couponOutL' hco e hs
  have htv : ∀ ρ₀ : H, T.outSelL readers hreaders couponOutL' ρ₀ (Expr.mapSig φ hin hout e)
      (Expr.labelsMap R.Perms readers φ hin hout e ℓ)
        (T.moveSel readers hreaders 1 (leftLift T.σ (dualRev K.dual w) ρ₀) ((AL z).den (v.σ z))) =
      T.outSelL readers hreaders couponOutL ρ₀ e ℓ
        (T.moveSel readers hreaders 1 (leftLift T.σ (dualRev K.dual w) ρ₀) ((AL z).den (v.σ z))) := fun ρ₀ =>
    T.outSelL_mapSig φ hin hout hreaders couponOutL couponOutL' hco ρ₀ e ℓ _
  have key : ∀ ρ₀ : H, leftLift T.σ w (leftLift T.σ (dualRev K.dual w) v.ρ) = ρ₀ →
      ∀ (hc₀ : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ₀ e ℓ)
        (ev₀ : (T.outSelL readers hreaders couponOutL ρ₀ e ℓ
          (T.moveSel readers hreaders 1 (leftLift T.σ (dualRev K.dual w) ρ₀) ((AL z).den (v.σ z)))).letters = v'),
        (K.visibleClasses readers hreaders M hA hT hL).classOf ρ₀ c =
          (K.visibleClasses readers hreaders M hA hT hL).classOf ρ₀ c' →
        (W.fullRowOfL T readers hreaders mat A hsize ρ₀ e ℓ 1 1 ((AL z).den (v.σ z)) _ eu ev₀ c ≠ 0 ↔
          W.fullRowOfL T readers hreaders mat A hsize ρ₀ e ℓ 1 1 ((AL z).den (v.σ z)) _ eu ev₀ c' ≠ 0) := by
    intro ρ₀ e₀
    subst e₀
    intro hc₀ ev₀ hcl₀
    have ev' : (T.outSelL readers hreaders couponOutL' (leftLift T.σ w (leftLift T.σ (dualRev K.dual w) v.ρ))
        (Expr.mapSig φ hin hout e)
        (Expr.labelsMap R.Perms readers φ hin hout e ℓ)
        (T.moveSel readers hreaders 1 (leftLift T.σ (dualRev K.dual w)
          (leftLift T.σ w (leftLift T.σ (dualRev K.dual w) v.ρ))) ((AL z).den (v.σ z)))).letters = v' := by
      rw [htv]
      exact ev₀
    have hrow : ∀ x, W.fullRowOfL T readers hreaders mat A hsize
        (leftLift T.σ w (leftLift T.σ (dualRev K.dual w) v.ρ)) e ℓ 1 1 ((AL z).den (v.σ z)) _ eu ev₀ x =
        W.fullRowOfL T readers hreaders mat' A hsize (leftLift T.σ w (leftLift T.σ (dualRev K.dual w) v.ρ))
          (Expr.mapSig φ hin hout e) (Expr.labelsMap R.Perms readers φ hin hout e ℓ) 1 1 ((AL z).den (v.σ z)) _ eu
          ev' x := fun x =>
      (W.fullRowOfL_mapSig T readers hreaders φ hin hout hmat A hsize _ e ℓ 1 1 _ _ eu ev₀ x).symm.trans
        (W.fullRowOfL_congr_out T readers hreaders hsize _ (Expr.mapSig φ hin hout e)
          (Expr.labelsMap R.Perms readers φ hin hout e ℓ) 1 1 _ _ _ eu (htv _).symm ev₀ ev' x)
    rw [hrow c, hrow c']
    exact W.fullRowOfL_ne_zero_congr T readers hreaders hsize hA hT hR K hL Mr w _ eu (Expr.mapSig φ hin hout e) _
      ν hν (Expr.labelsMap R.Perms readers φ hin hout e ℓ) ((T.cons_mapSig φ hin hout hmat A _ e ℓ).mpr hc₀) hs' ev'
      (T.isLine_of_mem_selWord readers hreaders _ (by rw [ev']; exact hlv) _)
      (T.isLine_of_mem_selWord readers hreaders _ (by rw [eu]; exact hlu) _) (hgood w _) hcl₀
  have hbent := leftLift_bent T.σ K.dual K.sigma_dual w v.ρ
  exact key _ hbent hc ev hcl

end RowVisit

end Fields

end SymPlGH.Evaluation.Odd.Record
