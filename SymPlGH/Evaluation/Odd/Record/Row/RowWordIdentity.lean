module

public import SymPlGH.Evaluation.Odd.Record.Row.RowFields
public import SymPlGH.Evaluation.Odd.Record.Row.RowOutputs

/-!
# The supports and the output classes of the identities of the walk

Lemma 14.36 (the word tables read the word at its positions; at an
arrow column the completed reading of an old map between total lines is zero or an isomorphism; every
reached block has a visible class).

The row of an identity of a word at a column is nonzero exactly when its selected input word has a left block there
(`rowNZ_identity_iff`, from `WordLines.fullRowOfL_id_ne_zero_iff`): its only label is `1` and its output is its input.
So at a reached column the support of an identity of the walk is the union over the classes of the tuples at which its
selected input word carries the column into the class, and its output class is that class
(`RowVisit.suppAt_identity_iff`, `RowVisit.outCls_identity_iff`), when every block reached from a reached column by the
input word has a class.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion portWordAt)

section Identity

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ)

/-- **The row of an identity at a column is nonzero exactly when its selected input word has a left block there**
(Lemma 14.36), at the codes of no variable and turns agreeing with its label `1`, when its selected input word has line
letters. -/
theorem rowNZ_identity_iff (hA : TwistLaws R A act) (ρ : H) (w : ℕ × Bool) (y τ : List (Fin d))
    (tu : TSel readers) (col : Fin M.blocks) (hy : y = [])
    (hτ : Agrees code hrL (Expr.id (S := S) ((portWordAt ws w).map X.letterOf)) (1 : R.Perms)
      (wordCoords ws X wp (.identity w)) τ)
    (eu : tu.letters = (portWordAt ws w).map X.letterOf)
    (hl : ∀ x ∈ T.selWord readers hreaders tu (leftLift T.σ ((portWordAt ws w).map X.letterOf) ρ), M.isLine x.1) :
    rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ρ (.identity w) y τ tu col ↔
      (M.leftOf (T.selWord readers hreaders tu (leftLift T.σ ((portWordAt ws w).map X.letterOf) ρ)) col).isSome := by
  set u := (portWordAt ws w).map X.letterOf with hu
  have hmv : T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu = tu := T.moveSel_one readers hreaders _ tu
  unfold rowNZ
  constructor
  · rintro ⟨E, ps, hE, ℓ, eu', ev, hc, -, -, hne⟩
    simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    have hℓ : ℓ = 1 := hc
    subst hℓ
    change W.fullRowOfL T readers hreaders mat A hsize ρ (Expr.id u) 1 1 1 tu
      (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu) eu' ev col ≠ 0 at hne
    rw [W.fullRowOfL_congr_out T readers hreaders hsize ρ _ 1 1 1 tu _ tu eu' hmv ev eu'] at hne
    exact (W.fullRowOfL_id_ne_zero_iff T readers hreaders hsize hA ρ u tu eu' hl col).mp hne
  · intro hs
    have ev : (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu).letters = u := by rw [hmv]; exact eu
    refine ⟨_, [], rfl, (1 : R.Perms), eu, ev, rfl, by rw [hy]; exact List.Forall₂.nil, hτ, ?_⟩
    change W.fullRowOfL T readers hreaders mat A hsize ρ (Expr.id u) 1 1 1 tu
      (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu) eu ev col ≠ 0
    rw [W.fullRowOfL_congr_out T readers hreaders hsize ρ _ 1 1 1 tu _ tu eu hmv ev eu]
    exact (W.fullRowOfL_id_ne_zero_iff T readers hreaders hsize hA ρ u tu eu hl col).mpr hs

variable (Asel : SelAlg R) {Z : Type} (O : Z → ℕ → Asel.Sel)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : Z → LiftSelAlg n readers R.Perms H mv) (D : Z → Prop) (inProgram outP : CExpr S → H)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel) (VC : WordClasses T M)

namespace RowVisit

variable (v : RowVisit S H Z (fun z => (AL z).Sel) d)

/-- **The support of an identity of the walk at a column is the union over the classes of the tuples at which its
selected input word carries the reached column into the class** (Lemma 14.36): on the domain, when it has no
variable, its turns agree with its label `1`, its input has the letters of its word with line letters, and every block
reached from a reached column by its input word has a class. -/
theorem suppAt_identity_iff (hA : TwistLaws R A act) {w : ℕ × Bool} (hn : v.node = .identity w)
    (hy : ∀ z, D z → v.y z = [])
    (hτ : ∀ z, D z → Agrees code hrL (Expr.id (S := S) ((portWordAt ws w).map X.letterOf)) (1 : R.Perms)
      (wordCoords ws X wp (.identity w)) (oracleTurns hr Asel (O z) v.node v.off))
    (hlet : ∀ z, D z → TSel.letters ((AL z).den (v.σ z)) = (portWordAt ws w).map X.letterOf)
    (hl : ∀ z, D z → ∀ x ∈ T.selWord readers hreaders ((AL z).den (v.σ z))
      (leftLift T.σ ((portWordAt ws w).map X.letterOf) v.ρ), M.isLine x.1)
    (hcls : ∀ z, D z → ∀ c, T.Reached M v.ρ c → ∀ b, M.leftOf (T.selWord readers hreaders ((AL z).den (v.σ z))
      (leftLift T.σ ((portWordAt ws w).map X.letterOf) v.ρ)) c = some b →
        (VC.classOf (leftLift T.σ ((portWordAt ws w).map X.letterOf) v.ρ) b).isSome)
    (col : Fin M.blocks) (z : Z) :
    v.suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z ↔
      D z ∧ ∃ K : Fin VC.classes, T.Reached M v.ρ col ∧ D z ∧
        (M.leftOf (T.selWord readers hreaders ((AL z).den (v.σ z))
          (leftLift T.σ ((portWordAt ws w).map X.letterOf) v.ρ)) col).bind
            (VC.classOf (leftLift T.σ ((portWordAt ws w).map X.letterOf) v.ρ)) = some K := by
  have key : ∀ z, D z → (rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp v.ρ v.node (v.y z)
      (oracleTurns hr Asel (O z) v.node v.off) ((AL z).den (v.σ z)) col ↔
        (M.leftOf (T.selWord readers hreaders ((AL z).den (v.σ z))
          (leftLift T.σ ((portWordAt ws w).map X.letterOf) v.ρ)) col).isSome) := by
    intro z hz
    have hτ' := hτ z hz
    rw [hn] at hτ' ⊢
    exact rowNZ_identity_iff W T readers hreaders mat A act couponOutL hsize code hrL X ws wp hA v.ρ w _ _ _ col
      (hy z hz) hτ' (hlet z hz) (hl z hz)
  unfold suppAt supp
  constructor
  · rintro ⟨hR, hz, hrow⟩
    rw [key z hz] at hrow
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hrow
    obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp (hcls z hz col hR b hb)
    exact ⟨hz, K, hR, hz, by rw [hb, Option.bind_some, hK]⟩
  · rintro ⟨hz, K, hR, -, hK⟩
    refine ⟨hR, hz, ?_⟩
    rw [key z hz]
    cases hb : M.leftOf (T.selWord readers hreaders ((AL z).den (v.σ z))
      (leftLift T.σ ((portWordAt ws w).map X.letterOf) v.ρ)) col with
    | none => rw [hb] at hK; exact absurd hK (by simp)
    | some b => rfl

/-- **The output class of an identity of the walk at a reached column is the class into which its selected input word
carries the column** (Lemma 14.36): on the domain, when its output selection is its input and its output permutation
lifts to the left lift of its word. -/
theorem outCls_identity_iff {w : ℕ × Bool}
    (hsel : ∀ z, D z → v.outSel readers code act inProgram outP ws AL HoutL z = (AL z).den (v.σ z))
    (hlift : permLift (outP v.node) v.ρ = leftLift T.σ ((portWordAt ws w).map X.letterOf) v.ρ)
    (col : Fin M.blocks) (K : Fin VC.classes) (z : Z) :
    v.outCls T readers hreaders code act inProgram outP ws AL HoutL VC D col K z ↔
      T.Reached M v.ρ col ∧ D z ∧
        (M.leftOf (T.selWord readers hreaders ((AL z).den (v.σ z))
          (leftLift T.σ ((portWordAt ws w).map X.letterOf) v.ρ)) col).bind
            (VC.classOf (leftLift T.σ ((portWordAt ws w).map X.letterOf) v.ρ)) = some K := by
  unfold outCls
  rw [hlift]
  constructor
  · rintro ⟨hz, hR, hK⟩
    rw [hsel z hz] at hK
    exact ⟨hR, hz, hK⟩
  · rintro ⟨hR, hz, hK⟩
    rw [← hsel z hz] at hK
    exact ⟨hz, hR, hK⟩

end RowVisit

end Identity

end SymPlGH.Evaluation.Odd.Record
