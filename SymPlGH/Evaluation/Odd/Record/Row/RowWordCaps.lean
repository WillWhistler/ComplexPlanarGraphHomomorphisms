module

public import SymPlGH.Evaluation.Odd.Record.Row.RowWordCups

@[expose] public section

attribute [local simp] Function.swap

/-!
# The supports of the read caps of the walk

Lemma 14.36 (the cap pairs the two inverse lines nondegenerately; the word tables
read the word at its positions), Lemma 14.37 (the cap reverses the row by the snake identity), the diagonal rule after
Lemma 14.36 (at a consistent label the value of a cap on the unit is `1 ⊗ cap`, and moving a selection through the bend
gives the dual selection at the same slot. Distinct slots then kill the
result by orthogonality), Lemmas 14.32 and 13.23.

The row of a read cap at the lifts at a column is nonzero exactly when its readers read the slots of its input, these
are diagonal, and the second half of its selected input word has a left block at the column
(`WordLines.capRows_of_capVecRows`). A diagonal cap turn returns every column at which its second half is defined
(`MoritaLines.leftOf_capTurn_of_dualLines`). So when the readers read the slots of a diagonal input, the row of a read
cap at a column is nonzero exactly when its selected input word has a left block there (`rowNZ_cap_iff`), and at a
reached column the support of a read cap of the walk is the union over the classes of the tuples at which its selected
input word carries the column into the class (`RowVisit.suppAt_cap_iff`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion portWordAt OExpr Letter Word dualLetter readCap readsOn ForcedBy
  MapRep capRep)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Cap

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ)

/-- **When the readers read the slots of a diagonal input, the row of a read cap at a column is nonzero exactly when
its selected input word has a left block there** (Lemma 14.36; Lemma 14.37; the diagonal rule after Lemma 14.36): at
the codes of no variable and turns read by a consistent labelling, when the read caps of the datum have the rows of the
cap turns, the duals have the transposed lines and the input has line letters. -/
theorem rowNZ_cap_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k)
    (letterCap : ∀ a : Letter, OExpr S [X.letterOf (dualLetter a), X.letterOf a] [])
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (letterCap a))
    (hut : ∀ a, Expr.Untwisted T.σ (letterCap a)) (hcaps : ∀ a, MapRep T.dim mat (letterCap a) (capRep 1))
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) =
      R.dual (T.lo l (X.letterOf x)))
    (hCV : ∀ Wd, W.CapVecRows Wd) (hDL : M.DualLines) (hdd : ∀ a, R.dual (R.dual a) = a) (ρ : H)
    (w : ℕ × Bool) (hX : X.cap (portWordAt ws w) = some (readCap X.letterOf letterCap (portWordAt ws w)))
    (y τ : List (Fin d)) (tu : TSel readers) (col : Fin M.blocks) (hy : y = [])
    (hlet : tu.letters = (WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf)
    (hlab : ∃ ℓ : Expr.Labels R.Perms readers (readCap X.letterOf letterCap (portWordAt ws w)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (readCap X.letterOf letterCap (portWordAt ws w)) ℓ ∧
      Agrees code hrL (readCap X.letterOf letterCap (portWordAt ws w)) ℓ (wordCoords ws X wp (.cap w)) τ)
    (hrd : ∀ ℓ : Expr.Labels R.Perms readers (readCap X.letterOf letterCap (portWordAt ws w)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (readCap X.letterOf letterCap (portWordAt ws w)) ℓ →
      Agrees code hrL (readCap X.letterOf letterCap (portWordAt ws w)) ℓ (wordCoords ws X wp (.cap w)) τ →
      T.outSelL readers hreaders couponOutL ρ
        (readsOn ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf)) ℓ.2.1 tu = tu)
    (hdiag : TurnDiag (portWordAt ws w).length tu.pos)
    (hl : ∀ x ∈ T.selWord readers hreaders tu
      (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) ρ), M.isLine x.1) :
    rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ρ (.cap w) y τ tu col ↔
      (M.leftOf (T.selWord readers hreaders tu
        (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) ρ)) col).isSome := by
  obtain ⟨hs, hlen, hdrop⟩ :=
    T.selWord_capTurn readers hreaders X.letterOf hσ hdualL (portWordAt ws w) ρ tu hlet
  have hpos := T.posOf_selWord readers hreaders tu
    (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) ρ)
  have hl1 : ∀ x ∈ T.selWord readers hreaders tu
      (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) ρ * 1),
      M.isLine x.1 := by
    rw [mul_one]
    exact hl
  -- the row of the read cap through the rows of the cap turns
  have hrow : ∀ (ℓ : Expr.Labels R.Perms readers (readCap X.letterOf letterCap (portWordAt ws w)))
      (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (readCap X.letterOf letterCap (portWordAt ws w)) ℓ)
      (ev : (T.outSelL readers hreaders couponOutL ρ (readCap X.letterOf letterCap (portWordAt ws w)) ℓ
        (T.moveSel readers hreaders 1
          (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) ρ) tu)).letters =
            []),
      (W.fullRowOfL T readers hreaders mat A hsize ρ (readCap X.letterOf letterCap (portWordAt ws w)) ℓ 1 1 tu _ hlet
          ev col ≠ 0 ↔
        T.outSelL readers hreaders couponOutL ρ
            (readsOn ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf)) ℓ.2.1 tu = tu ∧
          (M.leftOf (T.selWord readers hreaders tu
            (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) ρ)) col).isSome) :=
      by
    intro ℓ hc ev
    rw [W.capRows_of_capVecRows T readers hreaders hsize hA hT hR couponLetters X.letterOf letterCap hnat hut hcaps
      hσ hdualL hCV (portWordAt ws w) ρ ℓ hc tu hlet ev hl1 col]
    constructor
    · rintro ⟨hrd', hd, hsec⟩
      refine ⟨hrd', ?_⟩
      rw [MoritaLines.leftOf_capTurn_of_dualLines hDL hdd _ _ hs (by rw [hpos, hlen]; exact hd) hl col
        (by rw [hlen, hdrop]; exact hsec)]
      rfl
    · rintro ⟨hrd', hwhole⟩
      refine ⟨hrd', hdiag, ?_⟩
      have := MoritaLines.isSome_leftOf_drop hwhole (portWordAt ws w).length
      rwa [hdrop] at this
  constructor
  · rintro ⟨E, ps, hE, ℓ, eu, ev, hc, -, hτ, hne⟩
    simp only [CExpr.expandVars, hX, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    exact ((hrow ℓ hc ev).mp hne).2
  · intro hwhole
    obtain ⟨ℓ, hc, hτ⟩ := hlab
    have ev : (T.outSelL readers hreaders couponOutL ρ (readCap X.letterOf letterCap (portWordAt ws w)) ℓ
        (T.moveSel readers hreaders 1
          (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) ρ) tu)).letters =
            [] :=
      T.letters_outSelL couponLetters ρ _ ℓ _ (by rw [T.letters_moveSel]; exact hlet)
    refine ⟨⟨_, [], readCap X.letterOf letterCap (portWordAt ws w)⟩, [],
      by simp only [CExpr.expandVars, hX, Option.map_some], ℓ, hlet, ev, hc,
      by rw [hy]; exact List.Forall₂.nil, hτ, ?_⟩
    exact (hrow ℓ hc ev).mpr ⟨hrd ℓ hc hτ, hwhole⟩

variable (Asel : SelAlg R) {Z : Type} (O : Z → ℕ → Asel.Sel)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : Z → LiftSelAlg n readers R.Perms H mv) (D : Z → Prop) (VC : WordClasses T M)

namespace RowVisit

variable (v : RowVisit S H Z (fun z => (AL z).Sel) d)

/-- **The support of a read cap of the walk at a column is the union over the classes of the tuples at which its
selected input word carries the reached column into the class** (Lemma 14.36; the diagonal rule after Lemma 14.36): on
the domain, when it has no variable, its input has the letters of its cap turn with line letters, it has a consistent
labelling reading the turns of the oracle, the readers of every such labelling read the slots of the input, these are
diagonal, and every block reached from a reached column by its input word has a class; the read caps of the datum have
the rows of the cap turns and the duals have the transposed lines. -/
theorem suppAt_cap_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k)
    (letterCap : ∀ a : Letter, OExpr S [X.letterOf (dualLetter a), X.letterOf a] [])
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (letterCap a))
    (hut : ∀ a, Expr.Untwisted T.σ (letterCap a)) (hcaps : ∀ a, MapRep T.dim mat (letterCap a) (capRep 1))
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) =
      R.dual (T.lo l (X.letterOf x)))
    (hCV : ∀ Wd, W.CapVecRows Wd) (hDL : M.DualLines) (hdd : ∀ a, R.dual (R.dual a) = a) {w : ℕ × Bool}
    (hn : v.node = .cap w) (hX : X.cap (portWordAt ws w) = some (readCap X.letterOf letterCap (portWordAt ws w)))
    (hy : ∀ z, D z → v.y z = [])
    (hlet : ∀ z, D z → TSel.letters ((AL z).den (v.σ z)) =
      (WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf)
    (hlab : ∀ z, D z → ∃ ℓ : Expr.Labels R.Perms readers (readCap X.letterOf letterCap (portWordAt ws w)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ
        (readCap X.letterOf letterCap (portWordAt ws w)) ℓ ∧
      Agrees code hrL (readCap X.letterOf letterCap (portWordAt ws w)) ℓ (wordCoords ws X wp (.cap w))
        (oracleTurns hr Asel (O z) v.node v.off))
    (hrd : ∀ z, D z → ∀ ℓ : Expr.Labels R.Perms readers (readCap X.letterOf letterCap (portWordAt ws w)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ
        (readCap X.letterOf letterCap (portWordAt ws w)) ℓ →
      Agrees code hrL (readCap X.letterOf letterCap (portWordAt ws w)) ℓ (wordCoords ws X wp (.cap w))
        (oracleTurns hr Asel (O z) v.node v.off) →
      T.outSelL readers hreaders couponOutL v.ρ
        (readsOn ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf)) ℓ.2.1
          ((AL z).den (v.σ z)) = (AL z).den (v.σ z))
    (hdiag : ∀ z, D z → TurnDiag (portWordAt ws w).length (TSel.pos ((AL z).den (v.σ z))))
    (hl : ∀ z, D z → ∀ x ∈ T.selWord readers hreaders ((AL z).den (v.σ z))
      (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) v.ρ), M.isLine x.1)
    (hcls : ∀ z, D z → ∀ c, T.Reached M v.ρ c → ∀ b,
      M.leftOf (T.selWord readers hreaders ((AL z).den (v.σ z))
        (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) v.ρ)) c = some b →
        (VC.classOf (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) v.ρ)
          b).isSome)
    (col : Fin M.blocks) (z : Z) :
    v.suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z ↔
      D z ∧ ∃ K : Fin VC.classes, T.Reached M v.ρ col ∧ D z ∧
        (M.leftOf (T.selWord readers hreaders ((AL z).den (v.σ z))
          (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) v.ρ)) col).bind
            (VC.classOf (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf)
              v.ρ)) = some K := by
  have key : ∀ z, D z → (rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp v.ρ v.node (v.y z)
      (oracleTurns hr Asel (O z) v.node v.off) ((AL z).den (v.σ z)) col ↔
        (M.leftOf (T.selWord readers hreaders ((AL z).den (v.σ z))
          (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) v.ρ))
            col).isSome) := by
    intro z hz
    have hlab' := hlab z hz
    have hrd' := hrd z hz
    generalize oracleTurns hr Asel (O z) v.node v.off = τ at hlab' hrd' ⊢
    rw [hn]
    exact rowNZ_cap_iff W T readers hreaders mat A act couponOutL hsize code hrL X ws wp hA hT hR couponLetters
      letterCap hnat hut hcaps hσ hdualL hCV hDL hdd v.ρ w hX _ _ _ col (hy z hz) (hlet z hz) hlab' hrd'
      (hdiag z hz) (hl z hz)
  unfold suppAt supp
  constructor
  · rintro ⟨hRc, hz, hrow⟩
    rw [key z hz] at hrow
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hrow
    obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp (hcls z hz col hRc b hb)
    exact ⟨hz, K, hRc, hz, by rw [hb, Option.bind_some, hK]⟩
  · rintro ⟨hz, K, hRc, -, hK⟩
    refine ⟨hRc, hz, ?_⟩
    rw [key z hz]
    cases hb : M.leftOf (T.selWord readers hreaders ((AL z).den (v.σ z))
      (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) v.ρ)) col with
    | none => rw [hb] at hK; exact absurd hK (by simp)
    | some b => rfl

end RowVisit

end Cap

end SymPlGH.Evaluation.Odd.Record
