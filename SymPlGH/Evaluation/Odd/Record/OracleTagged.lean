module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeEval
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkRoute
/-!
# An oracle of a family of representations, read in one representation

Section 14 (the values of the oracle at the word nodes, their turns and the conditions on
them).

For a family of representations `A z` of the selected words and an oracle `O z` in each, the tagged representation
(`SelAlg.tagged`) carries a selected word together with, at the values of the oracle, the value it stands for in the
representation of its index (`SelAlg.taggedOracle`). The turns of the oracle, its fitting at a node for a condition read
on the values themselves (`SelAlg.TaggedCond`), and so the hypotheses of the probe evaluator at the lifts, are the same
in the tagged representation as in the representation of the index (`oracleTurns_tagged`, `oracleFits_tagged`,
`ProbeHypsL.toTagged`). So a condition on the values that is not read through their selected words survives the passage
to one representation for all tuples.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {Z : Type} (A : Z → SelAlg R)

/-- **The tagged representation of a family of representations**: a selected word, with possibly a value of the
representation of an index; the operations read the selected words and forget the tag. -/
def SelAlg.tagged : SelAlg R where
  Sel := SelWord R × Option (Σ z, (A z).Sel)
  den := Prod.fst
  lit w := (w, none)
  den_lit _ := rfl
  take n σ := (σ.1.take n, none)
  den_take _ _ := rfl
  drop n σ := (σ.1.drop n, none)
  den_drop _ _ := rfl
  cat σ τ := (σ.1 ++ τ.1, none)
  den_cat _ _ := rfl
  move h σ := (SelWord.move h σ.1, none)
  den_move _ _ := rfl

/-- The oracle of an index in the tagged representation: its selected word, tagged by its value. -/
def SelAlg.taggedOracle (O : ∀ z, ℕ → (A z).Sel) (z : Z) (o : ℕ) : (SelAlg.tagged A).Sel :=
  ((A z).den (O z o), some ⟨z, O z o⟩)

/-- A condition on the values of the representations of the indices, read on the tags. -/
def SelAlg.TaggedCond {n : ℕ} {S : CouponSignature n} (Q : ∀ z, CExpr S → (A z).Sel → Prop) (J : CExpr S)
    (σ : SelWord R × Option (Σ z, (A z).Sel)) : Prop :=
  match σ.2 with
  | some p => Q p.1 J p.2
  | none => False

section Oracle

variable {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) {n : ℕ} {S : CouponSignature n} (O : ∀ z, ℕ → (A z).Sel)

/-- **The turn tuple of the tagged oracle of an index is that of the oracle of the index.** -/
theorem oracleTurns_tagged (z : Z) : ∀ (c : CExpr S) (off : ℕ),
    oracleTurns hr (SelAlg.tagged A) (SelAlg.taggedOracle A O z) c off = oracleTurns hr (A z) (O z) c off
  | .comp f g, off => by
      simp only [oracleTurns, oracleTurns_tagged z f, oracleTurns_tagged z g]
  | .tensor f g, off => by
      simp only [oracleTurns, oracleTurns_tagged z f, oracleTurns_tagged z g]
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl
  | .table _ _ _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl

/-- **The tagged oracle of an index fits a node for the condition read on the tags exactly when the oracle of the index
fits it for the condition.** -/
theorem oracleFits_tagged (wp : CExpr S → List ℕ) (Q : ∀ z, CExpr S → (A z).Sel → Prop) (z : Z) :
    ∀ (c : CExpr S) (off : ℕ), OracleFits wp (SelAlg.tagged A) (SelAlg.taggedOracle A O z)
      (SelAlg.TaggedCond A Q) c off ↔ OracleFits wp (A z) (O z) (Q z) c off
  | .comp f g, off => by
      simp only [OracleFits, oracleFits_tagged wp Q z f, oracleFits_tagged wp Q z g]
  | .tensor f g, off => by
      simp only [OracleFits, oracleFits_tagged wp Q z f, oracleFits_tagged wp Q z g]
  | .occ _, _ => Iff.rfl
  | .read _, _ => Iff.rfl
  | .select _, _ => Iff.rfl
  | .table _ _ _, _ => Iff.rfl
  | .identity _, _ => Iff.rfl
  | .cup _, _ => Iff.rfl
  | .cap _, _ => Iff.rfl

end Oracle

section Hyps

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {hr : ∀ a, R.readerCount a ≤ d} {wp : CExpr S → List ℕ}
variable {H : Type} [Group H] {readers : Fin n → ℕ}
variable {code : R.Perms ↪ Fin d} {hrL : ∀ a, readers a ≤ d}
  {outP : CExpr S → H} {ws : SymPlGH.Record.Direct.WordProgram} {lift : Fin n → H}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : LiftSelAlg n readers R.Perms H mv} {P : ProbeTables M hsize Λ val}
  {isLocal isStripP isLeafP : CExpr S → Bool}
  {LH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
  {SH : CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks →
    (Fin M.blocks → P.Entry) → P.Entry}
  {PH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
  {X : CompressedExpansion S} {K : ℕ}
  {Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop}
  {outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {ty : List (Fin n) → H → List (Fin R.letters)} {tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R}
  {prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
  {lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat}
variable {A} {O : ∀ z, ℕ → (A z).Sel} {Q : ∀ z, CExpr S → (A z).Sel → Prop}

/-- **The hypotheses of the probe evaluator at the lifts hold for the tagged oracle of an index** in the tagged
representation, for the condition read on the tags, where they hold for the oracle of the index and the condition. -/
theorem ProbeHypsL.toTagged {z : Z}
    (h : ProbeHypsL code hr hrL outP ws wp (A z) lift AL P isLocal isStripP isLeafP LH SH PH X (O z) (Q z) K Cons
      outSelL ty tySel prowL lmatL) :
    ProbeHypsL code hr hrL outP ws wp (SelAlg.tagged A) lift AL P isLocal isStripP isLeafP LH SH PH X
      (SelAlg.taggedOracle A O z) (SelAlg.TaggedCond A Q) K Cons outSelL ty tySel prowL lmatL := by
  refine ⟨h.wordBound, h.localOut, ?_, ?_, ?_, h.bank⟩
  · intro f hf E ps hE ρ ℓ y off hc hy hfit hw
    rw [oracleTurns_tagged] at hw
    exact h.localRep f hf hE ρ ℓ y off hc hy ((oracleFits_tagged A O wp Q z f off).mp hfit) hw
  · intro c hpl hl hlt E ps hE ρ ℓ y off hc hy hfit hw
    rw [oracleTurns_tagged] at hw
    exact h.leafRep c hpl hl hlt hE ρ ℓ y off hc hy ((oracleFits_tagged A O wp Q z c off).mp hfit) hw
  · intro f i₁ C i₂ hf hs hsw E ps hE hK ρ ℓ y off hc hy hfit hw
    rw [oracleTurns_tagged] at hw
    intro hh s sv svw hsv ev hl su hsu hsvw col xC hC
    refine h.stripRep f i₁ C i₂ hf hs hsw hE hK ρ ℓ y off hc hy ((oracleFits_tagged A O wp Q z _ off).mp hfit) hw hh
      s sv svw hsv ev hl su hsu hsvw col xC ?_
    intro EC psC hEC hKC ℓC hcC hyC hfitC hwC
    exact hC hEC hKC ℓC hcC hyC ((oracleFits_tagged A O wp Q z C _).mpr hfitC)
      (by rw [oracleTurns_tagged]; exact hwC)

end Hyps

end SymPlGH.Evaluation.Odd.Record
