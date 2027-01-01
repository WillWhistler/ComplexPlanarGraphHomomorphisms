module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeLifted
public import SymPlGH.Evaluation.Odd.Record.Core.CoreProbeMatrix
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeDoubling

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bank of the probe rows at the lifts

Lemma 14.37 (`x x^*` is the reading of a native test at a bounded boundary, and a rank-one positive operator
determines the line of `x`), read in the labelled frame of Lemmas 13.25 and 14.24 (a node at a right lift, twisted or
not).

The probe row at the lifts of a node at a right lift `ρ`, a label `h` and a twist `s` is the probe row of its value at
the lifts in typed coordinates. At the label and the twist `1` the value is twisted by its stored list and right linear
(`LiftedLetters.typedVal_twistedRL`), so its doubled probe row is read linearly off its doubled test
(`MultLines.mrowAt_doubled`), through finitely many readings (`MoritaLines.doubledReadML`); and the doubled test is a
diagram on the typed input word when the value at the unit is realised in the coordinates of the untyped words
(`LiftedLetters.realisedAs_selAt_typedVal_one`, `RecordDatum.doubled_mem_range`). So when the typed datum has whole
finite type the doubled rows at one typed input word lie on finitely many rays, and the probe rows at the label and the
twist `1` at one typed input word lie in a finite bank (`LiftedLetters.exists_probeRowBankL_one_at`). At a label `h`
and a twist `s` the value is the value at the label and the twist `1` after the input list `α_h A_s`
(`LiftedLetters.typedVal_eq_mul_twistMat`), so its probe row is the composite step of the local matrix of the input
list on the probe row at the label and the twist `1`. The labels, twists and lifts being finitely many, the probe rows
at the lifts at input words of length at most `N` lie in one finite bank of probe rows, each at one input word, one left
output block and one output column (`LiftedLetters.exists_probeRowBankL`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b}

/-! ## The readings of the doubled tests -/

namespace MoritaLines

variable (M) (hsize)

end MoritaLines

namespace RecordDatum

end RecordDatum

/-! ## The realised values at the lifts -/

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- The coordinates of `F(Y)` of a typed word renumbered by the coordinates of the untyped word are those of the
untyped word at the lift. -/
theorem eF_trans_wordEquiv (w : List (Fin n)) (l : H) :
    (R.eF (T.word w l)).trans (Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv w l)) = T.eF w l := by
  ext x <;> rfl

/-- **The value at the lifts in typed coordinates at the label and the twist `1` is realised on the typed words** in a
family of generators when the value at the unit is realised there in the coordinates of the untyped words at their
lifts. -/
theorem realisedAs_typedVal_oneIn (G : R.GenFamily) (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (hreal : G.RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
      (T.unitL laws mat A readers hreaders ρ e ℓ)) :
    G.RealisedAs (R.eF (T.word u (leftLift T.σ u ρ))) (R.eF (T.word v (leftLift T.σ v ρ)))
      (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ 1 1) := by
  rw [T.typedVal_one hA]
  have h := hreal.reindex (Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv v (leftLift T.σ v ρ))).symm
    (Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv u (leftLift T.σ u ρ))).symm
  rw [Equiv.symm_symm, Equiv.symm_symm] at h
  refine h.congr_eq ?_ ?_
  · rw [← T.eF_trans_wordEquiv u, Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl]
  · rw [← T.eF_trans_wordEquiv v, Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl]

variable (ML : MultLines M hsize)

variable (mat A readers hreaders) in
/-- **The probe rows at the lifts at the label and the twist `1`** with the typed input word `U`, at the typed output
selected words of line letters and the output columns, read at `U`. -/
def probeRowsAtL (U : List (Fin R.letters)) : Set (M.BasisIdx U × M.UnitIdx × M.UnitIdx → L.K) :=
  {x | ∃ (ρ : H) (u v : List (Fin n)) (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
    T.word u (leftLift T.σ u ρ) = U ∧ ∃ (sv : SelWord R) (ev : sv.letters = T.word v (leftLift T.σ v ρ)),
      (∀ s ∈ sv, M.isLine s.1) ∧ ∃ c : Fin M.blocks,
        x = M.prowAt U (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ 1 1) sv ev c)}

variable (mat A readers hreaders) in
/-- **A bank of the probe rows at the lifts** at the input words of length at most `N`
(Lemmas 13.25, 14.24 and 14.37): a finite family of nonzero probe rows, each at one input word, one
left output block and one output column,
whose lines contain the probe row at the lifts of every node with an input word of length at most `N`, at every right
lift, labelling, label and twist, typed output selected word of line letters and output column. -/
def ProbeRowBankL (N : ℕ) : Prop :=
  ∃ (nb : ℕ) (brep : Fin nb → M.PRow) (bword : Fin nb → List (Fin R.letters)) (bleft bcol : Fin nb → Fin M.blocks),
    (∀ r, brep r ≠ 0) ∧
    (∀ r (p : Σ w : List (Fin R.letters), M.BasisIdx w) (o q : M.UnitIdx), brep r p o q ≠ 0 →
      p.1 = bword r ∧ o.1 = bleft r ∧ q.1 = bcol r) ∧
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e), u.length ≤ N →
      ∀ (h : R.Perms) (s : H) (sv : SelWord R) (ev : sv.letters = T.word v (leftLift T.σ v ρ)),
      (∀ x ∈ sv, M.isLine x.1) → ∀ c : Fin M.blocks,
      InLinesP brep (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s) sv ev c)

/-- **The probe rows at the lifts at bounded input words lie in one finite bank of probe rows**
(Lemmas 13.25, 14.24 and 14.37), from finite banks of the probe rows at the label and the twist `1`
at every typed input word: the banks at
the finitely many typed input words, after the finitely many input lists, contain every probe row at the lifts, and its
representatives are taken among the rows themselves. -/
theorem exists_probeRowBankL_of_atBanks [Fintype H] (hA : TwistLaws R A act)
    (hone : ∀ U : List (Fin R.letters), ∃ (nb : ℕ) (rep : Fin nb → M.BasisIdx U × M.UnitIdx × M.UnitIdx → L.K),
      (∀ r, rep r ≠ 0) ∧ ∀ x ∈ T.probeRowsAtL mat A readers hreaders ML U, InRowBank rep x)
    (N : ℕ) : T.ProbeRowBankL mat A readers hreaders ML N := by
  classical
  unfold ProbeRowBankL
  -- the untyped words of length at most `N`
  let wordOf : (Σ k : Fin (N + 1), Fin k → Fin n) → List (Fin n) := fun w => List.ofFn w.2
  have hword : ∀ u : List (Fin n), u.length ≤ N → ∃ w, wordOf w = u := fun u hu =>
    ⟨⟨⟨u.length, Nat.lt_succ_of_le hu⟩, u.get⟩, List.ofFn_get u⟩
  -- a bank at the label and the twist `1` at the typed word of every such word at every lift
  choose nw repw hrepw hbankw using fun wl : (Σ k : Fin (N + 1), Fin k → Fin n) × H =>
    hone (T.word (wordOf wl.1) wl.2)
  -- the representatives after the input lists
  let J := Σ wl : (Σ k : Fin (N + 1), Fin k → Fin n) × H, Fin (nw wl) × (H × R.Perms × H)
  let gfam : J → M.PRow := fun j =>
    M.compP (T.word (wordOf j.1.1) j.1.2)
      (ML.lmatM (T.twistMat A (wordOf j.1.1) j.1.2 j.2.2.1 j.2.2.2.1 j.2.2.2.2))
      (M.prowOf (T.word (wordOf j.1.1) j.1.2) (repw j.1 j.2.1))
  let eG := Fintype.equivFin J
  -- the probe rows at the lifts at bounded input words
  let Srows : Set M.PRow := {x | ∃ (ρ : H) (u v : List (Fin n)) (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
    u.length ≤ N ∧ ∃ (h : R.Perms) (s : H) (sv : SelWord R) (ev : sv.letters = T.word v (leftLift T.σ v ρ)),
      (∀ x ∈ sv, M.isLine x.1) ∧ ∃ c : Fin M.blocks,
        x = ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s) sv ev c}
  have hS : ∀ x ∈ Srows, x = 0 ∨ ∃ (a : L.K) (r : Fin (Fintype.card J)), a ≠ 0 ∧ x = a • gfam (eG.symm r) := by
    rintro x ⟨ρ, u, v, e, ℓ, hu, h, s, sv, ev, hv, c, rfl⟩
    obtain ⟨w, hw⟩ := hword u hu
    subst hw
    rw [T.typedVal_eq_mul_twistMat hA, ML.mrow_mul]
    have hmem : M.prowAt (T.word (wordOf w) (leftLift T.σ (wordOf w) ρ))
        (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (wordOf w) ρ) ρ e ℓ 1 1) sv ev c) ∈
          T.probeRowsAtL mat A readers hreaders ML (T.word (wordOf w) (leftLift T.σ (wordOf w) ρ)) :=
      ⟨ρ, _, v, e, ℓ, rfl, sv, ev, hv, c, rfl⟩
    have hsupp : ∀ p o q, p.1 ≠ T.word (wordOf w) (leftLift T.σ (wordOf w) ρ) →
        ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (wordOf w) ρ) ρ e ℓ 1 1) sv ev c p o q = 0 :=
      fun p o q hp => ML.mrow_other _ sv ev c p hp o q
    rw [← M.prowOf_prowAt _ _ hsupp]
    rcases hbankw (w, leftLift T.σ (wordOf w) ρ) _ hmem with h0 | ⟨a, r, ha, e'⟩
    · left
      rw [h0, M.prowOf_zero, M.compProgram_zero_right]
    · right
      refine ⟨a, eG ⟨(w, leftLift T.σ (wordOf w) ρ), r, (leftLift T.σ (wordOf w) ρ * s, h, s)⟩, ha, ?_⟩
      rw [e', M.prowOf_smul, Equiv.symm_apply_apply]
      have key := M.compProgram_smul (T.word (wordOf w) (leftLift T.σ (wordOf w) ρ)) 1 a
        (ML.lmatM (T.twistMat A (wordOf w) (leftLift T.σ (wordOf w) ρ) (leftLift T.σ (wordOf w) ρ * s) h s))
        (M.prowOf (T.word (wordOf w) (leftLift T.σ (wordOf w) ρ)) (repw (w, leftLift T.σ (wordOf w) ρ) r))
      rw [one_smul, one_mul] at key
      exact key
  obtain ⟨nb, brep, hbrep, hmemb, hbank⟩ := exists_bank_of_members (K := L.K) Srows _ hS
  choose ρ' u' v' e' ℓ' hu' h' s' sv' ev' hl' c' hx' using hmemb
  refine ⟨nb, brep, fun r => T.word (u' r) (leftLift T.σ (u' r) (ρ' r) * s' r),
    fun r => (M.leftOf (sv' r) (c' r)).getD (c' r), c', hbrep, ?_, ?_⟩
  · intro r p o q hne
    rw [hx' r] at hne
    obtain ⟨h1, h2, h3⟩ := ML.mrow_ne_zero _ _ _ _ p o q hne
    refine ⟨h1, ?_, h2⟩
    change o.1 = (M.leftOf (sv' r) (c' r)).getD (c' r)
    rw [← h2, h3, Option.getD_some]
  · intro ρ u v e ℓ hu h s sv ev hl c
    exact hbank _ ⟨ρ, u, v, e, ℓ, hu, h, s, sv, ev, hl, c, rfl⟩

/-- **The bank of `ProbeHypsL` for the probe rows at the lifts** (Lemma 14.37) at the input words of length at most
`K`, at the consistent labellings at the lifts and the typed selected words of the output selected words at their left
lifts, from a bank of the probe rows at the lifts at the input words of length at most `N ≥ K`. -/
theorem probeBankL_of_bank {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (P : ProbeTables M hsize Λ val)
    {ws : SymPlGH.Record.Direct.WordProgram} {X : CompressedExpansion S} (isLocal isStripP isLeafP : CExpr S → Bool)
    {K N : ℕ} (hKN : K ≤ N)
    (hbank : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e), u.length ≤ N →
      ∀ (h : R.Perms) (s : H) (sv : SelWord R) (ev : sv.letters = T.word v (leftLift T.σ v ρ)),
      (∀ x ∈ sv, M.isLine x.1) → ∀ c : Fin M.blocks,
      InLinesP P.rep (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s) sv ev c)) :
    ∀ c : CExpr S, ProbeForm isLocal isStripP isLeafP c → ∀ {E : Σ u v, SymPlGH.Record.Direct.OExpr S u v}
      {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → E.1.length ≤ K →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
      ∀ (h : R.Perms) (s : H) (svw : TSel readers) (ev : svw.map Sigma.fst = E.2.1),
      (∀ x ∈ T.selWord readers hreaders svw (leftLift T.σ E.2.1 ρ), M.isLine x.1) → ∀ col : Fin M.blocks,
      InLinesP P.rep (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ E.1 ρ * s) ρ E.2.2 ℓ h s)
        (T.selWord readers hreaders svw (leftLift T.σ E.2.1 ρ)) (T.letters_selWord readers hreaders svw _ ev) col) :=
  fun _ _ _ _ _ hK ρ ℓ _ h s _ _ hl col => hbank ρ _ ℓ (le_trans hK hKN) h s _ _ hl col

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
