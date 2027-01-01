module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandBuild
public import SymPlGH.Even.Direct.RecordProbeBank

/-!
# The bank of the probe rows from the doubled rows

Lemma 14.37 (`x x^*` is the reading of a native test at a bounded boundary, and a rank-one positive operator
determines the line of `x`; the bank of directions is finite: `t^* t` for a disk of this kind, its labels pinned, is
read at a bounded boundary, all its old outputs facing those of its mirror along one interval).

A probe row may have an arbitrarily long output word: the word of a subdivision, the output of an island core. Its
input word is bounded (Lemma 14.37). The doubled row `x x^*`, indexed by pairs of indices of the probe row at its input
word, has a bounded boundary.

* `ProbeDoubling ML N`: for every input word of length at most `N`, the doubled probe rows of the expressions from that
  word lie, up to scalars, on finitely many rays of a fixed reindexing.
* `ProbeRowBank ML N`: one finite bank of probe rows, each a probe row at one input word, one left output block and one
  output column, contains the probe row of every expression with an input word of length at most `N`, at every
  consistent labelling, twist, output selected word of line letters and output column.
* `exists_probeRowBank`: `ProbeDoubling` gives `ProbeRowBank` (`exists_bank_of_doubledRays` at every input word, the
  banks joined over the finitely many words, then representatives taken among the rows themselves,
  `exists_bank_of_members`).
* `stripBank_of_bank`, `probeBank_of_bank`: such a bank at `N = K + 2` gives the bank of the levels of every word
  subdivision at a port of length at most `K` (`StripBank`) and the bank of `ProbeHyps`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A set of vectors on finitely many lines lies on finitely many lines spanned by its own members.** -/
theorem exists_bank_of_members {K V : Type} [Field K] [AddCommGroup V] [Module K V] (S : Set V) {n : ℕ}
    (rep : Fin n → V) (h : ∀ x ∈ S, x = 0 ∨ ∃ (s : K) (r : Fin n), s ≠ 0 ∧ x = s • rep r) :
    ∃ (m : ℕ) (rep' : Fin m → V), (∀ r, rep' r ≠ 0) ∧ (∀ r, rep' r ∈ S) ∧
      ∀ x ∈ S, x = 0 ∨ ∃ (s : K) (r : Fin m), s ≠ 0 ∧ x = s • rep' r := by
  classical
  let G := Finset.univ.filter (fun r : Fin n => ∃ x ∈ S, x ≠ 0 ∧ ∃ s : K, s ≠ 0 ∧ x = s • rep r)
  have hc : ∀ r ∈ G, ∃ x ∈ S, x ≠ 0 ∧ ∃ s : K, s ≠ 0 ∧ x = s • rep r := fun r hr => (Finset.mem_filter.mp hr).2
  choose pick hpick using hc
  refine ⟨G.card, fun i => pick (G.equivFin.symm i).1 (G.equivFin.symm i).2, fun i => (hpick _ _).2.1,
    fun i => (hpick _ _).1, fun x hx => ?_⟩
  rcases h x hx with h0 | ⟨s, r, hs, e⟩
  · exact Or.inl h0
  · by_cases hx0 : x = 0
    · exact Or.inl hx0
    have hr : r ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hx0, s, hs, e⟩
    obtain ⟨-, -, t, ht, et⟩ := hpick r hr
    refine Or.inr ⟨s / t, G.equivFin ⟨r, hr⟩, div_ne_zero hs ht, ?_⟩
    have key : ∀ z : {r // r ∈ G}, z = ⟨r, hr⟩ → pick z.1 z.2 = pick r hr := by
      rintro z rfl
      rfl
    change x = (s / t) • pick (G.equivFin.symm (G.equivFin ⟨r, hr⟩)).1 (G.equivFin.symm (G.equivFin ⟨r, hr⟩)).2
    rw [key _ (Equiv.symm_apply_apply _ _), et, smul_smul, div_mul_cancel₀ s ht, e]

namespace MoritaLines

variable {M : MoritaLines R laws}

/-- **A probe row read at one input word**, indexed by the basis of the word and the two output unit indices. -/
def prowAt (u : List (Fin R.letters)) (x : M.PRow) : M.BasisIdx u × M.UnitIdx × M.UnitIdx → L.K :=
  fun i => x ⟨u, i.1⟩ i.2.1 i.2.2

/-- **The probe row of a row at one input word**, zero at the other input words. -/
def prowOf (u : List (Fin R.letters)) (y : M.BasisIdx u × M.UnitIdx × M.UnitIdx → L.K) : M.PRow :=
  fun p o q => if h : p.1 = u then y (h ▸ p.2, o, q) else 0

/-- The probe row of a scaled vector is the scaled probe row. -/
theorem prowOf_smul (u : List (Fin R.letters)) (s : L.K) (y : M.BasisIdx u × M.UnitIdx × M.UnitIdx → L.K) :
    M.prowOf u (s • y) = s • M.prowOf u y := by
  funext p o q
  simp only [prowOf, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The probe row of zero is zero. -/
theorem prowOf_zero (u : List (Fin R.letters)) : M.prowOf u (0 : M.BasisIdx u × M.UnitIdx × M.UnitIdx → L.K) = 0 := by
  funext p o q
  simp only [prowOf, Pi.zero_apply]
  split_ifs <;> rfl

/-- A probe row supported on one input word is the probe row of its reading at that word. -/
theorem prowOf_prowAt (u : List (Fin R.letters)) (x : M.PRow) (hx : ∀ p o q, p.1 ≠ u → x p o q = 0) :
    M.prowOf u (M.prowAt u x) = x := by
  funext p o q
  obtain ⟨u', p⟩ := p
  by_cases h : u' = u
  · subst h
    simp [prowOf, prowAt]
  · simp only [prowOf, h, ↓reduceDIte]
    exact (hx ⟨u', p⟩ o q h).symm

end MoritaLines

section Doubling

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b}

/-- **The doubled probe rows lie on finitely many rays** (Lemma 14.37): for every input word `u` of length at most `N`
there are a set `A` of functions with finitely many projective rays and an encoding `enc` of the pairs of indices of
the probe rows read at `u`, such that the doubled row `x i * conj (x j)` of every nonzero probe row `x` of an
expression from `u`, at a consistent labelling, a twist, an output selected word of line letters and an output column,
is a scalar times a member of `A` read through `enc`. -/
def ProbeDoubling (ML : MultLines M hsize) (N : ℕ) : Prop :=
  ∀ u : List (Fin R.letters), u.length ≤ N →
    ∃ (α : Type) (A : Set (α → L.K))
      (enc : (M.BasisIdx u × M.UnitIdx × M.UnitIdx) × (M.BasisIdx u × M.UnitIdx × M.UnitIdx) → α),
      (projectiveRay L.K '' A).Finite ∧
      ∀ (v : List (Fin R.letters)) (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
        R.ConsistentNode laws e ℓ → ∀ (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v),
        (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks, M.prowAt u (ML.prow e ℓ h sv ev c) ≠ 0 →
          ∃ f ∈ A, ∃ s : L.K, ∀ i j,
            M.prowAt u (ML.prow e ℓ h sv ev c) i * R.conj (M.prowAt u (ML.prow e ℓ h sv ev c) j) = s * f (enc (i, j))

/-- The probe rows of the expressions from the input word `u`, at consistent labellings, twists, output selected words
of line letters and output columns, read at `u`. -/
def probeRowsAt (ML : MultLines M hsize) (u : List (Fin R.letters)) :
    Set (M.BasisIdx u × M.UnitIdx × M.UnitIdx → L.K) :=
  {x | ∃ (v : List (Fin R.letters)) (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
    R.ConsistentNode laws e ℓ ∧ ∃ (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v), (∀ s ∈ sv, M.isLine s.1) ∧
      ∃ c : Fin M.blocks, x = M.prowAt u (ML.prow e ℓ h sv ev c)}

/-- **At one input word the probe rows lie in a finite bank** (Lemma 14.37), from the doubled rows. -/
theorem exists_probeRowBank_at (ML : MultLines M hsize) {N : ℕ} (hdbl : ProbeDoubling ML N)
    (u : List (Fin R.letters)) (hu : u.length ≤ N) :
    ∃ (n : ℕ) (rep : Fin n → M.BasisIdx u × M.UnitIdx × M.UnitIdx → L.K), (∀ r, rep r ≠ 0) ∧
      ∀ x ∈ probeRowsAt ML u, InRowBank rep x := by
  obtain ⟨α, A, enc, hA, mem⟩ := hdbl u hu
  refine SymPlGH.Record.Direct.exists_bank_of_doubledRays R.conj (probeRowsAt ML u) A hA enc ?_
  rintro x ⟨v, e, ℓ, hc, h, sv, ev, hl, c, rfl⟩ hx
  exact mem v e ℓ hc h sv ev hl c hx

/-- **A bank of the probe rows at the input words of length at most `N`** (Lemma 14.37): a finite family
of nonzero probe rows, each at one input word, one left output block and one output column, whose lines contain the
probe row of every expression with an input word of length at most `N`, at every consistent labelling, twist, output
selected word of line letters and output column. -/
def ProbeRowBank (ML : MultLines M hsize) (N : ℕ) : Prop :=
  ∃ (nb : ℕ) (brep : Fin nb → M.PRow) (bword : Fin nb → List (Fin R.letters)) (bleft bcol : Fin nb → Fin M.blocks),
    (∀ r, brep r ≠ 0) ∧
    (∀ r (p : Σ u : List (Fin R.letters), M.BasisIdx u) (o q : M.UnitIdx), brep r p o q ≠ 0 →
      p.1 = bword r ∧ o.1 = bleft r ∧ q.1 = bcol r) ∧
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
      u.length ≤ N → R.ConsistentNode laws e ℓ → ∀ (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v),
      (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks, InLinesP brep (ML.prow e ℓ h sv ev c)

/-- **The probe rows at bounded input words lie in one finite bank of probe rows** (Lemma 14.37), from
`ProbeDoubling ML N`. -/
theorem exists_probeRowBank (ML : MultLines M hsize) {N : ℕ} (hdbl : ProbeDoubling ML N) : ProbeRowBank ML N := by
  classical
  unfold ProbeRowBank
  -- the input words of length at most `N`
  let wordOf : (Σ k : Fin (N + 1), Fin k → Fin R.letters) → List (Fin R.letters) := fun w => List.ofFn w.2
  have hwlen : ∀ w, (wordOf w).length ≤ N := fun w => by
    simp only [wordOf, List.length_ofFn]
    exact Nat.lt_succ_iff.mp w.1.2
  have hword : ∀ u : List (Fin R.letters), u.length ≤ N → ∃ w, wordOf w = u := fun u hu =>
    ⟨⟨⟨u.length, Nat.lt_succ_of_le hu⟩, u.get⟩, List.ofFn_get u⟩
  -- a bank at every such word
  choose nw repw hrepw hbankw using fun w => exists_probeRowBank_at ML hdbl (wordOf w) (hwlen w)
  -- the joined family
  let gfam : (Σ w : (Σ k : Fin (N + 1), Fin k → Fin R.letters), Fin (nw w)) → M.PRow :=
    fun j => M.prowOf (wordOf j.1) (repw j.1 j.2)
  let eG := Fintype.equivFin (Σ w : (Σ k : Fin (N + 1), Fin k → Fin R.letters), Fin (nw w))
  -- the probe rows at bounded input words
  let S : Set M.PRow := {x | ∃ (u v : List (Fin R.letters)) (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e), u.length ≤ N ∧ R.ConsistentNode laws e ℓ ∧
    ∃ (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v), (∀ s ∈ sv, M.isLine s.1) ∧
      ∃ c : Fin M.blocks, x = ML.prow e ℓ h sv ev c}
  have hS : ∀ x ∈ S, x = 0 ∨ ∃ (s : L.K) (r : Fin (Fintype.card
      (Σ w : (Σ k : Fin (N + 1), Fin k → Fin R.letters), Fin (nw w)))), s ≠ 0 ∧ x = s • gfam (eG.symm r) := by
    rintro x ⟨u, v, e, ℓ, hu, hc, h, sv, ev, hl, c, rfl⟩
    obtain ⟨w, hw⟩ := hword u hu
    subst hw
    have hmem : M.prowAt (wordOf w) (ML.prow e ℓ h sv ev c) ∈ probeRowsAt ML (wordOf w) :=
      ⟨v, e, ℓ, hc, h, sv, ev, hl, c, rfl⟩
    have hsupp : ∀ p o q, p.1 ≠ wordOf w → ML.prow e ℓ h sv ev c p o q = 0 :=
      fun p o q hp => ML.prow_other e ℓ h sv ev c p hp o q
    rw [← M.prowOf_prowAt (wordOf w) _ hsupp]
    rcases hbankw w _ hmem with h0 | ⟨s, r, hs, e'⟩
    · left
      rw [h0, M.prowOf_zero]
    · right
      refine ⟨s, eG ⟨w, r⟩, hs, ?_⟩
      rw [e', M.prowOf_smul]
      simp only [Equiv.symm_apply_apply, gfam]
  obtain ⟨nb, brep, hbrep, hmemb, hbank⟩ := exists_bank_of_members (K := L.K) S _ hS
  -- the input word, left output block and output column of each member
  choose u' v' e' ℓ' hu' hc' h' sv' ev' hl' c' hx' using hmemb
  refine ⟨nb, brep, u', fun r => (M.leftOf (sv' r) (c' r)).getD (c' r), c', hbrep, ?_, ?_⟩
  · intro r p o q hne
    rw [hx' r] at hne
    obtain ⟨h1, h2, h3⟩ := ML.prow_ne_zero _ _ _ _ _ _ p o q hne
    refine ⟨h1, ?_, h2⟩
    change o.1 = (M.leftOf (sv' r) (c' r)).getD (c' r)
    rw [← h2, h3, Option.getD_some]
  · intro u v e ℓ hu hc h sv ev hl c
    exact hbank _ ⟨u, v, e, ℓ, hu, hc, h, sv, ev, hl, c, rfl⟩

end Doubling

section Banks

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (ML : MultLines M hsize) (P : ProbeTables M hsize Λ val)

/-- **The bank of the levels of the word subdivisions** (`StripBank`) at the ports of the class `portOK` of the word
read through them, of length at most `K`, from a bank of the probe rows at the input words of length at most `K + 2`,
the crossing of each letter keeping the class of the rest of the word and the bound. -/
theorem stripBank_of_bank {α π : Type} (far dualL : α → Fin R.letters) (nextPort : α → π → π)
    {portW : π → List (Fin R.letters)}
    (gate : ∀ (a : α) (Q : π), Expr R.signature (portW Q) ([far a] ++ (portW (nextPort a Q) ++ [dualL a])))
    (K : ℕ) (portOK : List α → π → Prop)
    (hport : ∀ a W Q, portOK (a :: W) Q → (portW Q).length ≤ K →
      portOK W (nextPort a Q) ∧ (portW (nextPort a Q)).length ≤ K)
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
      u.length ≤ K + 2 → R.ConsistentNode laws e ℓ → ∀ (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v),
      (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks, InLinesP P.rep (ML.prow e ℓ h sv ev c)) :
    ∀ (W : List α) (Q : π) {Y : List (Fin R.letters)} (C : Expr R.signature (portW (innerPort nextPort W Q)) Y)
      (ℓC : Expr.Labels R.Perms R.readerCount C), portOK W Q → (portW Q).length ≤ K →
      StripBank far dualL nextPort gate ML P W Q C ℓC
  | [], _, _, _, _, _, _ => trivial
  | a :: W, Q, _, C, ℓC, hOK, hQ => by
      have hQ' := (hport a W Q hOK hQ).2
      refine ⟨fun ℓ hc _ => ⟨fun h sv ev hl c => hbank _ ℓ (by omega) hc h sv ev hl c,
        fun sv ev hl c => hbank _ ℓ.2.2 ?_ hc.2.1 1 sv ev hl c,
        fun sv ev hl c => hbank _ ℓ.2.2.2.2 ?_ hc.2.1.2.1 1 sv ev hl c⟩,
        stripBank_of_bank far dualL nextPort gate K portOK hport hbank W (nextPort a Q) C ℓC
          (hport a W Q hOK hQ).1 hQ'⟩
      · simp only [List.length_append, List.length_singleton]
        omega
      · simp only [List.length_append, List.length_singleton]
        omega

variable {d : ℕ} {code : R.Perms ↪ Fin d} {ws : SymPlGH.Record.Direct.WordProgram}
  {X : CompressedExpansion R.signature}

/-- **The bank of `ProbeHyps`** at the input words of length at most `K`, from a bank of the probe rows at the input
words of length at most `N ≥ K`. -/
theorem probeBank_of_bank (isLocal isStripP isLeafP : CExpr R.signature → Bool) {K N : ℕ} (hKN : K ≤ N)
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
      u.length ≤ N → R.ConsistentNode laws e ℓ → ∀ (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v),
      (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks, InLinesP P.rep (ML.prow e ℓ h sv ev c)) :
    ∀ c : CExpr R.signature, ProbeForm isLocal isStripP isLeafP c → ∀ {E : Σ u v, OExpr R.signature u v}
      {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → E.1.length ≤ K →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2), R.ConsistentNode laws E.2.2 ℓ → ∀ (h : R.Perms)
      (svw : SelWord R) (ev : svw.letters = E.2.1), (∀ s ∈ svw, M.isLine s.1) → ∀ col : Fin M.blocks,
      InLinesP P.rep (ML.prow E.2.2 ℓ h svw ev col) :=
  fun _ _ _ _ _ hK ℓ hc h svw ev hl col => hbank _ ℓ (le_trans hK hKN) hc h svw ev hl col

end Banks

end SymPlGH.Evaluation.Odd.Record
