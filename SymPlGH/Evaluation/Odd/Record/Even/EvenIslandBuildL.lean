module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandHypsL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandBuild

/-!
# The tables of the island evaluation at the lifts from finite lists

Lemma 14.37 (the banks, the line representatives, the transition tables, the constants and the group of
the ledger are fixed with the datum; each exists, and none is computed from the instance), read in the labelled frame
of Lemmas 13.25 and 14.24: the tables hold the local matrices and probe rows of the values at the lifts, in typed
coordinates, at every right lift, labelling, label and twist, finitely many when the lifts are.

The families (`exists_islandFamiliesL`) are built from a bank of the probe rows at the lifts, the finite lists of the
expansions of the closure and local coupons and of the leaves, the one-letter gates of the word subdivisions at the
ports of length at most `K` at fixed labels, the identities of these ports and the identities of one selected letter,
all at the lifts. The tables of the row evaluator, of the probe constructor and of the read-off are built on every
ledger whose values contain a finite set of nonzero numbers, with one representative of every line of probe rows
(Lemma 14.37; `exists_islandTablesL_factorsR`), as over the datum (`exists_islandTables_factorsR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr castTarget)
open SymPlGH.UnitEquation

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section FamiliesL

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {R₀ : RecordDatum L} {H : Type} [Group H]
  [Fintype H] (T : LiftedLetters R R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (ML : MultLines M hsize)

/-- **The families of the tables of the island evaluation at the lifts** (Lemmas 13.25, 14.24 and 14.37): from a
bank of probe rows, the finite lists `Ex` and `Fx` of the expansions of the closure and local coupons and of the
leaves, and the one-letter gates at fixed labels, a finite family of nonzero probe rows, each at one input word, one
left output block and one column, containing the bank and the nonzero probe rows at the lifts of the members of `Fx`
and of the identities of one selected letter, and a finite family of local matrices containing the local matrices at
the lifts of the members of `Ex`, of the gates at the ports of length at most `K` and of the identities of these ports,
at every right lift, labelling, label and twist. -/
theorem exists_islandFamiliesL (nb : ℕ) (brep : Fin nb → M.PRow) (hbrep : ∀ r, brep r ≠ 0)
    (bword : Fin nb → List (Fin R.letters)) (bleft bcol : Fin nb → Fin M.blocks)
    (hbsupp : ∀ r (p : Σ u : List (Fin R.letters), M.BasisIdx u) (o q : M.UnitIdx), brep r p o q ≠ 0 →
      p.1 = bword r ∧ o.1 = bleft r ∧ q.1 = bcol r)
    {mL mF : ℕ} (Ex : Fin mL → Σ u v, OExpr R₀.signature u v) (Fx : Fin mF → Σ u v, OExpr R₀.signature u v)
    (far dualL : Fin R₀.letters → Fin R₀.letters)
    (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
    (gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
      Expr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
    (gl : ∀ a Q, Expr.Labels R.Perms readers (gate a Q)) (K : ℕ) :
    ∃ (np : ℕ) (prep : Fin np → M.PRow) (word : Fin np → List (Fin R.letters)) (outLeft pcol : Fin np → Fin M.blocks)
      (nL : ℕ) (lrep : Fin nL → M.LMat) (lout : Fin nL → List (Fin R.letters)),
      (∀ r, prep r ≠ 0) ∧
      (∀ r (p : Σ u : List (Fin R.letters), M.BasisIdx u) (o q : M.UnitIdx), prep r p o q ≠ 0 →
        p.1 = word r ∧ o.1 = outLeft r ∧ q.1 = pcol r) ∧
      (∀ r, ∃ r', prep r' = brep r) ∧
      (∀ E, (∃ i, Ex i = E) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (h : R.Perms) (s : H),
        ∃ a, lrep a = ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ E.1 ρ * s) ρ E.2.2 ℓ h s) ∧
          lout a = T.word E.2.1 (leftLift T.σ E.2.1 ρ)) ∧
      (∀ a Q (ρ : H) (h : R.Perms) (s : H), Q.length ≤ K → ∃ a',
        lrep a' = ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (gate a Q) (gl a Q) h s) ∧
          lout a' = T.word ([far a] ++ (nextPort a Q ++ [dualL a]))
            (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ)) ∧
      (∀ Q (ρ : H) (h : R.Perms) (s : H), Q.length ≤ K → ∃ a,
        lrep a = ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (Expr.id Q) 1 h s) ∧
          lout a = T.word Q (leftLift T.σ Q ρ)) ∧
      (∀ E, (∃ i, Fx i = E) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (h : R.Perms) (s : H)
        (sv : SelWord R) (ev : sv.letters = T.word E.2.1 (leftLift T.σ E.2.1 ρ)) (col : Fin M.blocks),
        ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ E.1 ρ * s) ρ E.2.2 ℓ h s) sv ev col = 0 ∨
          ∃ r, prep r = ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ E.1 ρ * s) ρ E.2.2 ℓ h s) sv ev
            col) ∧
      (∀ (x : Σ a : Fin R₀.letters, Fin (readers a)) (t : R.Perms) (g ρ : H) (c : Fin M.blocks),
        ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ [x.1] ρ * g) ρ (Expr.id [x.1]) 1 t g)
            (T.selWord readers hreaders [x] (leftLift T.σ [x.1] ρ)) (T.letters_selWord readers hreaders [x] _ rfl) c =
          0 ∨
          ∃ r, prep r = ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ [x.1] ρ * g) ρ (Expr.id [x.1]) 1
            t g) (T.selWord readers hreaders [x] (leftLift T.σ [x.1] ρ)) (T.letters_selWord readers hreaders [x] _ rfl)
            c) := by
  classical
  -- the local matrices: the members of `Ex`, the gates and the identities of the ports, at the lifts
  let ιL := (Σ i : Fin mL, H × Expr.Labels R.Perms readers (Ex i).2.2 × R.Perms × H) ⊕
    ((Fin R₀.letters × (Σ k : Fin (K + 1), Fin k → Fin R₀.letters) × H × R.Perms × H) ⊕
      ((Σ k : Fin (K + 1), Fin k → Fin R₀.letters) × H × R.Perms × H))
  let lfam : ιL → M.LMat := Sum.elim
    (fun j => ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ (Ex j.1).1 j.2.1 * j.2.2.2.2) j.2.1
      (Ex j.1).2.2 j.2.2.1 j.2.2.2.1 j.2.2.2.2))
    (Sum.elim (fun j => ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ (List.ofFn j.2.1.2) j.2.2.1 *
        j.2.2.2.2) j.2.2.1 (gate j.1 (List.ofFn j.2.1.2)) (gl j.1 (List.ofFn j.2.1.2)) j.2.2.2.1 j.2.2.2.2))
      (fun j => ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ (List.ofFn j.1.2) j.2.1 * j.2.2.2)
        j.2.1 (Expr.id (List.ofFn j.1.2)) 1 j.2.2.1 j.2.2.2)))
  let lfout : ιL → List (Fin R.letters) := Sum.elim (fun j => T.word (Ex j.1).2.1 (leftLift T.σ (Ex j.1).2.1 j.2.1))
    (Sum.elim (fun j => T.word ([far j.1] ++ (nextPort j.1 (List.ofFn j.2.1.2) ++ [dualL j.1]))
        (leftLift T.σ ([far j.1] ++ (nextPort j.1 (List.ofFn j.2.1.2) ++ [dualL j.1])) j.2.2.1))
      (fun j => T.word (List.ofFn j.1.2) (leftLift T.σ (List.ofFn j.1.2) j.2.1)))
  let eL := Fintype.equivFin ιL
  -- the probe rows: the members of `Fx` and the identities of one selected letter, at the lifts
  let ιP := (Σ i : Fin mF, Σ ρ : H, Expr.Labels R.Perms readers (Fx i).2.2 × R.Perms × H ×
      SelOver R (T.word (Fx i).2.1 (leftLift T.σ (Fx i).2.1 ρ)) × Fin M.blocks) ⊕
    ((Σ a : Fin R₀.letters, Fin (readers a)) × R.Perms × H × H × Fin M.blocks)
  let pfam : ιP → M.PRow := Sum.elim
    (fun j => ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (Fx j.1).1 j.2.1 * j.2.2.2.2.1) j.2.1
      (Fx j.1).2.2 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1) j.2.2.2.2.2.1.1 j.2.2.2.2.2.1.2 j.2.2.2.2.2.2)
    (fun j => ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ [j.1.1] j.2.2.2.1 * j.2.2.1) j.2.2.2.1
      (Expr.id [j.1.1]) 1 j.2.1 j.2.2.1) (T.selWord readers hreaders [j.1] (leftLift T.σ [j.1.1] j.2.2.2.1))
      (T.letters_selWord readers hreaders [j.1] _ rfl) j.2.2.2.2)
  let pword : ιP → List (Fin R.letters) := Sum.elim
    (fun j => T.word (Fx j.1).1 (leftLift T.σ (Fx j.1).1 j.2.1 * j.2.2.2.2.1))
    (fun j => T.word [j.1.1] (leftLift T.σ [j.1.1] j.2.2.2.1 * j.2.2.1))
  let pleft : ιP → Fin M.blocks := Sum.elim (fun j => (M.leftOf j.2.2.2.2.2.1.1 j.2.2.2.2.2.2).getD j.2.2.2.2.2.2)
    (fun j => (M.leftOf (T.selWord readers hreaders [j.1] (leftLift T.σ [j.1.1] j.2.2.2.1)) j.2.2.2.2).getD
      j.2.2.2.2)
  let pcol : ιP → Fin M.blocks := Sum.elim (fun j => j.2.2.2.2.2.2) (fun j => j.2.2.2.2)
  have hpsupp : ∀ j p o q, pfam j p o q ≠ 0 → p.1 = pword j ∧ o.1 = pleft j ∧ q.1 = pcol j := by
    rintro (j | j) p o q hne
    · obtain ⟨h1, h2, h3⟩ := ML.mrow_ne_zero _ _ _ _ p o q hne
      refine ⟨h1, ?_, h2⟩
      change o.1 = (M.leftOf j.2.2.2.2.2.1.1 j.2.2.2.2.2.2).getD j.2.2.2.2.2.2
      rw [← h2, h3, Option.getD_some]
    · obtain ⟨h1, h2, h3⟩ := ML.mrow_ne_zero _ _ _ _ p o q hne
      refine ⟨h1, ?_, h2⟩
      change o.1 = (M.leftOf (T.selWord readers hreaders [j.1] (leftLift T.σ [j.1.1] j.2.2.2.1)) j.2.2.2.2).getD
        j.2.2.2.2
      rw [← h2, h3, Option.getD_some]
  obtain ⟨m, idx, hidx, hcovP⟩ := exists_nonzero_members pfam
  -- the families of the tables
  let prep : Fin (nb + m) → M.PRow := Fin.append brep (fun r => pfam (idx r))
  let word : Fin (nb + m) → List (Fin R.letters) := Fin.append bword (fun r => pword (idx r))
  let outLeft : Fin (nb + m) → Fin M.blocks := Fin.append bleft (fun r => pleft (idx r))
  let pcol' : Fin (nb + m) → Fin M.blocks := Fin.append bcol (fun r => pcol (idx r))
  have hprep : ∀ r, prep r ≠ 0 := by
    intro r
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · simp only [prep, Fin.append_left]
      exact hbrep r
    · simp only [prep, Fin.append_right]
      exact hidx r
  have hsupp : ∀ r (p : Σ u : List (Fin R.letters), M.BasisIdx u) (o q : M.UnitIdx), prep r p o q ≠ 0 →
      p.1 = word r ∧ o.1 = outLeft r ∧ q.1 = pcol' r := by
    intro r
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · intro p o q hne
      simp only [prep, word, outLeft, pcol', Fin.append_left] at hne ⊢
      exact hbsupp r p o q hne
    · intro p o q hne
      simp only [prep, word, outLeft, pcol', Fin.append_right] at hne ⊢
      exact hpsupp (idx r) p o q hne
  refine ⟨nb + m, prep, word, outLeft, pcol', Fintype.card ιL, fun r => lfam (eL.symm r), fun r => lfout (eL.symm r),
    hprep, hsupp, fun r => ⟨Fin.castAdd m r, by simp only [prep, Fin.append_left]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro E ⟨i, rfl⟩ ρ ℓ h s
    refine ⟨eL (Sum.inl ⟨i, ρ, ℓ, h, s⟩), ?_, ?_⟩ <;> simp only [Equiv.symm_apply_apply] <;> rfl
  · intro a Q ρ h s hQ
    refine ⟨eL (Sum.inr (Sum.inl (a, ⟨⟨Q.length, Nat.lt_succ_of_le hQ⟩, Q.get⟩, ρ, h, s))), ?_⟩
    simp only [Equiv.symm_apply_apply]
    change ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ (List.ofFn Q.get) ρ * s) ρ
        (gate a (List.ofFn Q.get)) (gl a (List.ofFn Q.get)) h s) = _ ∧
      T.word ([far a] ++ (nextPort a (List.ofFn Q.get) ++ [dualL a]))
        (leftLift T.σ ([far a] ++ (nextPort a (List.ofFn Q.get) ++ [dualL a])) ρ) = _
    rw [List.ofFn_get]
    exact ⟨rfl, rfl⟩
  · intro Q ρ h s hQ
    refine ⟨eL (Sum.inr (Sum.inr (⟨⟨Q.length, Nat.lt_succ_of_le hQ⟩, Q.get⟩, ρ, h, s))), ?_⟩
    simp only [Equiv.symm_apply_apply]
    change ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ (List.ofFn Q.get) ρ * s) ρ
        (Expr.id (List.ofFn Q.get)) 1 h s) = _ ∧ T.word (List.ofFn Q.get) (leftLift T.σ (List.ofFn Q.get) ρ) = _
    rw [List.ofFn_get]
    exact ⟨rfl, rfl⟩
  · rintro E ⟨i, rfl⟩ ρ ℓ h s sv ev col
    rcases hcovP (Sum.inl ⟨i, ρ, ℓ, h, s, ⟨sv, ev⟩, col⟩) with hz | ⟨r, hr⟩
    · exact Or.inl hz
    · refine Or.inr ⟨Fin.natAdd nb r, ?_⟩
      simp only [prep, Fin.append_right, hr]
      rfl
  · intro x t g ρ c
    rcases hcovP (Sum.inr (x, t, g, ρ, c)) with hz | ⟨r, hr⟩
    · exact Or.inl hz
    · refine Or.inr ⟨Fin.natAdd nb r, ?_⟩
      simp only [prep, Fin.append_right, hr]
      rfl

end FamiliesL

section TablesL

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {R₀ : RecordDatum L} {H : Type} [Group H]
  [Fintype H] (T : LiftedLetters R R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (ML : MultLines M hsize)

end TablesL

end SymPlGH.Evaluation.Odd.Record
