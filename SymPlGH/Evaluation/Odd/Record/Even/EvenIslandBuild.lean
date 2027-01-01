module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandTables

/-!
# The tables of the island evaluation from finite lists

Lemma 14.37 (the banks, the line representatives, the transition tables, the constants and the group of
the ledger are fixed with the datum; each exists, and none is computed from the instance).

The tables of the row evaluator, of the probe constructor and of the read-off are built on every ledger whose values
contain a finite set of nonzero numbers (`exists_islandTables_factors`; one such ledger with further constants,
`exists_islandTables`) from the families of `exists_islandFamilies`, built from

* a bank of the full rows of the row evaluator and a bank of the probe rows, each representative at one input block or
  word and one output column;
* the finite lists of the expansions of the closure and local coupons and of the leaf coupons;
* the one-letter gates of the word subdivisions at the ports of length at most `K`, at fixed labels;
* the identities of the ports of length at most `K`, at every twist;
* the identities of one selected letter.

The local matrices of the local maps, of the gates and of the identities of the ports, and the probe rows of the
leaves and of the identities of one selected letter, are representatives of the tables or zero, so their entries carry
the ledger `1`: these are the coverage hypotheses of the handles `localH`, `leafH`, `gateH`, `idLH`, `idProbeH`. The
lines of the given banks are kept, and the lines of the row evaluator contain the read-offs of the probe
representatives. The ledger values contain the proportionality coefficients of the rows of the occurrences against the
representatives of the row evaluator, and their conjugates ("Occurrence factors in the group S_D").

With one representative of every line (Lemma 14.37, `exists_islandTables_factorsR`) the family of probe rows is
reduced first: the probe rows of the leaves and of the identities are then a ledger value, a reduction factor, times a
representative, and are represented by entries of the tables (Lemma 14.37: `c v'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (OExpr)
open scoped BigOperators Kronecker
open SymPlGH.UnitEquation

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The nonzero members of a finite family**, listed once each. -/
theorem exists_nonzero_members {K ι κ : Type} [Zero K] [Fintype ι] (f : ι → κ → K) :
    ∃ (n : ℕ) (idx : Fin n → ι), (∀ r, f (idx r) ≠ 0) ∧ ∀ i, f i = 0 ∨ ∃ r, idx r = i := by
  classical
  let S := Finset.univ.filter (fun i => f i ≠ 0)
  refine ⟨S.card, fun r => (S.equivFin.symm r).1, fun r => (Finset.mem_filter.mp (S.equivFin.symm r).2).2,
    fun i => ?_⟩
  by_cases h : f i = 0
  · exact Or.inl h
  · exact Or.inr ⟨S.equivFin ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩, by simp⟩

/-- **The families of the tables of the island evaluation** (Lemma 14.37): from a bank
of the probe rows, the finite lists `Ex` of the expansions of the closure and local coupons and `Fx` of the leaf
coupons and the one-letter gates at the ports of length at most `K` at the labels `gl`, a family of nonzero probe rows,
each at one input word, one left output block and one output column, containing the bank and the nonzero probe rows of
the members of `Fx` and of the identities of one selected letter, and a family of local matrices containing those of
the members of `Ex`, of the gates at the ports of length at most `K` and of the identities of these ports at every
twist. -/
theorem exists_islandFamilies {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    (nb : ℕ) (brep : Fin nb → M.PRow) (hbrep : ∀ r, brep r ≠ 0) (bword : Fin nb → List (Fin R.letters))
    (bleft bcol : Fin nb → Fin M.blocks)
    (hbsupp : ∀ r (p : Σ u : List (Fin R.letters), M.BasisIdx u) (o q : M.UnitIdx), brep r p o q ≠ 0 →
      p.1 = bword r ∧ o.1 = bleft r ∧ q.1 = bcol r)
    {mL mF : ℕ} (Ex : Fin mL → Σ u v, OExpr R.signature u v) (Fx : Fin mF → Σ u v, OExpr R.signature u v)
    (far dualL : Fin R.letters → Fin R.letters)
    (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
    (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
      Expr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
    (gl : ∀ a Q, Expr.Labels R.Perms R.readerCount (gate a Q)) (K : ℕ) :
    ∃ (np : ℕ) (prep : Fin np → M.PRow) (word : Fin np → List (Fin R.letters)) (outLeft pcol : Fin np → Fin M.blocks)
      (nL : ℕ) (lrep : Fin nL → M.LMat) (lout : Fin nL → List (Fin R.letters)),
      (∀ r, prep r ≠ 0) ∧
      (∀ r (p : Σ u : List (Fin R.letters), M.BasisIdx u) (o q : M.UnitIdx), prep r p o q ≠ 0 →
        p.1 = word r ∧ o.1 = outLeft r ∧ q.1 = pcol r) ∧
      (∀ r, ∃ r', prep r' = brep r) ∧
      (∀ E, (∃ i, Ex i = E) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (h : R.Perms),
        ∃ a, lrep a = ML.lmat E.2.2 ℓ h ∧ lout a = E.2.1) ∧
      (∀ a (Q : List (Fin R.letters)), Q.length ≤ K → ∀ h, ∃ a', lrep a' = ML.lmat (gate a Q) (gl a Q) h ∧
        lout a' = [far a] ++ (nextPort a Q ++ [dualL a])) ∧
      (∀ Q : List (Fin R.letters), Q.length ≤ K → ∀ h, ∃ a, lrep a = ML.lmat (Expr.id Q) 1 h ∧ lout a = Q) ∧
      (∀ E, (∃ i, Fx i = E) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (h : R.Perms) (svw : SelWord R)
        (ev : svw.letters = E.2.1) (col : Fin M.blocks),
        ML.prow E.2.2 ℓ h svw ev col = 0 ∨ ∃ r, prep r = ML.prow E.2.2 ℓ h svw ev col) ∧
      (∀ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
        ML.prow (Expr.id [s.1]) 1 t [s] rfl c = 0 ∨ ∃ r, prep r = ML.prow (Expr.id [s.1]) 1 t [s] rfl c) := by
  classical
  -- the local matrices: the members of `Ex`, the gates and the identities of the ports
  let ιL := (Σ i : Fin mL, Expr.Labels R.Perms R.readerCount (Ex i).2.2 × R.Perms) ⊕
    ((Fin R.letters × (Σ k : Fin (K + 1), Fin k → Fin R.letters) × R.Perms) ⊕
      ((Σ k : Fin (K + 1), Fin k → Fin R.letters) × R.Perms))
  let lfam : ιL → M.LMat := Sum.elim (fun j => ML.lmat (Ex j.1).2.2 j.2.1 j.2.2)
    (Sum.elim (fun j => ML.lmat (gate j.1 (List.ofFn j.2.1.2)) (gl j.1 (List.ofFn j.2.1.2)) j.2.2)
      (fun j => ML.lmat (Expr.id (List.ofFn j.1.2)) 1 j.2))
  let lfout : ιL → List (Fin R.letters) := Sum.elim (fun j => (Ex j.1).2.1)
    (Sum.elim (fun j => [far j.1] ++ (nextPort j.1 (List.ofFn j.2.1.2) ++ [dualL j.1])) (fun j => List.ofFn j.1.2))
  let eL := Fintype.equivFin ιL
  -- the probe rows: the members of `Fx` and the identities of one selected letter
  let ιP := (Σ i : Fin mF, Expr.Labels R.Perms R.readerCount (Fx i).2.2 × R.Perms × SelOver R (Fx i).2.1 ×
      Fin M.blocks) ⊕ ((Σ a : Fin R.letters, Fin (R.readerCount a)) × R.Perms × Fin M.blocks)
  let pfam : ιP → M.PRow := Sum.elim
    (fun j => ML.prow (Fx j.1).2.2 j.2.1 j.2.2.1 j.2.2.2.1.1 j.2.2.2.1.2 j.2.2.2.2)
    (fun j => ML.prow (Expr.id [j.1.1]) 1 j.2.1 [j.1] rfl j.2.2)
  let pword : ιP → List (Fin R.letters) := Sum.elim (fun j => (Fx j.1).1) (fun j => [j.1.1])
  let pleft : ιP → Fin M.blocks := Sum.elim (fun j => (M.leftOf j.2.2.2.1.1 j.2.2.2.2).getD j.2.2.2.2)
    (fun j => (M.leftOf [j.1] j.2.2).getD j.2.2)
  let pcol : ιP → Fin M.blocks := Sum.elim (fun j => j.2.2.2.2) (fun j => j.2.2)
  have hpsupp : ∀ j p o q, pfam j p o q ≠ 0 → p.1 = pword j ∧ o.1 = pleft j ∧ q.1 = pcol j := by
    rintro (j | j) p o q hne
    · obtain ⟨h1, h2, h3⟩ := ML.prow_ne_zero _ _ _ _ _ _ p o q hne
      refine ⟨h1, ?_, h2⟩
      change o.1 = (M.leftOf j.2.2.2.1.1 j.2.2.2.2).getD j.2.2.2.2
      rw [← h2, h3, Option.getD_some]
    · obtain ⟨h1, h2, h3⟩ := ML.prow_ne_zero _ _ _ _ _ _ p o q hne
      refine ⟨h1, ?_, h2⟩
      change o.1 = (M.leftOf [j.1] j.2.2).getD j.2.2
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
  · rintro E ⟨i, rfl⟩ ℓ h
    refine ⟨eL (Sum.inl ⟨i, ℓ, h⟩), ?_, ?_⟩ <;> simp only [Equiv.symm_apply_apply] <;> rfl
  · intro a Q hQ h
    refine ⟨eL (Sum.inr (Sum.inl (a, ⟨⟨Q.length, Nat.lt_succ_of_le hQ⟩, Q.get⟩, h))), ?_⟩
    simp only [Equiv.symm_apply_apply]
    change ML.lmat (gate a (List.ofFn Q.get)) (gl a (List.ofFn Q.get)) h = ML.lmat (gate a Q) (gl a Q) h ∧
      [far a] ++ (nextPort a (List.ofFn Q.get) ++ [dualL a]) = [far a] ++ (nextPort a Q ++ [dualL a])
    rw [List.ofFn_get]
    exact ⟨rfl, rfl⟩
  · intro Q hQ h
    refine ⟨eL (Sum.inr (Sum.inr (⟨⟨Q.length, Nat.lt_succ_of_le hQ⟩, Q.get⟩, h))), ?_⟩
    simp only [Equiv.symm_apply_apply]
    change ML.lmat (Expr.id (List.ofFn Q.get)) 1 h = ML.lmat (Expr.id Q) 1 h ∧ List.ofFn Q.get = Q
    rw [List.ofFn_get]
    exact ⟨rfl, rfl⟩
  · rintro E ⟨i, rfl⟩ ℓ h svw ev col
    rcases hcovP (Sum.inl ⟨i, ℓ, h, ⟨svw, ev⟩, col⟩) with hz | ⟨r, hr⟩
    · exact Or.inl hz
    · refine Or.inr ⟨Fin.natAdd nb r, ?_⟩
      simp only [prep, Fin.append_right, hr]
      rfl
  · intro s t c
    rcases hcovP (Sum.inr (s, t, c)) with hz | ⟨r, hr⟩
    · exact Or.inl hz
    · refine Or.inr ⟨Fin.natAdd nb r, ?_⟩
      simp only [prep, Fin.append_right, hr]
      rfl

/-- A local matrix of a family whose members are local representatives of the tables is a local representative. -/
theorem ProbeTables.lrep_cover {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
    {val : Λ →* L.Kˣ} (P : ProbeTables M hsize Λ val) {nL : ℕ} {lrep : Fin nL → M.LMat}
    {lout : Fin nL → List (Fin R.letters)} (hPl : ∀ a, ∃ a', P.lrep a' = lrep a ∧ P.lout a' = lout a) {A : M.LMat}
    {w : List (Fin R.letters)} (h : ∃ a, lrep a = A ∧ lout a = w) : ∃ a', P.lrep a' = A ∧ P.lout a' = w := by
  obtain ⟨a, rfl, rfl⟩ := h
  exact hPl a

/-- **The factors of the tables of the island evaluation, paying the coefficients of a finite set of
rows** (Lemma 14.37 , Lemma 14.37): as `exists_islandTables_factorsR`, the ledger paying moreover
the proportionality coefficients of
the rows of a finite set `rows` against the representatives of the row evaluator. -/
theorem exists_islandTables_factorsRows {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b}
    (ML : MultLines M hsize) {nT : ℕ} {S : CouponSignature nT} {H : Type} [Finite H] {readers : Fin nT → ℕ}
    (rowL : H → ∀ {u v : List (Fin nT)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
      ∀ tu tv : List (Σ a : Fin nT, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
        Fin M.blocks → M.FullRow)
    (n : ℕ) (rep : Fin n → M.FullRow) (hrep : ∀ r, rep r ≠ 0)
    (inBlock outCol : Fin n → Fin M.blocks) (hin : ∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r)
    (hout : ∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r)
    (nb : ℕ) (brep : Fin nb → M.PRow) (hbrep : ∀ r, brep r ≠ 0) (bword : Fin nb → List (Fin R.letters))
    (bleft bcol : Fin nb → Fin M.blocks)
    (hbsupp : ∀ r (p : Σ u : List (Fin R.letters), M.BasisIdx u) (o q : M.UnitIdx), brep r p o q ≠ 0 →
      p.1 = bword r ∧ o.1 = bleft r ∧ q.1 = bcol r)
    {mL mF : ℕ} (Ex : Fin mL → Σ u v, OExpr R.signature u v) (Fx : Fin mF → Σ u v, OExpr R.signature u v)
    (far dualL : Fin R.letters → Fin R.letters)
    (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
    (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
      Expr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
    (gl : ∀ a Q, Expr.Labels R.Perms R.readerCount (gate a Q)) (K : ℕ) (rows : Set M.FullRow) (hrows : rows.Finite) :
    ∃ F : Set L.K, F.Finite ∧ (0 : L.K) ∉ F ∧ ∀ {Λ : Type} [CommGroup Λ] (val : Λ →* L.Kˣ),
      (∀ s ∈ F, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = s) →
      ∃ (T : EvenTables M hsize Λ val) (P : ProbeTables M hsize Λ val) (_ : ReadTables P T),
        (∀ c ∈ couponScales rowL T.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
        (∀ c ∈ couponScales rowL T.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = R.conj c) ∧
        (∀ c ∈ rowScales rows T.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
        (∀ x, InLines rep x → InLines T.rep x) ∧ (∀ x, InLinesP brep x → InLinesP P.rep x) ∧
        (∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks) (r : Fin P.n),
          InLines T.rep (M.readRow hsize [x] rfl c (P.rep r))) ∧
        (∀ E, (∃ i, Ex i = E) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (h : R.Perms),
          ∃ a, P.lrep a = ML.lmat E.2.2 ℓ h ∧ P.lout a = E.2.1) ∧
        (∀ a (Q : List (Fin R.letters)), Q.length ≤ K → ∀ h, ∃ a', P.lrep a' = ML.lmat (gate a Q) (gl a Q) h ∧
          P.lout a' = [far a] ++ (nextPort a Q ++ [dualL a])) ∧
        (∀ Q : List (Fin R.letters), Q.length ≤ K → ∀ h, ∃ a, P.lrep a = ML.lmat (Expr.id Q) 1 h ∧ P.lout a = Q) ∧
        (∀ E, (∃ i, Fx i = E) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (h : R.Perms) (svw : SelWord R)
          (ev : svw.letters = E.2.1) (col : Fin M.blocks),
          ∃ x : P.Entry, P.Represents x (ML.prow E.2.2 ℓ h svw ev col)) ∧
        (∀ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
          ∃ x : P.Entry, P.Represents x (ML.prow (Expr.id [s.1]) 1 t [s] rfl c)) ∧ ReducedLinesP P.rep := by
  obtain ⟨np, prep, word, outLeft, pcol, nL, lrep, lout, hprep, hsupp, hbP, hc_l, hcG, hcId, hcF, hcI⟩ :=
    exists_islandFamilies ML nb brep hbrep bword bleft bcol hbsupp Ex Fx far dualL nextPort gate gl K
  -- one representative of every line, the others its multiples by the reduction factors `sc`
  obtain ⟨np', ι, hred, hsub⟩ := exists_reducedLinesP prep hprep
  choose κ sc hsc hκ using hsub
  obtain ⟨F, hF, hF0, hcore⟩ := exists_probeTables_readOff_factorsRows M hsize rowL n rep hrep inBlock outCol hin hout
    np' (prep ∘ ι) (fun r => hprep (ι r)) (word ∘ ι) (outLeft ∘ ι) (pcol ∘ ι) (fun r p o q h => hsupp (ι r) p o q h)
    nL lrep lout rows hrows
  refine ⟨F ∪ Set.range sc, hF.union (Set.finite_range sc), ?_, fun val hled => ?_⟩
  · rintro (h | ⟨r, hr⟩)
    · exact hF0 h
    · exact hsc r hr
  obtain ⟨T, P, Rd, hcs, hcc, hrs, hT, hPrep, hPl, hR, hPred⟩ := hcore val fun c hc => hled c (Or.inl hc)
  -- every member of the family is a ledger value times a representative of the tables
  have hmem : ∀ r, ∃ g, ∃ r' : Fin P.n, prep r = ((val g : L.Kˣ) : L.K) • P.rep r' := by
    intro r
    obtain ⟨g, hg⟩ := hled (sc r) (Or.inr ⟨r, rfl⟩)
    obtain ⟨r', hr'⟩ := hPrep (κ r)
    refine ⟨g, r', ?_⟩
    rw [hκ r, hr', hg]
    rfl
  have hrepr : ∀ {v : M.PRow}, (v = 0 ∨ ∃ r, prep r = v) → ∃ x : P.Entry, P.Represents x v := by
    rintro v (hz | ⟨r, rfl⟩)
    · exact P.exists_represents (Or.inl hz)
    · obtain ⟨g, r', hr'⟩ := hmem r
      exact ⟨some (some (g, r')), by simp, by rw [hr']; rfl⟩
  refine ⟨T, P, Rd, hcs, hcc, hrs, hT, ?_, hR, fun E hE ℓ h => P.lrep_cover hPl (hc_l E hE ℓ h),
    fun a Q hQ h => P.lrep_cover hPl (hcG a Q hQ h), fun Q hQ h => P.lrep_cover hPl (hcId Q hQ h),
    fun E hE ℓ h svw ev col => hrepr (hcF E hE ℓ h svw ev col), fun s t c => hrepr (hcI s t c), hPred hred⟩
  rintro x (h | ⟨t, r, ht, e⟩)
  · exact Or.inl h
  · obtain ⟨r₁, hr₁⟩ := hbP r
    obtain ⟨g, r', hr'⟩ := hmem r₁
    refine Or.inr ⟨t * ((val g : L.Kˣ) : L.K), r', mul_ne_zero ht (Units.ne_zero _), ?_⟩
    rw [e, ← hr₁, hr', smul_smul]

end SymPlGH.Evaluation.Odd.Record
