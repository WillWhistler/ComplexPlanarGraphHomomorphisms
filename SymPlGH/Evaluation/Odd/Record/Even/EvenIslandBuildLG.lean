module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandBuildL
/-!
# The tables of the island evaluation at the lifts with further local maps of the datum

Lemma 14.37 (the transition tables, among them those for the letter updates of a strip), read with the
lifts of Lemmas 13.25 and 14.24.

The tables of the island evaluation at the lifts hold moreover, among their local representatives, the local matrices
of the members of a finite family `Gx` of local maps of the datum at every labelling and twist, and among the entries of
their probe tables the probe rows of the identities of one selected letter of the datum
(`exists_islandFamiliesLG`, `exists_islandTablesL_factorsRowsG`); with a bank of the probe rows of the datum among the
bank of the probe rows, the probe rows of the datum at bounded input words lie in the lines of the probe tables, with
the hypotheses of the probe evaluator at the lifts at every instance (`exists_islandTablesL_probeHypsL_rowsG`). These
are the tables read by the word handle at the typed datum: the gates of the transports, the identities and the strip
banks of the transports.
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

section FamiliesLG

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {R₀ : RecordDatum L} {H : Type} [Group H]
  [Fintype H] (T : LiftedLetters R R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (ML : MultLines M hsize)

/-- **The families of the tables of the island evaluation at the lifts with further local maps of the datum**
(Lemma 14.37): the families of `exists_islandFamiliesL`, the local matrices containing moreover those of the
members of `Gx` at every labelling and twist, and the probe rows containing moreover the nonzero probe rows of the
identities of one selected letter of the datum. -/
theorem exists_islandFamiliesLG (nb : ℕ) (brep : Fin nb → M.PRow) (hbrep : ∀ r, brep r ≠ 0)
    (bword : Fin nb → List (Fin R.letters)) (bleft bcol : Fin nb → Fin M.blocks)
    (hbsupp : ∀ r (p : Σ u : List (Fin R.letters), M.BasisIdx u) (o q : M.UnitIdx), brep r p o q ≠ 0 →
      p.1 = bword r ∧ o.1 = bleft r ∧ q.1 = bcol r)
    {mL mF : ℕ} (Ex : Fin mL → Σ u v, OExpr R₀.signature u v) (Fx : Fin mF → Σ u v, OExpr R₀.signature u v)
    (far dualL : Fin R₀.letters → Fin R₀.letters)
    (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
    (gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
      Expr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
    (gl : ∀ a Q, Expr.Labels R.Perms readers (gate a Q)) (K : ℕ)
    {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr R.signature u v) :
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
            c) ∧
      (∀ E, (∃ i, Gx i = E) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (h : R.Perms),
        ∃ a, lrep a = ML.lmat E.2.2 ℓ h ∧ lout a = E.2.1) ∧
      (∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
        ML.prow (Expr.id [x.1]) 1 t [x] rfl c = 0 ∨ ∃ r, prep r = ML.prow (Expr.id [x.1]) 1 t [x] rfl c) := by
  classical
  obtain ⟨np, prep, word, outLeft, pcol, nL, lrep, lout, hprep, hsupp, hbP, hc_l, hcG, hcId, hcF, hcI⟩ :=
    exists_islandFamiliesL T ML nb brep hbrep bword bleft bcol hbsupp Ex Fx far dualL nextPort gate gl K
  -- the local matrices of the members of `Gx` at every labelling and twist
  let ιG := Σ i : Fin mG, Expr.Labels R.Perms R.readerCount (Gx i).2.2 × R.Perms
  let eG := Fintype.equivFin ιG
  let fG : ιG → M.LMat := fun j => ML.lmat (Gx j.1).2.2 j.2.1 j.2.2
  let gG : ιG → List (Fin R.letters) := fun j => (Gx j.1).2.1
  let lG : Fin (Fintype.card ιG) → M.LMat := fun r => fG (eG.symm r)
  let oG : Fin (Fintype.card ιG) → List (Fin R.letters) := fun r => gG (eG.symm r)
  -- the probe rows of the identities of one selected letter
  let pI : (Σ a : Fin R.letters, Fin (R.readerCount a)) × R.Perms × Fin M.blocks → M.PRow :=
    fun j => ML.prow (Expr.id [j.1.1]) 1 j.2.1 [j.1] rfl j.2.2
  obtain ⟨m, idx, hidx, hcovI⟩ := exists_nonzero_members pI
  refine ⟨np + m, Fin.append prep (fun r => pI (idx r)), Fin.append word (fun r => [(idx r).1.1]),
    Fin.append outLeft (fun r => (M.leftOf [(idx r).1] (idx r).2.2).getD (idx r).2.2),
    Fin.append pcol (fun r => (idx r).2.2), nL + Fintype.card ιG, Fin.append lrep lG, Fin.append lout oG,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · rw [Fin.append_left]; exact hprep r
    · rw [Fin.append_right]; exact hidx r
  · intro r
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · intro p o q hne
      rw [Fin.append_left] at hne
      simp only [Fin.append_left]
      exact hsupp r p o q hne
    · intro p o q hne
      rw [Fin.append_right] at hne
      simp only [Fin.append_right]
      obtain ⟨h1, h2, h3⟩ := ML.prow_ne_zero _ _ _ _ _ _ p o q hne
      refine ⟨h1, ?_, h2⟩
      rw [← h2, h3, Option.getD_some]
  · intro r
    obtain ⟨r', hr'⟩ := hbP r
    exact ⟨Fin.castAdd m r', by rw [Fin.append_left]; exact hr'⟩
  · intro E hE ρ ℓ h s
    obtain ⟨a, ha, hb⟩ := hc_l E hE ρ ℓ h s
    exact ⟨Fin.castAdd _ a, by rw [Fin.append_left]; exact ha, by rw [Fin.append_left]; exact hb⟩
  · intro a Q ρ h s hQ
    obtain ⟨a', ha, hb⟩ := hcG a Q ρ h s hQ
    exact ⟨Fin.castAdd _ a', by rw [Fin.append_left]; exact ha, by rw [Fin.append_left]; exact hb⟩
  · intro Q ρ h s hQ
    obtain ⟨a, ha, hb⟩ := hcId Q ρ h s hQ
    exact ⟨Fin.castAdd _ a, by rw [Fin.append_left]; exact ha, by rw [Fin.append_left]; exact hb⟩
  · intro E hE ρ ℓ h s sv ev col
    rcases hcF E hE ρ ℓ h s sv ev col with hz | ⟨r, hr⟩
    · exact Or.inl hz
    · exact Or.inr ⟨Fin.castAdd m r, by rw [Fin.append_left]; exact hr⟩
  · intro x t g ρ c
    rcases hcI x t g ρ c with hz | ⟨r, hr⟩
    · exact Or.inl hz
    · exact Or.inr ⟨Fin.castAdd m r, by rw [Fin.append_left]; exact hr⟩
  · rintro E ⟨i, rfl⟩ ℓ h
    refine ⟨Fin.natAdd nL (eG ⟨i, ℓ, h⟩), ?_, ?_⟩
    · rw [Fin.append_right]
      show fG (eG.symm (eG ⟨i, ℓ, h⟩)) = _
      rw [Equiv.symm_apply_apply]
    · rw [Fin.append_right]
      show gG (eG.symm (eG ⟨i, ℓ, h⟩)) = _
      rw [Equiv.symm_apply_apply]
  · intro x t c
    rcases hcovI (x, t, c) with hz | ⟨r, hr⟩
    · exact Or.inl hz
    · exact Or.inr ⟨Fin.natAdd np r, by rw [Fin.append_right, hr]⟩

end FamiliesLG

section TablesLG

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {R₀ : RecordDatum L} {H : Type} [Group H]
  [Fintype H] (T : LiftedLetters R R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (ML : MultLines M hsize)

/-- **The factors of the tables of the island evaluation at the lifts paying a finite set of rows, with further
local maps of the datum** (Lemma 14.37): as `exists_islandTablesL_factorsRows`, the local representatives
containing moreover the local matrices of the members of `Gx` at every labelling and twist, and the probe rows of the
identities of one selected letter of the datum represented by entries. -/
theorem exists_islandTablesL_factorsRowsG {nT : ℕ} {S : CouponSignature nT} {H' : Type} [Finite H']
    {readers' : Fin nT → ℕ}
    (rowL : H' → ∀ {u v : List (Fin nT)} (e : Expr S u v), Expr.Labels R.Perms readers' e → R.Perms → H' →
      ∀ tu tv : List (Σ a : Fin nT, Fin (readers' a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
        Fin M.blocks → M.FullRow)
    (n : ℕ) (rep : Fin n → M.FullRow) (hrep : ∀ r, rep r ≠ 0)
    (inBlock outCol : Fin n → Fin M.blocks) (hin : ∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r)
    (hout : ∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r)
    (nb : ℕ) (brep : Fin nb → M.PRow) (hbrep : ∀ r, brep r ≠ 0) (bword : Fin nb → List (Fin R.letters))
    (bleft bcol : Fin nb → Fin M.blocks)
    (hbsupp : ∀ r (p : Σ u : List (Fin R.letters), M.BasisIdx u) (o q : M.UnitIdx), brep r p o q ≠ 0 →
      p.1 = bword r ∧ o.1 = bleft r ∧ q.1 = bcol r)
    {mL mF : ℕ} (Ex : Fin mL → Σ u v, OExpr R₀.signature u v) (Fx : Fin mF → Σ u v, OExpr R₀.signature u v)
    (far dualL : Fin R₀.letters → Fin R₀.letters)
    (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
    (gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
      Expr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
    (gl : ∀ a Q, Expr.Labels R.Perms readers (gate a Q)) (K : ℕ) {mG : ℕ}
    (Gx : Fin mG → Σ u v, OExpr R.signature u v) (rows : Set M.FullRow) (hrows : rows.Finite) :
    ∃ F : Set L.K, F.Finite ∧ (0 : L.K) ∉ F ∧ ∀ {Λ : Type} [CommGroup Λ] (val : Λ →* L.Kˣ),
      (∀ s ∈ F, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = s) →
      ∃ (Tb : EvenTables M hsize Λ val) (P : ProbeTables M hsize Λ val) (_ : ReadTables P Tb),
        (∀ c ∈ couponScales rowL Tb.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
        (∀ c ∈ couponScales rowL Tb.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = R.conj c) ∧
        (∀ c ∈ rowScales rows Tb.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
        (∀ x, InLines rep x → InLines Tb.rep x) ∧ (∀ x, InLinesP brep x → InLinesP P.rep x) ∧
        (∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks) (r : Fin P.n),
          InLines Tb.rep (M.readRow hsize [x] rfl c (P.rep r))) ∧ ReducedLinesP P.rep ∧
        (∀ E, (∃ i, Ex i = E) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (h : R.Perms) (s : H),
          ∃ a, P.lrep a = ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ E.1 ρ * s) ρ E.2.2 ℓ h s) ∧
            P.lout a = T.word E.2.1 (leftLift T.σ E.2.1 ρ)) ∧
        (∀ a Q (ρ : H) (h : R.Perms) (s : H), Q.length ≤ K → ∃ a',
          P.lrep a' = ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (gate a Q) (gl a Q) h
            s) ∧
            P.lout a' = T.word ([far a] ++ (nextPort a Q ++ [dualL a]))
              (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ)) ∧
        (∀ Q (ρ : H) (h : R.Perms) (s : H), Q.length ≤ K → ∃ a,
          P.lrep a = ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (Expr.id Q) 1 h s) ∧
            P.lout a = T.word Q (leftLift T.σ Q ρ)) ∧
        (∀ E, (∃ i, Fx i = E) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (h : R.Perms) (s : H)
          (sv : SelWord R) (ev : sv.letters = T.word E.2.1 (leftLift T.σ E.2.1 ρ)) (col : Fin M.blocks),
          ∃ x : P.Entry, P.Represents x
            (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ E.1 ρ * s) ρ E.2.2 ℓ h s) sv ev col)) ∧
        (∀ (x : Σ a : Fin R₀.letters, Fin (readers a)) (t : R.Perms) (g ρ : H) (c : Fin M.blocks),
          ∃ e : P.Entry, P.Represents e
            (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ [x.1] ρ * g) ρ (Expr.id [x.1]) 1 t g)
              (T.selWord readers hreaders [x] (leftLift T.σ [x.1] ρ)) (T.letters_selWord readers hreaders [x] _ rfl)
              c)) ∧
        (∀ E, (∃ i, Gx i = E) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (h : R.Perms),
          ∃ a, P.lrep a = ML.lmat E.2.2 ℓ h ∧ P.lout a = E.2.1) ∧
        (∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
          ∃ e : P.Entry, P.Represents e (ML.prow (Expr.id [x.1]) 1 t [x] rfl c)) := by
  obtain ⟨np, prep, word, outLeft, pcol, nL, lrep, lout, hprep, hsupp, hbP, hc_l, hcG, hcId, hcF, hcI, hcGx, hcIT⟩ :=
    exists_islandFamiliesLG T ML nb brep hbrep bword bleft bcol hbsupp Ex Fx far dualL nextPort gate gl K Gx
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
  obtain ⟨Tb, P, Rd, hcs, hcc, hrs, hT, hPrep, hPl, hR, hPred⟩ := hcore val fun c hc => hled c (Or.inl hc)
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
  refine ⟨Tb, P, Rd, hcs, hcc, hrs, hT, ?_, hR, hPred hred, fun E hE ρ ℓ h s => P.lrep_cover hPl (hc_l E hE ρ ℓ h s),
    fun a Q ρ h s hQ => P.lrep_cover hPl (hcG a Q ρ h s hQ), fun Q ρ h s hQ => P.lrep_cover hPl (hcId Q ρ h s hQ),
    fun E hE ρ ℓ h s sv ev col => hrepr (hcF E hE ρ ℓ h s sv ev col), fun x t g ρ c => hrepr (hcI x t g ρ c),
    fun E hE ℓ h => P.lrep_cover hPl (hcGx E hE ℓ h), fun x t c => hrepr (hcIT x t c)⟩
  rintro x (h | ⟨t, r, ht, e⟩)
  · exact Or.inl h
  · obtain ⟨r₁, hr₁⟩ := hbP r
    obtain ⟨g, r', hr'⟩ := hmem r₁
    refine Or.inr ⟨t * ((val g : L.Kˣ) : L.K), r', mul_ne_zero ht (Units.ne_zero _), ?_⟩
    rw [e, ← hr₁, hr', smul_smul]

/-- **The tables of the island evaluation at the lifts paying a finite set of rows, with further local maps and the
probe rows of the datum, and the hypotheses of the probe evaluator at the lifts at every instance** (Lemma 14.37): as
`exists_islandTablesL_probeHypsL_rows`, the local representatives containing moreover the local matrices of the members
of `Gx` at every labelling and twist, the probe rows of the identities of one selected letter of the datum represented
by entries, and the probe rows of the datum at the input words of length at most `NT` in the lines of the probe tables,
from a bank of them (`ProbeRowBank`). -/
theorem exists_islandTablesL_probeHypsL_rowsG {nT : ℕ} {S : CouponSignature nT} {H' : Type} [Finite H']
    {readers' : Fin nT → ℕ}
    (rowL : H' → ∀ {u v : List (Fin nT)} (e : Expr S u v), Expr.Labels R.Perms readers' e → R.Perms → H' →
      ∀ tu tv : List (Σ a : Fin nT, Fin (readers' a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
        Fin M.blocks → M.FullRow)
    (n : ℕ) (rep : Fin n → M.FullRow) (hrep : ∀ r, rep r ≠ 0)
    (inBlock outCol : Fin n → Fin M.blocks) (hin : ∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r)
    (hout' : ∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r) {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders)
    (X : CompressedExpansion R₀.signature) (closeL localL stripL leafL : ℕ → Bool)
    (leafOK : SymPlGH.Record.Direct.WordProgram → CExpr R₀.signature → Bool) (K : ℕ)
    (hbank : T.ProbeRowBankL mat A readers hreaders ML (K + 2))
    {mL mF : ℕ} (Ex : Fin mL → Σ u v, OExpr R₀.signature u v) (Fx : Fin mF → Σ u v, OExpr R₀.signature u v)
    (hLs : ∀ l us vs e, (closeL l || localL l) = true → X.table l us vs = some e → ∃ i, Ex i = ⟨_, _, e⟩)
    (hFs : ∀ (ws : SymPlGH.Record.Direct.WordProgram) (c : CExpr R₀.signature), isLeafC leafL c = true →
      leafOK ws c = true → LeafTie ws c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
        CExpr.expandVars X ws c = some (E, ps) → ∃ i, Fx i = E)
    (far dualL : Fin R₀.letters → Fin R₀.letters)
    (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
    (gate : ∀ (a : Fin R₀.letters) (Q' : List (Fin R₀.letters)),
      Expr R₀.signature Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
    (gl : ∀ a Q', Expr.Labels R.Perms readers (gate a Q'))
    (stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R₀.letters)))
    (hout : ∀ l us vs e, (closeL l || localL l) = true → X.table l us vs = some e → vs.length ≤ K)
    (portOK : List (Fin R₀.letters) → List (Fin R₀.letters) → Prop)
    (hport : ∀ a W Q', portOK (a :: W) Q' → portOK W (nextPort a Q') ∧ (nextPort a Q').length = Q'.length)
    (hX : ∀ l us vs e, stripL l = true → X.table l us vs = some e → ∃ W, stripOf l us vs = some W ∧
      ∃ hv : W.map far ++ (innerPort nextPort W (us.map X.letterOf) ++ (W.map dualL).reverse) = vs.map X.letterOf,
        e = castTarget hv (readFold far dualL nextPort gate W (us.map X.letterOf)))
    (hportX : ∀ l us vs e W, stripL l = true → X.table l us vs = some e → stripOf l us vs = some W →
      portOK W (us.map X.letterOf))
    (hgate : ∀ ρ a Q' ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q') ℓg →
      T.unitL laws mat A readers hreaders ρ (gate a Q') ℓg =
        T.unitL laws mat A readers hreaders ρ (gate a Q') (gl a Q'))
    (hgl : ∀ ρ a Q', R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q') (gl a Q'))
    (htop : ∀ ρ a Q' ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q') ℓg →
      Expr.top (gate a Q') ℓg = 1) (rows : Set M.FullRow) (hrows : rows.Finite) {mG : ℕ}
    (Gx : Fin mG → Σ u v, OExpr R.signature u v) (NT : ℕ) (hbankT : ProbeRowBank ML NT) :
    ∃ F : Set L.K, F.Finite ∧ (0 : L.K) ∉ F ∧ ∀ {Λ : Type} [CommGroup Λ] (val : Λ →* L.Kˣ),
      (∀ s ∈ F, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = s) →
      ∃ (Tb : EvenTables M hsize Λ val) (P : ProbeTables M hsize Λ val) (_ : ReadTables P Tb),
        (∀ c ∈ couponScales rowL Tb.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
        (∀ c ∈ couponScales rowL Tb.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = R.conj c) ∧
        (∀ c ∈ rowScales rows Tb.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
        (∀ x, InLines rep x → InLines Tb.rep x) ∧
        (∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks) (r : Fin P.n),
          InLines Tb.rep (M.readRow hsize [x] rfl c (P.rep r))) ∧ ReducedLinesP P.rep ∧
        (∀ E, (∃ i, Gx i = E) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (h : R.Perms),
          ∃ a, P.lrep a = ML.lmat E.2.2 ℓ h ∧ P.lout a = E.2.1) ∧
        (∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
          ∃ e : P.Entry, P.Represents e (ML.prow (Expr.id [x.1]) 1 t [x] rfl c)) ∧
        (∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
          u.length ≤ NT → R.ConsistentNode laws e ℓ → ∀ (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v),
          (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks, InLinesP P.rep (ML.prow e ℓ h sv ev c)) ∧
        ∀ (wt : Λ → ℕ) {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
          (inProgram outP : CExpr R₀.signature → H) (ws : SymPlGH.Record.Direct.WordProgram)
          (wp : CExpr R₀.signature → List ℕ) (OA : SelAlg R)
          (AL : LiftSelAlg R₀.letters readers R.Perms H (T.moveSel readers hreaders)) (O : ℕ → OA.Sel)
          (Q : CExpr R₀.signature → OA.Sel → Prop)
          (couponOutL : H → Fin R₀.signature.coupons → R.Perms → TSel readers → TSel readers),
          (∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
            (couponOutL ρ k g tu).letters = R₀.signature.output k) →
          (∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
            CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1) →
          (∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
            CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1) →
          (∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
            {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H)
            (ℓ : Expr.Labels R.Perms readers E.2.2),
              R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
                Expr.top E.2.2 ℓ = 1) →
          (∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
            CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2) →
          (∀ (l : ℕ) (s₀ t : ℕ × Bool), (closeL l || localL l) = true → ∀ (ρ : H) (y : List (Fin d)) (off : ℕ)
            {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws (.table l s₀ t) = some (E, ps) →
            ∀ ℓ ℓ' : Expr.Labels R.Perms readers E.2.2,
              ProbeAdmitsL code hr hrL ws wp OA X O Q (T.consTL laws mat A act readers) ρ (.table l s₀ t) y off E ps
                ℓ →
              ProbeAdmitsL code hr hrL ws wp OA X O Q (T.consTL laws mat A act readers) ρ (.table l s₀ t) y off E ps
                ℓ' → ℓ = ℓ') →
          (∀ c : CExpr R₀.signature, (isLeafC leafL c && leafOK ws c) = true → ∀ (ρ : H) (y : List (Fin d))
            (off : ℕ)
            {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
            ∀ ℓ ℓ' : Expr.Labels R.Perms readers E.2.2,
              ProbeAdmitsL code hr hrL ws wp OA X O Q (T.consTL laws mat A act readers) ρ c y off E ps ℓ →
              ProbeAdmitsL code hr hrL ws wp OA X O Q (T.consTL laws mat A act readers) ρ c y off E ps ℓ' →
                ℓ = ℓ') →
          ProbeHypsL code hr hrL outP ws wp OA T.σ AL P (isLocalC closeL localL) (isStripC stripL)
            (fun c => isLeafC leafL c && leafOK ws c)
            (localHL code hr hrL ws wp OA X O Q (T.consTL laws mat A act readers) P wt T.σ (fun w l => T.word w l)
              (T.lmatTL laws mat A readers hreaders ML))
            (stripSHL code act inProgram outP ws X AL P T.σ far dualL nextPort stripOf
              (gateHL T mat A readers hreaders ML P far dualL nextPort gate gl K wt)
              (idProbeHL T mat A readers hreaders ML P wt) (idLHL T mat A readers hreaders ML P K wt))
            (leafHL code hr hrL ws wp OA X O Q (T.consTL laws mat A act readers) P wt AL
              (T.prowTL laws mat A readers hreaders ML)) X O Q K (T.consTL laws mat A act readers)
            (T.outSelL readers hreaders couponOutL) (fun w l => T.word w l)
            (fun tw l => T.selWord readers hreaders tw l) (T.prowTL laws mat A readers hreaders ML)
            (T.lmatTL laws mat A readers hreaders ML) := by
  obtain ⟨nb, brep, bword, bleft, bcol, hbrep, hbsupp, hbk⟩ := hbank
  obtain ⟨nb', brep', bword', bleft', bcol', hbrep', hbsupp', hbk'⟩ := hbankT
  have hbrepA : ∀ r, Fin.append brep brep' r ≠ 0 := fun r =>
    Fin.addCases (fun r => by rw [Fin.append_left]; exact hbrep r) (fun r => by rw [Fin.append_right]; exact hbrep' r) r
  have hbsuppA : ∀ r (p : Σ u : List (Fin R.letters), M.BasisIdx u) (o q : M.UnitIdx),
      Fin.append brep brep' r p o q ≠ 0 →
      p.1 = Fin.append bword bword' r ∧ o.1 = Fin.append bleft bleft' r ∧ q.1 = Fin.append bcol bcol' r := by
    intro r
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · simp only [Fin.append_left]
      exact hbsupp r
    · simp only [Fin.append_right]
      exact hbsupp' r
  have hbL : ∀ {x : M.PRow}, InLinesP brep x → InLinesP (Fin.append brep brep') x := by
    rintro x (h | ⟨s, r, hs, e⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, Fin.castAdd nb' r, hs, by rw [Fin.append_left]; exact e⟩
  have hbR : ∀ {x : M.PRow}, InLinesP brep' x → InLinesP (Fin.append brep brep') x := by
    rintro x (h | ⟨s, r, hs, e⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, Fin.natAdd nb r, hs, by rw [Fin.append_right]; exact e⟩
  obtain ⟨F, hF, hF0, hcore⟩ := exists_islandTablesL_factorsRowsG T ML rowL n rep hrep inBlock outCol hin hout'
    (nb + nb') (Fin.append brep brep') hbrepA (Fin.append bword bword') (Fin.append bleft bleft')
    (Fin.append bcol bcol') hbsuppA Ex Fx far dualL nextPort gate gl K Gx rows hrows
  refine ⟨F, hF, hF0, fun val hled => ?_⟩
  obtain ⟨Tb, P, Rd, hcs, hcc, hrs, hTb, hPb, hRd, hred, hc_l, hcG, hcId, hcF, hcI, hcGx, hcIT⟩ := hcore val hled
  refine ⟨Tb, P, Rd, hcs, hcc, hrs, hTb, hRd, hred, hcGx, hcIT,
    fun e ℓ hu hc h sv ev hl c => hPb _ (hbR (hbk' e ℓ hu hc h sv ev hl c)), ?_⟩
  intro wt d code hr hrL inProgram outP ws wp OA AL O Q couponOutL couponLetters hinP houtP htopL hwb huniqL huniqF
  refine probeHypsL_islands_of_represents ML hA hT hR code hr hrL inProgram outP ws wp OA AL P X O Q closeL localL stripL
    (fun c => isLeafC leafL c && leafOK ws c) K wt couponOutL couponLetters far dualL nextPort gate gl stripOf portOK
    hport hinP houtP htopL hwb hout hX hportX hgate hgl htop huniqL ?_ ?_ huniqF hcG hcId hcI ?_
  · intro l us vs e hl he ρ ℓ h s
    obtain ⟨i, hi⟩ := hLs l us vs e hl he
    exact hc_l _ ⟨i, hi⟩ ρ ℓ h s
  · intro c hc htie E ps hE ρ ℓ h s svw ev col
    obtain ⟨i, hi⟩ := hFs ws c (Bool.and_eq_true _ _ ▸ hc).1 (Bool.and_eq_true _ _ ▸ hc).2 htie hE
    exact hcF _ ⟨i, hi⟩ ρ ℓ h s _ _ col
  · intro ρ u v e ℓ hu h s sv ev hl c
    exact hPb _ (hbL (hbk ρ e ℓ hu h s sv ev hl c))

end TablesLG

end SymPlGH.Evaluation.Odd.Record
