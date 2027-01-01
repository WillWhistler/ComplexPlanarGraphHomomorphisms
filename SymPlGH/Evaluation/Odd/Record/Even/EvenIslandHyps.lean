module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeBank

/-!
# The hypotheses of the probe evaluator at every instance

Lemma 14.37.

* `probeHyps_islands`: at one instance, the hypotheses `ProbeHyps` of the probe evaluator hold for the handles of the
  tables (`localH`, the strip handle on `gateH` and `idProbeH`, `leafH`), at the tests of the four label classes of the
  island coupons, when the strip coupons expand to the read gates of their words, the oracle values at the strip
  coupons have the far and dual letters, and the tables contain the local matrices, the leaf and identity rows and a
  bank of the probe rows at the input words of length at most `K + 2`. Over the decorated selected words,
  `ProbeHyps.toDeco` carries them to the decorated strip handle.
* `exists_islandTables_probeHyps_factors`: a finite set of nonzero numbers such that on every ledger whose values
  contain it the tables below exist with the same properties; with one probe representative of every line (Lemma 14.37
) in `exists_islandTables_probeHyps_factorsR`, the leaf and identity rows then represented by entries carrying
  the ledgers of the reduction factors (`probeHyps_islands_of_represents`).
* `exists_islandTables_probeHyps`: the tables are fixed once (Lemma 14.37: they are fixed with the datum,
and none is computed from the instance). From
  a bank of the probe rows at the input words of length at most `K + 2` (`ProbeRowBank`), the finite lists of the
  expansions of the closure and local coupons and of the leaf coupons, and the natural gates of the subdivisions, there
  are one ledger and the tables of the row evaluator, of the probe constructor and of the read-off, such that at every
  instance whose word coordinates of the table nodes are the slots of their readers and whose strip words are read as
  in P2(a), the hypotheses `ProbeHyps` hold, the handles being the entries of least weight for any weight of the
  ledgers. The ledger values contain the given constants, the proportionality coefficients of the rows of the
  occurrences against the representatives of the row evaluator
  ("Occurrence factors in the group S_D"), and the conjugates of
  both, as the list of the group S_D is stable under conjugation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr portWordAt castTarget)
open scoped BigOperators Kronecker
open SymPlGH.UnitEquation

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b}

/-- **The hypotheses of the probe evaluator at one instance** (Lemma 14.37): for the handles of the tables, at
the tests of the four label classes, from the forced lists, the letters of the output selected words of the coupons,
the
bounds of the word coordinates, the word coordinates of the table nodes equal to the slots of their readers, the bound
`K` of the outputs of the closure and local coupons, the strip coupons (the read gates of their words, the
empty word included, with natural gates carrying no reader) at input ports of a class `portOK` of their words (the port
before the letters of the word pass it), the crossing of each letter keeping the class of the rest of the word at the
length of the port, and the far and dual letters of the oracle values at them,
the tables containing the local matrices of the closure, local and gate coupons and of the identities of the ports of
length at most `K`, representing the probe rows of the leaves (leaf coupons and enlarged decoder leaves, whose admitted
labellings are unique) and of the identities of one selected letter by entries (Lemma 14.37: zero or a ledger value
times a representative), and containing the probe rows at the input words of length at most `K + 2`. -/
theorem probeHyps_islands_of_represents {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (ML : MultLines M hsize) {d : ℕ}
    (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (ws : SymPlGH.Record.Direct.WordProgram)
    (wp : CExpr R.signature → List ℕ) (A : SelAlg R) (P : ProbeTables M hsize Λ val)
    (X : CompressedExpansion R.signature) (O : ℕ → A.Sel) (Q : CExpr R.signature → A.Sel → Prop)
    (closeL localL stripL leafL : ℕ → Bool) (K : ℕ) (wt : Λ → ℕ)
    (far dualL : Fin R.letters → Fin R.letters)
    (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
    (gate : ∀ (a : Fin R.letters) (Q' : List (Fin R.letters)),
      Expr R.signature Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
    (GT : ∀ (a : Fin R.letters) (Q' : List (Fin R.letters)), R.OMap Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
    (gl : ∀ a Q', Expr.Labels R.Perms R.readerCount (gate a Q'))
    (stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R.letters)))
    (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
    (forced : X.ForcedLists R laws)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hwb : ∀ c : CExpr R.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    (hout : ∀ l us vs e, (closeL l || localL l) = true → X.table l us vs = some e → vs.length ≤ K)
    (portOK : List (Fin R.letters) → List (Fin R.letters) → Prop)
    (hport : ∀ a W Q', portOK (a :: W) Q' → portOK W (nextPort a Q') ∧ (nextPort a Q').length = Q'.length)
    (hX : ∀ l us vs e, stripL l = true → X.table l us vs = some e → ∃ W, stripOf l us vs = some W ∧
      ∃ hv : W.map far ++ (innerPort nextPort W (us.map X.letterOf) ++ (W.map dualL).reverse) = vs.map X.letterOf,
        e = castTarget hv (readFold far dualL nextPort gate W (us.map X.letterOf)))
    (hportX : ∀ l us vs e W, stripL l = true → X.table l us vs = some e → stripOf l us vs = some W →
      portOK W (us.map X.letterOf))
    (hQl : ∀ l s t W σ, stripL l = true → stripOf l (portWordAt ws s) (portWordAt ws t) = some W →
      Q (.table l s t) σ → (A.den σ).letters = W.map far ++ (W.map dualL).reverse)
    (hgR : ∀ a Q', readSlots (gate a Q') = [])
    (hgate : ∀ a Q' (ℓ : Expr.Labels R.Perms R.readerCount (gate a Q')), R.ConsistentNode laws (gate a Q') ℓ →
      R.termOf laws (gate a Q') ℓ = GT a Q')
    (hgl : ∀ a Q', R.ConsistentNode laws (gate a Q') (gl a Q'))
    (htop : ∀ a Q' (ℓg : Expr.Labels R.Perms R.readerCount (gate a Q')), R.ConsistentNode laws (gate a Q') ℓg →
      R.topLabel (gate a Q') ℓg = 1)
    (hfar : ∀ a, M.isLine (far a)) (hdual : ∀ a, M.isLine (dualL a))
    (hcovL : ∀ l us vs e, (closeL l || localL l) = true → X.table l us vs = some e →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms),
        ∃ a, P.lrep a = ML.lmat e ℓ h ∧ P.lout a = vs.map X.letterOf)
    (hcovF : ∀ c : CExpr R.signature, isLeafC leafL c = true → LeafTie ws c →
      ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (h : R.Perms)
        (svw : SelWord R) (ev : svw.letters = E.2.1) (col : Fin M.blocks),
        ∃ x : P.Entry, P.Represents x (ML.prow E.2.2 ℓ h svw ev col))
    (huniqF : ∀ c : CExpr R.signature, isLeafC leafL c = true → ∀ (y : List (Fin d)) (off : ℕ)
      {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ ℓ ℓ' : Expr.Labels R.Perms R.readerCount E.2.2, ProbeAdmits laws code hr ws wp A X O Q c y off E ps ℓ →
        ProbeAdmits laws code hr ws wp A X O Q c y off E ps ℓ' → ℓ = ℓ')
    (hcovG : ∀ a (Q' : List (Fin R.letters)), Q'.length ≤ K → ∀ h, ∃ a', P.lrep a' = ML.lmat (gate a Q') (gl a Q') h ∧
      P.lout a' = [far a] ++ (nextPort a Q' ++ [dualL a]))
    (hcovId : ∀ Q' : List (Fin R.letters), Q'.length ≤ K → ∀ h,
      ∃ a, P.lrep a = ML.lmat (Expr.id Q') 1 h ∧ P.lout a = Q')
    (hcovI : ∀ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
      ∃ x : P.Entry, P.Represents x (ML.prow (Expr.id [s.1]) 1 t [s] rfl c))
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
      u.length ≤ K + 2 → R.ConsistentNode laws e ℓ → ∀ (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v),
      (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks, InLinesP P.rep (ML.prow e ℓ h sv ev c)) :
    ProbeHyps ML code hr ws wp A P (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL)
      (localH ML code hr ws wp A P X O Q wt)
      (stripSH code ws X A P O nextPort stripOf (gateH ML P far dualL nextPort gate K wt) (idProbeH ML P wt)
        (idLH ML P K wt))
      (leafH ML code hr ws wp A P X O Q wt) X O Q K couponOut where
  forced := forced
  couponLetters := couponLetters
  wordBound := hwb
  localOut := localOut_of_table closeL localL K hout
  localRep := localH_rep closeL localL forced hwp hcovL
  leafRep := leafH_rep_of_represents leafL _ _ hcovF huniqF
  stripRep := stripSH_rep ML K portOK hport far dualL gate GT gl closeL localL stripL forced couponLetters hwb hwp hX
    hportX hQl hgR hgate hgl htop (gateH_rep GT gl hgate hgl K hcovG) (idLH_rep K hcovId)
    (idProbeH_rep_of_represents hcovI) hfar hdual
    (fun W Q' {_} eC ℓC hOK hQ _ => stripBank_of_bank ML P far dualL nextPort gate K portOK
      (fun a W' Q hQ' hQK => ⟨(hport a W' Q hQ').1, by rw [(hport a W' Q hQ').2]; exact hQK⟩) hbank W Q' eC ℓC hOK
      hQ)
    (fun _ {_} eC ℓC hQ hc h sv ev hl c => hbank eC ℓC (by omega) hc h sv ev hl c)
  bank := probeBank_of_bank ML P _ _ _ (Nat.le_add_right K 2) hbank

/-- **The factors of the tables of the island evaluation, with the hypotheses of the probe evaluator at every
instance, paying the coefficients of a finite set of rows** (Lemma 14.37): as
`exists_islandTables_probeHyps_factorsG`, the ledger paying moreover the proportionality coefficients of the rows of a
finite set `rows` against the representatives of the row evaluator. -/
theorem exists_islandTables_probeHyps_factorsRows (ML : MultLines M hsize)
    {nT : ℕ} {S : CouponSignature nT} {H : Type} [Finite H] {readers : Fin nT → ℕ}
    (rowL : H → ∀ {u v : List (Fin nT)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
      ∀ tu tv : List (Σ a : Fin nT, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
        Fin M.blocks → M.FullRow)
    (n : ℕ) (rep : Fin n → M.FullRow) (hrep : ∀ r, rep r ≠ 0)
    (inBlock outCol : Fin n → Fin M.blocks) (hin : ∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r)
    (hout' : ∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r)
    (X : CompressedExpansion R.signature) (closeL localL stripL leafL : ℕ → Bool) (K : ℕ)
    (hbank : ProbeRowBank ML (K + 2))
    {mL mF : ℕ} (Ex : Fin mL → Σ u v, OExpr R.signature u v) (Fx : Fin mF → Σ u v, OExpr R.signature u v)
    (hLs : ∀ l us vs e, (closeL l || localL l) = true → X.table l us vs = some e → ∃ i, Ex i = ⟨_, _, e⟩)
    (hFs : ∀ (ws : SymPlGH.Record.Direct.WordProgram) (c : CExpr R.signature), isLeafC leafL c = true →
      LeafTie ws c → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
        ∃ i, Fx i = E)
    (far dualL : Fin R.letters → Fin R.letters)
    (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
    (gate : ∀ (a : Fin R.letters) (Q' : List (Fin R.letters)),
      Expr R.signature Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
    (GT : ∀ (a : Fin R.letters) (Q' : List (Fin R.letters)), R.OMap Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
    (gl : ∀ a Q', Expr.Labels R.Perms R.readerCount (gate a Q'))
    (stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R.letters)))
    (forced : X.ForcedLists R laws)
    (hout : ∀ l us vs e, (closeL l || localL l) = true → X.table l us vs = some e → vs.length ≤ K)
    (portOK : List (Fin R.letters) → List (Fin R.letters) → Prop)
    (hport : ∀ a W Q', portOK (a :: W) Q' → portOK W (nextPort a Q') ∧ (nextPort a Q').length = Q'.length)
    (hX : ∀ l us vs e, stripL l = true → X.table l us vs = some e → ∃ W, stripOf l us vs = some W ∧
      ∃ hv : W.map far ++ (innerPort nextPort W (us.map X.letterOf) ++ (W.map dualL).reverse) = vs.map X.letterOf,
        e = castTarget hv (readFold far dualL nextPort gate W (us.map X.letterOf)))
    (hportX : ∀ l us vs e W, stripL l = true → X.table l us vs = some e → stripOf l us vs = some W →
      portOK W (us.map X.letterOf))
    (hgR : ∀ a Q', readSlots (gate a Q') = [])
    (hgate : ∀ a Q' (ℓ : Expr.Labels R.Perms R.readerCount (gate a Q')), R.ConsistentNode laws (gate a Q') ℓ →
      R.termOf laws (gate a Q') ℓ = GT a Q')
    (hgl : ∀ a Q', R.ConsistentNode laws (gate a Q') (gl a Q'))
    (htop : ∀ a Q' (ℓg : Expr.Labels R.Perms R.readerCount (gate a Q')), R.ConsistentNode laws (gate a Q') ℓg →
      R.topLabel (gate a Q') ℓg = 1)
    (hfar : ∀ a, M.isLine (far a)) (hdual : ∀ a, M.isLine (dualL a)) (rows : Set M.FullRow) (hrows : rows.Finite) :
    ∃ F : Set L.K, F.Finite ∧ (0 : L.K) ∉ F ∧ ∀ {Λ : Type} [CommGroup Λ] (val : Λ →* L.Kˣ),
      (∀ s ∈ F, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = s) →
      ∃ (T : EvenTables M hsize Λ val) (P : ProbeTables M hsize Λ val) (_ : ReadTables P T),
        (∀ c ∈ couponScales rowL T.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
        (∀ c ∈ couponScales rowL T.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = R.conj c) ∧
        (∀ c ∈ rowScales rows T.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
        (∀ x, InLines rep x → InLines T.rep x) ∧
        (∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks) (r : Fin P.n),
          InLines T.rep (M.readRow hsize [x] rfl c (P.rep r))) ∧ ReducedLinesP P.rep ∧
        (∀ E, (∃ i, Ex i = E) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (h : R.Perms),
          ∃ a, P.lrep a = ML.lmat E.2.2 ℓ h ∧ P.lout a = E.2.1) ∧
        ∀ (wt : Λ → ℕ) {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
          (ws : SymPlGH.Record.Direct.WordProgram)
          (wp : CExpr R.signature → List ℕ) (A : SelAlg R) (O : ℕ → A.Sel) (Q : CExpr R.signature → A.Sel → Prop)
          (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R),
          (∀ k g (su : SelWord R), su.letters = R.signature.input k →
            (couponOut k g su).letters = R.signature.output k) →
          (∀ c : CExpr R.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
            CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2) →
          (∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e) →
          (∀ l s t W σ, stripL l = true → stripOf l (portWordAt ws s) (portWordAt ws t) = some W →
            Q (.table l s t) σ → (A.den σ).letters = W.map far ++ (W.map dualL).reverse) →
          (∀ c : CExpr R.signature, isLeafC leafL c = true → ∀ (y : List (Fin d)) (off : ℕ)
            {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
            ∀ ℓ ℓ' : Expr.Labels R.Perms R.readerCount E.2.2, ProbeAdmits laws code hr ws wp A X O Q c y off E ps ℓ →
              ProbeAdmits laws code hr ws wp A X O Q c y off E ps ℓ' → ℓ = ℓ') →
          ProbeHyps ML code hr ws wp A P (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL)
            (localH ML code hr ws wp A P X O Q wt)
            (stripSH code ws X A P O nextPort stripOf (gateH ML P far dualL nextPort gate K wt) (idProbeH ML P wt)
              (idLH ML P K wt))
            (leafH ML code hr ws wp A P X O Q wt) X O Q K couponOut := by
  obtain ⟨nb, brep, bword, bleft, bcol, hbrep, hbsupp, hbk⟩ := hbank
  obtain ⟨F, hF, hF0, hcore⟩ := exists_islandTables_factorsRows ML rowL n rep hrep inBlock outCol hin hout' nb brep
    hbrep bword bleft bcol hbsupp Ex Fx far dualL nextPort gate gl K rows hrows
  refine ⟨F, hF, hF0, fun val hled => ?_⟩
  obtain ⟨T, P, Rd, hcs, hcc, hrs, hT, hPb, hR, hc_l, hcG, hcId, hcF, hcI, hred⟩ := hcore val hled
  refine ⟨T, P, Rd, hcs, hcc, hrs, hT, hR, hred, hc_l, ?_⟩
  intro wt d code hr ws wp A O Q couponOut couponLetters hwb hwp hQl huniqF
  refine probeHyps_islands_of_represents ML code hr ws wp A P X O Q closeL localL stripL leafL K wt far dualL nextPort
    gate GT gl stripOf couponOut forced couponLetters hwb hwp hout portOK hport hX hportX hQl hgR hgate hgl htop hfar
    hdual ?_ ?_ huniqF hcG hcId hcI ?_
  · intro l us vs e hl he ℓ h
    obtain ⟨i, hi⟩ := hLs l us vs e hl he
    exact hc_l _ ⟨i, hi⟩ ℓ h
  · intro c hc ht E ps hE ℓ h svw ev col
    obtain ⟨i, hi⟩ := hFs ws c hc ht hE
    exact hcF _ ⟨i, hi⟩ ℓ h svw ev col
  · intro u v e ℓ hu hc h sv ev hl c
    exact hPb _ (hbk e ℓ hu hc h sv ev hl c)

end SymPlGH.Evaluation.Odd.Record
