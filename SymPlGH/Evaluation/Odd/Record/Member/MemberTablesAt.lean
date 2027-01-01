module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberProgramAt
public import SymPlGH.Evaluation.Odd.Record.Member.MemberOutAt
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRouteAt
public import SymPlGH.Evaluation.Odd.Record.ElemCombR
public import SymPlGH.Evaluation.Odd.Record.Member.MemberTables
public import SymPlGH.Evaluation.Odd.Record.Member.MemberTablesCoreAt
public import SymPlGH.Evaluation.Odd.Record.CheckEntriesNatAt
public import SymPlGH.Evaluation.Odd.Record.CombFoldProgramAt

/-!
# The entries of the members of the canonical family computed by the program, at a member

Lemma 15.24 (the routing on the neutral words, the change of
coordinates to the record of the target word, the readout at its root).

At a member `C` of a family over an abstract action:

* the placement data of a member computed from the tables of the generators are those of its routing
  (`PhaseComp.placeData_specAt`); the words along the routing, as lists of pairs (piece, class code), are the letters
  and classes after each prefix of the exchanges (`PhaseComp.getD_routeWords_memberAt`), ending at the target word
  (`PhaseComp.swapsWord_pairs_memberAt`); the copies read from the tables are the copies of the exponent list
  (`PhaseComp.seq_copyTabAt`);
* the corners of the prefixes of a word of read pieces (`PhaseComp.prefCornerAt`); the readers of a prefix are kept
  when those of the word are (`PhaseComp.readerGuard_pfx`);
* the value of the root of the physical comb and of the neutral comb of a word from its pairs, when the combs have
  their laws and the folds their caps (`PhaseWire.rootPF_eq_combValAt`, `PhaseWire.rootNF_eq_eval`);
* the entry of a member computed by `MemberProgAt.memberF`: the tables of a corner family of the target word at the
  cut member `D m D` and the identity, and its vector tables, when the class counts agree
  (`PhaseWire.member_valid_outAt`), and at the zero member otherwise (`PhaseWire.member_zero_outAt`); together,
  `PhaseWire.memberF_specAt`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinProg CheckProgram CombProg
open CombExt (pfx clsPfx clsPfx_refines length_pfx)
open VerificationData (classCount)
open VerShared (opCoords classAverageOp)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## The placement data and the words along the routing -/

section Place

variable {P : PhaseRecipe R laws} (Rz : C.Realization P) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
  {letterOf : Cl → Fin V.pieces} (gens : List (C.ColouredGen Cl letterOf)) (code : Cl → ℕ)
  (hcode : Function.Injective code)

include hcode in
/-- **The placement data of a member** (Section 15): the class counts agree exactly when the
canonical placement exists, and then the exchanges are those of the routing of the member and the words are the
words of pairs (piece, class code) of the exponent word along them. -/
theorem placeData_specAt (U : List (Fin V.pieces)) (cls : Fin U.length → Cl) (hcls : ∀ i, letterOf (cls i) = U.get i)
    (nb : (Fin gens.length → ℕ) × (Cl → Bool)) :
    ((checkTablesOf Rz gens code).placeData (swCodes code nb.2) (List.ofFn nb.1)
        ((List.ofFn cls).map code)).1 = (canonicalPlacement C U cls gens nb).isSome ∧
      ∀ m, canonicalPlacement C U cls gens nb = some m →
        ((checkTablesOf Rz gens code).placeData (swCodes code nb.2) (List.ofFn nb.1)
            ((List.ofFn cls).map code)).2.1 = memberJsAt gens cls nb ∧
        ((checkTablesOf Rz gens code).placeData (swCodes code nb.2) (List.ofFn nb.1)
            ((List.ofFn cls).map code)).2.2 =
          CombExt.routeWords (((expWord gens (List.ofFn nb.1)).zip (expColours gens (List.ofFn nb.1))).map
              fun p => (p.1.val, code p.2)) (memberJsAt gens cls nb) := by
  have hiff := checkTablesOf_countsOk Rz gens code hcode cls (List.ofFn nb.1)
  have hsome : ∀ m, canonicalPlacement C U cls gens nb = some m →
      ∀ c, (expColours gens (List.ofFn nb.1)).count c = classCount cls c := by
    intro m hm
    obtain ⟨n, b⟩ := nb
    unfold canonicalPlacement at hm
    simp only at hm
    split_ifs at hm with hc
    exact hc
  refine ⟨?_, fun m hm => ?_⟩
  · show (checkTablesOf Rz gens code).countsOk ((List.ofFn cls).map code) (List.ofFn nb.1) = _
    rw [Bool.eq_iff_iff, hiff, Option.isSome_iff_exists]
    constructor
    · intro hc
      exact Option.isSome_iff_exists.mp (canonicalPlacement_isSome gens U cls hcls nb hc)
    · rintro ⟨m, hm⟩
      exact hsome m hm
  · have hc := hsome m hm
    have hord := checkTablesOf_ordNat Rz gens code hcode cls nb hc
    have hlt : ∀ x ∈ canonicalOrd gens cls nb, x < (canonicalOrd gens cls nb).length := fun x hx => by
      have h1 := canonicalOrd_ltAt gens U cls nb hc x hx
      rw [length_expColours_of_countsAt gens U cls nb hc, ← length_canonicalOrdAt gens U cls nb] at h1
      exact h1
    have hjs : CombExt.routeJsB ((checkTablesOf Rz gens code).ordNat (swCodes code nb.2) ((List.ofFn cls).map code)
        (List.ofFn nb.1)) = memberJsAt gens cls nb := by
      rw [hord, CombExt.routeJsB_eq _ hlt]
      rfl
    refine ⟨hjs, ?_⟩
    show CombExt.routeWords (((checkTablesOf Rz gens code).wordW (List.ofFn nb.1)).zip
      ((checkTablesOf Rz gens code).colW (List.ofFn nb.1))) (CombExt.routeJsB _) = _
    rw [hjs, checkTablesOf_wordW, checkTablesOf_colW, List.zip_map]
    rfl

omit [DecidableEq Cl] in
/-- **The copies read from the tables of the generators are the copies of the exponent list.** -/
theorem seq_copyTabAt (β : C.ColouredGen Cl letterOf → List L.K) (ks : List ℕ) :
    ((checkTablesOf Rz gens code).seq ks).map
        (fun i => (gens.map fun g => (g.word.map Fin.val, β g)).getD i ([], [])) = memberCopiesAt gens β ks := by
  rw [checkTablesOf_seq, List.map_map, memberCopiesAt]
  have hg : gens = (List.finRange gens.length).map gens.get := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  conv_rhs => rw [hg, copyList, repSeq_map, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  rfl

end Place

section Counts

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
  (gens : List (C.ColouredGen Cl letterOf)) (U : List (Fin V.pieces)) (cls : Fin U.length → Cl)
  (nb : (Fin gens.length → ℕ) × (Cl → Bool))
  (hc : ∀ c, (expColours gens (List.ofFn nb.1)).count c = classCount cls c) (code : Cl → ℕ)

include hc

/-- **The words along the routing of a member as lists of pairs** (piece, class code): after `t` exchanges, the
letters and classes of the word after `t` exchanges. -/
theorem getD_routeWords_memberAt (c₀ : Cl) {t : ℕ} (ht : t ≤ (memberJsAt gens cls nb).length) :
    (CombExt.routeWords (((expWord gens (List.ofFn nb.1)).zip (expColours gens (List.ofFn nb.1))).map
        fun p => (p.1.val, code p.2)) (memberJsAt gens cls nb)).getD t [] =
      (List.range U.length).map fun i =>
        ((memberAAt gens cls nb c₀ t i).val, code (memberClAt gens cls nb c₀ t i)) := by
  have hlen : (expWord gens (List.ofFn nb.1)).length = (expColours gens (List.ofFn nb.1)).length := by
    rw [← map_expColoursAt gens (List.ofFn nb.1), List.length_map]
  have hlenU : (expWord gens (List.ofFn nb.1)).length = U.length := by
    rw [hlen]
    exact length_expColours_of_countsAt gens U cls nb hc
  rw [CombExt.getD_routeWords _ _ ht, ← CombExt.map_swapsWord, CombExt.swapsWord_zip _ _ hlen,
    CombExt.map_zip_eq_range _ _ (by rw [CombExt.length_swapsWord, CombExt.length_swapsWord, hlen]) (letterOf c₀) c₀
      (fun a c => (a.val, code c)), CombExt.length_swapsWord, hlenU]
  rfl

/-- **The routing ends at the pairs of the target word and its class map.** -/
theorem swapsWord_pairs_memberAt (hcls : ∀ i, letterOf (cls i) = U.get i) (c₀ : Cl) :
    CombExt.swapsWord (((expWord gens (List.ofFn nb.1)).zip (expColours gens (List.ofFn nb.1))).map
        fun p => (p.1.val, code p.2)) (memberJsAt gens cls nb) = (U.map Fin.val).zip ((List.ofFn cls).map code) := by
  have hlen : (expWord gens (List.ofFn nb.1)).length = (expColours gens (List.ofFn nb.1)).length := by
    rw [← map_expColoursAt gens (List.ofFn nb.1), List.length_map]
  rw [← CombExt.map_swapsWord, CombExt.swapsWord_zip _ _ hlen, swapsWord_memberJs_wordAt gens U cls nb hc hcls c₀,
    swapsWord_memberJs_coloursAt gens U cls nb hc c₀, List.zip_map]
  rfl

end Counts

/-! ## The corners of the prefixes and the readers of the prefixes -/

section Corners

variable (C) {Cl : Type} [Fintype Cl] [DecidableEq Cl]

open Classical in
/-- **The corners of the prefixes of a word of read pieces** whose classes determine its letters, at the member. -/
def prefCornerAt (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (hcl : ∀ i j, cl i = cl j → a i = a j)
    (hlive : ∀ p, C.Live p) (k : ℕ) : C.NMor [] (pfx a k) :=
  Classical.choose (cornerFacts' (C := C) (pfx a k) Cl (clsPfx cl a k) (clsPfx_refines cl a hcl k)
    (fun p _ => hlive p))

/-- The coordinates of the prefix corner at level `k` are those of the class average on the prefix
of length `k`. -/
theorem prefCornerAt_ω (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (hcl : ∀ i j, cl i = cl j → a i = a j)
    (hlive : ∀ p, C.Live p) (k : ℕ) :
    (prefCornerAt C a cl hcl hlive k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k)) :=
  (Classical.choose_spec (cornerFacts' (C := C) (pfx a k) Cl (clsPfx cl a k) (clsPfx_refines cl a hcl k)
    (fun p _ => hlive p))).1

end Corners

/-- **The readers of a word are cut to zero when those of a first part are.** -/
theorem readerGuard_append {z : R.Reg → L.K} (hz : R.IsCentral z) (U W : List (Fin V.pieces))
    (h : ocut R z (readerWord laws V.reader U) = 0) : ocut R z (readerWord laws V.reader (U ++ W)) = 0 := by
  have e : (U ++ W).map V.base = U.map V.base ++ W.map V.base := List.map_append
  have hH : readerWord laws V.reader (U ++ W) =
      ocast R e.symm e.symm (otensor laws (readerWord laws V.reader U) (readerWord laws V.reader W)) :=
    eq_of_heq ((readerWord_append V.reader U W).trans (heq_ocast _ _ _).symm)
  rw [hH, ocut_ocast, ← otensor_ocut_left laws hz, h, otensor_zero_left, ocast_zero]

/-- If the cut of the reader word of a prefix by a central element vanishes, it vanishes for every
longer prefix. -/
theorem readerGuard_pfx_add {z : R.Reg → L.K} (hz : R.IsCentral z) (a : ℕ → Fin V.pieces) (j : ℕ)
    (h0 : ocut R z (readerWord laws V.reader (pfx a j)) = 0) :
    ∀ r, ocut R z (readerWord laws V.reader (pfx a (j + r))) = 0
  | 0 => h0
  | r + 1 => readerGuard_append hz (pfx a (j + r)) [a (j + r)] (readerGuard_pfx_add hz a j h0 r)

/-- **A member keeps the readers of every prefix of a word whose readers it keeps.** -/
theorem readerGuard_pfx {z : R.Reg → L.K} (hz : R.IsCentral z) (a : ℕ → Fin V.pieces) {n : ℕ}
    (h : ocut R z (readerWord laws V.reader (pfx a n)) ≠ 0) {j : ℕ} (hj : j ≤ n) :
    ocut R z (readerWord laws V.reader (pfx a j)) ≠ 0 := by
  intro h0
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact h (readerGuard_pfx_add hz a j h0 r)

end PhaseComp

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **The second product with the zero element is zero.** -/
theorem sMul_zero_rightAt (K : List (Fin V.pieces)) (x : A.St K) : C.sMul K x 0 = 0 := by
  have h := C.sMul_smul_right K 0 x 0
  rw [zero_smul, zero_smul] at h
  exact h

/-- **The zero member cut by a corner is zero.** -/
theorem cornerCut_zeroAt {U : List (Fin V.pieces)} (D z : C.NMor [] U) (hz : z.1 = 0) :
    (C.cornerCut D z).1 = 0 := by
  rw [cornerCut_val, hz, sMul_zero_rightAt, sMul_zero_left]

/-- The zero states on equal words are heterogeneously equal. -/
theorem heq_zero_of_eqAt {w w' : List (Fin V.pieces)} (h : w = w') :
    HEq (0 : R.OMap (A.nw []) (A.nw w)) (0 : R.OMap (A.nw []) (A.nw w')) := by
  subst h
  rfl

/-- **The value of the root of the neutral comb of a word, from its pairs**: the root of its comb, when the comb has
the laws of the chain and the fold program computes it. -/
theorem rootNF_eq_eval {Cl : Type} [Fintype Cl] [DecidableEq Cl] {d : ℕ} {ρ : ElemRep A}
    {letCut : List (Fin V.pieces) → R.Reg → L.K} {StN : ElemStaticR C ρ (fun _ => True) Cl d}
    {xs : (b : Fin V.pieces) → ℕ → A.St [b]} {code : Cl → ℕ}
    {foldN : Program (List (ℕ × ℕ)) (List (CVal L)) (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
      (listBitEncoding (CVB L))}
    (hfoldN : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) (Dn : ∀ k, C.NMor [] (pfx a k)),
      ElemLawsR (fun _ => True) letCut StN a cl Dn xs →
        foldN.run ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))) =
          [(combTreeKR StN a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
            (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)])
    {a : ℕ → Fin V.pieces} {cl : ℕ → Cl} {k : ℕ} {Dn : ∀ k, C.NMor [] (pfx a k)}
    (Λ : ElemLawsR (fun _ => True) letCut StN a cl Dn xs) :
    MemberProgAt.rootNF foldN ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))) =
      (combTreeKR StN a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
        (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces) := by
  unfold MemberProgAt.rootNF
  rw [hfoldN a cl k Dn Λ]
  rfl

end PhaseComp

namespace PhaseWire

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A) {d : ℕ}
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (W.map V.base)) (R.Reg × WordIdx R.letterDim (W.map V.base)) L.K)
  {M : ℕ} (eι : F.ι ≃ Fin M) (i₀ : F.ι) (K : ℕ)

/-- **The value of the root of the physical comb of a word** at the member `i₀`, from its pairs and its labels. -/
def rootPF (prs : List (ℕ × ℕ)) (labs : List (List (ℕ × ℕ))) : CVal L :=
  ((PhaseFamily.combFoldPAt Wa F Xs Pi eι i₀ K).run (prs, labs)).getD 0 cdflt

variable {Wa F Xs Pi eι i₀ K} {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The value of the root of the physical comb of a word, from its pairs**: the root of its comb, when the comb has
the laws of the chain and the fold has its cap. -/
theorem rootPF_eq_combValAt (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hlive : F.LivePropagates) (hAL : ∀ i, (F.F i).ActionLaws) (code : Cl → ℕ) (hcode : Function.Injective code)
    {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (hKP : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) (labs : List (List (ℕ × ℕ))),
      labs.length ≤ 1 → ∀ Dn : ∀ k, (F.F i₀).NMor [] (pfx a k),
      ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl Dn xs →
      (PhaseFamily.combFoldPAt Wa F Xs Pi eι i₀ K).run
          (((List.range (k + 1)).map fun i => ((a i).val, code (cl i))), labs) =
        [(PhaseFamily.combTreeK (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code
          hcode) a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
            (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)])
    {a : ℕ → Fin V.pieces} {cl : ℕ → Cl} {k : ℕ} {labs : List (List (ℕ × ℕ))} (hl : labs.length ≤ 1)
    {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)}
    (Λ : ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl Dn
      xs) :
    rootPF Wa F Xs Pi eι i₀ K ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))) labs =
      combValAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode a cl := by
  unfold rootPF
  rw [hKP a cl k labs hl Dn Λ]
  rfl

/-- **The entry of a member whose class counts disagree** (Lemma 15.24: the member is zero): the readout of the
zero coordinates at the physical comb of the target word, and the vector tables of its combs with one label each, are
the tables of a corner family of the target word at the zero member and the identity, and its vector tables. -/
theorem member_zero_outAt (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hlive : F.LivePropagates) (hAL : ∀ i, (F.F i).ActionLaws) (code : Cl → ℕ) (hcode : Function.Injective code)
    (hlive₀ : ∀ p, (F.F i₀).Live p) (hd : 0 < d) {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (hKP : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) (labs : List (List (ℕ × ℕ))),
      labs.length ≤ 1 → ∀ Dn : ∀ k, (F.F i₀).NMor [] (pfx a k),
      ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl Dn xs →
      (PhaseFamily.combFoldPAt Wa F Xs Pi eι i₀ K).run
          (((List.range (k + 1)).map fun i => ((a i).val, code (cl i))), labs) =
        [(PhaseFamily.combTreeK (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code
          hcode) a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
            (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)])
    (hΛP : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) (labs : List (List (ℕ × ℕ)))
      (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)), labs.length ≤ 1 → (∀ i j, cl i = cl j → a i = a j) →
      (∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))) →
        ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl Dn
          xs)
    {letterOf : Cl → Fin V.pieces} (U : List (Fin V.pieces)) (hU0 : 0 < U.length) (cls : Fin U.length → Cl)
    (hcls : ∀ i, letterOf (cls i) = U.get i) (D : (F.F i₀).NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) (labs : List (List (ℕ × ℕ))) :
    ∃ (k : ℕ) (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K),
      IsCornerFamily laws (PhaseComp.stateMat U D) g ∧
      (((CapRead.memberReadProgram (recPres L) (Fintype.card R.Reg)).run
          (rootPF Wa F Xs Pi eι i₀ K ((U.map Fin.val).zip ((List.ofFn cls).map code)) [],
            List.replicate (CChain.lastFlags (rootPF Wa F Xs Pi eι i₀ K
              ((U.map Fin.val).zip ((List.ofFn cls).map code)) []).2.2.2).length 0)).1,
        (labs.map fun ℓ => (rootPF Wa F Xs Pi eι i₀ K
          ((U.map Fin.val).zip ((List.ofFn cls).map code)) [ℓ]).1.2.1).flatten) =
      ((semTab R g [atUnit (R.regAlgebra laws) (A.act U 0), 1], 1),
        vTab R g (labs.map (ambVec laws (U.map V.base)))) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, U.length = k + 1 := ⟨U.length - 1, by omega⟩
  set c₀ := cls ⟨0, hU0⟩
  set aU : ℕ → Fin V.pieces := fun i => U.getD i (letterOf c₀) with haU
  set clU : ℕ → Cl := fun i => (List.ofFn cls).getD i c₀ with hclU
  have hlet : ∀ i, letterOf (clU i) = aU i := fun i => by
    by_cases hi : i < U.length
    · have e1 : clU i = cls ⟨i, hi⟩ := by
        show (List.ofFn cls).getD i c₀ = cls ⟨i, hi⟩
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
      have e2 : aU i = U.get ⟨i, hi⟩ := by
        show U.getD i (letterOf c₀) = U.get ⟨i, hi⟩
        rw [List.getD_eq_getElem _ _ hi]
        rfl
      rw [e1, e2]
      exact hcls ⟨i, hi⟩
    · have e1 : clU i = c₀ := by
        show (List.ofFn cls).getD i c₀ = c₀
        exact List.getD_eq_default _ _ (by rw [List.length_ofFn]; omega)
      have e2 : aU i = letterOf c₀ := by
        show U.getD i (letterOf c₀) = letterOf c₀
        exact List.getD_eq_default _ _ (by omega)
      rw [e1, e2]
  have hcl : ∀ i j, clU i = clU j → aU i = aU j := fun i j h => by rw [← hlet, ← hlet, h]
  have hpairs : (U.map Fin.val).zip ((List.ofFn cls).map code) =
      (List.range (k + 1)).map fun i => ((aU i).val, code (clU i)) := by
    rw [List.zip_map, ← hk]
    exact CombExt.map_zip_eq_range U (List.ofFn cls) (by simp) (letterOf c₀) c₀ (fun a c => (a.val, code c))
  have hpfx : pfx aU (k + 1) = U := by
    rw [← hk]
    exact CombExt.pfx_getD U (letterOf c₀)
  have hDU := PhaseComp.prefCornerAt_ω (F.F i₀) aU clU hcl hlive₀
  have Λ : ∀ labs' : List (List (ℕ × ℕ)), labs'.length ≤ 1 →
      ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs' (k + 1) i₀ code hcode) aU clU
        (PhaseComp.prefCornerAt (F.F i₀) aU clU hcl hlive₀) xs :=
    fun labs' hl => hΛP aU clU k labs' _ hl hcl hDU
  have hv : ∀ labs' : List (List (ℕ × ℕ)), labs'.length ≤ 1 →
      rootPF Wa F Xs Pi eι i₀ K ((U.map Fin.val).zip ((List.ofFn cls).map code)) labs' =
        combValAt Wa F Xs Pi hA hF hW hC hlive hAL labs' (k + 1) i₀ code hcode aU clU := fun labs' hl => by
    rw [hpairs]
    exact rootPF_eq_combValAt hA hF hW hC hlive hAL code hcode hKP hl (Λ labs' hl)
  have hrec := (elemInv_combTreeK (Λ [] (Nat.zero_le _)) hd k).1
  have hζ : (List.replicate (CChain.lastFlags (combValAt Wa F Xs Pi hA hF hW hC hlive hAL [] (k + 1) i₀ code hcode
      aU clU).2.2.2).length (0 : L.K)).length =
      CChain.nAt (combValAt Wa F Xs Pi hA hF hW hC hlive hAL [] (k + 1) i₀ code hcode aU clU).2.2.2 (k + 1) := by
    rw [List.length_replicate, ← CChain.nAt_length_eq]
    exact congrArg _ hrec
  obtain ⟨z0, hz0⟩ : ∃ z0 : (F.F i₀).NMor [] (pfx aU (k + 1)), z0.1 = 0 := ⟨⟨0, Submodule.zero_mem _⟩, rfl⟩
  obtain ⟨labs₀, hfam, hread, hvt⟩ := member_outAt hA hF hW hC hlive hAL code hcode (Xs := Xs) (Pi := Pi)
    (fun labs' hl => Λ labs' hl) hd z0
    (List.replicate (CChain.lastFlags (combValAt Wa F Xs Pi hA hF hW hC hlive hAL [] (k + 1) i₀ code hcode
      aU clU).2.2.2).length (0 : L.K)) hζ
    (fun _ => (PhaseComp.cornerCut_zeroAt _ z0 hz0).trans (Finset.sum_eq_zero fun c _ => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> simp).symm) labs
  have hDD : HEq (PhaseComp.prefCornerAt (F.F i₀) aU clU hcl hlive₀ (k + 1)) D := by
    refine PhaseComp.corner_heq_of_cls hpfx _ cls (fun i j hij => ?_) (hDU (k + 1)) hD
    show (List.ofFn cls).getD i.val c₀ = cls j
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    exact congrArg cls (Fin.ext hij)
  have hzero : HEq ((F.F i₀).cornerCut (PhaseComp.prefCornerAt (F.F i₀) aU clU hcl hlive₀ (k + 1)) z0).1
      (0 : R.OMap (A.nw []) (A.nw U)) :=
    HEq.trans (heq_of_eq (PhaseComp.cornerCut_zeroAt _ z0 hz0)) (PhaseComp.heq_zero_of_eqAt hpfx)
  obtain ⟨g, hg, htab, hvtab⟩ := PhaseComp.transport_entry hpfx hDD hzero _ hfam labs
  refine ⟨labs₀.length, g, hg, ?_⟩
  rw [hv [] (Nat.zero_le _), hread]
  refine Prod.ext (congrArg (fun T => (T, 1)) htab) ?_
  show (labs.map fun ℓ => (rootPF Wa F Xs Pi eι i₀ K
    ((U.map Fin.val).zip ((List.ofFn cls).map code)) [ℓ]).1.2.1).flatten = _
  rw [← hvtab, ← hvt]
  congr 1
  refine List.map_congr_left fun ℓ _ => ?_
  rw [hv [ℓ] (by simp)]

open PhaseComp (expColours expWord) in
/-- **The records of the neutral combs of a list of words.** -/
def histsOf (foldN : Program (List (ℕ × ℕ)) (List (CVal L))
    (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)) (listBitEncoding (CVB L)))
    (ws : List (List (ℕ × ℕ))) (t : ℕ) : List (CChain.Entry L.K) :=
  (ws.map fun w => (MemberProgAt.rootNF foldN w).2.2.2).getD t []

open PhaseComp (expColours expWord) in
/-- **The entry of a member whose class counts agree** (Section 15): the program's coordinates of
the member, carried along its routing on the neutral words, changed to the record of the physical comb of the target
word and read there, with the vector tables of its physical combs with one label each, are the tables of a corner
family of the target word at the cut member `D m D` and the identity, and its vector tables. -/
theorem member_valid_outAt (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hlive : F.LivePropagates) (hAL : ∀ i, (F.F i).ActionLaws) (code : Cl → ℕ) (hcode : Function.Injective code)
    (hlive₀ : ∀ p, (F.F i₀).Live p) (hpass : (F.F i₀).CompPasses) (hd : 0 < d)
    {xs : (b : Fin V.pieces) → ℕ → A.St [b]} (hxs : ∀ b g, A.IsOE [b] (xs b g)) {ue : Fin V.pieces → List L.K}
    (hue : ∀ b, (ue b).length = d)
    (hunit : ∀ b, ∑ g ∈ Finset.range d, (ue b).getD g 0 • xs b g = (PhaseComp.NMor.unitWord (F.F i₀) [b]).1)
    (Etab : Fin V.pieces → Fin V.pieces → ℕ → ℕ → ℕ → ℕ → L.K)
    (hE : ∀ α γ g h, g < d → h < d →
      ocomp laws (PhaseComp.NMor.symm (F.F i₀) α γ).1 (A.sTen (xs α g) (xs γ h)) =
        ((List.range d).flatMap fun h' => (List.range d).map fun g' =>
          Etab α γ g h h' g' • A.sTen (xs γ h') (xs α g')).sum)
    {ρ : PhaseComp.ElemRep A} {letCut : List (Fin V.pieces) → R.Reg → L.K}
    {StN : PhaseComp.ElemStaticR (F.F i₀) ρ (fun _ => True) Cl d}
    {foldN : Program (List (ℕ × ℕ)) (List (CVal L)) (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
      (listBitEncoding (CVB L))}
    (hΛN : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)),
      (∀ i j, cl i = cl j → a i = a j) →
      (∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))) →
        PhaseComp.ElemLawsR (fun _ => True) letCut StN a cl Dn xs)
    (hfoldN : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)),
      PhaseComp.ElemLawsR (fun _ => True) letCut StN a cl Dn xs →
        foldN.run ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))) =
          [(PhaseComp.combTreeKR StN a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
            (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)])
    (hKP : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) (labs : List (List (ℕ × ℕ))),
      labs.length ≤ 1 → ∀ Dn : ∀ k, (F.F i₀).NMor [] (pfx a k),
      ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl Dn xs →
      (PhaseFamily.combFoldPAt Wa F Xs Pi eι i₀ K).run
          (((List.range (k + 1)).map fun i => ((a i).val, code (cl i))), labs) =
        [(PhaseFamily.combTreeK (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code
          hcode) a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
            (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)])
    (hΛP : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) (labs : List (List (ℕ × ℕ)))
      (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)), labs.length ≤ 1 → (∀ i j, cl i = cl j → a i = a j) →
      (∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))) →
        ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl Dn
          xs)
    {P : PhaseRecipe R laws} (Rz : (F.F i₀).Realization P) {letterOf : Cl → Fin V.pieces}
    (gens : List ((F.F i₀).ColouredGen Cl letterOf)) (hgens : ∀ g ∈ gens, g.word ≠ [])
    (β : (F.F i₀).ColouredGen Cl letterOf → List L.K) (hβ : ∀ g ∈ gens, (β g).length = d ^ g.word.length)
    (hexp : ∀ g ∈ gens, ∀ (b : Fin V.pieces) (w : List (Fin V.pieces)) (hw : g.word = b :: w),
      A.castW hw g.state.1 = ((CChain.idxs d (w.length + 1)).map fun h =>
        (β g).getD (CChain.codeOf d h) 0 • A.rten1 xs b w h).sum)
    (U : List (Fin V.pieces)) (hU0 : 0 < U.length) (cls : Fin U.length → Cl)
    (hcls : ∀ i, letterOf (cls i) = U.get i) (D : (F.F i₀).NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) (labs : List (List (ℕ × ℕ)))
    (nb : (Fin gens.length → ℕ) × (Cl → Bool)) (m : (F.F i₀).NMor [] U)
    (hm : PhaseComp.canonicalPlacement (F.F i₀) U cls gens nb = some m) :
    ∃ (k : ℕ) (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K),
      IsCornerFamily laws (PhaseComp.stateMat U D) g ∧
      MemberProgAt.memberF V foldN (PhaseComp.checkTablesOf Rz gens code) (swCodes code nb.2)
          (gens.map fun g => (g.word.map Fin.val, β g)) (ueTabOf ue) (etTabOf d Etab) (d := d) (List.ofFn nb.1)
          (U.map Fin.val, ((List.ofFn cls).map code,
            (rootPF Wa F Xs Pi eι i₀ K ((U.map Fin.val).zip ((List.ofFn cls).map code)) [],
              (labs.map fun ℓ => (rootPF Wa F Xs Pi eι i₀ K
                ((U.map Fin.val).zip ((List.ofFn cls).map code)) [ℓ]).1.2.1).flatten))) =
        ((semTab R g [PhaseComp.stateMat U ((F.F i₀).cornerCut D m), 1], 1),
          vTab R g (labs.map (ambVec laws (U.map V.base)))) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, U.length = k + 1 := ⟨U.length - 1, by omega⟩
  set c₀ := cls ⟨0, hU0⟩
  have hc : ∀ c, (expColours gens (List.ofFn nb.1)).count c = classCount cls c := by
    have h := hm
    obtain ⟨n, b⟩ := nb
    unfold PhaseComp.canonicalPlacement at h
    simp only at h
    split_ifs at h with hcount
    exact hcount
  obtain ⟨φ, hφ, -⟩ : ∃ φ, PhaseComp.routeMor (F.F i₀) (expWord gens (List.ofFn nb.1)) U
      (PhaseComp.canonicalOrd gens cls nb) = some φ ∧
        φ.comp (PhaseComp.expState (F.F i₀) gens (List.ofFn nb.1)) = m := by
    have h := hm
    obtain ⟨n, b⟩ := nb
    unfold PhaseComp.canonicalPlacement at h
    simp only [hc, implies_true, ↓reduceIte] at h
    exact Option.map_eq_some_iff.mp h
  have hrp := PhaseComp.routePos_eq_memberJsAt gens U cls nb hc
  have hlenC := PhaseComp.length_expColours_of_countsAt gens U cls nb hc
  have hlenW : (expWord gens (List.ofFn nb.1)).length = k + 1 := by
    rw [← PhaseComp.map_expColoursAt gens (List.ofFn nb.1), List.length_map, hlenC, hk]
  -- the words along the routing
  have hlet : ∀ t i, letterOf (PhaseComp.memberClAt gens cls nb c₀ t i) =
      PhaseComp.memberAAt gens cls nb c₀ t i := fun t i =>
    PhaseComp.letterOf_routeLettersAt gens (List.ofFn nb.1) (PhaseComp.memberJsAt gens cls nb) c₀ t i
  have hcl : ∀ t i j, PhaseComp.memberClAt gens cls nb c₀ t i = PhaseComp.memberClAt gens cls nb c₀ t j →
      PhaseComp.memberAAt gens cls nb c₀ t i = PhaseComp.memberAAt gens cls nb c₀ t j := fun t i j h => by
    rw [← hlet, ← hlet, h]
  have hDT := fun t => PhaseComp.prefCornerAt_ω (F.F i₀) (PhaseComp.memberAAt gens cls nb c₀ t)
    (PhaseComp.memberClAt gens cls nb c₀ t) (hcl t) hlive₀
  have ΛN := fun t => hΛN (PhaseComp.memberAAt gens cls nb c₀ t) (PhaseComp.memberClAt gens cls nb c₀ t)
    (PhaseComp.prefCornerAt (F.F i₀) (PhaseComp.memberAAt gens cls nb c₀ t) (PhaseComp.memberClAt gens cls nb c₀ t)
      (hcl t) hlive₀) (hcl t) (hDT t)
  have hinvN := fun t => PhaseComp.elemInvR_combTreeKR (ΛN t) hd k
  have ΛP : ∀ labs' : List (List (ℕ × ℕ)), labs'.length ≤ 1 →
      ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs' (k + 1) i₀ code hcode)
        (PhaseComp.memberAAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)
        (PhaseComp.memberClAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)
        (PhaseComp.prefCornerAt (F.F i₀) (PhaseComp.memberAAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)
          (PhaseComp.memberClAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length) (hcl _) hlive₀) xs :=
    fun labs' hl => hΛP _ _ k labs' _ hl (hcl _) (hDT _)
  have hinvP := elemInv_combTreeK (ΛP [] (Nat.zero_le _)) hd k
  -- the placement data
  obtain ⟨pd, hpd⟩ : ∃ pd, (PhaseComp.checkTablesOf Rz gens code).placeData (swCodes code nb.2) (List.ofFn nb.1)
      ((List.ofFn cls).map code) = pd := ⟨_, rfl⟩
  have hspec := PhaseComp.placeData_specAt Rz gens code hcode U cls hcls nb
  rw [hpd] at hspec
  have hok : pd.1 = true := by rw [hspec.1, hm]; rfl
  obtain ⟨hpd1, hpd2⟩ := hspec.2 m hm
  have hwt : ∀ t ≤ (PhaseComp.memberJsAt gens cls nb).length, pd.2.2.getD t [] =
      (List.range (k + 1)).map fun i => ((PhaseComp.memberAAt gens cls nb c₀ t i).val,
        code (PhaseComp.memberClAt gens cls nb c₀ t i)) := fun t ht => by
    rw [hpd2, ← hk]
    exact PhaseComp.getD_routeWords_memberAt gens U cls nb hc code c₀ ht
  have hlenpd : pd.2.2.length = (PhaseComp.memberJsAt gens cls nb).length + 1 := by
    rw [hpd2, CombExt.length_routeWords]
  -- the records of the neutral combs along the routing
  have hhist : ∀ t ≤ (PhaseComp.memberJsAt gens cls nb).length, histsOf foldN pd.2.2 t =
      ((PhaseComp.combTreeKR StN (PhaseComp.memberAAt gens cls nb c₀ t) (PhaseComp.memberClAt gens cls nb c₀ t)
        (k + 1)).eval R.conj (Fintype.card R.Reg)
          (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).2.2.2 := fun t ht => by
    unfold histsOf
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hlenpd]; omega), List.getElem_map,
      ← List.getD_eq_getElem _ [] (by rw [hlenpd]; omega), hwt t ht, PhaseComp.rootNF_eq_eval hfoldN (ΛN t)]
  -- the positions of the exchanges
  have hj : ∀ t < (PhaseComp.memberJsAt gens cls nb).length,
      (PhaseComp.memberJsAt gens cls nb).getD t 0 + 1 < k + 1 := by
    intro t ht
    have h := PhaseComp.routePos_lt _ _ _ φ hφ
    rw [hrp] at h
    rw [List.getD_eq_getElem _ _ ht, ← hlenW]
    exact h _ (List.getElem_mem ht)
  -- the end of the routing
  have hfin : U = pfx (PhaseComp.memberAAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length) (k + 1) := by
    rw [← hlenW, CombExt.pfx_routeLetters, List.take_length]
    exact (PhaseComp.swapsWord_memberJs_wordAt gens U cls nb hc hcls c₀).symm
  -- the coordinates of the exponent product
  have hcps := PhaseComp.seq_copyTabAt Rz gens code β (List.ofFn nb.1)
  have hWflat : expWord gens (List.ofFn nb.1) =
      ((PhaseComp.copyList (F.F i₀) gens (List.ofFn nb.1)).map fun g => g.word).flatten := by
    rw [PhaseComp.expWord_eq_flatMap, List.flatMap_def]
  have hz₀len : (PhaseComp.memberZ₀At d (histsOf foldN pd.2.2 0) gens β (List.ofFn nb.1)).length =
      CChain.nAt (histsOf foldN pd.2.2 0) (k + 1) := by
    obtain ⟨n', hn'⟩ : ∃ n', (PhaseComp.copyList (F.F i₀) gens (List.ofFn nb.1)).length = n' + 1 := by
      rcases Nat.eq_zero_or_pos (PhaseComp.copyList (F.F i₀) gens (List.ofFn nb.1)).length with h | h
      · exfalso
        rw [List.length_eq_zero_iff] at h
        rw [hWflat, h] at hlenW
        simp at hlenW
      · exact ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    have hmc : ∀ i (hi : i < (PhaseComp.copyList (F.F i₀) gens (List.ofFn nb.1)).length),
        (PhaseComp.memberCopiesAt gens β (List.ofFn nb.1)).getD i ([], []) =
          (((PhaseComp.copyList (F.F i₀) gens (List.ofFn nb.1))[i]'hi).word.map Fin.val,
            β ((PhaseComp.copyList (F.F i₀) gens (List.ofFn nb.1))[i]'hi)) := fun i hi => by
      rw [PhaseComp.memberCopiesAt, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
    have hne : ∀ i (hi : i < (PhaseComp.copyList (F.F i₀) gens (List.ofFn nb.1)).length),
        ((PhaseComp.copyList (F.F i₀) gens (List.ofFn nb.1))[i]'hi).word ≠ [] := fun i hi =>
      hgens _ (PhaseComp.mem_copyListAt gens _ _ (List.getElem_mem hi))
    have hlvl : CChain.lvl (fun i => ((PhaseComp.memberCopiesAt gens β (List.ofFn nb.1)).getD i ([], [])).1.length) 0
        (n' + 1) = k + 1 := by
      rw [CombExt.lvl_eq_length_flatten _ ((PhaseComp.copyList (F.F i₀) gens (List.ofFn nb.1)).map fun g => g.word)
        (n' + 1) (by rw [List.length_map, hn']) (fun j hj => by
          rw [hmc j (by omega), List.length_map, List.getD_eq_getElem _ _ (by rw [List.length_map]; omega),
            List.getElem_map]),
        List.take_of_length_le (by rw [List.length_map, hn']), ← hWflat, hlenW]
    unfold PhaseComp.memberZ₀At
    have hlenM : (PhaseComp.memberCopiesAt gens β (List.ofFn nb.1)).length = n' + 1 := by
      rw [PhaseComp.memberCopiesAt, List.length_map, hn']
    rw [hlenM, CChain.length_copiesCoords d (histsOf foldN pd.2.2 0) _ _ 0 [1] hd n' (fun i hi => by
        rw [hmc i (by omega), List.length_map]
        exact List.length_pos_of_ne_nil (hne i (by omega)))
      (fun i hi => by
        rw [hmc i (by omega), List.length_map,
          hβ _ (PhaseComp.mem_copyListAt gens _ _ (List.getElem_mem (by omega)))]), hlvl]
  -- the coordinates computed along the exchanges
  have hfold : (MemberProg.memberEvs V (ueTabOf ue) (etTabOf d Etab)
      (pd.2.2.map fun w => (MemberProgAt.rootNF foldN w).2.2.2) pd.2.1 pd.2.2).foldl
        (CChain.trStep d) (PhaseComp.memberZ₀At d (histsOf foldN pd.2.2 0) gens β (List.ofFn nb.1)) =
      PhaseComp.memberCoordsAt d ue Etab gens cls nb c₀ β (histsOf foldN pd.2.2) (k + 1) := by
    rw [hpd1]
    refine CChain.foldl_trStep d (histsOf foldN pd.2.2)
      (fun t => (pd.2.2.getD (t + 1) []).map fun p => (ueTabOf ue).getD p.1 [])
      (fun t => (etTabOf d Etab).getD
        (((pd.2.2.getD t []).getD ((PhaseComp.memberJsAt gens cls nb).getD t 0) (0, 0)).1 * V.pieces +
          ((pd.2.2.getD t []).getD ((PhaseComp.memberJsAt gens cls nb).getD t 0 + 1) (0, 0)).1) [])
      (fun t => (PhaseComp.memberJsAt gens cls nb).getD t 0)
      (fun t => V.ueAt ue (PhaseComp.memberAAt gens cls nb c₀ t))
      (fun t => Etab (PhaseComp.memberAAt gens cls nb c₀ t ((PhaseComp.memberJsAt gens cls nb).getD t 0))
        (PhaseComp.memberAAt gens cls nb c₀ t ((PhaseComp.memberJsAt gens cls nb).getD t 0 + 1))) (k + 1)
      (PhaseComp.memberZ₀At d (histsOf foldN pd.2.2 0) gens β (List.ofFn nb.1))
      (PhaseComp.memberJsAt gens cls nb).length hd (fun t ht => ?_) (fun t ht kk hkk => ?_)
      (fun t ht g h h' g' hg hh hh' hg' => ?_) (fun t ht kk c hc => ?_) hj hz₀len.le
      (PhaseComp.memberJsAt gens cls nb).length le_rfl
    · rw [hhist (t + 1) ht]
      exact (hinvN (t + 1)).1
    · rw [hwt (t + 1) ht, List.map_map, List.getD_eq_getElem _ _ (by simpa using hkk), List.getElem_map,
        List.getElem_range]
      simp only [Function.comp_apply]
      rw [getD_ueTabOf]
      exact ⟨rfl, hue _⟩
    · have hjt := hj t ht
      generalize (PhaseComp.memberJsAt gens cls nb).getD t 0 = jv at hjt ⊢
      have hgd : ∀ (f : ℕ → ℕ × ℕ) (i : ℕ), i < k + 1 → ((List.range (k + 1)).map f).getD i (0, 0) = f i :=
        fun f i hi => by rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
      rw [hwt t ht.le, hgd _ jv (by omega), hgd _ (jv + 1) hjt, getD_etTabOf, tabEC_etList d Etab _ _ hg hh hh' hg']
    · by_cases hkk : kk < k + 1
      · rw [hhist t ht.le] at hc ⊢
        exact (hinvN t).2.2.1 kk hkk c hc
      · exfalso
        have hl : (histsOf foldN pd.2.2 t).length = k + 1 := by
          rw [hhist t ht.le]
          exact (hinvN t).1
        have h0 : CChain.nAt (histsOf foldN pd.2.2 t) (kk + 1) = 0 := by
          show ((histsOf foldN pd.2.2 t).getD kk ([], [])).1.length = 0
          rw [List.getD_eq_default _ _ (by omega)]
          rfl
        omega
  have hζeq : (MemberProg.memberEvs V (ueTabOf ue) (etTabOf d Etab)
      (pd.2.2.map fun w => (MemberProgAt.rootNF foldN w).2.2.2) pd.2.1 pd.2.2).foldl
        (CChain.trStep d) (CChain.copiesCoords d
          ((pd.2.2.map fun w => (MemberProgAt.rootNF foldN w).2.2.2).getD 0 [])
          (fun i => ((PhaseComp.memberCopiesAt gens β (List.ofFn nb.1)).getD i ([], [])).1.length)
          (fun i => ((PhaseComp.memberCopiesAt gens β (List.ofFn nb.1)).getD i ([], [])).2) 0 [1]
          (PhaseComp.memberCopiesAt gens β (List.ofFn nb.1)).length) =
      PhaseComp.memberCoordsAt d ue Etab gens cls nb c₀ β (histsOf foldN pd.2.2) (k + 1) := hfold
  -- the physical comb of the target word
  have hUpairs : (U.map Fin.val).zip ((List.ofFn cls).map code) =
      (List.range (k + 1)).map fun i =>
        ((PhaseComp.memberAAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length i).val,
          code (PhaseComp.memberClAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length i)) := by
    rw [← hwt _ le_rfl, hpd2, CombExt.getD_routeWords _ _ le_rfl, List.take_length]
    exact (PhaseComp.swapsWord_pairs_memberAt gens U cls nb hc code hcls c₀).symm
  have hvU : ∀ labs' : List (List (ℕ × ℕ)), labs'.length ≤ 1 →
      rootPF Wa F Xs Pi eι i₀ K ((U.map Fin.val).zip ((List.ofFn cls).map code)) labs' =
        combValAt Wa F Xs Pi hA hF hW hC hlive hAL labs' (k + 1) i₀ code hcode
          (PhaseComp.memberAAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)
          (PhaseComp.memberClAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length) := fun labs' hl => by
    rw [hUpairs]
    exact rootPF_eq_combValAt hA hF hW hC hlive hAL code hcode hKP hl (ΛP labs' hl)
  -- the readout at the physical comb of the target word
  have hζ : (CChain.convertCoords d (histsOf foldN pd.2.2 (PhaseComp.memberJsAt gens cls nb).length)
      (combValAt Wa F Xs Pi hA hF hW hC hlive hAL [] (k + 1) i₀ code hcode
        (PhaseComp.memberAAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)
        (PhaseComp.memberClAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)).2.2.2 (k + 1)
      (PhaseComp.memberCoordsAt d ue Etab gens cls nb c₀ β (histsOf foldN pd.2.2) (k + 1))).length =
      CChain.nAt (combValAt Wa F Xs Pi hA hF hW hC hlive hAL [] (k + 1) i₀ code hcode
        (PhaseComp.memberAAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)
        (PhaseComp.memberClAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)).2.2.2 (k + 1) := by
    rw [CChain.convertCoords, CChain.length_lcomb]
  obtain ⟨labs₀, hfam, hread, hvt⟩ := member_outAt hA hF hW hC hlive hAL code hcode (Xs := Xs) (Pi := Pi)
    (fun labs' hl => ΛP labs' hl) hd (PhaseComp.castN (F.F i₀) hfin m) _ hζ (fun hΘ => by
      have hlevP : ∀ j < k + 1, CChain.LevelOK d
          ((F.F i₀).elemT (PhaseComp.memberAAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)
            (fun j => (PhaseComp.prefCornerAt (F.F i₀)
              (PhaseComp.memberAAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)
              (PhaseComp.memberClAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length) (hcl _) hlive₀ j).1) xs)
          (PhaseComp.elemOne (PhaseComp.memberAAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)
            (fun j => (PhaseComp.prefCornerAt (F.F i₀)
              (PhaseComp.memberAAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)
              (PhaseComp.memberClAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length) (hcl _) hlive₀ j).1))
          (combValAt Wa F Xs Pi hA hF hW hC hlive hAL [] (k + 1) i₀ code hcode
            (PhaseComp.memberAAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)
            (PhaseComp.memberClAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)).2.2.2 j :=
        fun j hj => hinvP.2.1 j hj (PhaseComp.readerGuard_pfx (F.F i₀).comp_central _ hΘ (by omega))
      rw [PhaseComp.cornerCut_val, PhaseComp.castN_val (C := F.F i₀), ← PhaseComp.cornerL_apply (C := F.F i₀)]
      exact PhaseComp.memberRouteAt xs d ue Etab gens c₀ β U cls nb m (k + 1)
        (fun t => PhaseComp.prefCornerAt (F.F i₀) (PhaseComp.memberAAt gens cls nb c₀ t)
          (PhaseComp.memberClAt gens cls nb c₀ t) (hcl t) hlive₀)
        (histsOf foldN pd.2.2) _ hfin hA hpass (fun p _ => hlive₀ p) hxs hd hue hunit hE hgens hβ hexp hcls hm
        hlenW (Nat.succ_pos k) hDT
        (fun t ht kk hkk => by rw [hhist t ht]; exact (hinvN t).2.1 kk hkk trivial)
        (fun t ht kk hkk => by rw [hhist t ht.le]; exact (hinvN t).2.2.1 kk hkk) hlevP) labs
  have hDD : HEq (PhaseComp.prefCornerAt (F.F i₀)
      (PhaseComp.memberAAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)
      (PhaseComp.memberClAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length) (hcl _) hlive₀ (k + 1)) D := by
    refine PhaseComp.corner_heq_of_cls hfin.symm _ cls (fun i j hij => ?_) (hDT _ (k + 1)) hD
    show CombExt.routeLetters (expColours gens (List.ofFn nb.1)) (PhaseComp.memberJsAt gens cls nb) c₀
      (PhaseComp.memberJsAt gens cls nb).length i.val = cls j
    rw [CombExt.routeLetters, List.take_length, PhaseComp.swapsWord_memberJs_coloursAt gens U cls nb hc c₀,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    exact congrArg cls (Fin.ext hij)
  have hcut : HEq ((F.F i₀).cornerCut (PhaseComp.prefCornerAt (F.F i₀)
      (PhaseComp.memberAAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)
      (PhaseComp.memberClAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length) (hcl _) hlive₀ (k + 1))
      (PhaseComp.castN (F.F i₀) hfin m)).1 ((F.F i₀).cornerCut D m).1 :=
    PhaseComp.cornerCut_heq hfin.symm hDD (PhaseComp.castN_heq (C := F.F i₀) hfin m)
  obtain ⟨g, hg, htab, hvtab⟩ := PhaseComp.transport_entry hfin.symm hDD hcut _ hfam labs
  refine ⟨labs₀.length, g, hg, ?_⟩
  have hlenP : (combValAt Wa F Xs Pi hA hF hW hC hlive hAL [] (k + 1) i₀ code hcode
      (PhaseComp.memberAAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)
      (PhaseComp.memberClAt gens cls nb c₀ (PhaseComp.memberJsAt gens cls nb).length)).2.2.2.length = k + 1 :=
    hinvP.1
  simp only [MemberProgAt.memberF]
  rw [hpd, ite_eq_left hok, hcps, hζeq, hvU [] (Nat.zero_le _), hpd1, hlenP]
  rw [show (pd.2.2.map fun w => (MemberProgAt.rootNF foldN w).2.2.2).getD (PhaseComp.memberJsAt gens cls nb).length [] =
    histsOf foldN pd.2.2 (PhaseComp.memberJsAt gens cls nb).length from rfl, hread]
  refine Prod.ext (congrArg (fun T => (T, 1)) htab) ?_
  show (labs.map fun ℓ => (rootPF Wa F Xs Pi eι i₀ K
    ((U.map Fin.val).zip ((List.ofFn cls).map code)) [ℓ]).1.2.1).flatten = _
  rw [← hvtab, ← hvt]
  refine congrArg List.flatten ?_
  refine List.map_congr_left fun ℓ _ => ?_
  rw [hvU [ℓ] (by simp)]

open PhaseComp (expColours expWord) in
/-- **The entry of a member at a nonempty target word** (Section 15): the program's entry of a member
is the pair of the tables of a corner family of the target word at the cut member and the identity, and its vector
tables; the cut member is `D m D` for the canonical placement `m` when it exists, and zero otherwise. -/
theorem memberF_specAt (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hlive : F.LivePropagates) (hAL : ∀ i, (F.F i).ActionLaws) (code : Cl → ℕ) (hcode : Function.Injective code)
    (hlive₀ : ∀ p, (F.F i₀).Live p) (hpass : (F.F i₀).CompPasses) (hd : 0 < d)
    {xs : (b : Fin V.pieces) → ℕ → A.St [b]} (hxs : ∀ b g, A.IsOE [b] (xs b g)) {ue : Fin V.pieces → List L.K}
    (hue : ∀ b, (ue b).length = d)
    (hunit : ∀ b, ∑ g ∈ Finset.range d, (ue b).getD g 0 • xs b g = (PhaseComp.NMor.unitWord (F.F i₀) [b]).1)
    (Etab : Fin V.pieces → Fin V.pieces → ℕ → ℕ → ℕ → ℕ → L.K)
    (hE : ∀ α γ g h, g < d → h < d →
      ocomp laws (PhaseComp.NMor.symm (F.F i₀) α γ).1 (A.sTen (xs α g) (xs γ h)) =
        ((List.range d).flatMap fun h' => (List.range d).map fun g' =>
          Etab α γ g h h' g' • A.sTen (xs γ h') (xs α g')).sum)
    {ρ : PhaseComp.ElemRep A} {letCut : List (Fin V.pieces) → R.Reg → L.K}
    {StN : PhaseComp.ElemStaticR (F.F i₀) ρ (fun _ => True) Cl d}
    {foldN : Program (List (ℕ × ℕ)) (List (CVal L)) (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
      (listBitEncoding (CVB L))}
    (hΛN : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)),
      (∀ i j, cl i = cl j → a i = a j) →
      (∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))) →
        PhaseComp.ElemLawsR (fun _ => True) letCut StN a cl Dn xs)
    (hfoldN : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)),
      PhaseComp.ElemLawsR (fun _ => True) letCut StN a cl Dn xs →
        foldN.run ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))) =
          [(PhaseComp.combTreeKR StN a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
            (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)])
    (hKP : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) (labs : List (List (ℕ × ℕ))),
      labs.length ≤ 1 → ∀ Dn : ∀ k, (F.F i₀).NMor [] (pfx a k),
      ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl Dn xs →
      (PhaseFamily.combFoldPAt Wa F Xs Pi eι i₀ K).run
          (((List.range (k + 1)).map fun i => ((a i).val, code (cl i))), labs) =
        [(PhaseFamily.combTreeK (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code
          hcode) a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
            (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)])
    (hΛP : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) (labs : List (List (ℕ × ℕ)))
      (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)), labs.length ≤ 1 → (∀ i j, cl i = cl j → a i = a j) →
      (∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))) →
        ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl Dn
          xs)
    {P : PhaseRecipe R laws} (Rz : (F.F i₀).Realization P) {letterOf : Cl → Fin V.pieces}
    (gens : List ((F.F i₀).ColouredGen Cl letterOf)) (hgens : ∀ g ∈ gens, g.word ≠ [])
    (β : (F.F i₀).ColouredGen Cl letterOf → List L.K) (hβ : ∀ g ∈ gens, (β g).length = d ^ g.word.length)
    (hexp : ∀ g ∈ gens, ∀ (b : Fin V.pieces) (w : List (Fin V.pieces)) (hw : g.word = b :: w),
      A.castW hw g.state.1 = ((CChain.idxs d (w.length + 1)).map fun h =>
        (β g).getD (CChain.codeOf d h) 0 • A.rten1 xs b w h).sum)
    (U : List (Fin V.pieces)) (hU0 : 0 < U.length) (cls : Fin U.length → Cl)
    (hcls : ∀ i, letterOf (cls i) = U.get i) (D : (F.F i₀).NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) (labs : List (List (ℕ × ℕ)))
    (nb : (Fin gens.length → ℕ) × (Cl → Bool)) :
    ∃ (k : ℕ) (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K),
      IsCornerFamily laws (PhaseComp.stateMat U D) g ∧
      MemberProgAt.memberF V foldN (PhaseComp.checkTablesOf Rz gens code) (swCodes code nb.2)
          (gens.map fun g => (g.word.map Fin.val, β g)) (ueTabOf ue) (etTabOf d Etab) (d := d) (List.ofFn nb.1)
          (U.map Fin.val, ((List.ofFn cls).map code,
            (rootPF Wa F Xs Pi eι i₀ K ((U.map Fin.val).zip ((List.ofFn cls).map code)) [],
              (labs.map fun ℓ => (rootPF Wa F Xs Pi eι i₀ K
                ((U.map Fin.val).zip ((List.ofFn cls).map code)) [ℓ]).1.2.1).flatten))) =
        ((semTab R g [atUnit (R.regAlgebra laws) (A.act U
            (((PhaseComp.canonicalPlacement (F.F i₀) U cls gens nb).map
              fun m => ((F.F i₀).cornerCut D m).1).getD 0)), 1], 1),
          vTab R g (labs.map (ambVec laws (U.map V.base)))) := by
  cases hm : PhaseComp.canonicalPlacement (F.F i₀) U cls gens nb with
  | some m =>
    exact member_valid_outAt hA hF hW hC hlive hAL code hcode hlive₀ hpass hd hxs hue hunit Etab hE hΛN hfoldN hKP
      hΛP Rz gens hgens β hβ hexp U hU0 cls hcls D hD labs nb m hm
  | none =>
    obtain ⟨k, g, hg, h⟩ := member_zero_outAt hA hF hW hC hlive hAL code hcode hlive₀ hd hKP hΛP U hU0 cls hcls D hD
      labs
    refine ⟨k, g, hg, ?_⟩
    have hspec := (PhaseComp.placeData_specAt Rz gens code hcode U cls hcls nb).1
    rw [hm] at hspec
    simp only [MemberProgAt.memberF, hspec, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact h

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
