module

public import SymPlGH.Decision.RealTest.Witness
public import SymPlGH.Decision.RealTest.Solver
public import SymPlGH.Algorithm.TotalSearch

/-!
# The total search for algebraic witnesses

See Section 45.  Existence is decided first; if it
holds, `selectWitness` from `Algorithm/TotalSearch` finds isolating descriptions of
tuples passing the rational solver.  This gives a total algorithm on both yes and
no inputs.

* `exTokens n ts`: the code of `∃ x₀ … x_{n-1}` applied to the code `ts`;
  `decideTokens (exTokens n φ.code)` decides whether `φ` has `n` real
  coordinates satisfying it (`decideTokens_exTokens`).
* `describeTokens ds ts`: the code of "the numbers described by `ds` satisfy
  the formula coded by `ts`"; both constructions are programs of the
  language.
* `exists_witnessSearch`: a computable `w` such that whenever `φ` is
  satisfiable at `n` real coordinates, `w (n, φ.code)` is a list of `n`
  isolating descriptions of real algebraic numbers satisfying `φ`.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open SymPlGH.Algorithm.Language Expr

/-! ### Every well-formed code is the code of a formula -/

/-- The stack machine building formulas. -/
def fmStep : Option (List RFormula) → Token → Option (List RFormula) :=
  stackStep (fun a => RFormula.atom a.1 a.2) .tt .ff .and .or .not .ex .all

/-- The semantic step on formula truths is the truth of the formula step. -/
theorem semStep_map (o : Option (List RFormula)) (t : Token) :
    semStep (o.map (List.map RFormula.Holds)) t = (fmStep o t).map (List.map RFormula.Holds) := by
  rcases o with _ | s
  · rfl
  · unfold semStep fmStep stackStep
    simp only [Option.map_some]
    split_ifs <;> rcases s with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> rfl

/-- Running the semantic steps on formula truths is the truth of the formula steps. -/
theorem foldl_semStep_map (ts : List Token) (o : Option (List RFormula)) :
    ts.foldl semStep (o.map (List.map RFormula.Holds)) =
      (ts.foldl fmStep o).map (List.map RFormula.Holds) := by
  induction ts generalizing o with
  | nil => rfl
  | cons t ts ih => rw [List.foldl_cons, List.foldl_cons, semStep_map, ih]

/-- The semantic steps started from failure stay failed. -/
theorem foldl_semStep_none (ts : List Token) : ts.foldl semStep none = none := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact ih

/-- A token list whose semantics is a single truth function is the code of some formula up to
    semantics. -/
theorem decode_single (ts : List Token) {P : (ℕ → ℝ) → Prop}
    (h : ts.foldl semStep (some []) = some [P]) :
    ∃ φ : RFormula, ts.foldl semStep (some []) = φ.code.foldl semStep (some []) ∧ P = φ.Holds := by
  have e := foldl_semStep_map ts (some [])
  simp only [Option.map_some, List.map_nil] at e
  rw [e] at h
  rcases hf : ts.foldl fmStep (some []) with _ | s
  · rw [hf] at h; simp at h
  · rw [hf] at h
    rcases s with _ | ⟨φ, _ | ⟨ψ, r⟩⟩ <;> simp at h
    refine ⟨φ, by rw [e, hf, foldl_semStep_code]; simp [h], h.symm⟩

/-! ### Codes of existential closures and of description sentences -/

/-- The `∃` token. -/
def exTok : Token := (6, noAtom)
/-- The `∧` token. -/
def andTok : Token := (3, noAtom)

/-- `∃ x₀ … x_{n-1}` applied to a code. -/
def exTokens (n : ℕ) (ts : List Token) : List Token := ts ++ List.replicate n exTok

/-- The code of `exN n ψ` is `exTokens n` of the code of `ψ`. -/
theorem code_exN (n : ℕ) (ψ : RFormula) : (exN n ψ).code = exTokens n ψ.code := by
  induction n with
  | zero => simp [exN, exTokens]
  | succ n ih =>
    simp only [exN, RFormula.code, ih, exTokens, List.replicate_succ', List.append_assoc]
    rfl

/-- The code of `rootF`. -/
def rootFcode (d : Iso) (j : ℕ) : List Token :=
  [(0, (polyAt d.1 j, zeroC)), (0, (lowerAt d j, posC)), (0, (upperAt d j, posC)), andTok,
    andTok, (0, (polyAt d.1 0, zeroC)), (0, (lowerAt d 0, posC)), (0, (upperAt d 0, posC)),
    andTok, andTok, (0, (diffAt j, neC)), andTok, exTok, (5, noAtom), andTok]

/-- The root formula code is the code of the root formula. -/
theorem rootFcode_eq (d : Iso) (j : ℕ) : rootFcode d j = (rootF d j).code := rfl

/-- The code of `rootsF ds j`. -/
def rootsCode (ds : List Iso) (j : ℕ) : List Token :=
  ((List.range ds.length).flatMap fun i => rootFcode (ds.getD i ([], (0, 0), (0, 0))) (j + i)) ++
    [(1, noAtom)] ++ List.replicate ds.length andTok

/-- The root list code is the code of the root list formula. -/
theorem rootsCode_eq (ds : List Iso) (j : ℕ) : rootsCode ds j = (rootsF ds j).code := by
  induction ds generalizing j with
  | nil => rfl
  | cons d ds ih =>
    rw [rootsF, RFormula.code, ← ih, ← rootFcode_eq]
    simp only [rootsCode, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero,
      List.replicate_succ', List.append_assoc, andTok]
    simp only [Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.add_right_comm j 1]

/-- The code of the description sentence over a code `ts`. -/
def describeTokens (ds : List Iso) (ts : List Token) : List Token :=
  exTokens ds.length (ts ++ rootsCode ds 0 ++ [andTok])

/-- Describing the token code of a formula gives the code of the described formula. -/
theorem describeTokens_code (ds : List Iso) (φ : RFormula) :
    describeTokens ds φ.code = (describes ds φ).code := by
  rw [describes, code_exN, RFormula.code, ← rootsCode_eq]; rfl

/-- Existence of `n` real coordinates. -/
theorem decideTokens_exTokens (n : ℕ) (φ : RFormula) :
    decideTokens (exTokens n φ.code) = true ↔ ∃ L : List ℝ, L.length = n ∧ φ.Holds (envOf L) := by
  rw [← code_exN, decideTokens_code, holds_exN]
  simp [prepend_zero]

/-- The description sentence. -/
theorem decideTokens_describeTokens (ds : List Iso) (φ : RFormula) :
    decideTokens (describeTokens ds φ.code) = true ↔
      ∃ L : List ℝ, List.Forall₂ Describes ds L ∧ φ.Holds (envOf L) := by
  rw [describeTokens_code, decideTokens_code, describes_holds]

/-! ### The search -/

/-- Quantifier tokens leading to a single proposition start from a single proposition. -/
theorem foldl_ex_single (n : ℕ) (s : List ((ℕ → ℝ) → Prop)) {Q : (ℕ → ℝ) → Prop}
    (h : (List.replicate n exTok).foldl semStep (some s) = some [Q]) : ∃ P, s = [P] := by
  induction n generalizing s with
  | zero => exact ⟨Q, by simpa using h⟩
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons] at h
    rcases s with _ | ⟨a, r⟩
    · rw [show semStep (some []) exTok = none from rfl, foldl_semStep_none] at h
      simp at h
    · obtain ⟨P, hP⟩ := ih _ h
      simp at hP
      exact ⟨a, by rw [hP.2]⟩

/-- The relation searched for: on a satisfiable input, `n` descriptions of a
solution. -/
def WitnessRel (x : ℕ × List Token) (ds : List Iso) : Prop :=
  TokenHolds (exTokens x.1 x.2) → ds.length = x.1 ∧ TokenHolds (describeTokens ds x.2)

/-- Every sentence has a witness list. -/
theorem witnessRel_complete (x : ℕ × List Token) : ∃ ds, WitnessRel x ds := by
  classical
  by_cases hx : TokenHolds (exTokens x.1 x.2)
  · obtain ⟨n, ts⟩ := x
    simp only at hx
    unfold TokenHolds at hx
    rcases hrun : (exTokens n ts).foldl semStep (some []) with _ | ⟨_ | ⟨Q, _ | ⟨_, _⟩⟩⟩ <;>
      rw [hrun] at hx <;> try exact absurd hx id
    rw [exTokens, List.foldl_append] at hrun
    rcases hts : ts.foldl semStep (some []) with _ | s
    · rw [hts, foldl_semStep_none] at hrun; simp at hrun
    rw [hts] at hrun
    obtain ⟨P, rfl⟩ := foldl_ex_single n s hrun
    obtain ⟨φ, hφ, -⟩ := decode_single ts hts
    have hex : decideTokens (exTokens n φ.code) = true := by
      rw [decideTokens_iff]
      unfold TokenHolds
      rw [exTokens, List.foldl_append, ← hφ, hts, hrun]
      exact hx
    obtain ⟨L, hL, hφL⟩ := (decideTokens_exTokens n φ).1 hex
    obtain ⟨ds, hds, hdesc⟩ := exists_describes_formula φ L hφL
    refine ⟨ds, fun _ => ⟨by rw [hds, hL], ?_⟩⟩
    have h1 : decideTokens (describeTokens ds φ.code) = true := by
      rw [describeTokens_code, decideTokens_code]; exact hdesc
    rw [decideTokens_iff] at h1
    unfold TokenHolds at h1 ⊢
    rw [describeTokens, exTokens, List.foldl_append, List.foldl_append, List.foldl_append] at h1 ⊢
    rw [← hφ] at h1
    simp only [hts] at h1 ⊢
    exact h1
  · exact ⟨[], fun h => absurd h hx⟩

/-- `exTokens` as a program. -/
def exTokensP : Expr [.prod .nat (.list Prog.tokenT)] (.list Prog.tokenT) :=
  Prog.append (snd v0) (Prog.replicate (fst v0) (.const exTok))

/-- `polyAt`. -/
def polyAtE {Γ : List Ty} (f : Expr Γ (.list .int)) (j : Expr Γ .nat) : Expr Γ Prog.mpolyT :=
  map (range (length f)) (.pair (getD f.weaken v0 0)
    (Prog.append (Prog.replicate j.weaken (.const 0)) (cons v0 Prog.nil)))

/-- An atom token. -/
def atomTok {Γ : List Ty} (p : Expr Γ Prog.mpolyT) (c : Cond) : Expr Γ Prog.tokenT :=
  .pair (.const 0) (.pair p (.const c))

/-- `lowerAt`, `upperAt`, `diffAt`. -/
def lowerAtE {Γ : List Ty} (d : Expr Γ (.prod (.list .int) (.prod (.prod .int .nat) (.prod .int .nat))))
    (j : Expr Γ .nat) : Expr Γ Prog.mpolyT :=
  cons (.pair (intOfNat (snd (fst (snd d))))
      (Prog.append (Prog.replicate j (.const 0)) (cons (.const 1) Prog.nil)))
    (cons (.pair (Prog.intNeg (fst (fst (snd d)))) Prog.nil) Prog.nil)

/-- The expression for the upper bound polynomial at index `j` of an isolating description. -/
def upperAtE {Γ : List Ty} (d : Expr Γ (.prod (.list .int) (.prod (.prod .int .nat) (.prod .int .nat))))
    (j : Expr Γ .nat) : Expr Γ Prog.mpolyT :=
  cons (.pair (fst (snd (snd d))) Prog.nil)
    (cons (.pair (Prog.intNeg (intOfNat (snd (snd (snd d)))))
      (Prog.append (Prog.replicate j (.const 0)) (cons (.const 1) Prog.nil))) Prog.nil)

/-- The expression for the difference polynomial at index `j`. -/
def diffAtE {Γ : List Ty} (j : Expr Γ .nat) : Expr Γ Prog.mpolyT :=
  cons (.pair (.const 1) (.const [1]))
    (cons (.pair (.const (-1)) (Prog.append (Prog.replicate (natAdd j (.const 1)) (.const 0))
      (cons (.const 1) Prog.nil))) Prog.nil)

/-- `rootFcode` as a program. -/
def rootFcodeP : Expr [.prod (.prod (.list .int) (.prod (.prod .int .nat) (.prod .int .nat))) .nat]
    (.list Prog.tokenT) :=
  let d := fst v0
  let j := snd v0
  let t := fun (e : Expr [.prod (.prod (.list .int) (.prod (.prod .int .nat) (.prod .int .nat))) .nat]
    Prog.tokenT) (l : Expr _ (.list Prog.tokenT)) => cons e l
  t (atomTok (polyAtE (fst d) j) zeroC) <| t (atomTok (lowerAtE d j) posC) <|
  t (atomTok (upperAtE d j) posC) <| t (.const andTok) <| t (.const andTok) <|
  t (atomTok (polyAtE (fst d) (.const 0)) zeroC) <| t (atomTok (lowerAtE d (.const 0)) posC) <|
  t (atomTok (upperAtE d (.const 0)) posC) <| t (.const andTok) <| t (.const andTok) <|
  t (atomTok (diffAtE j) neC) <| t (.const andTok) <| t (.const exTok) <|
  t (.const ((5, noAtom) : Token)) <| t (.const andTok) Prog.nil

/-- The program `rootFcodeP` evaluates to `rootFcode env.1.1 env.1.2`. -/
theorem eval_rootFcodeP (env : Env [.prod (.prod (.list .int) (.prod (.prod .int .nat) (.prod .int .nat))) .nat]) :
    rootFcodeP.eval env = rootFcode env.1.1 env.1.2 := by
  simp [rootFcodeP, rootFcode, polyAtE, lowerAtE, upperAtE, diffAtE, atomTok, polyAt, lowerAt,
    upperAt, diffAt]

/-- `describeTokens` as a program. -/
def describeTokensP : Expr [.prod (.list (.prod (.list .int) (.prod (.prod .int .nat) (.prod .int .nat))))
    (.list Prog.tokenT)] (.list Prog.tokenT) :=
  Prog.append (Prog.append (Prog.append (snd v0)
    (Prog.append (Prog.append (Prog.flatMap (range (length (fst v0)))
      (call rootFcodeP (.pair (getD (fst v1) v0 ([], (0, 0), (0, 0))) v0)))
      (cons (.const ((1, noAtom) : Token)) Prog.nil))
      (Prog.replicate (length (fst v0)) (.const andTok))))
    (cons (.const andTok) Prog.nil)) (Prog.replicate (length (fst v0)) (.const exTok))

/-- The program `describeTokensP` evaluates to `describeTokens p.1 p.2`. -/
theorem eval_describeTokensP (p : List Iso × List Token) :
    describeTokensP.eval (p, ()) = describeTokens p.1 p.2 := by
  simp [describeTokensP, describeTokens, exTokens, rootsCode, eval_rootFcodeP]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
/-- The program `describeTokensP` is total. -/
theorem describeTokensP_total : describeTokensP.isTotal = true := by
    simp [describeTokensP, rootFcodeP, polyAtE, lowerAtE, upperAtE, diffAtE, atomTok,
      Expr.isTotal, Expr.isTotal_rename, Expr.weaken, Expr.call, Prog.append, Prog.replicate,
      Prog.flatMap, Prog.nil, Prog.intNeg, Expr.weaken1, Expr.v0, Expr.v1, Expr.fst, Expr.snd,
      Expr.getD, Expr.length, Expr.range, Expr.cons, Expr.map, Expr.natAdd, Expr.intOfNat,
      Expr.prim₂, Expr.concat]

/-- `describeTokens` is computable as a function of the tuple of its arguments. -/
theorem describeTokens_computable : Computable fun p : List Iso × List Token =>
    describeTokens p.1 p.2 :=
  (computable_closed describeTokensP describeTokensP_total).of_eq eval_describeTokensP

set_option linter.unusedSimpArgs false in
/-- `exTokens` is computable as a function of the tuple of its arguments. -/
theorem exTokens_computable : Computable fun p : ℕ × List Token => exTokens p.1 p.2 := by
  have ht : exTokensP.isTotal = true := by
    simp [exTokensP, Expr.isTotal, Prog.append, Prog.replicate, Expr.prim₂, Expr.fst, Expr.snd,
      Expr.v0]
  exact (computable_closed exTokensP ht).of_eq fun p => by
    simp [exTokensP, exTokens]

/-- **The witness search** (Lemma 17.29): a total computable choice of
isolating descriptions, correct on every satisfiable formula. -/
theorem exists_witnessSearch : ∃ w : ℕ × List Token → List Iso, Computable w ∧
    ∀ (n : ℕ) (φ : RFormula), (∃ L : List ℝ, L.length = n ∧ φ.Holds (envOf L)) →
      (w (n, φ.code)).length = n ∧
        ∃ L : List ℝ, List.Forall₂ Describes (w (n, φ.code)) L ∧ φ.Holds (envOf L) := by
  classical
  let f : (ℕ × List Token) × List Iso → Bool := fun p =>
    !decideTokens (exTokens p.1.1 p.1.2) ||
      (decide (p.2.length = p.1.1) && decideTokens (describeTokens p.2 p.1.2))
  have hf : Computable f := by
    have h1 : Computable fun p : (ℕ × List Token) × List Iso => decideTokens (exTokens p.1.1 p.1.2) :=
      (decideTokens_computable.comp (exTokens_computable.comp Computable.fst)).of_eq fun _ => rfl
    have hp : Computable fun p : (ℕ × List Token) × List Iso => ((p.2, p.1.2) : List Iso × List Token) :=
      Computable.pair Computable.snd (Computable.snd.comp Computable.fst)
    have hd : Computable fun p : (ℕ × List Token) × List Iso => describeTokens p.2 p.1.2 :=
      (describeTokens_computable.comp hp).of_eq fun _ => rfl
    have h2 : Computable fun p : (ℕ × List Token) × List Iso =>
        decideTokens (describeTokens p.2 p.1.2) := (decideTokens_computable.comp hd).of_eq fun _ => rfl
    have h3 : Computable fun p : (ℕ × List Token) × List Iso => decide (p.2.length = p.1.1) :=
      (Primrec.eq.decide.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.fst.comp Primrec.fst)).to_comp
    exact (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp h1) (Primrec.and.to_comp.comp h3 h2))
  have hiff : ∀ p, f p = true ↔ WitnessRel p.1 p.2 := by
    intro p
    simp only [f, WitnessRel, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
      ← decideTokens_iff]
    cases decideTokens (exTokens p.1.1 p.1.2) <;> simp
  have test : ComputablePred fun p : (ℕ × List Token) × List Iso => WitnessRel p.1 p.2 :=
    ⟨fun p => decidable_of_iff _ (hiff p), hf.of_eq fun p => by
      cases h : f p <;> simp [h, decide]⟩
  obtain ⟨a, ha⟩ := SymPlGH.Algorithm.selectWitness WitnessRel test witnessRel_complete
  refine ⟨a.run, a.computable, fun n φ hsat => ?_⟩
  have hex : TokenHolds (exTokens n φ.code) := by
    rw [← decideTokens_iff]; exact (decideTokens_exTokens n φ).2 hsat
  obtain ⟨hlen, hd⟩ := ha (n, φ.code) hex
  exact ⟨hlen, (decideTokens_describeTokens _ φ).1 ((decideTokens_iff _).2 hd)⟩

end SymPlGH.Decision.RealTest
