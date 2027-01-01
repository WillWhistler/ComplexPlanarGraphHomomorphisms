module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoLabels

/-!
# The member values of the word nodes of the evaluation expression (Section 14.10, Lemma 14.47; Lemma 14.37)

The member of a word node of the evaluation expression is the member of its word node of `D⁺` under the site map
(`Record.privSiteMap`), and a given value `islVal` off the site map (`Record.privMembers`). The public offset of a
word node under the site map is a program (`privSiteOffP`, `privSiteOffP_run`), and so are the members
(`privMembersP`, `privMembersP_run`): at a word node of the evaluation expression with a word node of `D⁺` under the
site map, its member is the public member at that word node (`privMembers_getD_site`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) {V : Type} (dV : V)

/-- **The members of the word nodes of the evaluation expression**: the public member `pubTv` at the word node of
`D⁺` under the site map, `islVal` off the site map. -/
def Record.privMembers (pubTv : List V) (islVal : ℕ × ℕ × CExpr P.R.signature → V) (r : Record) : List V :=
  (wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0).map fun e =>
    match Record.privSiteMap Cat Ev K starts r e with
    | some e' => pubTv.getD e'.1 dV
    | none => islVal e

/-- **The member of a word node of the evaluation expression with a word node of `D⁺` under the site map is the
public member at that word node.** -/
theorem privMembers_getD_site (pubTv : List V) (islVal : ℕ × ℕ × CExpr P.R.signature → V) (r : Record)
    {e e' : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (h : Record.privSiteMap Cat Ev K starts r e = some e') :
    (Record.privMembers Cat Ev K starts dV pubTv islVal r).getD e.1 dV = pubTv.getD e'.1 dV := by
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom _ he
  unfold Record.privMembers
  rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map]
  simp only [hg, h]

section Prog

variable {I : Type} {eI : BitEncoding I} {eV : BitEncoding V}
  (privWT pubWT : Program I (List (ℕ × ℕ × CToken × CToken)) eI (listBitEncoding WTTB))
  (recP : Program I Record eI recordData)

/-- **The public offset of a word node of the evaluation expression under the site map**, as a program on the word
node (its offset, its leaf and its token) in a context. -/
def privSiteOffP : Program (EX I) (Option ℕ) (EXB eI) (optionBitEncoding NB) :=
  let rr : Program (EX I) I (EXB eI) eI := projectSecond wTB eI
  let off : Program (EX I) ℕ (EXB eI) NB := (projectFirst NB _).comp (projectFirst wTB eI)
  let tx : Program ((ℕ × ℕ × CToken × CToken) × EX I) Bool (prodBitEncoding WTTB (EXB eI)) BB :=
    eqNatP ((projectFirst NB _).comp (projectFirst WTTB _)) (off.comp (projectSecond WTTB _))
  let τ : Program ((ℕ × ℕ × CToken × CToken) × EX I) CToken (prodBitEncoding WTTB (EXB eI)) ctokenBits :=
    (projectSecond ctokenBits ctokenBits).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
      (projectFirst WTTB _)))
  let r1 : Program ((ℕ × ℕ × CToken × CToken) × EX I) I (prodBitEncoding WTTB (EXB eI)) eI :=
    rr.comp (projectSecond WTTB _)
  let ty : Program ((ℕ × ℕ × CToken × CToken) × ((ℕ × ℕ × CToken × CToken) × EX I)) Bool
      (prodBitEncoding WTTB (prodBitEncoding WTTB (EXB eI))) BB :=
    tokEqP ((projectSecond ctokenBits ctokenBits).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
      (projectFirst WTTB _)))) (τ.comp (projectSecond WTTB _))
  obindProgram (findP (privWT.comp rr) tx dfltWT) dfltWT
    (ifProgram (specNodeP.comp (((projectFirst NB _).comp τ).fanout (recP.comp r1))) (constant _ (optionBitEncoding NB) none)
      (obindProgram (findP (pubWT.comp r1) ty dfltWT) dfltWT
        ((optionSome NB).comp ((projectFirst NB _).comp (projectFirst WTTB _)))))

theorem privSiteOffP_eq (w : ℕ × ℕ × CToken) (z : I) :
    (privSiteOffP privWT pubWT recP).run (w, z) =
      ((privWT.run z).find? fun x => decide (x.1 = w.1)).bind fun x =>
        if Record.specNode (recP.run z) x.2.2.2.1 then none else
          ((pubWT.run z).find? fun y => y.2.2.2 == x.2.2.2).map fun y => y.1 := by
  simp only [privSiteOffP, obindProgram_run, findP_run, Program.comp_run, projectFirst_run, projectSecond_run, eqNatP_run,
    ifProgram_run, Program.fanout_run, specNodeP_run, tokEqP_run, constant_run, optionSome_run]
  congr 1
  funext x
  split
  · rfl
  · cases (pubWT.run z).find? fun y => y.2.2.2 == x.2.2.2 <;> rfl

/-- **The program of the public offsets reads the site map**, when the word nodes with their tags are printed. -/
theorem privSiteOffP_run (z : I) (r : Record) (hrec : recP.run z = r)
    (hPv : privWT.run z = Record.privWordTags Cat Ev K starts r) (hPb : pubWT.run z = Record.pubWordTags Cat K r)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (e : ℕ × ℕ × CExpr P.R.signature) :
    (privSiteOffP privWT pubWT recP).run ((e.1, e.2.1, nodeTok e.2.2), z) =
      (Record.privSiteMap Cat Ev K starts r e).map fun e' => e'.1 := by
  rw [privSiteOffP_eq, hPv, hPb, hrec]
  unfold Record.privSiteMap Record.privTagOf
  cases hx : (Record.privWordTags Cat Ev K starts r).find? (fun x => decide (x.1 = e.1)) with
  | none => rfl
  | some x =>
      simp only [Option.map_some, Option.bind_some]
      by_cases hsp : Record.specNode r x.2.2.2.1 = true
      · simp [hsp]
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        cases hy : (Record.pubWordTags Cat K r).find? (fun y => y.2.2.2 == x.2.2.2) with
        | none => rfl
        | some y =>
            obtain ⟨e', he', hget, h1, -, -⟩ := pubWordTags_node Cat K r hsQ (List.mem_of_find?_eq_some hy)
            simp only [Option.map_some, Option.bind_some, hget, h1]

variable (pubTvP : Program I (List V) eI (listBitEncoding eV)) (islValP : Program (EX I) V (EXB eI) eV)
  (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits))

/-- **The members of the word nodes of the evaluation expression**, as a program. -/
def privMembersP : Program I (List V) eI (listBitEncoding eV) :=
  mapWithProgram (wordToksP tokP) (optCase (privSiteOffP privWT pubWT recP) 0 (getDP (entProgram NB) (inProgram (inProgram pubTvP)) dV)
    islValP)

/-- **The program prints the members of the word nodes of the evaluation expression**, when the tokens of the
evaluation expression and the word nodes with their tags are printed, and `islValP` prints `islVal` at the word
nodes. -/
theorem privMembersP_run (z : I) (r : Record) (islVal : ℕ × ℕ × CExpr P.R.signature → V) (hrec : recP.run z = r)
    (htok : tokP.run z = (Record.evalWith Cat Ev K starts r).2.tokens)
    (hPv : privWT.run z = Record.privWordTags Cat Ev K starts r) (hPb : pubWT.run z = Record.pubWordTags Cat K r)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hisl : ∀ e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0,
      islValP.run ((e.1, e.2.1, nodeTok e.2.2), z) = islVal e) :
    (privMembersP dV privWT pubWT recP pubTvP islValP tokP).run z =
      Record.privMembers Cat Ev K starts dV (pubTvP.run z) islVal r := by
  rw [privMembersP, mapWithProgram_run, wordToksP_run, htok, wordToksFrom_tokens, List.map_map, Record.privMembers]
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply]
  rw [optCase_run, privSiteOffP_run Cat Ev K starts privWT pubWT recP z r hrec hPv hPb hsQ e]
  cases h : Record.privSiteMap Cat Ev K starts r e with
  | none => simpa using hisl e he
  | some e' => simp [getDP_run, entProgram_run, inProgram_run]

end Prog

end SymPlGH.Paper.Section14Record
