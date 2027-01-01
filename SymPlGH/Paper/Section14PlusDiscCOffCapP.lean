module

public import SymPlGH.Paper.Section14PlusDiscCOffCap

/-!
# The coordinates of the readers of the pairings on a path, as programs (proof of Lemma 14.36)

For a program of the tokens of a symbolic disc, a program of the lengths of the words of the program of the expansion
and a program of a position `p`, the number of the coordinates `plusCapV` of the readers of the pairing at the prefix
of `p` of length `ℓ`, and the coordinate `i` among them, are programs on `(x, ℓ)` and `((x, ℓ), i)` (`capLenP`,
`capVP`): the first token of the disc at the prefix (`coTokAtP`), its coordinate and the number of labels of its paired
disc (`coSPosP`), and the polynomials of the read slots and of the coordinates of a rotation (`coRotAtP`).

* `coRotAtP`, `coCapMP`, `coCapLenP`, `coCapAtP`: the pieces, as programs;
* `capLenP`, `capVP`, `capVP_spec`: **the coordinates of the readers of every pairing of the family on the path**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
  SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (Letter Word dualLetter CExpr WordProgram CToken ctokenBits compressBits
  CompressedExpansion)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run ltP ltP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run natMulProgram natMulProgram_run entProgram
  entProgram_run inProgram inProgram_run lengthProgram lengthProgram_run eqP eqP_run takeP takeP_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run appP appP_run
  isNatProgram isNatProgram_run andBP andBP_run optCaseE optCaseE_run)

/-! ## The polynomial of the coordinates of a rotation -/

section Rot

variable {J : Type} {eJ : BitEncoding J}

/-- **The coordinate `i` of the readers of a rotation of `n` letters, as a program.** -/
def coRotAtP (nP iP : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  let c := fun k => natProgram (eI := eJ) k
  let T := addP (addP (natMulProgram (c 2) (natMulProgram nP nP)) (natMulProgram (c 14) nP)) (c 12)
  let U := fun (a : Program J ℕ eJ NB) => addP (natMulProgram (c 2) (natMulProgram a a)) (natMulProgram (c 10) a)
  let fL := fun (L : Program J ℕ eJ NB) => ifProgram (isNatProgram L 1) (c 3) (addP (natMulProgram (c 2) L) (c 3))
  let gL := fun (L : Program J ℕ eJ NB) => ifProgram (isNatProgram L 1) (c 6) (addP (natMulProgram (c 2) L) (c 6))
  let L2 := subP (natMulProgram (c 2) nP) iP
  ifProgram (ltP iP nP) (addP (fL (addP iP (c 1))) (subP T (U (addP iP (c 2)))))
    (addP (gL L2) (subP T (U (addP L2 (c 1)))))

theorem coRotAtP_run (nP iP : Program J ℕ eJ NB) (x : J) : (coRotAtP nP iP).run x = coRotAt (nP.run x) (iP.run x) := by
  simp only [coRotAtP, ifProgram_run, ltP_run, addP_run, subP_run, natMulProgram_run, natProgram_run,
    isNatProgram_run, decide_eq_true_eq, coRotAt, coFL, coGL, coT, coU]

end Rot

/-! ## The pieces read off the first token -/

section Pieces

variable {P : PlusData} {J : Type} {eJ : BitEncoding J} (lensP : Program J (List ℕ) eJ LNB)
  (tokP : Program J (DTok P) eJ (dtokBits P))

/-- The string `k` of the token, as a program. -/
def coTStrP (k : ℕ) : Program J (List SItem) eJ swBits :=
  getDP (natProgram k) ((projectFirst (listBitEncoding swBits) _).comp ((projectSecond NB _).comp tokP)) []

@[simp] theorem coTStrP_run (k : ℕ) (x : J) : (coTStrP tokP k).run x = (tokP.run x).2.1.getD k [] := by
  simp [coTStrP]

/-- The part of the token, as a program. -/
def coTPieceP : Program J (Option (SPiece P)) eJ (optionBitEncoding (spieceBits P)) :=
  (projectFirst (optionBitEncoding (spieceBits P)) _).comp ((projectSecond (listBitEncoding swBits) _).comp
    ((projectSecond NB _).comp tokP))

@[simp] theorem coTPieceP_run (x : J) : (coTPieceP tokP).run x = (tokP.run x).2.2.1 := by
  simp [coTPieceP]

/-- The length of the word of the cap at a part keeping a compressed expression, as a program. -/
def coCapExprP : Program (CExpr P.R.signature × (SPiece P × J)) (Option ℕ)
    (prodBitEncoding compressBits (prodBitEncoding (spieceBits P) eJ)) (optionBitEncoding NB) :=
  let toks := castP (listBitEncoding ctokenBits) (entProgram (eI := prodBitEncoding (spieceBits P) eJ) compressBits)
    (fun z => z.1.tokens) (fun _ => rfl)
  let hd := getDP (natProgram 0) toks ctokNil
  let tag := (projectFirst NB _).comp hd
  let port := (projectFirst NB BB).comp ((projectFirst _ _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp hd)))
  ifProgram (andBP (eqP (lengthProgram toks) (natProgram 1)) (isNatProgram tag 5))
    ((optionSome NB).comp (getDP port (inProgram (inProgram lensP)) 0)) (constant _ _ none)

theorem coCapExprP_run (e : CExpr P.R.signature) (sp : SPiece P) (x : J) :
    (coCapExprP lensP).run (e, (sp, x)) =
      if e.tokens.length = 1 ∧ (e.tokens.headD ctokNil).1 = 5 then
        some ((lensP.run x).getD (e.tokens.headD ctokNil).2.2.1.1 0) else none := by
  have hc : ∀ z : CExpr P.R.signature × (SPiece P × J),
      (castP (listBitEncoding ctokenBits) (entProgram (eI := prodBitEncoding (spieceBits P) eJ) compressBits)
        (fun z => z.1.tokens) (fun _ => rfl)).run z = z.1.tokens := fun _ => rfl
  simp only [coCapExprP, ifProgram_run, andBP_run, eqP_run, lengthProgram_run, isNatProgram_run, getDP_run,
    natProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, inProgram_run, constant_run, hc]
  generalize e.tokens = ts
  rcases ts with _ | ⟨t, _ | ⟨t', r⟩⟩
  · simp
  · by_cases h5 : t.1 = 5 <;> simp [h5, optionSome]
  · simp

/-- The length of the word of the cap at a part, as a program. -/
def coCapPartP : Program (SPiece P × J) (Option ℕ) (prodBitEncoding (spieceBits P) eJ) (optionBitEncoding NB) :=
  let sp := entProgram (eI := eJ) (spieceBits P)
  let eo := (projectFirst (optionBitEncoding compressBits) _).comp ((projectSecond NB _).comp (pieceFieldsP sp))
  optCaseE eo (coCapExprP lensP)
    (ifProgram (isNatProgram (wlenP (inProgram lensP) (pieceSrcP sp)) 2) ((optionSome NB).comp (natProgram 1))
      (constant _ _ none))

/-- **The length of the word of the cap of the pairing of the token, as a program.** -/
def coCapMP : Program J (Option ℕ) eJ (optionBitEncoding NB) :=
  optCaseE (coTPieceP tokP) (coCapPartP lensP) (constant _ _ none)

theorem coCapMP_run (x : J) : (coCapMP lensP tokP).run x = coCapM (lensP.run x) (tokP.run x) := by
  simp only [coCapMP, optCaseE_run, coTPieceP_run, coCapM]
  rcases (tokP.run x).2.2.1 with _ | sp
  · rfl
  · simp only [coCapPartP, optCaseE_run, Program.comp_run, projectFirst_run, projectSecond_run, pieceFieldsP_run,
      entProgram_run, SPiece.fields]
    rcases sp.expr with _ | e
    · simp only [ifProgram_run, isNatProgram_run, wlenP_run, inProgram_run, pieceSrcP_run, entProgram_run,
        decide_eq_true_eq, Program.comp_run, natProgram_run, constant_run]
      split_ifs <;> rfl
    · exact coCapExprP_run lensP e sp x

variable (offP subP' : Program J ℕ eJ NB)

/-- **The number of coordinates of the readers of the pairing of the token, as a program.** -/
def coCapLenP : Program J ℕ eJ NB :=
  optCaseE (coCapMP lensP tokP) (natMulProgram (natProgram 2) (entProgram NB))
    (natMulProgram (natProgram 2) (wlenP lensP (coTStrP tokP 2)))

theorem coCapLenP_run (x : J) : (coCapLenP lensP tokP).run x = coCapLen (lensP.run x) (tokP.run x) := by
  simp only [coCapLenP, optCaseE_run, coCapMP_run, coCapLen]
  rcases coCapM (lensP.run x) (tokP.run x) with _ | m
  · simp [wlenP_run]
  · simp

/-- **The coordinate `i` of the readers of the pairing of the token, as a program.** -/
def coCapAtP (iP : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  let B := addP (addP offP subP') (coIdArP (wlenP lensP (coTStrP tokP 1)))
  optCaseE (coCapMP lensP tokP)
    (inProgram (addP (addP (addP (natMulProgram (natProgram 3) iP) (natProgram 2)) B) (natProgram 4)))
    (addP (addP (coRotAtP (wlenP lensP (coTStrP tokP 2)) iP) B) (natProgram 3))

theorem coCapAtP_run (iP : Program J ℕ eJ NB) (x : J) :
    (coCapAtP lensP tokP offP subP' iP).run x =
      coCapAt (lensP.run x) (tokP.run x) (offP.run x) (subP'.run x) (iP.run x) := by
  simp only [coCapAtP, optCaseE_run, coCapMP_run, coCapAt]
  rcases coCapM (lensP.run x) (tokP.run x) with _ | m
  · simp [coRotAtP_run, wlenP_run, coIdArP_run]
  · simp [wlenP_run, coIdArP_run]

end Pieces

/-! ## The programs on the path -/

section Path

variable {P : PlusData} {I : Type} {eI : BitEncoding I} (lensP : Program I (List ℕ) eI LNB)
  (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (pathP : Program I (List Step) eI stepsBits)

/-- The prefix of the path of the given length. -/
def coQP : Program (I × ℕ) (List Step) (prodBitEncoding eI NB) stepsBits :=
  takeP (projectSecond eI NB) (pathP.comp (projectFirst eI NB))

/-- The first token of the disc at the prefix. -/
def coQTokP : Program (I × ℕ) (DTok P) (prodBitEncoding eI NB) (dtokBits P) :=
  coTokAtP (toksP.comp (projectFirst eI NB)) (coQP pathP)

/-- The coordinate of the disc at the prefix. -/
def coQOffP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB :=
  (projectFirst NB NB).comp ((optionGetD _ (0, 0)).comp
    (coSPosP (lensP.comp (projectFirst eI NB)) (toksP.comp (projectFirst eI NB)) (coQP pathP)))

/-- The number of labels of the paired disc of the disc at the prefix. -/
def coQSubP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB :=
  (projectSecond NB NB).comp ((optionGetD _ (0, 0)).comp
    (coSPosP (lensP.comp (projectFirst eI NB)) (toksP.comp (projectFirst eI NB))
      (appP (coQP pathP) (constant _ stepsBits [Step.compL]))))

/-- **The number of coordinates of the readers of the pairing at the prefix of length `ℓ` of the path, as a program
on `(x, ℓ)`.** -/
def capLenP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB :=
  coCapLenP (lensP.comp (projectFirst eI NB)) (coQTokP toksP pathP)

/-- **The coordinate `i` of the readers of the pairing at the prefix of length `ℓ` of the path, as a program on
`((x, ℓ), i)`.** -/
def capVP : Program ((I × ℕ) × ℕ) ℕ (prodBitEncoding (prodBitEncoding eI NB) NB) NB :=
  let xl := projectFirst (prodBitEncoding eI NB) NB
  coCapAtP ((lensP.comp (projectFirst eI NB)).comp xl) ((coQTokP toksP pathP).comp xl)
    ((coQOffP lensP toksP pathP).comp xl) ((coQSubP lensP toksP pathP).comp xl) (projectSecond _ NB)

end Path

/-! ## The specification -/

section Spec

variable {W A : Type}

mutual
theorem prunedFamily_false : ∀ d : Disc W A, discPrunedFamily (fun _ => false) d = d.family
  | .local p none b => by simp only [discPrunedFamily, Disc.family, bodyPrunedFamily_false b]
  | .local p (some l) b => by simp only [discPrunedFamily, Disc.family, bodyPrunedFamily_false b]
  | .wrap p X chi d => by simp only [discPrunedFamily, Disc.family, prunedFamily_false d]
  | .bend x => by simp only [discPrunedFamily, Disc.family]
  | .pairing d L Y R pp => by
      simp only [discPrunedFamily, Disc.family, prunedFamily_false d, Bool.false_eq_true, ↓reduceIte]
  | .bendFront q d x => by simp only [discPrunedFamily, Disc.family, prunedFamily_false d]

theorem bodyPrunedFamily_false : ∀ b : Body W A, bodyPrunedFamily (fun _ => false) b = b.family
  | .nil => by simp only [bodyPrunedFamily, Body.family]
  | .disc d r => by simp only [bodyPrunedFamily, Body.family, prunedFamily_false d, bodyPrunedFamily_false r]
  | .leg w r => by simp only [bodyPrunedFamily, Body.family, bodyPrunedFamily_false r]
end

/-- **The positions of the family of a disc are distinct.** -/
theorem nodup_family (d : Disc W A) : (d.family.map Prod.snd).Nodup := by
  rw [← prunedFamily_false]; exact nodup_discPrunedFamily _ d

theorem coForall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ b ∈ l', ∃ a ∈ l, R a b
  | _, _, List.Forall₂.nil, _, hb => by simp at hb
  | a :: _, b :: _, List.Forall₂.cons h t, c, hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨a, List.mem_cons_self, h⟩
      · obtain ⟨a', ha', h'⟩ := coForall₂_mem_right t c hc
        exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

variable {P : PlusData} {I : Type} {eI : BitEncoding I} (lensP : Program I (List ℕ) eI LNB)
  (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (pathP : Program I (List Step) eI stepsBits)
  {Cat : PlusCatalogue P} {ws : WordProgram} {X : CompressedExpansion P.R.signature}
  (hdual : ∀ a, P.X.letterOf (dualLetter a) = P.R.dual (P.X.letterOf a))
  {d : SDisc P} {Δ : Disc Letter (Section14Composite.Piece P)}
  {E : Σ u v, Expr P.R.signature u v} {ps : List ℕ}

/-- **The coordinates of the readers of every pairing of the family on the path**: where the tokens are those of a
symbolic disc spelling the disc `Δ`, the lengths those of the words of the program of the expansion, the flattened
term of `Δ` expands to `E` and the leaf weights are those of the expansion, for every pairing of the family of `Δ`
at a prefix `q` of the path, `capLenP` at `(x, q.length)` is the number of the coordinates `plusCapV` of its readers,
and `capVP` at `((x, q.length), i)` the coordinate `i` among them. -/
theorem capVP_spec (x : I) (hw : EcLeafW (coLW (wordLens (Cat.plusProgram ws))) X (Cat.plusProgram ws))
    (h : Cat.WordsListed ws) (hr : DRel Cat ws d Δ)
    (he : CExpr.expandVars X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) = some (E, ps))
    (hl : lensP.run x = wordLens (Cat.plusProgram ws)) (ht : toksP.run x = Disc.stoks Cat ws d)
    {q : List Step} {dd : Disc Letter (Section14Composite.Piece P)} {Lw Y Rw : Word}
    {a : Section14Composite.Piece P} (hq : (.pairing dd Lw Y Rw a, q) ∈ Δ.family) (hp : q <+: pathP.run x) :
    (capLenP lensP toksP pathP).run (x, q.length) =
        (plusCapV Cat ws hdual E.2.2 q (.pairing dd Lw Y Rw a)).length ∧
      ∀ i < (plusCapV Cat ws hdual E.2.2 q (.pairing dd Lw Y Rw a)).length,
        (capVP lensP toksP pathP).run ((x, q.length), i) =
          (plusCapV Cat ws hdual E.2.2 q (.pairing dd Lw Y Rw a)).getD i 0 := by
  -- the prefix is the position
  have hQ : (coQP pathP).run (x, q.length) = q := by
    simp only [coQP, takeP_run, projectSecond_run, Program.comp_run, projectFirst_run]
    exact (List.prefix_iff_eq_take.mp hp).symm
  -- the symbolic disc at the position
  obtain ⟨es, hes, hpos, hrel⟩ := coForall₂_mem_right (family_rel d Δ hr) _ hq
  simp only at hpos hrel
  have htok : (coQTokP toksP pathP).run (x, q.length) = (Disc.stoks Cat ws es.1).headD dtokNil := by
    rw [coQTokP, coTokAtP_run, hQ, coFamP_run _ Cat ws d (x, q.length) (by simp [ht])]
    rw [← hpos]
    exact famLook_family Cat ws (nodup_family d) hes
  -- the coordinate and the number of labels of the paired disc
  have hsub := Disc.family_sub_term (plusKinds Cat ws) Δ _ hq
  simp only at hsub
  have hoff : (coQOffP lensP toksP pathP).run (x, q.length) = offAt E.2.2 q := by
    simp only [coQOffP, Program.comp_run, projectFirst_run]
    rw [coSPosP_run _ _ (x, q.length) hw h hr he (by simp [hl]) (by simp [ht]), hQ, hsub]
    rfl
  have hsubA : (coQSubP lensP toksP pathP).run (x, q.length) = subArity E.2.2 (q ++ [Step.compL]) := by
    simp only [coQSubP, Program.comp_run, projectSecond_run]
    rw [coSPosP_run _ _ (x, q.length) hw h hr he (by simp [hl]) (by simp [ht]), appP_run, hQ, constant_run,
      Term.sub_append _ _ _ _ hsub]
    simp [Disc.term, Term.sub, optionGetD_run]
  obtain ⟨h1, h2⟩ := plusCapV_tok Cat ws hdual h E.2.2 q hrel
  refine ⟨?_, fun i hi => ?_⟩
  · rw [capLenP, coCapLenP_run, Program.comp_run, projectFirst_run, hl, htok, h1]
  · rw [h2 i hi, capVP, coCapAtP_run]
    simp only [Program.comp_run, projectFirst_run, projectSecond_run]
    rw [hl, htok, hoff, hsubA]

end Spec

end SymPlGH.Paper.Section14Record
