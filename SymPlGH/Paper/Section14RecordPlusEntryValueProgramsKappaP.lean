module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsKappaC

/-!
# The twists of the decorations of the base as a program (Section 14.10, proof of Lemma 14.23)

The kinds and the lifts of the variables of `D⁺` are read off its leaves with their right lifts (`varKinds_emitT`,
`varLifts_emitT`), so the start data of the labels (`varStart`) are read off the leaves (`varStartL`). The labels of
the letter nodes of a decorated program with their start data, and the typing table of the program at the twists of
its decorations, are programs; the first twist marked in every row (`plusKappaP`) types every node that a twist
types, for the start data `varStart` (`plusKappaP_types`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC getDP getDP_run isNatProgram isNatProgram_run singleProgram singleProgram_run)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run inProgram inProgram_run entProgram entProgram_run flatMapWithProgram
  flatMapWithProgram_run dropP dropP_run lengthProgram lengthProgram_run takeP takeP_run idxsProgram idxsProgram_run)

section Leaves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act R₀.readerCount hreaders τ) (X : CompressedExpansion R₀.signature) (ws : WordProgram) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

local notation "VV" => RT.Perms ⋊[actHom hτ.act hτ.mul] H

/-- The letter of a number. -/
def decL (a : ℕ) : Option (Fin R₀.letters) := if h : a < R₀.letters then some ⟨a, h⟩ else none

/-- The kinds of the variables of a leaf from its tokens. -/
def leafKindsT (ts : List CToken) : List (Option (Fin R₀.letters)) :=
  let t := ts.headD noTokV
  if t.1 = 0 then [none] else if t.1 = 1 then [decL t.2.1] else if t.1 = 6 then (ts.drop 1).map fun u => decL u.2.1
  else []

/-- The lifts of the readers of a leaf from its tokens and right lift. -/
def leafLiftsT (ρ : H) (ts : List CToken) : List (Option H) :=
  let t := ts.headD noTokV
  if t.1 = 0 then [none] else if t.1 = 1 then [some (((List.ofFn T.σ).getD t.2.1 1)⁻¹ * ρ)]
  else if t.1 = 6 then (List.range (ts.drop 1).length).map fun j =>
    some (letterToksPerm T ((ts.drop 1).take j) * (letterToksPerm T (ts.drop 1))⁻¹ * ρ)
  else []

theorem letterToksPerm_map : ∀ ls : List (Fin R₀.letters), letterToksPerm T (ls.map CExpr.letterTok) = wordPerm T.σ ls
  | [] => rfl
  | a :: ls => by
      simp only [List.map_cons, letterToksPerm, letterToksPerm_map ls, wordPerm_cons, CExpr.letterTok, getD_ofFn_fin]

theorem varKinds_emitT (y : List (Fin d)) : ∀ (ρ : H) (vb o : ℕ) (b : Option ℕ) (acc : VV) (rank : ℕ)
    (c : CExpr R₀.signature),
    CExpr.varKinds c = (emitT hτ code (inPC T X ws) (outPC T X ws) y ρ vb o b acc rank c).flatMap
      fun le => leafKindsT (R₀ := R₀) le.2.2.2.2
  | ρ, vb, o, b, acc, rank, .comp f g | ρ, vb, o, b, acc, rank, .tensor f g => by
      simp only [CExpr.varKinds, emitT, List.flatMap_append, ← varKinds_emitT y _ _ _ _ _ _ f,
        ← varKinds_emitT y _ _ _ _ _ _ g]
  | _, _, _, _, _, _, .occ _ => by simp [CExpr.varKinds, emitT, CExpr.tokens, leafKindsT]
  | _, _, _, _, _, _, .read a => by simp [CExpr.varKinds, emitT, CExpr.tokens, leafKindsT, decL, a.isLt]
  | _, _, _, _, _, _, .select ls => by
      simp [CExpr.varKinds, emitT, CExpr.tokens, leafKindsT, decL, CExpr.letterTok, Function.comp_def]
  | _, _, _, _, _, _, .table _ _ _ | _, _, _, _, _, _, .identity _ | _, _, _, _, _, _, .cup _
  | _, _, _, _, _, _, .cap _ => by simp [CExpr.varKinds, emitT, CExpr.tokens, leafKindsT]

theorem varLifts_emitT (y : List (Fin d)) : ∀ (ρ : H) (vb o : ℕ) (b : Option ℕ) (acc : VV) (rank : ℕ)
    (c : CExpr R₀.signature),
    varLifts T (outPC T X ws) ρ c = (emitT hτ code (inPC T X ws) (outPC T X ws) y ρ vb o b acc rank c).flatMap
      fun le => leafLiftsT (T := T) le.2.1 le.2.2.2.2
  | ρ, vb, o, b, acc, rank, .comp f g | ρ, vb, o, b, acc, rank, .tensor f g => by
      simp only [varLifts, emitT, List.flatMap_append, ← varLifts_emitT y _ _ _ _ _ _ f,
        ← varLifts_emitT y _ _ _ _ _ _ g]
  | _, _, _, _, _, _, .occ _ => by simp [varLifts, emitT, CExpr.tokens, leafLiftsT]
  | _, _, _, _, _, _, .read a => by
      simp [varLifts, emitT, CExpr.tokens, leafLiftsT, getD_ofFn_fin, permLift, outPC, outLettersC]
  | _, _, _, _, _, _, .select ls => by
      simp only [varLifts, emitT, CExpr.tokens, List.flatMap_cons, List.flatMap_nil, List.append_nil, leafLiftsT,
        List.headD_cons, show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide, ite_false, ite_true, List.drop_one,
        List.tail_cons, List.length_map]
      apply List.map_congr_left
      intro j _
      rw [← List.map_take, letterToksPerm_map, letterToksPerm_map]
      simp [permLift, outPC, outLettersC, mul_assoc]
  | _, _, _, _, _, _, .table _ _ _ | _, _, _, _, _, _, .identity _ | _, _, _, _, _, _, .cup _
  | _, _, _, _, _, _, .cap _ => by simp [varLifts, emitT, CExpr.tokens, leafLiftsT]

/-- **The start datum of a label** from the kinds and the lifts of the variables. -/
def varStartL (a₀ : Fin R₀.letters) (kinds : List (Option (Fin R₀.letters))) (lifts : List (Option H)) (lab : ℕ × ℕ) :
    H × Fin R₀.letters :=
  match kinds[lab.1]?, lifts[lab.1]? with
  | some (some a), some (some l) => (l, a)
  | _, _ => (1, a₀)

theorem varStartL_eq (y : List (Fin d)) (a₀ : Fin R₀.letters) (c : CExpr R₀.signature) :
    varStartL a₀ ((emitT hτ code (inPC T X ws) (outPC T X ws) y 1 0 0 none 1 0 c).flatMap
        fun le => leafKindsT (R₀ := R₀) le.2.2.2.2)
      ((emitT hτ code (inPC T X ws) (outPC T X ws) y 1 0 0 none 1 0 c).flatMap
        fun le => leafLiftsT (T := T) le.2.1 le.2.2.2.2) =
      varStart T (outPC T X ws) a₀ c := by
  funext lab
  rw [← varKinds_emitT hτ X ws code y, ← varLifts_emitT hτ X ws code y]
  rfl

end Leaves

/-! ## The programs -/

section Progs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) {V : Type} [Fintype V]

/-- **The kinds of the variables of the leaves**, as a program on the leaves with their regions. -/
def varKindsLP {I : Type} {eI : BitEncoding I} (lv : Program I (List (LeafE H V)) eI (listBitEncoding (leB H V))) :
    Program I (List (Option (Fin R₀.letters))) eI (listBitEncoding (optionBitEncoding (finBitEncoding R₀.letters))) :=
  let le : Program (LeafE H V × I) (LeafE H V) _ (leB H V) := entProgram _
  let ts : Program (LeafE H V × I) (List CToken) _ TB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp le)))
  let t : Program (LeafE H V × I) CToken _ ctokenBits := getDP (natProgram 0) ts noTokV
  let tag : Program (LeafE H V × I) ℕ _ NB := (projectFirst _ _).comp t
  let dl (a : Program (LeafE H V × I) ℕ _ NB) := (tokenLetterProgram R₀.letters).comp a
  flatMapWithProgram lv (ifProgram (isNatProgram tag 0) (singleProgram (constant _ _ none))
    (ifProgram (isNatProgram tag 1) (singleProgram (dl ((projectFirst _ _).comp ((projectSecond _ _).comp t))))
      (ifProgram (isNatProgram tag 6) (mapWithProgram (dropP (natProgram 1) ts)
          ((tokenLetterProgram R₀.letters).comp ((projectFirst _ _).comp ((projectSecond _ _).comp (entProgram _)))))
        (constant _ _ []))))

theorem varKindsLP_run {I : Type} {eI : BitEncoding I} (lv : Program I (List (LeafE H V)) eI (listBitEncoding (leB H V)))
    (i : I) : (varKindsLP (R₀ := R₀) lv).run i = (lv.run i).flatMap fun le => leafKindsT (R₀ := R₀) le.2.2.2.2 := by
  simp only [varKindsLP, flatMapWithProgram_run]
  congr 1
  funext le
  simp only [ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, getDP_run, natProgram_run, entProgram_run,
    singleProgram_run, constant_run, mapWithProgram_run, dropP_run, inProgram_run, tokenLetterProgram_run, leafKindsT, decL,
    tokenLetter, List.headD_eq_getD]
  by_cases h0 : (le.2.2.2.2.getD 0 noTokV).1 = 0
  · simp [h0]
  · by_cases h1 : (le.2.2.2.2.getD 0 noTokV).1 = 1
    · simp [h1]
    · by_cases h6 : (le.2.2.2.2.getD 0 noTokV).1 = 6 <;> simp [h0, h1, h6]

/-- **The lifts of the readers of the leaves**, as a program on the leaves with their regions. -/
def varLiftsLP {I : Type} {eI : BitEncoding I} (lv : Program I (List (LeafE H V)) eI (listBitEncoding (leB H V))) :
    Program I (List (Option H)) eI (listBitEncoding (optionBitEncoding (liftBits H))) :=
  let le : Program (LeafE H V × I) (LeafE H V) _ (leB H V) := entProgram _
  let ts : Program (LeafE H V × I) (List CToken) _ TB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp le)))
  let ρ : Program (LeafE H V × I) H _ (liftBits H) := (projectFirst _ _).comp ((projectSecond _ _).comp le)
  let t : Program (LeafE H V × I) CToken _ ctokenBits := getDP (natProgram 0) ts noTokV
  let tag : Program (LeafE H V × I) ℕ _ NB := (projectFirst _ _).comp t
  let lp : Program (LeafE H V × I) H _ (liftBits H) :=
    getDP ((projectFirst _ _).comp ((projectSecond _ _).comp t)) (constant _ (listBitEncoding (liftBits H)) (List.ofFn T.σ)) 1
  let rest : Program (LeafE H V × I) (List CToken) _ TB := dropP (natProgram 1) ts
  let ltp {J : Type} {eJ : BitEncoding J} (l : Program J (List CToken) eJ TB) : Program J H eJ (liftBits H) :=
    (linFold (liftBits H) ctokenBits (ltpStepP T) 0 _ (ltpStepP_size T)).comp ((constant _ _ 1).fanout l)
  let invMul : Program (H × H) H (prodBitEncoding (liftBits H) (liftBits H)) (liftBits H) :=
    ofFiniteDomain _ _ fun z => z.1⁻¹ * z.2
  let sel : Program (ℕ × (LeafE H V × I)) (Option H) _ (optionBitEncoding (liftBits H)) :=
    (optionSome _).comp ((ofFiniteDomain (prodBitEncoding (prodBitEncoding (liftBits H) (liftBits H)) (liftBits H))
      (liftBits H) fun z => z.1.1 * z.1.2⁻¹ * z.2).comp
      (((ltp (takeP (entProgram NB) (inProgram rest))).fanout (ltp (inProgram rest))).fanout (inProgram ρ)))
  flatMapWithProgram lv (ifProgram (isNatProgram tag 0) (singleProgram (constant _ _ none))
    (ifProgram (isNatProgram tag 1) (singleProgram ((optionSome _).comp (invMul.comp (lp.fanout ρ))))
      (ifProgram (isNatProgram tag 6) (mapWithProgram ((idxsProgram ctokenBits).comp rest) sel) (constant _ _ []))))

theorem varLiftsLP_run {I : Type} {eI : BitEncoding I} (lv : Program I (List (LeafE H V)) eI (listBitEncoding (leB H V)))
    (i : I) : (varLiftsLP T lv).run i = (lv.run i).flatMap fun le => leafLiftsT (T := T) le.2.1 le.2.2.2.2 := by
  simp only [varLiftsLP, flatMapWithProgram_run]
  congr 1
  funext le
  simp only [ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    getDP_run, natProgram_run, entProgram_run, singleProgram_run, constant_run, mapWithProgram_run, dropP_run, inProgram_run, takeP_run,
    optionSome_run, ofFiniteDomain_run, linFold_run, ltpStepP_run, foldl_ltpStep, mul_one, idxsProgram_run, leafLiftsT,
    List.headD_eq_getD]
  by_cases h0 : (le.2.2.2.2[0]?.getD noTokV).1 = 0
  · simp [h0]
  · by_cases h1 : (le.2.2.2.2[0]?.getD noTokV).1 = 1
    · simp [h1]
    · by_cases h6 : (le.2.2.2.2[0]?.getD noTokV).1 = 6 <;> simp [h0, h1, h6]

/-- **The labels of the letter nodes of a decorated program**, as a program. -/
def labelsP {I : Type} {eI : BitEncoding I} (P0 : Program I DecoProgram eI decoProgramBits) :
    Program I (List (ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB NB)) :=
  let cd : Program (DecoNode × I) (ℕ × ℕ × ℕ × ℕ × Bool) _ CompileProg.dCB := decoCodeProgram.comp (entProgram _)
  flatMapWithProgram P0 (ifProgram (isNatProgram ((projectFirst _ _).comp cd) 1)
    (singleProgram (((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cd))).fanout
      ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cd))))))
    (constant _ _ []))

theorem labelsP_run {I : Type} {eI : BitEncoding I} (P0 : Program I DecoProgram eI decoProgramBits) (i : I) :
    (labelsP P0).run i = decoLabelsOf (P0.run i) := by
  simp only [labelsP, flatMapWithProgram_run, decoLabelsOf, List.filterMap_eq_flatMap_toList]
  congr 1
  funext nd
  rcases nd with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | k | ⟨h, k⟩ <;>
    simp [ifProgram_run, decoCodeProgram_run, decoNodeCode, constant_run, singleProgram_run]

/-- **The start data of the labels**, as a program on the labels, the kinds and the lifts of the variables. -/
def labelStartsP {I : Type} {eI : BitEncoding I} (a₀ : Fin R₀.letters)
    (labs : Program I (List (ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB NB)))
    (kinds : Program I (List (Option (Fin R₀.letters))) eI (listBitEncoding (optionBitEncoding (finBitEncoding R₀.letters))))
    (lifts : Program I (List (Option H)) eI (listBitEncoding (optionBitEncoding (liftBits H)))) :
    Program I (List (H × Fin R₀.letters)) eI (listBitEncoding (startBits R₀ H)) :=
  let lab : Program ((ℕ × ℕ) × I) ℕ _ NB := (projectFirst _ _).comp (entProgram _)
  mapWithProgram labs ((ofFiniteDomain (prodBitEncoding (optionBitEncoding (finBitEncoding R₀.letters))
    (optionBitEncoding (liftBits H))) (startBits R₀ H) fun z => match z.1, z.2 with
      | some a, some l => (l, a)
      | _, _ => (1, a₀)).comp ((getDP lab (inProgram kinds) none).fanout (getDP lab (inProgram lifts) none)))

theorem labelStartsP_run {I : Type} {eI : BitEncoding I} (a₀ : Fin R₀.letters)
    (labs : Program I (List (ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB NB)))
    (kinds : Program I (List (Option (Fin R₀.letters))) eI (listBitEncoding (optionBitEncoding (finBitEncoding R₀.letters))))
    (lifts : Program I (List (Option H)) eI (listBitEncoding (optionBitEncoding (liftBits H)))) (i : I) :
    (labelStartsP a₀ labs kinds lifts).run i = (labs.run i).map (varStartL a₀ (kinds.run i) (lifts.run i)) := by
  simp only [labelStartsP, mapWithProgram_run]
  congr 1
  funext lab
  simp only [Program.comp_run, Program.fanout_run, ofFiniteDomain_run, getDP_run, projectFirst_run, entProgram_run, inProgram_run,
    varStartL, List.getD_eq_getElem?_getD]
  rcases (kinds.run i)[lab.1]? with _ | _ | a <;> rcases (lifts.run i)[lab.1]? with _ | _ | l <;> rfl

end Progs

/-! ## The twists of the decorations of the base -/

section PlusKappa

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) {RT : RecordDatum P.L} {G : Type}
  [Group G] [Fintype G] [DecidableEq G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)
  (a₀ : Fin P.R.letters)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- **The twists of the decorations of a decorated program**, as a program on the program, the twists of its
decorations and the leaves of `D⁺` with their regions: the first twist marked in every row of the typing table, at the
start data of the labels of its letter nodes. -/
def plusKappaP {I : Type} {eI : BitEncoding I} (P0P : Program I DecoProgram eI decoProgramBits)
    (twP : Program I (List G) eI (listBitEncoding (liftBits G)))
    (lvP : Program I (List (LeafE G VG)) eI (listBitEncoding (leB G VG))) :
    Program I (List G) eI (listBitEncoding (liftBits G)) :=
  (kappaTabProgram TL P.X letterP letter_run).comp (P0P.fanout (twP.fanout ((labelsP P0P).fanout
    (labelStartsP a₀ (labelsP P0P) (varKindsLP (R₀ := P.R) lvP) (varLiftsLP TL lvP)))))

/-- **The twists read off the program type every node that a twist types**, for the start data `varStart` of the
labels of `D⁺` (the hypothesis `hκ` of the oracle of `D⁺`). -/
theorem plusKappaP_types {I : Type} {eI : BitEncoding I} (P0P : Program I DecoProgram eI decoProgramBits)
    (twP : Program I (List G) eI (listBitEncoding (liftBits G)))
    (lvP : Program I (List (LeafE G VG)) eI (listBitEncoding (leB G VG))) (z : I) (r : Record) (y : List (Fin d))
    (hlv : lvP.run z = Record.plusLeaves Cat K TL hτ code r y) (i : ℕ) (u : G)
    (h : TypesNode TL P.X.letterOf (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r))
      (fun h => (twP.run z).getD h 1) (P0P.run z) i u) :
    TypesNode TL P.X.letterOf (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r))
      (fun h => (twP.run z).getD h 1) (P0P.run z) i
      (((plusKappaP TL hτ letterP letter_run a₀ P0P twP lvP).run z).getD i 1) := by
  have hs : (labelStartsP a₀ (labelsP P0P) (varKindsLP (R₀ := P.R) lvP) (varLiftsLP TL lvP)).run z =
      (decoLabelsOf (P0P.run z)).map (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r)) := by
    rw [labelStartsP_run, labelsP_run, varKindsLP_run, varLiftsLP_run, hlv]
    unfold Record.plusLeaves
    rw [varStartL_eq hτ P.X (Record.tws Cat K r) code y a₀ (Record.plusD Cat K r)]
  simp only [plusKappaP, Program.comp_run, Program.fanout_run, labelsP_run, hs,
    kappaTabProgram_run TL P.X letterP letter_run]
  exact kappa_types_varStart TL P.X _ (twP.run z) (P0P.run z) i u h

end PlusKappa

end SymPlGH.Paper.Section14Record
