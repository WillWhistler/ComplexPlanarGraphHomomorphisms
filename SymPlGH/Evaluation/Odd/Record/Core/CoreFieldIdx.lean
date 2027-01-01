module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreFieldProgs
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtTables
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtSites
public import SymPlGH.Evaluation.Odd.Record.WordTabDefs
public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripSites
public import SymPlGH.Even.Direct.RouteCore.RouteCoreHandlesP

/-!
# The indices of the word tables of the outer identities and of the word subdivisions as programs

Lemma 14.36 (the word tables of the outer words of a word subdivision), Lemma 14.36.

The word table of an outer identity on a port `w` read at the right lift `ρ` is the table of the typed program at the
key of the port: the typed address of the copy of the node at its lift, the orientation, `ρ`, the member `1`, the column
and the class, among the tables after a base (`tabIdx`). As a program it reads the port off the token of the identity
and the lift of the copy off a program (`idIdxFP`, `idIdxFP_run`). The word table of a word subdivision is the table of
the column and the class in the block of the key of its offset among the sites of the core (`coreWtIdx` at
`coreWtKeyOf`); as a program it reads the base, the bound and the sites off programs (`wtIdxFP`, `wtIdxFP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr CToken ctokenBits liftBits idTok typedAddr typedAddrProgram typedAddrProgram_run)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natMulProgram natMulProgram_run)
open EvenProg (addP addP_run isNatProgram isNatProgram_run)

/-! ## The word tables of the outer identities -/

section Ident

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type}
  [Group H] [Fintype H] {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type}
  {nH nG : ℕ} (eH : H ≃ Fin nH) (eG : G ≃ Fin nG) (m₁ : G) {I : Type} {eI : BitEncoding I}
  (L0P lenP : Program I ℕ eI NB) (tokP : Program I CToken eI ctokenBits) (lftP ρP : Program I H eI (liftBits H))
  (colP : Program I (Fin M.blocks) eI (finBitEncoding M.blocks))
  (KP : Program I (Fin VC.classes) eI (finBitEncoding VC.classes))

/-- **The index of the word table of an outer identity, as a program** (Lemma 14.36): at a token of an identity on a
port of a node below the bound read by `lenP`, the table after the base read by `L0P` of the typed address of the port
at the lift read by `lftP`, the orientation of the port, the right lift, the member `m₁`, the column and the class; `0`
at every other token. -/
def idIdxFP : Program I ℕ eI NB :=
  ifProgram (EvenProg.andBP (isNatProgram ((projectFirst _ _).comp tokP) 3) (EvenProg.ltP ((projectFirst _ _).comp
      ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp tokP)))) lenP))
    (addP (addP L0P (natMulProgram ((typedAddrProgram H).comp (((projectFirst _ _).comp ((projectFirst _ _).comp
        ((projectSecond _ _).comp ((projectSecond _ _).comp tokP)))).fanout lftP))
        (constant _ NB (tabWidth VC nH nG))))
      ((ofFiniteDomain (prodBitEncoding BB (prodBitEncoding (liftBits H)
          (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding VC.classes)))) NB
          fun z : Bool × H × Fin M.blocks × Fin VC.classes =>
            (tabKeyEquiv VC eH eG (z.1, z.2.1, m₁, z.2.2.1, z.2.2.2) : ℕ)).comp
        (((projectSecond _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
          tokP)))).fanout (ρP.fanout (colP.fanout KP)))))
    (constant _ NB 0)

/-- **The program reads the word table of an outer identity**: at the token of an identity on the port `w` of a node
below the bound, the table `tabIdx` at the typed address of `w` at the lift read by `lftP`; `0` otherwise. -/
theorem idIdxFP_run (i : I) (w : ℕ × Bool) (htok : tokP.run i = idTok w) :
    (idIdxFP VC eH eG m₁ L0P lenP tokP lftP ρP colP KP).run i =
      if w.1 < lenP.run i then
        tabIdx VC eH eG (L0P.run i) (typedAddr w.1 (lftP.run i)) w.2 (ρP.run i) m₁ (colP.run i) (KP.run i)
      else 0 := by
  by_cases hw : w.1 < lenP.run i
  · simp only [idIdxFP, ifProgram_run, EvenProg.andBP_run, isNatProgram_run, EvenProg.ltP_run, Program.comp_run,
      projectFirst_run, projectSecond_run, htok, hw, decide_true, Bool.and_self, ↓reduceIte, addP_run,
      natMulProgram_run, Program.fanout_run, typedAddrProgram_run, constant_run, ofFiniteDomain_run, tabIdx]
  · simp only [idIdxFP, ifProgram_run, EvenProg.andBP_run, isNatProgram_run, EvenProg.ltP_run, Program.comp_run,
      projectFirst_run, projectSecond_run, htok, hw, decide_true, decide_false, Bool.and_false, ↓reduceIte,
      constant_run, Bool.false_eq_true]

end Ident

/-! ## The word tables of the word subdivisions -/

section Strip

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type}
  [Group H] [Fintype H] {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M)
  {eG : BitEncoding (ℕ × Bool)} {I : Type} {eI : BitEncoding I} (nt : ℕ) (bP mWP offP : Program I ℕ eI NB)
  (sitesP : Program I (List (ℕ × H × (ℕ × Bool) × ℕ)) eI (listBitEncoding (stripSiteBits (H := H) eG)))
  (colP : Program I (Fin M.blocks) eI (finBitEncoding M.blocks))
  (KP : Program I (Fin VC.classes) eI (finBitEncoding VC.classes))

omit [Group H] [Fintype H] in
/-- The key of a word subdivision is the first index of its offset among the offsets of the sites. -/
theorem coreWtKeyOf_eq_idxOf {n' : ℕ} {S : CouponSignature n'} (sites : List (ℕ × H × (ℕ × Bool) × ℕ)) (c : CExpr S)
    (off : ℕ) (ρ : H) : coreWtKeyOf sites c off ρ = (sites.map Prod.fst).idxOf off := by
  unfold coreWtKeyOf
  induction sites with
  | nil => rfl
  | cons e l ih =>
      rw [List.findIdx_cons, List.map_cons, List.idxOf_cons, ih]

/-- **The index of the word table of a word subdivision, as a program** (Lemma 14.36): after the base read by `bP`, the
block of the key of the offset read by `offP` among the sites read by `sitesP`, the agreements and the diagonal of at
most the bound read by `mWP`, the table of the column and the class. -/
def wtIdxFP : Program I ℕ eI NB :=
  addP (addP bP (natMulProgram ((firstIndexFramedList NB).comp (offP.fanout
      ((mapFramedList (projectFirst _ _)).comp sitesP))) (addP (addP mWP (constant _ NB 1)) (constant _ NB nt))))
    (addP (addP mWP (constant _ NB 1))
      ((ofFiniteDomain (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding VC.classes)) NB
        fun z : Fin M.blocks × Fin VC.classes => coreWtTOf z.1 z.2).comp (colP.fanout KP)))

/-- **The program reads the word table of a word subdivision** (`coreWtIdx` at the key `coreWtKeyOf` of the sites
and the table `coreWtTOf`). -/
theorem wtIdxFP_run {S : CouponSignature n} (i : I) (c : CExpr S) (ρ s : H) :
    (wtIdxFP VC nt bP mWP offP sitesP colP KP).run i =
      coreWtIdx VC (bP.run i) (mWP.run i) nt (coreWtKeyOf (sitesP.run i)) coreWtTOf c (offP.run i) ρ s (colP.run i)
        (KP.run i) := by
  simp only [coreWtIdx, coreWtKeyOf_eq_idxOf, wtIdxFP, addP_run, natMulProgram_run, Program.comp_run, Program.fanout_run,
    constant_run, ofFiniteDomain_run,
    firstIndexFramedList_run, mapFramedList_run, coreWtWidth]
  rfl

end Strip

end SymPlGH.Evaluation.Odd.Record
