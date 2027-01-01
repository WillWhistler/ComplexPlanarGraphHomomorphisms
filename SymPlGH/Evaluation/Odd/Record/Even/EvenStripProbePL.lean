module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripPassLP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripProbeP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyedPL

/-!
# The strip handle at lifted frames as a program

Lemma 14.37, at the lifts of the letters (Lemmas 13.25 and 14.24).

At a word subdivision whose oracle value is a node of the decorated program of the base followed by a second
reference, the decorated strip handle at the lifts at ports of at most `KQ` letters (`stripSHKL`) is the stored value
at the lifts of the node applied to the entries of the child. The program of the handle (`stripVPKL`) reads, at the
frame at the lifts of the coupon of the subdivision:

* through the frame seen at the typed datum (`adaptLP`): the node, the orientation and the members of the two
  references off the tokens of the oracle value, the length of the node off the context of the base, the label of the
  frame, the root of the composite off the records, and the port word of the coupon off the windows `uW` of the
  untyped word program;
* off the records at the lifts: the permutations of the outputs of the child, of the identity after it and of the
  composite, and the top label of the child at its right lift;
* the start lift of the reference off the table of the permutations of the words (`annTok`);
* the tables of the pass at the lifts at the top label of the child (`stripPassPL`), read at the key of the node.

On an environment at the lifts of an expression, the program is the handle at every subdivision (`stripVPKL_run_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion DecoProgram DecoNode Letter Word portWordAt eraseDecorated
  liftBits liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB RB WInfo wIsB ifProgram ifProgram_run portBW windowsOf)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Lists of lifts -/

section Perm

variable {n : ℕ} {H : Type} [Group H] [Fintype H]

omit [Fintype H] in
/-- The product of a word under `σ` is the list product of the mapped word. -/
theorem wordPerm_eq_listPerm (σ : Fin n → H) : ∀ w : List (Fin n),
    wordPerm σ w = SymPlGH.Record.Direct.listPerm (w.map σ)
  | [] => rfl
  | a :: w => by
      simp only [wordPerm_cons, List.map_cons, SymPlGH.Record.Direct.listPerm, wordPerm_eq_listPerm σ w]

/-- **The permutation of a word**, as a program. -/
def wordPermProgram (σ : Fin n → H) : Program (List (Fin n)) H (listBitEncoding (finBitEncoding n)) (liftBits H) :=
  (SymPlGH.Record.Direct.permFoldProgram (H := H)).comp ((constant _ (liftBits H) 1).fanout
    (mapFramedList (ofFiniteDomain (finBitEncoding n) (liftBits H) σ)))

/-- The program of the word product returns `wordPerm`. -/
theorem wordPermProgram_run (σ : Fin n → H) (w : List (Fin n)) : (wordPermProgram σ).run w = wordPerm σ w := by
  simp only [wordPermProgram, Program.comp_run, Program.fanout_run, constant_run, mapFramedList_run,
    SymPlGH.Record.Direct.permFoldProgram_run, mul_one, wordPerm_eq_listPerm]
  rfl

end Perm

/-! ## The steps of the ports at the lifts and the lift of the far identity -/

section Steps

variable {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] (lift : Fin R₀.letters → H)
  (far dualL : Fin R₀.letters → Fin R₀.letters)
  (nextPortP : Program (Fin R₀.letters × List (Fin R₀.letters)) (List (Fin R₀.letters))
    (prodBitEncoding (finBitEncoding R₀.letters) (listBitEncoding (finBitEncoding R₀.letters)))
    (listBitEncoding (finBitEncoding R₀.letters)))

local notation "PB0" => listBitEncoding (finBitEncoding R₀.letters)

/-- **One letter on the port with the permutations of the far word and of the reversed dual word**, as a program
(`stripLiftStep`). -/
def stepLPs : Program (Fin R₀.letters × (List (Fin R₀.letters) × H × H)) (List (Fin R₀.letters) × H × H)
    (prodBitEncoding (finBitEncoding R₀.letters) (portLBits PB0 H)) (portLBits PB0 H) :=
  let a : Program (Fin R₀.letters × (List (Fin R₀.letters) × H × H)) (Fin R₀.letters)
      (prodBitEncoding (finBitEncoding R₀.letters) (portLBits PB0 H)) (finBitEncoding R₀.letters) := projectFirst _ _
  let Q : Program (Fin R₀.letters × (List (Fin R₀.letters) × H × H)) (List (Fin R₀.letters))
      (prodBitEncoding (finBitEncoding R₀.letters) (portLBits PB0 H)) PB0 :=
    (projectFirst _ _).comp (projectSecond _ _)
  let p : Program (Fin R₀.letters × (List (Fin R₀.letters) × H × H)) H
      (prodBitEncoding (finBitEncoding R₀.letters) (portLBits PB0 H)) (liftBits H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let q : Program (Fin R₀.letters × (List (Fin R₀.letters) × H × H)) H
      (prodBitEncoding (finBitEncoding R₀.letters) (portLBits PB0 H)) (liftBits H) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  (nextPortP.comp (a.fanout Q)).fanout
    ((SymPlGH.Record.Direct.mulHProgram.comp
        (((ofFiniteDomain (finBitEncoding R₀.letters) (liftBits H) fun x => lift (far x)).comp a).fanout p)).fanout
      (SymPlGH.Record.Direct.mulHProgram.comp
        (q.fanout ((ofFiniteDomain (finBitEncoding R₀.letters) (liftBits H) fun x => lift (dualL x)).comp a))))

/-- The program of the lifted port step returns the lifted step at the given next-port function. -/
theorem stepLPs_run {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
    (hnext : ∀ a Q, nextPortP.run (a, Q) = nextPort a Q) (a : Fin R₀.letters) (x : List (Fin R₀.letters) × H × H) :
    (stepLPs lift far dualL nextPortP).run (a, x) =
      stripLiftStep nextPort (fun a _ => far a) (fun a _ => dualL a) lift a x := by
  simp [stepLPs, stripLiftStep, hnext, SymPlGH.Record.Direct.mulHProgram]

/-- **The lift of the far identity of a letter at the lifts**, as a program: `lam⁻¹ * leftLift lift (Q' ++ [d]) ρ`
for the next port `Q'` and the dual letter `d`. -/
def muPs : Program (Fin R₀.letters × List (Fin R₀.letters) × H × H) H
    (prodBitEncoding (finBitEncoding R₀.letters) (prodBitEncoding PB0 (liftPairBits H))) (liftBits H) :=
  let E := prodBitEncoding (finBitEncoding R₀.letters) (prodBitEncoding PB0 (liftPairBits H))
  let a : Program (Fin R₀.letters × List (Fin R₀.letters) × H × H) (Fin R₀.letters) E (finBitEncoding R₀.letters) :=
    projectFirst _ _
  let Q : Program (Fin R₀.letters × List (Fin R₀.letters) × H × H) (List (Fin R₀.letters)) E PB0 :=
    (projectFirst _ _).comp (projectSecond _ _)
  let lam : Program (Fin R₀.letters × List (Fin R₀.letters) × H × H) H E (liftBits H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let ρ : Program (Fin R₀.letters × List (Fin R₀.letters) × H × H) H E (liftBits H) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let wp : Program (Fin R₀.letters × List (Fin R₀.letters) × H × H) H E (liftBits H) :=
    (wordPermProgram lift).comp (nextPortP.comp (a.fanout Q))
  let dl : Program (Fin R₀.letters × List (Fin R₀.letters) × H × H) H E (liftBits H) :=
    (ofFiniteDomain (finBitEncoding R₀.letters) (liftBits H) fun x => lift (dualL x)).comp a
  (ofFiniteDomain (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H) (liftPairBits H))) (liftBits H)
    fun z : H × H × H × H => z.1⁻¹ * ((z.2.1 * z.2.2.1)⁻¹ * z.2.2.2)).comp (lam.fanout (dl.fanout (wp.fanout ρ)))

/-- The program of the lift correction returns `lam⁻¹` times the left lift of the next port followed by the dual
letter. -/
theorem muPs_run {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
    (hnext : ∀ a Q, nextPortP.run (a, Q) = nextPort a Q) (a : Fin R₀.letters) (Q : List (Fin R₀.letters))
    (lam ρ : H) :
    (muPs lift dualL nextPortP).run (a, Q, lam, ρ) =
      lam⁻¹ * leftLift lift ((fun Q => Q) (nextPort a Q) ++ [(fun a _ => dualL a) a Q]) ρ := by
  simp only [muPs, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ofFiniteDomain_run,
    wordPermProgram_run, hnext, leftLift, wordPerm_append, wordPerm_cons, wordPerm_nil, one_mul]

end Steps

/-! ## The program -/

section Program

variable (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Group H] [Fintype H] [DecidableEq H] (d : ℕ) (Pt : ProbeTables M hsize Λ val) (KQ : ℕ)
  (T : LiftedLetters RT R₀.letters H) (un : Fin RT.letters → Fin R₀.letters) (act : H → RT.Perms → RT.Perms)
  {readers : Fin R₀.letters → ℕ} (eS : BitEncoding (Σ b : Fin R₀.letters, Fin (readers b)))
  (lift : Fin R₀.letters → H) (far dualL : Fin R₀.letters → Fin R₀.letters)
  (letterP₀ : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  (nextPortP : Program (Fin R₀.letters × List (Fin R₀.letters)) (List (Fin R₀.letters))
    (prodBitEncoding (finBitEncoding R₀.letters) (listBitEncoding (finBitEncoding R₀.letters)))
    (listBitEncoding (finBitEncoding R₀.letters)))
  (wlP : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  (sFP sDP : Program (Σ a : Fin RT.letters, Fin (RT.readerCount a)) (Σ b : Fin R₀.letters, Fin (readers b)) slotBits
    eS)
  (gateELP : Program (Fin R₀.letters × List (Fin R₀.letters) × H × RT.Perms × H) Pt.LEntry
    (prodBitEncoding (finBitEncoding R₀.letters) (prodBitEncoding (listBitEncoding (finBitEncoding R₀.letters))
      (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))))) (plBits Pt LB))
  (idELP : Program ((Σ b : Fin R₀.letters, Fin (readers b)) × RT.Perms × H × H × Fin M.blocks) Pt.Entry
    (prodBitEncoding eS (prodBitEncoding permsBits (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H)
      (finBitEncoding M.blocks))))) (peBits Pt LB))
  (idLELP : Program (List (Fin R₀.letters) × H × RT.Perms × H) Pt.LEntry
    (prodBitEncoding (listBitEncoding (finBitEncoding R₀.letters)) (prodBitEncoding (liftBits H)
      (prodBitEncoding permsBits (liftBits H)))) (plBits Pt LB)) (WG WI : ℕ)
  (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB)

local notation "IL" => LInL Tb Gl R₀ H d
local notation "XL" => linLBits Tb LB Gl R₀ H d
local notation "PB0" => listBitEncoding (finBitEncoding R₀.letters)

/-- The frame at the lifts seen at the typed datum. -/
abbrev adS : Program IL (LIn Tb Gl d) XL (linBits Tb LB Gl d) := adaptLP Tb LB Gl R₀ H d uW

/-- The letters of the port word of the coupon at the frame, off the windows `uW`. -/
def stripQPL : Program IL (List (Fin R₀.letters)) XL PB0 :=
  (mapFramedList letterP₀).comp ((wGet Tb LB Gl (stripPortProgram Tb LB Gl d KQ)).comp (adS Tb LB Gl R₀ H d uW))

/-- The permutation of the output word of the subterm at a position computed by a program, off the records at the
lifts. -/
def outAtPL (p : Program IL ℕ XL NB) : Program IL H XL (liftBits H) :=
  (liftOutPP (elLRecs Tb LB Gl R₀ H d)).comp ((projectFirst _ _).fanout p)

/-- The root of the composite of the subdivision at the frame. -/
def rootPL : Program IL ℕ XL NB := (stripRootProgram Tb LB Gl d).comp (adS Tb LB Gl R₀ H d uW)

/-- The right lift of the identity after the child of the subdivision at the frame. -/
def rho₂PL : Program IL H XL (liftBits H) :=
  permLiftProgram.comp ((outAtPL Tb LB Gl R₀ H d (subP (rootPL Tb LB Gl R₀ H d uW) (constant _ NB 3))).fanout
    ((projectFirst _ _).comp (liftTwProgram Tb LB Gl R₀ H d)))

/-- The top label of the child of the subdivision at the frame at its right lift, off the records at the lifts. -/
def topPL : Program IL RT.Perms XL permsBits :=
  (liftTopProgram (elLRecs Tb LB Gl R₀ H d)).comp ((projectFirst _ _).fanout
    ((subP (rootPL Tb LB Gl R₀ H d uW) (constant _ NB 4)).fanout (rho₂PL Tb LB Gl R₀ H d uW)))

/-- The left lift of the output of the child of the subdivision at the frame. -/
def lamPL : Program IL H XL (liftBits H) :=
  permLiftProgram.comp ((outAtPL Tb LB Gl R₀ H d (subP (rootPL Tb LB Gl R₀ H d uW) (constant _ NB 4))).fanout
    (rho₂PL Tb LB Gl R₀ H d uW))

/-- The start lift of the first reference of the oracle value at the frame, off the table of the permutations of the
words. -/
def refLPL : Program IL H XL (liftBits H) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((SymPlGH.Record.Direct.annTokProgram T un).comp
    (((oTokProgram Tb LB Gl d 0).comp (adS Tb LB Gl R₀ H d uW)).fanout
      ((elTabProgram Tb LB Gl R₀ H d).comp (projectFirst _ _)))))

/-- The far member of the key at a top label of the child: the member of the first reference moved by the top label at
the left lift of the output carried to the start lift of the reference. -/
def farMemberPL (tC : RT.Perms) : Program IL RT.Perms XL permsBits :=
  permMulProgram.comp (((ofFiniteDomain (prodBitEncoding (liftBits H) permsBits) permsBits fun p : H × RT.Perms =>
      act p.1 p.2).comp ((SymPlGH.Record.Direct.mulHProgram.comp
        ((SymPlGH.Record.Direct.invHProgram.comp (refLPL Tb LB Gl R₀ H d T un uW)).fanout
          (permLiftProgram.comp ((outAtPL Tb LB Gl R₀ H d (rootPL Tb LB Gl R₀ H d uW)).fanout
            ((projectFirst _ _).comp (liftTwProgram Tb LB Gl R₀ H d)))))).fanout (constant _ permsBits tC))).fanout
    ((tokMember (oTokProgram Tb LB Gl d 0)).comp (adS Tb LB Gl R₀ H d uW)))

/-- **The key of the stored value at the lifts** at a top label of the child and a column. -/
def stripKeyPL (tC : RT.Perms) (c : Fin M.blocks) :
    Program IL (SKeyL RT M H (List (Fin R₀.letters))) XL (skeyLBits RT M PB0 H) :=
  ((tokOrient (oTokProgram Tb LB Gl d 0)).comp (adS Tb LB Gl R₀ H d uW)).fanout
    ((farMemberPL Tb LB Gl R₀ H d T un act uW tC).fanout
      (((tokMember (mateTokProgram Tb LB Gl d)).comp (adS Tb LB Gl R₀ H d uW)).fanout
        ((stripQPL Tb LB Gl R₀ H d KQ letterP₀ uW).fanout ((lamPL Tb LB Gl R₀ H d uW).fanout
          (((projectFirst _ _).comp (liftTwProgram Tb LB Gl R₀ H d)).fanout
            (((lH Tb LB Gl d).comp (adS Tb LB Gl R₀ H d uW)).fanout
              (((projectSecond _ _).comp (liftTwProgram Tb LB Gl R₀ H d)).fanout
                (constant _ (finBitEncoding M.blocks) c))))))))

/-- **The tables of the pass at the lifts at a top label of the child**, computed at the frame from the context of the
base. -/
def stripTabsPL (tC : RT.Perms) : Program IL (List (NTab Pt (List (Fin R₀.letters) × H × H))) XL
    (listBitEncoding (ntabBits Pt LB (portLBits PB0 H))) :=
  ((stripPassPL Pt LB (finBitEncoding R₀.letters) PB0 (qWords R₀ KQ) eS tC (stepLPs lift far dualL nextPortP) wlP sFP
    sDP gateELP idELP (muPs lift dualL nextPortP) WG WI).comp
    (((lC Tb LB Gl d).fanout (lSl Tb LB Gl d)).fanout ((projectFirst _ _).comp (lC Tb LB Gl d)))).comp
    (adS Tb LB Gl R₀ H d uW)

/-- **The stored value of the identity of the port of the coupon at the frame at the lifts**, at its right lift, label
and twist and a column (`compLVal`). -/
def stripIdValPL (c : Fin M.blocks) : Program IL (StripVal Pt) XL (svBits Pt LB) :=
  let e : Program IL Pt.LEntry XL (plBits Pt LB) := idLELP.comp ((stripQPL Tb LB Gl R₀ H d KQ letterP₀ uW).fanout
    (((projectFirst _ _).comp (liftTwProgram Tb LB Gl R₀ H d)).fanout (((lH Tb LB Gl d).comp (adS Tb LB Gl R₀ H d uW)).fanout
      ((projectSecond _ _).comp (liftTwProgram Tb LB Gl R₀ H d)))))
  let compAt (y : Pt.Entry) : Program IL Pt.Entry XL (peBits Pt LB) :=
    (pCompEP Pt LB).comp (e.fanout (constant _ (peBits Pt LB) y))
  (constant _ (finBitEncoding M.blocks) c).fanout ((compAt none).fanout ((compAt (some none)).fanout
    (tableFixedPrograms XL (peBits Pt LB) fun r => compAt (some (some (1, r))))))

/-- The stored value at the lifts at a top label of the child and a column: the value of the node of the oracle value
at its key, the stored value of the identity of the port at a node of the empty word, undefined off the reference shape
or off the ports of at most `KQ` letters. -/
def stripColPL (tC : RT.Perms) (c : Fin M.blocks) : Program IL (StripVal Pt) XL (svBits Pt LB) :=
  ifProgram ((andTP (stripKeyOKP Tb LB Gl d) (wSome Tb LB Gl (stripPortProgram Tb LB Gl d KQ))).comp (adS Tb LB Gl R₀ H d uW))
    (ifProgram ((stripEmptyProgram Tb LB Gl d).comp (adS Tb LB Gl R₀ H d uW))
      (stripIdValPL Tb LB Gl R₀ H d Pt KQ letterP₀ idLELP uW c)
      (svLookLP Pt LB PB0 (qWords R₀ KQ)
        (stripTabsPL Tb LB Gl R₀ H d Pt KQ eS lift far dualL nextPortP wlP sFP sDP gateELP idELP WG WI uW tC)
        ((tokNode (oTokProgram Tb LB Gl d 0)).comp (adS Tb LB Gl R₀ H d uW))
        (stripKeyPL Tb LB Gl R₀ H d KQ T un act letterP₀ uW tC c)))
    (constant _ (svBits Pt LB) (undefVal Pt c))

/-- **The strip handle at lifted frames as a program** (Lemma 14.37): at the frame of the
coupon of a word subdivision, the stored values at the lifts of the node of its oracle value at every column, at the
top label of the child at its right lift. -/
def stripVPKL : Program IL (Fin M.blocks → StripVal Pt) XL (svColBits Pt LB) :=
  permCaseProgram (topPL Tb LB Gl R₀ H d uW) fun tC =>
    tableFixedPrograms XL (svBits Pt LB) fun c =>
      stripColPL Tb LB Gl R₀ H d Pt KQ T un act eS lift far dualL letterP₀ nextPortP wlP sFP sDP gateELP idELP idLELP
        WG WI uW tC c

omit [Group H] in
/-- The program of the identity strip value at lifted frames returns the composition value of the lifted identity
entry of the port word at the column. -/
theorem stripIdValPL_run (c : Fin M.blocks) (x : IL) :
    (stripIdValPL Tb LB Gl R₀ H d Pt KQ letterP₀ idLELP uW c).run x =
      compLVal Pt (idLELP.run (((portBW KQ (uW.run x.1) (tokAt x.1.1.1.1 x.2.2.1).2.2.1).getD []).map letterP₀.run,
        x.2.2.2.2.2.1.1, x.2.2.2.2.2.1.2.1, x.2.2.2.2.2.1.2.2)) c := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [stripIdValPL, compLVal, stripQPL, stripPortProgram, wGet_run, portP_run, mapFramedList_run, lH_run, adaptEnv]
  · simp [stripIdValPL, compLVal, stripQPL, stripPortProgram, wGet_run, portP_run, mapFramedList_run, lH_run, adaptEnv]
  · funext r
    simp [stripIdValPL, compLVal, stripQPL, stripPortProgram, wGet_run, portP_run, mapFramedList_run, lH_run, adaptEnv,
      tableFixedPrograms_run_fun]

/-- **The program at an input**: the stored value at the lifts of the node of the oracle value at its key, at the top
label of the child read off the records at the lifts, where the oracle value has the reference shape and the port word
at most `KQ` letters; at a node of the empty word, the stored value of the identity of the port at the frame. -/
theorem stripVPKL_run (x : IL) :
    (stripVPKL Tb LB Gl R₀ H d Pt KQ T un act eS lift far dualL letterP₀ nextPortP wlP sFP sDP gateELP idELP idLELP WG
        WI uW).run x =
      fun c => if (stripRefKey (otAt x.1.2.2.2.2.1 x.2.2.2.2.1)).isSome = true ∧
          (portBW KQ (uW.run x.1) (tokAt x.1.1.1.1 x.2.2.1).2.2.1).isSome = true then
        if ((otAt x.1.2.2.2.2.1 x.2.2.2.2.1).getD 0 default).1 = 0 ∨
          (x.1.2.2.1.1.1.2.1).getD ((otAt x.1.2.2.2.2.1 x.2.2.2.2.1).getD 0 default).2.2.1 0 = 0 then
          compLVal Pt (idLELP.run (((portBW KQ (uW.run x.1) (tokAt x.1.1.1.1 x.2.2.1).2.2.1).getD []).map
            letterP₀.run, x.2.2.2.2.2.1.1, x.2.2.2.2.2.1.2.1, x.2.2.2.2.2.1.2.2)) c
        else svLookL Pt (qWords R₀ KQ) ((stripTabsPL Tb LB Gl R₀ H d Pt KQ eS lift far dualL nextPortP wlP sFP sDP
            gateELP idELP WG WI uW ((topPL Tb LB Gl R₀ H d uW).run x)).run x)
          ((otAt x.1.2.2.2.2.1 x.2.2.2.2.1).getD 0 default).2.2.1
          (((otAt x.1.2.2.2.2.1 x.2.2.2.2.1).getD 0 default).2.2.2.2,
            (farMemberPL Tb LB Gl R₀ H d T un act uW ((topPL Tb LB Gl R₀ H d uW).run x)).run x,
            ((otAt x.1.2.2.2.2.1 x.2.2.2.2.1).getD (stripMate (otAt x.1.2.2.2.2.1 x.2.2.2.2.1)) default).2.2.2.1,
            ((portBW KQ (uW.run x.1) (tokAt x.1.1.1.1 x.2.2.1).2.2.1).getD []).map letterP₀.run,
            (lamPL Tb LB Gl R₀ H d uW).run x, x.2.2.2.2.2.1.1, x.2.2.2.2.2.1.2.1, x.2.2.2.2.2.1.2.2, c)
      else undefVal Pt c := by
  funext c
  rw [stripVPKL, permCaseProgram_run, tableFixedPrograms_run_fun]
  simp only [stripColPL, ifProgram_run, Program.comp_run, adaptLP_run, andTP_run, stripKeyOKP_run, mateTokProgram_run, oTokProgram,
    stripKeyPL, stripQPL, stripPortProgram, svLookLP_run, Program.fanout_run, constant_run,
    tokNode_run, tokOrient_run, tokMember_run, getDP_run, orTP_run, wSome_run, wGet_run,
    portP_run, mapFramedList_run, lH_run, stripEmptyProgram_run, stripIdValPL_run, liftTwProgram_run, decide_eq_true_eq,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, stripRefKey_isSome]
  simp only [adaptEnv, projectFirst_run, projectSecond_run]
  exact if_congr Iff.rfl rfl rfl

/-! ### The pieces read on the environment of an expression -/

omit [Group H] [Fintype H] [DecidableEq H] in
/-- Erasing the records does not change the root of a strip node. -/
theorem stripRoot_map_eraseARec (recs : List (ARec R₀.Perms)) (p : ℕ) :
    stripRoot (recs.map (eraseARec (RT := RT) R₀)) p = stripRoot recs p := by
  unfold stripRoot
  rw [List.map_map]
  rfl

variable {c : CExpr R₀.signature} {P₀ : DecoProgram} {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (X : CompressedExpansion R₀.signature) (code : RT.Perms ↪ Fin d) {y : List (Fin d)} {e : WEnvL Tb Gl R₀ H d}
  {l : ℕ} {s₀ t w₁ w₂ : ℕ × Bool} {C : CExpr R₀.signature} {q v : ℕ}

include code₀ in
omit [Group H] in
/-- At a strip node of the elimination, the root program at lifted frames returns the root of the node. -/
theorem rootPL_run_eq (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    (hs : SubAt c 0 0 (.comp (.table l s₀ t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v)
    (k off : ℕ) (st : LiftSt H RT.Perms) (σ : List (Tok RT × (H × H))) :
    (rootPL Tb LB Gl R₀ H d uW).run (e, (k, q, v, off, st, σ)) =
      rootAt q (CExpr.comp (.table l s₀ t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) := by
  simp only [rootPL, Program.comp_run, adaptLP_run, stripRootProgram_run, adaptEnv]
  rw [stripRoot_map_eraseARec, hrecs]
  exact stripRoot_recsOf code₀ _ [] hs

/-- The root of the inner expression `C` of a strip node lies four tokens before the root of the node. -/
theorem posC_eq (C : CExpr R₀.signature) (q : ℕ) :
    rootAt q (CExpr.comp (.table l s₀ t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) - 4 =
      rootAt (q + 2) C := by
  have := tokens_length_pos C
  simp [rootAt, CExpr.tokens]
  omega

/-- The root of the closing identity of a strip node lies three tokens before the root of the node. -/
theorem posI_eq (C : CExpr R₀.signature) (q : ℕ) :
    rootAt q (CExpr.comp (.table l s₀ t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) - 3 =
      rootAt (q + 2 + C.tokens.length) (CExpr.identity (S := R₀.signature) w₂) := by
  have := tokens_length_pos C
  simp [rootAt, CExpr.tokens]
  omega

/-- The inner expression of a strip node is a subexpression two tokens later at the same variables. -/
theorem subAt_child (hs : SubAt c 0 0 (.comp (.table l s₀ t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v) :
    SubAt c 0 0 C (q + 2) v := by
  have := hs.compR.tens_r.tens_l
  simpa [CExpr.tokens, nVars, CExpr.varKinds, Nat.add_assoc] using this

/-- The closing identity of a strip node is a subexpression after the tokens and variables of the inner expression. -/
theorem subAt_ident (hs : SubAt c 0 0 (.comp (.table l s₀ t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v) :
    SubAt c 0 0 (CExpr.identity (S := R₀.signature) w₂) (q + 2 + C.tokens.length) (v + nVars C) := by
  have := hs.compR.tens_r.tens_r
  simpa [CExpr.tokens, nVars, CExpr.varKinds, Nat.add_assoc] using this

include code₀ in
/-- At a strip node, the program of the second lift returns the lift of the output of the closing identity at the
state. -/
theorem rho₂PL_run_eq (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    (hlrecs : e.2.1.1 = liftRecsOf T X (eraseDecorated P₀) code act y c 0)
    (hs : SubAt c 0 0 (.comp (.table l s₀ t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v)
    (k off : ℕ) (st : LiftSt H RT.Perms) (σ : List (Tok RT × (H × H))) :
    (rho₂PL Tb LB Gl R₀ H d uW).run (e, (k, q, v, off, st, σ)) =
      permLift (outPC T X (eraseDecorated P₀) (.identity w₂)) st.1 := by
  simp only [rho₂PL, outAtPL, Program.comp_run, Program.fanout_run, permLiftProgram_run, subP_run, constant_run,
    projectFirst_run, liftTwProgram_run]
  rw [rootPL_run_eq Tb LB Gl R₀ H d uW code₀ hrecs hs, posI_eq, liftOutPP_run, elLRecs_run, hlrecs,
    liftRecAt_root T X (eraseDecorated P₀) code act y c (subAt_ident R₀ hs)]
  rfl

include code₀ in
/-- At a strip node, the top program at lifted frames returns the lifted top label of the inner expression at the rest
of the tuple. -/
theorem topPL_run_eq (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    (hlrecs : e.2.1.1 = liftRecsOf T X (eraseDecorated P₀) code act y c 0)
    (hs : SubAt c 0 0 (.comp (.table l s₀ t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v)
    (k off : ℕ) (st : LiftSt H RT.Perms) (σ : List (Tok RT × (H × H))) :
    (topPL Tb LB Gl R₀ H d uW).run (e, (k, q, v, off, st, σ)) =
      topCL code act (inPC T X (eraseDecorated P₀)) (outPC T X (eraseDecorated P₀)) C (y.drop v)
        (permLift (outPC T X (eraseDecorated P₀) (.identity w₂)) st.1) := by
  simp only [topPL, Program.comp_run, Program.fanout_run, subP_run, constant_run, projectFirst_run]
  rw [rho₂PL_run_eq Tb LB Gl R₀ H d T act uW code₀ X code hrecs hlrecs hs,
    rootPL_run_eq Tb LB Gl R₀ H d uW code₀ hrecs hs, posC_eq, liftTopProgram_run, elLRecs_run, hlrecs,
    liftRecAt_root T X (eraseDecorated P₀) code act y c (subAt_child R₀ hs)]
  rfl

include code₀ in
/-- At a strip node, the program of the lift `lam` returns the lift of the output of the inner expression after the
second lift. -/
theorem lamPL_run_eq (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    (hlrecs : e.2.1.1 = liftRecsOf T X (eraseDecorated P₀) code act y c 0)
    (hs : SubAt c 0 0 (.comp (.table l s₀ t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v)
    (k off : ℕ) (st : LiftSt H RT.Perms) (σ : List (Tok RT × (H × H))) :
    (lamPL Tb LB Gl R₀ H d uW).run (e, (k, q, v, off, st, σ)) =
      permLift (outPC T X (eraseDecorated P₀) C) (permLift (outPC T X (eraseDecorated P₀) (.identity w₂)) st.1) := by
  simp only [lamPL, outAtPL, Program.comp_run, Program.fanout_run, permLiftProgram_run, subP_run, constant_run,
    projectFirst_run]
  rw [rho₂PL_run_eq Tb LB Gl R₀ H d T act uW code₀ X code hrecs hlrecs hs,
    rootPL_run_eq Tb LB Gl R₀ H d uW code₀ hrecs hs, posC_eq, liftOutPP_run, elLRecs_run, hlrecs,
    liftRecAt_root T X (eraseDecorated P₀) code act y c (subAt_child R₀ hs)]
  rfl

include code₀ in
/-- At a strip node, the program of the far member returns the action of the inverse reference lift times the lift of
the output of the node, applied to `tC` and multiplied by `g`. -/
theorem farMemberPL_run_eq
    (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    (hlrecs : e.2.1.1 = liftRecsOf T X (eraseDecorated P₀) code act y c 0) {PT : DecoProgram} {DT : DecoReading RT}
    (htab : SymPlGH.Record.Direct.TabReads T un PT DT e.2.1.2)
    (hs : SubAt c 0 0 (.comp (.table l s₀ t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v)
    (k off : ℕ) (st : LiftSt H RT.Perms) (σ : List (Tok RT × (H × H))) {j : ℕ} {g : RT.Perms} {b : Bool}
    (hO : (otAt e.2.2.2.2.1 off).getD 0 default = ((1, [], j, g, b) : Tok RT))
    (tC : RT.Perms) :
    (farMemberPL Tb LB Gl R₀ H d T un act uW tC).run (e, (k, q, v, off, st, σ)) =
      act ((SymPlGH.Record.Direct.refLift T un PT DT j b)⁻¹ * permLift (outPC T X (eraseDecorated P₀)
        (.comp (.table l s₀ t) (.tensor (.identity w₁) (.tensor C (.identity w₂))))) st.1) tC * g := by
  have hroot := rootPL_run_eq Tb LB Gl R₀ H d uW code₀ hrecs hs k off st σ
  simp only [farMemberPL, refLPL, outAtPL, Program.comp_run, Program.fanout_run, permLiftProgram_run, constant_run,
    projectFirst_run, projectSecond_run, liftTwProgram_run, ofFiniteDomain_run, SymPlGH.Record.Direct.annTokProgram_run,
    tokMember_run, oTokProgram, getDP_run, orTP_run, adaptLP_run, adaptEnv, elTabProgram_run, permMulProgram_run, hroot]
  rw [liftOutPP_run, elLRecs_run, hlrecs, liftRecAt_root T X (eraseDecorated P₀) code act y c hs, hO]
  simp only [SymPlGH.Record.Direct.annTok]
  rw [show ((1, [], j, g, b) : Tok RT) = refTok j g b from rfl,
    SymPlGH.Record.Direct.tokLiftA_ref T un PT DT htab j g b]
  simp [SymPlGH.Record.Direct.mulHProgram, SymPlGH.Record.Direct.invHProgram, liftRecOf]

variable {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)} {wl : Letter → Fin R₀.letters}
  {sF sD : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b))}
  {gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry}
  {idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → RT.Perms → H → H → Fin M.blocks → Pt.Entry}
  {idLEL : List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry}

/-- **The tables of the pass at the lifts read the stored values at the lifts** at the ports of at most `KQ` letters,
also past the last node of the program. -/
theorem svLookL_stripTabsL_qWords {PD : DecoProgram} {D : DecoReading RT}
    (hportK : ∀ a Q, Q.length ≤ KQ → (nextPort a Q).length ≤ KQ) (tC : RT.Perms) (j : ℕ) (b : Bool)
    (g g' : RT.Perms) {Q : List (Fin R₀.letters)} (hQ : Q.length ≤ KQ) (lam ρ : H) (h : RT.Perms) (s : H)
    (c : Fin M.blocks) :
    svLookL Pt (qWords R₀ KQ) (stripTabsL Pt PD D nextPort wl (fun a _ => far a) (fun a _ => dualL a) (fun Q => Q)
        lift sF sD gateEL idEL tC (qWords R₀ KQ) PD.length) j (b, g, g', Q, lam, ρ, h, s, c) =
      stripMemoL Pt PD D nextPort wl (fun a _ => far a) (fun a _ => dualL a) (fun Q => Q) lift sF sD gateEL idEL tC j
        b g g' Q lam ρ h s c := by
  have hport : ∀ a Q, Q ∈ qWords R₀ KQ → nextPort a Q ∈ qWords R₀ KQ :=
    fun a Q hQ => mem_qWords (hportK a Q (length_le_of_mem_qWords hQ))
  by_cases hj : j < PD.length
  · exact (stripPassL_correct hport PD.length j hj).2 b g g' Q lam ρ h s c (mem_qWords hQ)
  · rw [stripMemoL_of_length_le Pt PD D nextPort wl _ _ _ lift sF sD gateEL idEL tC (by omega)]
    have hnil : (stripTabsL Pt PD D nextPort wl (fun a _ => far a) (fun a _ => dualL a) (fun Q => Q) lift sF sD gateEL
        idEL tC (qWords R₀ KQ) PD.length).getD j ([], []) = ([], []) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_stripTabsL]; omega)]
      rfl
    unfold svLookL
    rw [hnil]
    rfl

/-- At a strip node with the base context in order, the program of the strip tables returns the tables of the pass at
the lifts over all nodes. -/
theorem stripTabsPL_run_eq {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
    (hB : BaseOK Tb Gl PT DT lens vals Ks e.2.2) (hnext : ∀ a Q, nextPortP.run (a, Q) = nextPort a Q)
    (hportK : ∀ a Q, Q.length ≤ KQ → (nextPort a Q).length ≤ KQ) (hwl : ∀ x, wlP.run x = wl x)
    (hsF : ∀ s, sFP.run s = sF s) (hsD : ∀ s, sDP.run s = sD s)
    (hgate : ∀ a Q ρ h s, gateELP.run (a, Q, ρ, h, s) = gateEL a Q ρ h s)
    (hid : ∀ x t lam ρ c, idELP.run (x, t, lam, ρ, c) = idEL x t lam ρ c)
    (hG : ∀ a Q ρ h s, Pt.plw LB.wt (gateEL a Q ρ h s) ≤ WG)
    (hI : ∀ x t lam ρ c, Pt.pew LB.wt (idEL x t lam ρ c) ≤ WI) (tC : RT.Perms)
    (fr : WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))) :
    (stripTabsPL Tb LB Gl R₀ H d Pt KQ eS lift far dualL nextPortP wlP sFP sDP gateELP idELP WG WI uW tC).run (e, fr) =
      stripTabsL Pt PT DT nextPort wl (fun a _ => far a) (fun a _ => dualL a) (fun Q => Q) lift sF sD gateEL idEL tC
        (qWords R₀ KQ) PT.length := by
  have hC : ((e.2.2.1.1.1, e.2.2.1.1.2.1) : PassCtx RT).1.Fits DT := by
    show DCtx.Fits e.2.2.1.1.1 DT
    rw [hB.ctx]
    exact hB.fits
  have hr := stripPassPL_run (PT := Pt) (LB := LB) (eα := finBitEncoding R₀.letters)
    (eπ := listBitEncoding (finBitEncoding R₀.letters)) (ports := qWords R₀ KQ) (eS := eS) (tC := tC)
    (stepLP := stepLPs lift far dualL nextPortP) (wlP := wlP) (sFP := sFP) (sDP := sDP) (gateELP := gateELP)
    (idELP := idELP) (muP := muPs lift dualL nextPortP) (WG := WG) (WI := WI) (nextPort := nextPort) (wl := wl)
    (far := fun a _ => far a) (dualL := fun a _ => dualL a) (portW := fun Q => Q) (lift := lift) (sF := sF)
    (sD := sD) (gateEL := gateEL) (idEL := idEL)
    (stepLPs_run lift far dualL nextPortP hnext) hgate hid (muPs_run lift dualL nextPortP hnext) hwl hsF hsD
    (fun a Q hQ => mem_qWords (hportK a Q (length_le_of_mem_qWords hQ))) hG hI DT hB.ks
    (e.2.2.1.1.1, e.2.2.1.1.2.1) hC (by intro j; rw [hB.ctx]; exact hB.slots j)
  simp only [stripTabsPL, Program.comp_run, Program.fanout_run, adaptLP_run, lC_run, lSl_run, projectFirst_run,
    adaptEnv]
  rw [hr, hB.ctx]

/-- **The program is the strip handle at the lifts at every word subdivision** (Lemmas 13.25, 14.24 and 14.37): on an
environment at the lifts of an expression with its tokens, records and records at the lifts, whose table of the
permutations of the words reads the references of the program of the base and whose windows `uW` agree at the coupon
with the windows of the short port words of at most `KQ` letters of the untyped word program, on a base holding the
program of the typed datum with its slot data and the oracle values, at the frame of the coupon of a subdivision, the
stored values of the program applied to the entries of the child are the decorated strip handle at the lifts at the
ports of at most `KQ` letters, for the programs of the letters, the next ports, the letters of the program, the
selections, the gates and the identities, the next ports keeping the bound `KQ` and the gates and identities of weights
at most `WG` and `WI`. -/
theorem stripVPKL_run_eq (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    (hlrecs : e.2.1.1 = liftRecsOf T X (eraseDecorated P₀) code act y c 0)
    {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ}
    {vals : List RT.Perms} {Ks : ℕ} (hB : BaseOK Tb Gl PT DT lens vals Ks e.2.2)
    (htab : SymPlGH.Record.Direct.TabReads T un PT DT e.2.1.2)
    {O : ℕ → DecoSel RT RT.Perms} (hturns : ∀ off, otAt e.2.2.2.2.1 off = (O off).tokens)
    (hletter : ∀ a, letterP₀.run a = X.letterOf a) (hnext : ∀ a Q, nextPortP.run (a, Q) = nextPort a Q)
    (hportK : ∀ a Q, Q.length ≤ KQ → (nextPort a Q).length ≤ KQ) (hwl : ∀ x, wlP.run x = wl x)
    (hsF : ∀ s, sFP.run s = sF s) (hsD : ∀ s, sDP.run s = sD s)
    (hgate : ∀ a Q ρ h s, gateELP.run (a, Q, ρ, h, s) = gateEL a Q ρ h s)
    (hid : ∀ x t lam ρ c, idELP.run (x, t, lam, ρ, c) = idEL x t lam ρ c)
    (hidL : ∀ Q ρ h s, idLELP.run (Q, ρ, h, s) = idLEL Q ρ h s)
    (hG : ∀ a Q ρ h s, Pt.plw LB.wt (gateEL a Q ρ h s) ≤ WG)
    (hI : ∀ x t lam ρ c, Pt.pew LB.wt (idEL x t lam ρ c) ≤ WI)
    (hs : SubAt c 0 0 (.comp (.table l s₀ t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v)
    (hag : PortsAgree KQ (uW.run e) (windowsOf KQ (eraseDecorated P₀)) (2, l, s₀, t))
    {mv : RT.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    (AL : LiftSelAlg R₀.letters readers RT.Perms H mv) (off : ℕ) (st : LiftSt H RT.Perms)
    (σ : List (Tok RT × (H × H))) (sv : AL.Sel) (xC : Fin M.blocks → Pt.Entry) (col : Fin M.blocks) :
    applyVal Pt ((stripVPKL Tb LB Gl R₀ H d Pt KQ T un act eS lift far dualL letterP₀ nextPortP wlP sFP sDP gateELP
        idELP idLELP WG WI uW).run (e, (0, rootAt q (CExpr.table (S := R₀.signature) l s₀ t), v, off, st, σ)) col)
        xC =
      stripSHKL code act (inPC T X (eraseDecorated P₀)) (outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) X AL Pt PT
        DT O lift far dualL nextPort wl sF sD (SymPlGH.Record.Direct.refLift T un PT DT) gateEL idEL idLEL KQ
        (.table l s₀ t) (.identity w₁) C (.identity w₂)
        (yseg y v (.comp (.table l s₀ t) (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1 st.2.1
        st.2.2 sv col xC := by
  have hq : rootAt q (CExpr.table (S := R₀.signature) l s₀ t) = q := by simp [rootAt, CExpr.tokens]
  have htok : tokAt e.1.1.1 q = (2, l, s₀, t) := by
    have := tokAt_root_eq hs.compL
    rw [hq] at this
    rw [htoks, this]
    rfl
  have hpw : portBW KQ (uW.run e) s₀ = if (portWordAt (eraseDecorated P₀) s₀).length ≤ KQ then
      some (portWordAt (eraseDecorated P₀) s₀) else none := by
    rw [(hag (by norm_num) (by norm_num)).1, SymPlGH.Record.Direct.CompileProg.portBW_eq]
  have htop := topPL_run_eq Tb LB Gl R₀ H d T act uW code₀ X code hrecs hlrecs hs 0 off st σ
  have hlam := lamPL_run_eq Tb LB Gl R₀ H d T act uW code₀ X code hrecs hlrecs hs 0 off st σ
  have htabs := fun tC => stripTabsPL_run_eq Tb LB Gl R₀ H d Pt KQ eS lift far dualL nextPortP wlP sFP sDP gateELP
    idELP WG WI uW hB hnext hportK hwl hsF hsD hgate hid hG hI tC (0, q, v, off, st, σ)
  rw [hq, stripVPKL_run]
  simp only [htok, hpw, hturns, htop, hlam, htabs]
  by_cases hK : (portWordAt (eraseDecorated P₀) s₀).length ≤ KQ
  · have hKm : ((portWordAt (eraseDecorated P₀) s₀).map X.letterOf).length ≤ KQ := by
      rw [List.length_map]
      exact hK
    simp only [hK, ↓reduceIte, Option.isSome_some, and_true, Option.getD_some]
    unfold stripSHKL
    simp only [hKm, ↓reduceIte]
    rcases hk : stripRefKey (O off).tokens with _ | k
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, applyVal_undefVal]
      unfold stripSHDL
      split
      · rw [‹O off = _›, stripRefKey_cat_ref] at hk
        cases hk
      · rw [‹O off = _›, stripRefKey_split] at hk
        cases hk
      · rw [‹O off = _›, stripRefKey_empty] at hk
        cases hk
      · rfl
    · simp only [Option.isSome_some, ↓reduceIte]
      unfold stripSHDL
      have hlens : e.2.2.1.1.1.2.1 = SymPlGH.Record.Direct.CompileProg.lensOf PT := by
        rw [hB.ctx]
        exact hB.fits.1
      have hm : (portWordAt (eraseDecorated P₀) s₀).map letterP₀.run =
          (portWordAt (eraseDecorated P₀) s₀).map X.letterOf :=
        List.map_congr_left fun a _ => hletter a
      rcases stripRefKey_some hk with ⟨j', b', hO⟩ | ⟨j', b', u₁, u₂, hO⟩ | ⟨j', b', u₁, u₂, hO⟩
      rotate_right
      · rw [hO]
        simp only [DecoSel.tokens, List.cons_append, List.nil_append, List.getD_cons_zero, true_or, ↓reduceIte]
        rw [hidL, hm]
      all_goals (
        have h0 : (O off).tokens.getD 0 default = ((1, [], k.1, k.2.2.1, k.2.1) : Tok RT) := by
          rw [hO]
          rfl
        have hfar := farMemberPL_run_eq Tb LB Gl R₀ H d T un act uW code₀ X code hrecs hlrecs htab hs 0 off st σ
          (j := k.1) (g := k.2.2.1) (b := k.2.1) (by rw [hturns, h0])
        simp only [hfar]
        rw [hO])
      all_goals first | rw [stripMate_cat_ref] | rw [stripMate_split]
      all_goals simp only [DecoSel.tokens, List.cons_append, List.nil_append, List.getD_cons_zero,
        List.getD_cons_succ, Nat.one_ne_zero, false_or]
      all_goals (
        rw [hlens, SymPlGH.Record.Direct.CompileProg.lensOf_getD]
        by_cases hj : PT.len k.1 = 0
        · simp only [hj, ↓reduceIte]
          rw [hidL, hm]
        simp only [hj, ↓reduceIte]
        rw [hm, svLookL_stripTabsL_qWords R₀ H Pt KQ lift far dualL hportK _ _ _ _ _
          (by rw [List.length_map]; exact hK)]
        have hy : ((((yseg y v (CExpr.comp (.table l s₀ t) (.tensor (.identity w₁) (.tensor C (.identity w₂))))).drop
            (nVars (CExpr.table (S := R₀.signature) l s₀ t))).drop
              (nVars (CExpr.identity (S := R₀.signature) w₁))).take (nVars C)) = (y.drop v).take (nVars C) := by
          simp [yseg, nVars, CExpr.varKinds, List.take_take]
        rw [hy, topCL_take code act _ _ C (y.drop v) (nVars C) _ le_rfl])
  · have hKm : ¬ ((portWordAt (eraseDecorated P₀) s₀).map X.letterOf).length ≤ KQ := by
      rw [List.length_map]
      exact hK
    simp only [hK, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, and_false, applyVal_undefVal]
    unfold stripSHKL
    simp only [hKm, ↓reduceIte]

/-- **The program reads the strip values at the lifts of the probe walk** (Lemma 14.37):
at the first arm of every word subdivision, at every frame and every output term, the stored values of the program
applied to the entries of the child are the decorated strip handle at the lifts at the ports of at most `KQ` letters
at the state of the frame, under the hypotheses of `stripVPKL_run_eq`. -/
theorem stripVPKL_sub (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    (hlrecs : e.2.1.1 = liftRecsOf T X (eraseDecorated P₀) code act y c 0)
    {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ}
    {vals : List RT.Perms} {Ks : ℕ} (hB : BaseOK Tb Gl PT DT lens vals Ks e.2.2)
    (htab : SymPlGH.Record.Direct.TabReads T un PT DT e.2.1.2)
    {O : ℕ → DecoSel RT RT.Perms} (hturns : ∀ off, otAt e.2.2.2.2.1 off = (O off).tokens)
    (hletter : ∀ a, letterP₀.run a = X.letterOf a) (hnext : ∀ a Q, nextPortP.run (a, Q) = nextPort a Q)
    (hportK : ∀ a Q, Q.length ≤ KQ → (nextPort a Q).length ≤ KQ) (hwl : ∀ x, wlP.run x = wl x)
    (hsF : ∀ s, sFP.run s = sF s) (hsD : ∀ s, sDP.run s = sD s)
    (hgate : ∀ a Q ρ h s, gateELP.run (a, Q, ρ, h, s) = gateEL a Q ρ h s)
    (hid : ∀ x t lam ρ c, idELP.run (x, t, lam, ρ, c) = idEL x t lam ρ c)
    (hidL : ∀ Q ρ h s, idLELP.run (Q, ρ, h, s) = idLEL Q ρ h s)
    (hG : ∀ a Q ρ h s, Pt.plw LB.wt (gateEL a Q ρ h s) ≤ WG)
    (hI : ∀ x t lam ρ c, Pt.pew LB.wt (idEL x t lam ρ c) ≤ WI)
    {mv : RT.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    (AL : LiftSelAlg R₀.letters readers RT.Perms H mv) (enc : AL.Sel → List (Tok RT × (H × H)))
    (Inv : AL.Sel → Prop) {closeL localL stripL : ℕ → Bool}
    (hag : ∀ f w₁ C w₂ q v, SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true → ∀ t ∈ f.tokens,
      PortsAgree KQ (uW.run e) (windowsOf KQ (eraseDecorated P₀)) t) :
    ∀ f w₁ C w₂ q v, SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isLocalC closeL localL f = false →
      isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt H RT.Perms) σ, Inv σ → ∀ (x : Fin M.blocks → Pt.Entry) (col : Fin M.blocks),
        applyVal Pt ((stripVPKL Tb LB Gl R₀ H d Pt KQ T un act eS lift far dualL letterP₀ nextPortP wlP sFP sDP gateELP
            idELP idLELP WG WI uW).run (e, (0, rootAt q f, v, off, st, enc σ)) col) x =
          stripSHKL code act (inPC T X (eraseDecorated P₀)) (outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) X AL
            Pt PT DT O lift far dualL nextPort wl sF sD (SymPlGH.Record.Direct.refLift T un PT DT) gateEL idEL idLEL
            KQ f (.identity w₁) C (.identity w₂)
            (yseg y v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1 st.2.1 st.2.2 σ col
              x := by
  intro f w₁ C w₂ q v hs _ hst off st σ _ x col
  cases f with
  | table l s₀ t =>
      exact stripVPKL_run_eq Tb LB Gl R₀ H d Pt KQ T un act eS lift far dualL letterP₀ nextPortP wlP sFP sDP gateELP
        idELP idLELP WG WI uW code₀ X code htoks hrecs hlrecs hB htab hturns hletter hnext hportK hwl hsF hsD
        hgate hid hidL hG hI hs (hag _ w₁ C w₂ q v hs hst _ (by simp [CExpr.tokens])) AL off st (enc σ) σ x col
  | _ => simp [isStripC] at hst

end Program

end SymPlGH.Evaluation.Odd.Record.EvenProg
