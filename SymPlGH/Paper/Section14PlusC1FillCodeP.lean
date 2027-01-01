module

public import SymPlGH.Paper.Section14PlusC1FillCode
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics

/-!
# The code of the completion of prescribed labels, as a program (proof of Lemma 14.36)

From a program printing the nodes of an expression in prefix order, a program printing the prescription at every
coordinate and a program printing the right lift of the root, one program prints the code of the completion of the
prescribed labels (`fillCodeP`, `fillCodeP_run`): the nodes with their prescriptions, the annotation at every position
by the first pass over the nodes from it on, the right lift at every position by the second pass over the nodes before
it, and the letter at every position read off a fixed table of finitely many cases.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run dropP dropP_run takeP takeP_run revProgram revProgram_run enumProgram
  enumProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run subP subP_run)

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {S : CouponSignature n} (N : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H] (σ : Fin n → H)
  {G : Type} [Group G] [Fintype G] [DecidableEq G] {d : ℕ} (code : G ↪ Fin d) {readers : Fin n → ℕ}
  (hpos : ∀ a, 0 < readers a) (act : H → G → G) (hr : ∀ a, readers a ≤ d)

variable (S) in
/-- The encoding of the nodes with their prescriptions. -/
abbrev fillTokBits : BitEncoding (NTok n S.coupons N × Option (Fin d)) :=
  prodBitEncoding (ntokBits N (S₀ := S)) (optionBitEncoding (finBitEncoding d))

/-- The encoding of the annotations. -/
abbrev fillValBits (H G : Type) [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G] : BitEncoding (FillVal H G) :=
  stkBits (α := FillVal H G)

variable (S) in
/-- The encoding of the nodes with their annotations. -/
abbrev fillTok2Bits : BitEncoding (NTok n S.coupons N × FillVal H G) :=
  prodBitEncoding (ntokBits N (S₀ := S)) (fillValBits H G)

/-- **The letter at a node** from the node, the node before, the prescription, the annotation and the right lift. -/
def fillLetter (x : NTok n S.coupons N × NTok n S.coupons N × Option (Fin d) × FillVal H G × H) : Fin d :=
  match x.1 with
  | .rslot => match x.2.1 with
    | .read a => Expr.readerLetter hr ((x.2.2.1.map (decSlot hpos a)).getD ⟨0, hpos a⟩)
    | _ => code 1
  | _ => code (x.2.2.2.1.2.2.1 x.2.2.2.2)

variable {I : Type} {eI : BitEncoding I} (nodesP : Program I (List (NTok n S.coupons N)) eI
    (listBitEncoding (ntokBits N (S₀ := S))))
  (presP : Program (ℕ × I) (Option (Fin d)) (prodBitEncoding NB eI) (optionBitEncoding (finBitEncoding d)))
  (rhoP : Program I H eI (stkBits (α := H)))

/-- The nodes with their prescriptions. -/
def fillToksP : Program I (List (NTok n S.coupons N × Option (Fin d))) eI (listBitEncoding (fillTokBits S N)) :=
  mapWithProgram (enumProgram nodesP)
    (((projectSecond NB _).comp (entProgram _)).fanout (presP.comp ((projectFirst NB _).comp (entProgram _) |>.fanout
      (projectSecond _ eI))))

theorem fillToksP_run (x : I) :
    (fillToksP N nodesP presP).run x = (nodesP.run x).mapIdx fun k t => (t, presP.run (k, x)) := by
  simp only [fillToksP, mapWithProgram_run, enumProgram_run, Program.fanout_run,
    Program.comp_run, projectSecond_run, projectFirst_run, entProgram_run]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

variable (S) in
/-- The first step as a table of finitely many cases. -/
abbrev fillD1 : (NTok n S.coupons N × Option (Fin d)) × (FillVal H G × FillVal H G) → Fin 3 × Option (FillVal H G) :=
  fun x => fillStep1 S N σ code act (x.1.1, x.1.2, x.2)

variable (S) in
/-- The second step as a table of finitely many cases. -/
abbrev fillD2 : (NTok n S.coupons N × FillVal H G) × (H × H) → Fin 3 × Option H :=
  fun x => fillStep2 S N (x.1.1, x.1.2, x.2)

/-- **The annotation at a position**, as a program of the position and the input. -/
def fillAnnP : Program (ℕ × I) (FillVal H G) (prodBitEncoding NB eI) (fillValBits H G) :=
  getDP (natProgram 0) ((finStackP (fillTokBits S N) fillDflt1 (fillD1 S N σ code act)).comp
    ((constant _ (listBitEncoding (fillValBits H G)) []).fanout
      (revProgram (dropP (entProgram NB) (inProgram (fillToksP N nodesP presP)))))) fillDflt1

theorem fillAnnP_run (k : ℕ) (x : I) :
    (fillAnnP N σ code act nodesP presP).run (k, x) = fillAnn N σ code act ((fillToksP N nodesP presP).run x) k := by
  simp only [fillAnnP, getDP_run, natProgram_run, Program.comp_run, Program.fanout_run, constant_run, finStackP_run,
    revProgram_run, dropP_run, entProgram_run, inProgram_run, fillAnn, List.getD_eq_getElem?_getD]

/-- The nodes with their annotations, as a program. -/
def fillToks2P : Program I (List (NTok n S.coupons N × FillVal H G)) eI (listBitEncoding (fillTok2Bits S N)) :=
  mapWithProgram (enumProgram (fillToksP N nodesP presP))
    (((projectFirst _ _).comp ((projectSecond NB _).comp (entProgram _))).fanout
      ((fillAnnP N σ code act nodesP presP).comp (((projectFirst NB _).comp (entProgram _)).fanout
        (projectSecond _ eI))))

theorem fillToks2P_run (x : I) :
    (fillToks2P N σ code act nodesP presP).run x = fillToks2 N σ code act ((fillToksP N nodesP presP).run x) := by
  simp only [fillToks2P, mapWithProgram_run, enumProgram_run, Program.fanout_run,
    Program.comp_run, projectSecond_run, projectFirst_run, entProgram_run, fillAnnP_run, fillToks2]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- **The right lift at a position**, as a program of the position and the input. -/
def fillLiftP : Program (ℕ × I) H (prodBitEncoding NB eI) (stkBits (α := H)) :=
  getDP (natProgram 0) ((finStackP (fillTok2Bits S N) (1 : H) (fillD2 S N)).comp
    ((SymPlGH.Evaluation.Odd.Record.EvenProg.singleProgram (inProgram rhoP)).fanout
      (takeP (entProgram NB) (inProgram (fillToks2P N σ code act nodesP presP))))) 1

theorem fillLiftP_run (k : ℕ) (x : I) :
    (fillLiftP N σ code act nodesP presP rhoP).run (k, x) =
      fillLift N σ code act ((fillToksP N nodesP presP).run x) (rhoP.run x) k := by
  simp only [fillLiftP, getDP_run, natProgram_run, Program.comp_run, Program.fanout_run, finStackP_run,
    SymPlGH.Evaluation.Odd.Record.EvenProg.singleProgram_run, takeP_run, entProgram_run, inProgram_run,
    fillToks2P_run, fillLift, List.getD_eq_getElem?_getD]

/-- **The code of the completion of the prescribed labels**, as a program. -/
def fillCodeP : Program I (List (Fin d)) eI (listBitEncoding (finBitEncoding d)) :=
  let J := prodBitEncoding (prodBitEncoding NB (fillTokBits S N)) eI
  let k : Program _ ℕ J NB := (projectFirst NB _).comp (entProgram _)
  let t : Program _ (NTok n S.coupons N × Option (Fin d)) J (fillTokBits S N) := (projectSecond NB _).comp (entProgram _)
  let x : Program _ I J eI := projectSecond _ eI
  let t' : Program _ (NTok n S.coupons N × Option (Fin d)) J (fillTokBits S N) :=
    getDP (subP k (natProgram 1)) ((fillToksP N nodesP presP).comp x) (fillTokDflt N)
  let a : Program _ (FillVal H G) J (fillValBits H G) := (fillAnnP N σ code act nodesP presP).comp (k.fanout x)
  let l : Program _ H J (stkBits (α := H)) := (fillLiftP N σ code act nodesP presP rhoP).comp (k.fanout x)
  mapWithProgram (enumProgram (fillToksP N nodesP presP))
    ((ofFiniteDomain (prodBitEncoding (ntokBits N (S₀ := S)) (prodBitEncoding (ntokBits N (S₀ := S))
        (prodBitEncoding (optionBitEncoding (finBitEncoding d)) (prodBitEncoding (fillValBits H G) (stkBits (α := H))))))
        (finBitEncoding d) (fillLetter N code hpos hr)).comp
      (((projectFirst _ _).comp t).fanout (((projectFirst _ _).comp t').fanout (((projectSecond _ _).comp t).fanout
        (a.fanout l)))))

theorem fillCodeP_run (x : I) :
    (fillCodeP N σ code hpos act hr nodesP presP rhoP).run x =
      fillCodes N σ code hpos act hr ((fillToksP N nodesP presP).run x) (rhoP.run x) := by
  simp only [fillCodeP, mapWithProgram_run, enumProgram_run, Program.fanout_run,
    Program.comp_run, projectSecond_run, projectFirst_run, entProgram_run, ofFiniteDomain_run, getDP_run, subP_run,
    natProgram_run, fillAnnP_run, fillLiftP_run, fillCodes]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_range]
  unfold fillCodeAt fillLetter
  rw [List.getD_eq_getElem _ _ (show i < ((fillToksP N nodesP presP).run x).length by simpa using h1)]
  simp only [List.getD_eq_getElem?_getD]
  rfl

/-- **The program prints the code of the completion of the prescribed labels** of an expression whose identities are
short, when the program of the nodes prints its nodes in prefix order and the program of the prescriptions the
prescription at every coordinate. -/
theorem fillCodeP_eq (x : I) {u v : List (Fin n)} (e : Expr S u v) (hn : Narrow N e) (pres : ℕ → Option (Fin d))
    (hnodes : nodesP.run x = preN N e) (hpres : ∀ k, presP.run (k, x) = pres k) :
    (fillCodeP N σ code hpos act hr nodesP presP rhoP).run x =
      Expr.encode code hr e (fillL σ code hpos act pres (rhoP.run x) e) := by
  rw [fillCodeP_run, fillToksP_run, hnodes]
  have ht : ((preN N e).mapIdx fun k t => (t, presP.run (k, x))) = fillToks N pres e := by
    rw [fillToks_eq]; simp only [hpres]
  rw [ht, fillCodes_eq]
  exact hn

end SymPlGH.Paper.Section14Record
