module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyNodesB

/-!
# The keys of the map of a detached tree, as a program (Lemma 14.36)

The keys of the disc of the map of a detached tree are those of the disc of the tree (`Record.detTreeE`) at the
counter `2`, at the leaf `|wl m| + 10` after the letter `m` of the source, under the position of the disc
(`Record.keys_detached`). The side and the length of the letter are read by `detSrcP` (`Record.detData`), the keys of
the disc of the tree by the capped fold on the stack of its subtrees (`detKeysP`), with the counters and the leaves of
the maps of the subtrees read by `cntP` and `lcP` (`detKKP`, `detKKP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (CP : Cat.Programs) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData) (lensI : Program I (List ℕ) eI LNB)
  (gapP : Program I (List ℕ) eI LNB)
  (detSrcP : Program (I × ℕ) (Option (Bool × ℕ)) (prodBitEncoding eI NB) (optionBitEncoding (prodBitEncoding BB NB)))
  (cntP lcP : Program ((I × (ℕ × Bool)) × (RTree × ℕ)) ℕ
    (prodBitEncoding (prodBitEncoding eI (prodBitEncoding NB BB)) (prodBitEncoding rtreeBits NB)) NB)

/-- The context of the subtrees of a detached tree: the input, the node, the side. -/
abbrev DetY (I : Type) : Type := I × (ℕ × Bool)

abbrev detYB (eI : BitEncoding I) : BitEncoding (DetY I) := prodBitEncoding eI (prodBitEncoding NB BB)

abbrev detWsY : Program (DetY I) WordProgram (detYB eI) programBits := programP (recP.comp (projectFirst _ _))

abbrev detLensY : Program (DetY I) (List ℕ) (detYB eI) LNB := lensI.comp (projectFirst _ _)

/-- The side and the length of the letter of the detached tree at the node. -/
def kDetD : Program (KJ I) (Bool × ℕ) (kjB eI) (prodBitEncoding BB NB) :=
  (optionGetD _ (false, 0)).comp (detSrcP.comp (kXP.fanout kIP))

/-- The context of the subtrees at the node. -/
def kDetY : Program (KJ I) (DetY I) (kjB eI) (detYB eI) :=
  kXP.fanout (kIP.fanout ((projectFirst BB NB).comp (kDetD detSrcP)))

/-- The data of the root of the detached tree: no prefix, the leaf after the letter, the gaps, the counter `2`. -/
def kDetA : Program (KJ I) DAttr (kjB eI) dattrB :=
  (constant _ stepsBits []).fanout ((addP ((projectSecond BB NB).comp (kDetD detSrcP)) (natProgram 10)).fanout
    ((gapP.comp kXP).fanout (natProgram 2)))

/-- **The keys of the map of a detached tree**, the fold on its subtrees capped by `C · (s + 1) ^ e`. -/
def detKKP (C e : ℕ) : Program (KJ I) KK (kjB eI) kkB :=
  ifProgram ((optionIsSome _).comp (detSrcP.comp (kXP.fanout kIP)))
    (kDiscP (kPrefP [Step.compR, Step.tens_l]
      (detKeysP Cat CP (detWsY recP) (detLensY lensI) cntP lcP (kDetY detSrcP) kTreeP (kDetA gapP detSrcP) C e)))
    (constant _ kkB ([], []))

variable (tab : List KK) (bm : Bool) (i : ℕ) (x : I)

/-- **The states of the fold on the subtrees of the detached tree fit the cap.** -/
def DetFits (C e : ℕ) (t : RTree) (w : ℕ) : Prop :=
  ∀ k ≤ t.code.length * ((recP.run x).program.length + 3),
    dstB.size ((Record.dStep Cat K (recP.run x) i ((kDetD detSrcP).run (tab, ((bm, (i, .detached t w)), x))).1)^[k]
      ([(t, (kDetA gapP detSrcP).run (tab, ((bm, (i, .detached t w)), x)))], [])) ≤
    C * ((prodBitEncoding dstB (listBitEncoding (detYB eI))).size
      ((detInitP kTreeP (kDetA gapP detSrcP)).run (tab, ((bm, (i, .detached t w)), x)),
        (detEntriesP (detWsY recP) (kDetY detSrcP) kTreeP).run (tab, ((bm, (i, .detached t w)), x))) + 1) ^ e

theorem detKKP_run (C e : ℕ) {t : RTree} {w : ℕ} (hE : (recP.run x).exprs[i]? = some (.detached t w))
    (hl : lensI.run x = wordLens (Cat.plusProgram (recP.run x).program))
    (hg : gapP.run x = Record.gapPlan Cat K (recP.run x))
    (hsrc : detSrcP.run (x, i) = Record.detData Cat K (recP.run x) t w)
    (hb : Backward (recP.run x).program)
    (hcnt : ∀ s t c, cntP.run ((x, (i, s)), (t, c)) = Record.dCnt Cat K (recP.run x) i s t c)
    (hlc : ∀ s t c, lcP.run ((x, (i, s)), (t, c)) = Record.dLc Cat K (recP.run x) i s t c)
    (hfit : DetFits Cat K recP gapP detSrcP tab bm i x C e t w) :
    (detKKP Cat CP recP lensI gapP detSrcP cntP lcP C e).run (tab, ((bm, (i, .detached t w)), x)) =
      Record.keys0 Cat K (recP.run x) leg i := by
  rcases hd : Record.detData Cat K (recP.run x) t w with _ | dd
  · rw [Record.keys0_nil Cat K _ leg (Record.wrapEs_detached_none Cat K _ leg hE hd)]
    simp [detKKP, ifProgram_run, hsrc, hd, constant_run]
  obtain ⟨m, hm, hdd⟩ := Record.detData_some Cat K _ hd
  have hk := Record.keys_detached Cat K (recP.run x) leg (o := 0) hE hm
  have hD : (kDetD detSrcP).run (tab, ((bm, (i, .detached t w)), x)) = dd := by
    simp [kDetD, hsrc, hd, optionGetD_run]
  have htree : (kTreeP (eI := eI)).run (tab, ((bm, (i, .detached t w)), x)) = t := by
    simp [kTreeP, enodeFieldsP_run, ENode.fields, optionGetD_run]
  have hY : (kDetY detSrcP).run (tab, ((bm, (i, .detached t w)), x)) = (x, (i, dd.1)) := by
    simp [kDetY, hD]
  have hA : (kDetA gapP detSrcP).run (tab, ((bm, (i, .detached t w)), x)) =
      ([], (Cat.wl m).length + 10, Record.gapPlan Cat K (recP.run x), 2) := by
    simp [kDetA, hD, hdd, hg, constant_run, natProgram_run]
  have hkeys := detKeysP_run Cat CP (detWsY recP) (detLensY lensI) cntP lcP K (recP.run x) i dd.1 (x, (i, dd.1))
    (by simp) (by simp [hl]) (fun t c => hcnt dd.1 t c) (fun t c => hlc dd.1 t c) (kDetY detSrcP) kTreeP
    (kDetA gapP detSrcP) hb C e (tab, ((bm, (i, .detached t w)), x)) hY (by
      have := hfit
      unfold DetFits at this
      rw [hD] at this
      rw [htree]
      exact this)
  rw [htree, hA] at hkeys
  simp only [detKKP, ifProgram_run, Program.comp_run, Program.fanout_run, optionIsSome_run, projectFirst_run,
    projectSecond_run, hsrc, hd, Option.isSome_some, ite_true, kPref_run]
  rw [show (detKeysP Cat CP (detWsY recP) (detLensY lensI) cntP lcP (kDetY detSrcP) kTreeP (kDetA gapP detSrcP) C e).run
      ((tab, ((bm, (i, .detached t w)), x)) : KJ I) = _ from hkeys]
  simp only [Record.dItemKeys, prefK_nil, Record.keys0, hk.2, hk.1, hdd, Nat.zero_add]

end SymPlGH.Paper.Section14Composite
