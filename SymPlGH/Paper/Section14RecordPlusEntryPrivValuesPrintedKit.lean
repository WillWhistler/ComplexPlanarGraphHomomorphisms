module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivValuesPrinted
public import SymPlGH.Paper.Section14RecordPlusEntrySitesPrinted
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoVarOf
public import SymPlGH.Paper.Section14RecordPlusEntrySiteNodes
public import SymPlGH.Paper.Section14RecordPlusEntryKitForced
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingRootKitRecord
public import SymPlGH.Paper.Section14RecordPlusDecoProgramBelow
public import SymPlGH.Paper.Section14RecordPlusEvalKitPrograms

/-!
# The private variables of the public variables at the kit, printed (Section 14.10; Lemma 14.37)

At the kit the forced coupons are a program on their numbers (`kitForcedP`). With it the program of the site stream of
a record (`rSrcP`, with the streams of the detached trees printed by `detSiteTP` at `islandTP`) prints the sources of
the variables of the evaluation expression (`privSrcsKP`), and the translation of a public variable to its private
copy is a program (`privVarKP`). At a record of the run with a face, a well-typed covered content of the plane whose
listed readouts are listed at the kit and whose evaluation expression has an expansion at the root, the sources are
those of the sites of the comparison of `D⁺` with its evaluation (`siteFrom`, at the island sites of the forced
coupons of the kit; `privSrcsKP_run`), and the program reads the private copy of every public variable
(`privVarKP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (TB PB)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

/-! ## The forced coupons -/

/-- **The forced coupons of the kit**, as a program on the numbers of the coupons. -/
def kitForcedP : Program ℕ Bool NB BB :=
  memP (Program.identity NB) (constant NB LNB ((kitForcedList X B V).map Fin.val))

theorem kitForcedP_run (n : ℕ) :
    (kitForcedP X B V).run n = decide (n ∈ (kitForcedList X B V).map Fin.val) := by
  simp [kitForcedP, constant_run]

theorem kitForced_val (k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons) :
    decide (k.val ∈ (kitForcedList X B V).map Fin.val) = kitForced X B V k := by
  unfold kitForced
  congr 1
  apply propext
  constructor
  · intro h
    obtain ⟨k', hk', he⟩ := List.mem_map.mp h
    rw [← Fin.ext he]
    exact hk'
  · intro h
    exact List.mem_map.mpr ⟨k, h, rfl⟩

/-! ## The sources of the variables -/

variable (CP : (plusCatalogue X B V).Programs) (K : RecordKit) (KP : K.PlusPrograms) (lofP : Program Letter ℕ PB NB)

/-- The leg of `D⁺` at the kit, as a program. -/
abbrev kitLegP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken) LegCtxB TB :=
  legDP (plusCatalogue X B V) K CP KP lofP K.arity

/-- **The sources of the variables of the evaluation expression**: the private sources of the sites of the
comparison of `D⁺` with its evaluation at the island sites of the forced coupons of the kit, as a program. -/
abbrev privSrcsKP : Program Record (List (Option ℕ)) recordData (listBitEncoding (optionBitEncoding NB)) :=
  rSrcP (d := (plusDataKit X B V).labels) CP (kitLegP X B V CP K KP lofP)
    (detSiteTP CP KP (kitLegP X B V CP K KP lofP) (K.arity + 1) (kitForcedP X B V)
      ((plusDataKit X B V).code (1 : (plusTDatum X (routeTyping X) (kitExtra X B V)).Perms))
      (islandTP CP (kitEvalPrograms X B V CP) KP (kitDecZP X B V CP) (kitDecLP X B) (kitCloseLabelP X B V)
        (kitLegP X B V CP K KP lofP))) (K.arity + 1) KP

/-- **The private variable of a public variable** (`Record.privVarOf` at the sources `privSrcsKP`), as a program on
the public variable and the record. -/
abbrev privVarKP : Program (ℕ × Record) ℕ (prodBitEncoding NB recordData) NB :=
  privVarOfP ((privSrcsKP X B V CP K KP lofP).comp (projectSecond NB recordData)) (entProgram NB)

/-! ## The run equations at the route kit -/

section Route

variable (CPr : (plusCatalogue X (routeBlocks X) (routeBanks X)).Programs) (Kr : RecordKit) (KPr : Kr.PlusPrograms)
  (lofPr : Program Letter ℕ PB NB)
  (hlof : ∀ a, lofPr.run a = ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf a).val)
  (r : Record) (hinv : RunInv Kr r) (hf : r.faces ≠ []) (hcov : r.Covered (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr)
  (hroot : r.rootNode < r.exprs.length)
  (hK : ∀ t ws w m, (Kr.detached t ws w).src = [m] → m.2 = false)
  (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
    evalDetached (plusCatalogue X (routeBlocks X) (routeBanks X)) (kitEvalData X (routeBlocks X) (routeBanks X)) Kr
      r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ (routeBlocks X).decs sg.1)
  (hsP : ((evalFrom (plusCatalogue X (routeBlocks X) (routeBanks X)) (kitEvalData X (routeBlocks X) (routeBanks X)) Kr
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).stdLegS r.program
        (Record.fwdOut (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
        (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)) r
      (r.exprLegs Kr) 0 [] r.exprs).getD r.rootNode none).isSome)

include hcov hK hdec in
/-- The island reads of the detached nodes at the kit. -/
theorem kit_islandReads_nodes :
    ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w →
      IslandReads (Cat := plusCatalogue X (routeBlocks X) (routeBanks X))
        (Ev := kitEvalData X (routeBlocks X) (routeBanks X)) (K := Kr)
        (kitDecZP X (routeBlocks X) (routeBanks X) CPr) (kitDecLP X (routeBlocks X))
        (kitCloseLabelP X (routeBlocks X) (routeBanks X)) r.program t w := by
  intro i t w he
  have hi : r.exprs[i]? = some (.detached t w) := by
    rcases Nat.lt_or_ge i r.exprs.length with h | h
    · rw [List.getD_eq_getElem _ _ h] at he
      rw [List.getElem?_eq_getElem h, he]
    · rw [List.getD_eq_default _ _ h] at he
      cases he
  refine kit_islandReads X (routeBlocks X) (routeBanks X) CPr Kr hK r.program t w
    (hcov _ (List.mem_of_getElem? hi)) ?_
  intro m hm
  exact hdec i t w _ hi (by unfold evalDetached; rw [hm])

include hlof hinv hf hcov hroot hK hdec hsP in
/-- **The program prints the sources of the variables of the evaluation expression**: the private sources of the
sites of the comparison of `D⁺` with its evaluation. -/
theorem privSrcsKP_run :
    (privSrcsKP X (routeBlocks X) (routeBanks X) CPr Kr KPr lofPr).run r =
      (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X
        (Record.tws (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
        (fun l : ℕ => l = plusTrLabel X (routeTyping X))
        (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
          ((plusDataKit X (routeBlocks X) (routeBanks X)).code
            (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)))
        (Record.plusD (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
        (Record.evalWith (plusCatalogue X (routeBlocks X) (routeBanks X)) (kitEvalData X (routeBlocks X) (routeBanks X))
          Kr (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r) r).2).1 := by
  have hroot' := kit_plus_root X Kr r (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
    hinv.typed hcov hroot
  have hp := siteFrom_root (plusCatalogue X (routeBlocks X) (routeBanks X))
    (kitEvalData X (routeBlocks X) (routeBanks X)) Kr
    ((plusCatalogue X (routeBlocks X) (routeBanks X)).stdLegS r.program
      (Record.fwdOut (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
      (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((plusDataKit X (routeBlocks X) (routeBanks X)).code
        (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)))
    (plusDataKit X (routeBlocks X) (routeBanks X)).X
    (Record.tws (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
    (fun l : ℕ => l = plusTrLabel X (routeTyping X)) r (r.exprLegs Kr) hroot'.1
    (evalFrom_root_of_isSome (plusCatalogue X (routeBlocks X) (routeBanks X))
      (kitEvalData X (routeBlocks X) (routeBanks X)) Kr r _ hsP) hroot'.2
  exact (rSites_printed CPr (kitEvalPrograms X (routeBlocks X) (routeBanks X) CPr) KPr
    (kitDecZP X (routeBlocks X) (routeBanks X) CPr) (kitDecLP X (routeBlocks X))
    (kitCloseLabelP X (routeBlocks X) (routeBanks X)) (kitLegP X (routeBlocks X) (routeBanks X) CPr Kr KPr lofPr)
    (kitForcedP X (routeBlocks X) (routeBanks X)) _ (kitForced X (routeBlocks X) (routeBanks X))
    (fun n => decide (n ∈ (kitForcedList X (routeBlocks X) (routeBanks X)).map Fin.val))
    (kitForced_val X (routeBlocks X) (routeBanks X)) (kitForcedP_run X (routeBlocks X) (routeBanks X))
    (fun r => (plusCatalogue X (routeBlocks X) (routeBanks X)).stdLegS r.program
      (Record.fwdOut (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
      (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)) r hinv
    (below_rootNode_nodup r hinv hf)
    (fun i j o a => legDP_run (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr CPr KPr lofPr Kr.arity hlof r i j o a
      hinv.fixedArity)
    (kit_decZReads X (routeBlocks X) (routeBanks X) CPr Kr r)
    (kit_islandReads_nodes X CPr Kr r hcov hK hdec) hp).1

include hlof hinv hf hcov hroot hK hdec hsP in
/-- **The program reads the private copy of every public variable** at the sources of the sites of the comparison of
`D⁺` with its evaluation. -/
theorem privVarKP_run (v : ℕ) :
    (privVarKP X (routeBlocks X) (routeBanks X) CPr Kr KPr lofPr).run (v, r) =
      Record.privVarOf (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X
        (Record.tws (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
        (fun l : ℕ => l = plusTrLabel X (routeTyping X))
        (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
          ((plusDataKit X (routeBlocks X) (routeBanks X)).code
            (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)))
        (Record.plusD (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
        (Record.evalWith (plusCatalogue X (routeBlocks X) (routeBanks X)) (kitEvalData X (routeBlocks X) (routeBanks X))
          Kr (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r) r).2).1 v := by
  rw [privVarOfP_run, Program.comp_run, projectSecond_run, entProgram_run,
    privSrcsKP_run X CPr Kr KPr lofPr hlof r hinv hf hcov hroot hK hdec hsP]

end Route

end SymPlGH.Paper.Section14Record
