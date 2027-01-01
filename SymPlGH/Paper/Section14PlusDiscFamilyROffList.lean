module

public import SymPlGH.Paper.Section14PlusDiscFamilyROffMap
public import SymPlGH.Paper.Section14PlusDiscFamilyROffStep
public import SymPlGH.Paper.Section14PlusDiscFamilyROffFold
public import SymPlGH.Paper.Section14PlusDiscFamilyROffRel
public import SymPlGH.Paper.Section14PlusDiscFamilyROffCorrect
public import SymPlGH.Paper.Section14PlusDiscFamilyROffTokens

/-! ## The front permutation and the offsets at retained positions (Lemma 14.36) -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB)

open SymPlGH.Record.Direct.CoreProg (revProgram revProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {H : Type} [Group H] [Fintype H] {P : PlusData} {I : Type} {eI : BitEncoding I}
  (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (wsExp : Program I WordProgram eI programBits)
  (qP : Program Letter Bool PB BB)
  (pm dm : Program (WordProgram × List SItem) H (prodBitEncoding programBits (listBitEncoding PB)) (finTypeBits H))

/-- The right offsets in the order in which the family entries are printed. -/
def rOffListP : Program I (List H) eI (listBitEncoding (finTypeBits H)) :=
  let st := (rOffFoldP H (rOffStepP H) (rOffStepP_run H)).comp (rOffMapP toksP wsExp qP pm dm)
  revProgram ((projectSecond _ _).comp (getDP (natProgram 0) st (1, [])))

variable (Cat : PlusCatalogue P) (ws : WordProgram) (Q : Letter → Bool) (σ : Fin P.R.letters → H)

/-- At a valid disc the stack recovers all the right offsets, including the
descendants of each absorbed disc and omitting just the absorbed position. -/
theorem rOffListP_run (hq : ∀ a, qP.run a = Q a)
    (hp : ∀ w, pm.run (Cat.plusProgram ws, w) = rOffWord σ P.X.letterOf (spellW Cat ws w))
    (hd : ∀ w, dm.run (Cat.plusProgram ws, w) =
      rOffDual (plusKinds Cat ws) σ P.X.letterOf (spellW Cat ws w))
    (x : I) {Δs : SDisc P} {Δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece P)} (h : DRel Cat ws Δs Δ)
    (hv : Δ.Valid (plusKinds Cat ws))
    (ht : toksP.run x = Disc.stoks Cat ws Δs) (hw : wsExp.run x = Cat.plusProgram ws) :
    (rOffListP toksP wsExp qP pm dm).run x =
      (discPrunedFamily (readCapLeaf (fun a => Q a = true)) Δ).reverse.map fun e =>
        rOffPath (plusKinds Cat ws) σ P.X.letterOf (Δ.term (plusKinds Cat ws)) e.2 := by
  obtain ⟨hf, hd'⟩ := allTabs_eq Q qP hq (Cat.plusProgram ws)
  change ((allTabsP qP).run (Cat.plusProgram ws)).map (projectFirst BB BB).run = _ at hf
  change ((allTabsP qP).run (Cat.plusProgram ws)).map (projectSecond BB BB).run = _ at hd'
  have hl : ∀ (d : SDisc P) L Y R a, sReadCapLeaf Cat ws (fun a => Q a = true) (.pairing d L Y R a) =
      leafOfT (allTabF (Cat.plusProgram ws) Q) (allTabD (Cat.plusProgram ws) Q) Y := by
    intro d L Y R a
    rw [leafOfT_allTab]
    simp [sReadCapLeaf]
  have hr := rOffDisc_rel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws)
    (rOffWord σ P.X.letterOf) (rOffDual (plusKinds Cat ws) σ P.X.letterOf) _ _
    (sReadCapLeaf_rel (Cat := Cat) (ws := ws) (fun a => Q a = true)) Δs Δ h
  rw [rOffDisc_eq _ _ _ _ Δ hv] at hr
  rw [rOffListP, revProgram_run, Program.comp_run, projectSecond_run, getDP_run, natProgram_run,
    Program.comp_run, rOffFoldP_run, rOffMapP_run, ht]
  simp only [tfP, tdP, Program.comp_run, mapFramedList_run, hw, hp, hd, hf, hd']
  rw [rOffTokens_disc _ _ _ _ _ _ hl, hr, List.map_reverse]
  rfl

end SymPlGH.Paper.Section14Record
