module

public import SymPlGH.Decision.Compile.Bal.OddCol.SizeIds

/-!
# The listed identities of a completion are computable

Theorem 45.2 (the remaining shape is bounded by enumerating natural entries up to the bound): the listed
identities `exSup` of a completion, computed from the skeleton, the extended shape, the grading part, the layout of the
column part, the cyclic datum and two slot numbers, are a computable function of these codes (`exSup_computable`), from
the computable checks of the grading part, of the decoding and of the column part.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols SymPlGH.Decision.Run
open SymPlGH.Decision.Branch Primrec

/-- `decIdsAll` is computable as a function of the tuple of its arguments. -/
theorem decIdsAll_computable : Computable fun x : DecL × ℕ × ℕ => decIdsAll x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2 := by
  have he : Computable fun x : DecL × ℕ × ℕ => decEntsLay x.1.1.1 x.1.1.2 x.1.2 :=
    decEntsLay_computable.comp Computable.fst
  have sz : Primrec fun z : (DecL × ℕ × ℕ) × DecE => z.1 := fst
  have se : Primrec fun z : (DecL × ℕ × ℕ) × DecE => z.2 := snd
  have hts := list_cons.comp (fst.comp (snd.comp (snd.comp se))) (list_cons.comp (snd.comp (snd.comp (snd.comp se)))
    (const ([] : List (List MTok))))
  have sw : Primrec fun w : ((DecL × ℕ × ℕ) × DecE) × List MTok => w.1 := fst
  have sts : Primrec fun w : ((DecL × ℕ × ℕ) × DecE) × List MTok => w.2 := snd
  have hr := list_range.comp (snd.comp (snd.comp (fst.comp sw)))
  have sj : Primrec fun v : (((DecL × ℕ × ℕ) × DecE) × List MTok) × ℕ => v.1 := fst
  have hj : Primrec fun v : (((DecL × ℕ × ℕ) × DecE) × List MTok) × ℕ => v.2 := snd
  have hg := (Primrec.pair (list_cons.comp (Primrec.pair (const 0) (Primrec.pair (Primrec.nat_add.comp
    (fst.comp (snd.comp (fst.comp (fst.comp sj)))) hj) (const 0))) (const ([] : List MTok))) (snd.comp sj)).to₂
  have hin := (list_map hr hg).to₂
  have hf := (list_flatMap hts hin).to₂
  exact (comp_flatMap he hf.to_comp).of_eq fun _ => rfl

abbrev DecLD := (Shape × GPart) × Cols.ColsLayout

/-- `decExC` is computable as a function of the tuple of its arguments. -/
theorem decExC_computable : Computable fun x : DecLD => decExC x.1.1 x.1.2 x.2 := by
  have hs : Primrec fun x : DecLD => x.1.1 := fst.comp fst
  have hg : Primrec fun x : DecLD => x.1.2 := snd.comp fst
  have hV := pr_ltabOf.comp hs hg
  -- the map tests of the original generators
  have se : Primrec fun z : DecLD × (List ℕ × List ℕ × ℕ) => z.2 := snd
  have sx : Primrec fun z : DecLD × (List ℕ × List ℕ × ℕ) => z.1 := fst
  have hr := (pr_rdIds.comp (Primrec.pair (hV.comp sx) (Primrec.pair (olc_primrec.comp (fst.comp se))
    (Primrec.pair (olc_primrec.comp (fst.comp (snd.comp se))) (snd.comp (snd.comp se)))))).to₂
  have h1 := list_flatMap (origGens_primrec.comp snd) hr
  -- the identities of the answer tests
  have h2 := list_flatMap ansTestsAll_primrec (snd.comp snd).to₂
  exact (list_append.comp h1 h2).to_comp.of_eq fun _ => rfl

/-- `gradExC` is primitive recursive as a function of the tuple of its arguments. -/
theorem gradExC_primrec : Primrec fun x : Shape × GPart => gradExC x.1 x.2 := by
  have hs : Primrec fun x : Shape × GPart => x.1 := fst
  have hg : Primrec fun x : Shape × GPart => x.2 := snd
  have hV : Primrec fun x : Shape × GPart => ltabOf x.1 x.2 := pr_ltabOf
  have h1 := pr_reqIds
  -- the map tests of the listed maps
  have sy : Primrec fun z : (Shape × GPart) × (List ℕ × List ℕ × ℕ) => z.1 := fst
  have sl : Primrec fun z : (Shape × GPart) × (List ℕ × List ℕ × ℕ) => z.2 := snd
  have h2 := list_flatMap pr_slotsG (pr_rdIds.comp (Primrec.pair (hV.comp sy) sl)).to₂
  -- the identities of the input letters
  have sa : Primrec fun z : (Shape × GPart) × AnsC => z.1 := fst
  have sb : Primrec fun z : (Shape × GPart) × AnsC => z.2 := snd
  have h3 := list_flatMap (GPart.ans_primrec.comp hg) (pr_ansIds.comp (Primrec.pair (hV.comp sa) (Primrec.pair
    (GPart.lets_primrec.comp (hg.comp sa)) (Primrec.pair (GPart.fac_primrec.comp (hg.comp sa)) sb)))).to₂
  have h4 := pr_brgIds.comp (Primrec.pair hV (GPart.brg_primrec.comp hg))
  exact (list_append.comp (list_append.comp (list_append.comp h1 h2) h3) h4).of_eq fun _ => rfl

abbrev ExAtArg := ((Shape × GPart) × Cols.ColsLayout) × CycCode

/-- `exAtC` is computable as a function of the tuple of its arguments. -/
theorem exAtC_computable : Computable fun x : ExAtArg => exAtC x.1.1.1 x.1.1.2 x.1.2 x.2 := by
  have hs : Computable fun x : ExAtArg => x.1.1.1 := Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hg : Computable fun x : ExAtArg => x.1.1.2 := Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hl : Computable fun x : ExAtArg => x.1.2 := Computable.snd.comp Computable.fst
  have hc : Computable fun x : ExAtArg => x.2 := Computable.snd
  have hso := withOuter_primrec.to_comp.comp hs (GPart.outer_primrec.to_comp.comp hg)
  have hn := Primrec.encode.to_comp.comp hl
  have htok := Computable.list_cons.comp (Computable.pair (Computable.const 1)
    (Computable.pair (Computable.const 0) hn)) (Computable.const ([] : List MTok))
  have e1 := colIds_primrec.to_comp.comp (Computable.pair hso hl) (OddPal.Prog.oddPull_computable.comp hc)
  have e2 := OddPal.Prog.oddMore_computable.comp (Computable.pair hc (Computable.pair hso hl))
  have e3 := blkSz_primrec.to_comp.comp (Computable.pair hso hl)
  have hw := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (toRows_primrec.to_comp.comp hl)))
  have hgl := glG_primrec.to_comp.comp (Computable.pair hso hw)
  have hcz := csz_primrec.to_comp.comp (Computable.pair hso hgl)
  have hd := Computable.fst.comp (Computable.snd.comp (Computable.fst.comp hl))
  have e4 := Computable.list_cons.comp (colId_primrec.to_comp.comp hd hcz)
    (Computable.const ([] : List (List MTok × List MTok)))
  exact (Computable.list_cons.comp (Computable.pair htok htok) (Computable.list_append.comp
    (Computable.list_append.comp (Computable.list_append.comp e1 e2) e3) e4)).of_eq fun _ => rfl

/-- The arguments of the listed identities of a completion. -/
abbrev ExArg : Type := (Shape × Shape) × (GPart × Cols.ColsLayout) × CycCode × ℕ × ℕ

/-- **The listed identities of a completion are computable** in the skeleton, the extended shape, the grading part,
the layout, the cyclic datum and the two slot numbers. -/
theorem exSup_computable : Computable fun x : ExArg =>
    exSup x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hs0 : Computable fun x : ExArg => x.1.1 := Computable.fst.comp Computable.fst
  have hS : Computable fun x : ExArg => x.1.2 := Computable.snd.comp Computable.fst
  have hg : Computable fun x : ExArg => x.2.1.1 := Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hl : Computable fun x : ExArg => x.2.1.2 := Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hc : Computable fun x : ExArg => x.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hb : Computable fun x : ExArg => x.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hn : Computable fun x : ExArg => x.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have e1 := exAtC_computable.comp (Computable.pair (Computable.pair (Computable.pair hs0 hg) hl) hc)
  have e2 := decExC_computable.comp (Computable.pair (Computable.pair hS hg) hl)
  have e3 := decIdsAll_computable.comp (Computable.pair (Computable.pair (Computable.pair hS hg) hl)
    (Computable.pair hb hn))
  have e4 := gradExC_primrec.to_comp.comp (Computable.pair hS hg)
  have e5 := slotEqIds_computable.comp hs0
  exact (Computable.list_append.comp e1 (Computable.list_append.comp
    (Computable.list_append.comp (Computable.list_append.comp e2 e3) e4) e5)).of_eq fun _ => rfl

end SymPlGH.Decision.Compile.Bal.OddCol
