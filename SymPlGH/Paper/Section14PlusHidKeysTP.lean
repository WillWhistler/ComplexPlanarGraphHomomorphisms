module

public import SymPlGH.Paper.Section14PlusHidKeysRotP
public import SymPlGH.Paper.Section14PlusHidKeysDetP

/-!
# The keys of the expansion of a record, as a program (Lemma 14.36)

The template of the keys of a node (`keyTemplate`) is computed from the node, the record, the items of the earlier
nodes, the lengths of the words and the windows of the program (`keyTemplateP`, `keyTemplateP_run`): the references of a
node that reads earlier nodes, the keys of a fixed tensor with its legs, of the reader of a transport and of a detached
tree, and the segments of a map of a rotated form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run WInfo wIsB windowsOf)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  natProgram natProgram_run wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run isNatProgram isNatProgram_run orBP orBP_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (CP : Cat.Programs) (KP : K.PlusPrograms) (b : ℕ)

/-- The context of a template of keys: the node with its address, the record, the items of the nodes, the lengths of
the words and the windows of the program. -/
abbrev KY := (ℕ × ENode) × (Record × (List (Option (List Item × List Item)) × (List ℕ × List WInfo)))

/-- The encoding of the context of a template of keys. -/
abbrev KYB : BitEncoding KY :=
  prodBitEncoding (prodBitEncoding NB enodeBits) (prodBitEncoding recordData (prodBitEncoding LAccB (prodBitEncoding LNB wIsB)))

/-- The address of the node. -/
abbrev kI : Program KY ℕ KYB NB := (projectFirst NB enodeBits).comp (projectFirst _ _)
/-- The node. -/
abbrev kE : Program KY ENode KYB enodeBits := (projectSecond NB enodeBits).comp (projectFirst _ _)
/-- The record. -/
abbrev kR : Program KY Record KYB recordData := (projectFirst recordData _).comp (projectSecond _ _)
/-- The word program of the record. -/
abbrev kWs : Program KY WordProgram KYB programBits := programP kR
/-- The items of the nodes. -/
abbrev kLegs : Program KY (List (Option (List Item × List Item))) KYB LAccB :=
  (projectFirst LAccB _).comp ((projectSecond recordData _).comp (projectSecond _ _))
/-- The lengths of the words. -/
abbrev kLens : Program KY (List ℕ) KYB LNB :=
  (projectFirst LNB wIsB).comp ((projectSecond LAccB _).comp ((projectSecond recordData _).comp (projectSecond _ _)))
/-- The windows of the program. -/
abbrev kWins : Program KY (List WInfo) KYB wIsB :=
  (projectSecond LNB wIsB).comp ((projectSecond LAccB _).comp ((projectSecond recordData _).comp (projectSecond _ _)))

/-- Whether a leg of `D⁺` carries a variable, in the context of a template of keys. -/
abbrev kLegVar : Program ((ℕ × (ℕ × (ℕ × Letter))) × KY) Bool
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) KYB) BB :=
  (legVarP Cat K CP KP b).comp ((projectFirst _ _).fanout (kR.comp (projectSecond _ _)))

/-- Two references of a node. -/
abbrev refs2K (a c : ℕ) : Program KY (Option (List Seg)) KYB TmB :=
  someSegsP (consP (segInrP (numP kE a)) (singleProgram (segInrP (numP kE c))))

/-- One reference of a node. -/
abbrev ref1K (a : ℕ) : Program KY (Option (List Seg)) KYB TmB := someSegsP (singleProgram (segInrP (numP kE a)))

/-- **The template of the keys of a node**, as a program (`keyTemplate`). -/
def keyTemplateP : Program KY (Option (List Seg)) KYB TmB :=
  let tag := enodeTagP kE
  ifProgram (orBP (isNatProgram tag 2) (orBP (isNatProgram tag 11) (isNatProgram tag 12))) (refs2K 0 1) <|
  ifProgram (isNatProgram tag 6) (refs2K 1 0) <|
  ifProgram (orBP (isNatProgram tag 3) (isNatProgram tag 7)) (ref1K 1) <|
  ifProgram (orBP (isNatProgram tag 4) (orBP (isNatProgram tag 5) (isNatProgram tag 13))) (ref1K 0) <|
  ifProgram (orBP (isNatProgram tag 0) (isNatProgram tag 8))
    (litTP (occKeysVP kI (kLegVar Cat K CP KP b) (natProgram 0) (flatWP CP (legWordWP b kWins (srcNodesP kE)))
      (flatWP CP (legWordWP b kWins (tgtNodesP kE))))) <|
  ifProgram (isNatProgram tag 9)
    (litTP (singleProgram (hidKeyTokP (constant _ NB 3) kI (constant _ NB 0) (constant _ NB 0) (constant _ BB false)
      (constant _ BB false)))) <|
  ifProgram (isNatProgram tag 10) (litTP (detKP CP KP kI kE kWs (kLegVar Cat K CP KP b))) <|
  ifProgram (isNatProgram tag 15) (rotMapKTP CP kWs kLens kLegs kE kI) (litTP (constant _ TB []))

set_option maxRecDepth 20000 in
/-- **The program prints the template of the keys of a node**, at a record whose fixed tensors have at most `b`
letters, with the lengths and the windows of its word program. -/
theorem keyTemplateP_run (i : ℕ) (e : ENode) (r : Record) (legsL : List (Option (List Item × List Item)))
    (hb : ∀ e ∈ r.exprs, match e with
      | .fixed _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ b
      | .fixedMap _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ b
      | _ => True)
    (hbe : match e with
      | .fixed _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ b
      | .fixedMap _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ b
      | _ => True) :
    (keyTemplateP Cat K CP KP b).run ((i, e), (r, (legsL, (wordLens r.program, windowsOf b r.program)))) =
      keyTemplate Cat r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
        (fun a => legsL.getD a none) i e := by
  set y : KY := ((i, e), (r, (legsL, (wordLens r.program, windowsOf b r.program)))) with hy
  have hws : kWs.run y = r.program := by simp [kWs, hy]
  have hv : ∀ i j o a, (kLegVar Cat K CP KP b).run ((i, (j, (o, a))), y) =
      decide (plusVarCount (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a) = 1) := by
    intro i j o a
    simp only [kLegVar, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, hy]
    exact legVarP_run Cat K CP KP b r i j o a hb
  have h1 : ∀ i j o a, plusVarCount (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a) ≤ 1 := by
    intro i j o a
    rw [hidVarCount_stdLegS]
    split_ifs <;> omega
  have hkE : kE.run y = e := by simp [hy]
  have hkI : kI.run y = i := by simp [hy]
  have hkLegs : kLegs.run y = legsL := by simp [hy]
  have hkLens : kLens.run y = wordLens r.program := by simp [hy]
  cases e
  case fixed t sl gl =>
    have hwU := legWordWP_run b kWins (fun z => kWs.run z) (srcNodesP kE) y (by simp [hy])
    have hwV := legWordWP_run b kWins (fun z => kWs.run z) (tgtNodesP kE) y (by simp [hy])
    have hU : (flatWP CP (legWordWP b kWins (srcNodesP kE))).run y = Cat.flatW (legWord r.program sl) := by
      rw [flatWP_run, hwU, hws]
      simp only [srcNodesP, Program.comp_run, projectFirst_run, projectSecond_run, enodeFieldsP_run, hy, ENode.fields]
      rw [legWordW_eq b _ _ (by simp only at hbe; omega)]
    have hV : (flatWP CP (legWordWP b kWins (tgtNodesP kE))).run y = Cat.flatW (legWord r.program gl) := by
      rw [flatWP_run, hwV, hws]
      simp only [tgtNodesP, Program.comp_run, projectFirst_run, projectSecond_run, enodeFieldsP_run, hy, ENode.fields]
      rw [legWordW_eq b _ _ (by simp only at hbe; omega)]
    have hocc := occKeysVP_run kI (kLegVar Cat K CP KP b) (natProgram 0)
      (flatWP CP (legWordWP b kWins (srcNodesP kE))) (flatWP CP (legWordWP b kWins (tgtNodesP kE))) y hv
      (fun j o a => h1 _ j o a)
    rw [hU, hV, hkI, natProgram_run] at hocc
    simp [keyTemplateP, enodeTagP, ifProgram_run, hy, ENode.fields, keyTemplate, nodeTextKeys]
    exact hocc
  case fixedMap t sl gl =>
    have hwU := legWordWP_run b kWins (fun z => kWs.run z) (srcNodesP kE) y (by simp [hy])
    have hwV := legWordWP_run b kWins (fun z => kWs.run z) (tgtNodesP kE) y (by simp [hy])
    have hU : (flatWP CP (legWordWP b kWins (srcNodesP kE))).run y = Cat.flatW (legWord r.program sl) := by
      rw [flatWP_run, hwU, hws]
      simp only [srcNodesP, Program.comp_run, projectFirst_run, projectSecond_run, enodeFieldsP_run, hy, ENode.fields]
      rw [legWordW_eq b _ _ (by simp only at hbe; omega)]
    have hV : (flatWP CP (legWordWP b kWins (tgtNodesP kE))).run y = Cat.flatW (legWord r.program gl) := by
      rw [flatWP_run, hwV, hws]
      simp only [tgtNodesP, Program.comp_run, projectFirst_run, projectSecond_run, enodeFieldsP_run, hy, ENode.fields]
      rw [legWordW_eq b _ _ (by simp only at hbe; omega)]
    have hocc := occKeysVP_run kI (kLegVar Cat K CP KP b) (natProgram 0)
      (flatWP CP (legWordWP b kWins (srcNodesP kE))) (flatWP CP (legWordWP b kWins (tgtNodesP kE))) y hv
      (fun j o a => h1 _ j o a)
    rw [hU, hV, hkI, natProgram_run] at hocc
    simp [keyTemplateP, enodeTagP, ifProgram_run, hy, ENode.fields, keyTemplate, nodeTextKeys]
    exact hocc
  case detached t w =>
    have hd := detKP_run CP KP kI kE kWs (kLegVar Cat K CP KP b) y hkE hv
      (fun j o a => h1 _ j o a) (rotTextKeys Cat r.program (fun a => legsL.getD a none)) (fun _ => [])
    rw [hws, hkI] at hd
    simp [keyTemplateP, enodeTagP, ifProgram_run, hy, ENode.fields, keyTemplate]
    exact hd
  case rotMap tR tL j k =>
    have hrot := rotMapKTP_run CP kWs kLens kLegs kE kI y hkE
    rw [hws, hkLens, hkLegs, hkI, keyTemplateRotDyn_eq Cat r.program
      (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K legsL i tR tL j k] at hrot
    have ht : (enodeTagP kE).run y = 15 := by simp [enodeTagP, hy, ENode.fields]
    simp (config := { decide := true }) only [keyTemplateP, ifProgram_run, orBP_run, isNatProgram_run, ht,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    exact hrot
  case cup p =>
    have ht : (enodeTagP kE).run y = 1 := by simp [enodeTagP, hy, ENode.fields]
    simp only [keyTemplateP, ifProgram_run, orBP_run, isNatProgram_run, ht]
    simp [refs2K, ref1K, numP_run, hy, ENode.fields, keyTemplate, nodeTextKeys, keyTok, constant_run]
  case juxt a c =>
    have ht : (enodeTagP kE).run y = 2 := by simp [enodeTagP, hy, ENode.fields]
    simp only [keyTemplateP, ifProgram_run, orBP_run, isNatProgram_run, ht]
    simp [refs2K, ref1K, numP_run, hy, ENode.fields, keyTemplate, nodeTextKeys, keyTok, constant_run]
  case placeCup p a n =>
    have ht : (enodeTagP kE).run y = 3 := by simp [enodeTagP, hy, ENode.fields]
    simp only [keyTemplateP, ifProgram_run, orBP_run, isNatProgram_run, ht]
    simp [refs2K, ref1K, numP_run, hy, ENode.fields, keyTemplate, nodeTextKeys, keyTok, constant_run]
  case rotate a n =>
    have ht : (enodeTagP kE).run y = 4 := by simp [enodeTagP, hy, ENode.fields]
    simp only [keyTemplateP, ifProgram_run, orBP_run, isNatProgram_run, ht]
    simp [refs2K, ref1K, numP_run, hy, ENode.fields, keyTemplate, nodeTextKeys, keyTok, constant_run]
  case close a n p =>
    have ht : (enodeTagP kE).run y = 5 := by simp [enodeTagP, hy, ENode.fields]
    simp only [keyTemplateP, ifProgram_run, orBP_run, isNatProgram_run, ht]
    simp [refs2K, ref1K, numP_run, hy, ENode.fields, keyTemplate, nodeTextKeys, keyTok, constant_run]
  case apply m a =>
    have ht : (enodeTagP kE).run y = 6 := by simp [enodeTagP, hy, ENode.fields]
    simp only [keyTemplateP, ifProgram_run, orBP_run, isNatProgram_run, ht]
    simp [refs2K, ref1K, numP_run, hy, ENode.fields, keyTemplate, nodeTextKeys, keyTok, constant_run]
  case scalar c a =>
    have ht : (enodeTagP kE).run y = 7 := by simp [enodeTagP, hy, ENode.fields]
    simp only [keyTemplateP, ifProgram_run, orBP_run, isNatProgram_run, ht]
    simp [refs2K, ref1K, numP_run, hy, ENode.fields, keyTemplate, nodeTextKeys, keyTok, constant_run]
  case transport p w inv =>
    have ht : (enodeTagP kE).run y = 9 := by simp [enodeTagP, hy, ENode.fields]
    simp only [keyTemplateP, ifProgram_run, orBP_run, isNatProgram_run, ht]
    simp [refs2K, ref1K, numP_run, hy, ENode.fields, keyTemplate, nodeTextKeys, keyTok, constant_run]
  case mtensor a c =>
    have ht : (enodeTagP kE).run y = 11 := by simp [enodeTagP, hy, ENode.fields]
    simp only [keyTemplateP, ifProgram_run, orBP_run, isNatProgram_run, ht]
    simp [refs2K, ref1K, numP_run, hy, ENode.fields, keyTemplate, nodeTextKeys, keyTok, constant_run]
  case mcomp a c =>
    have ht : (enodeTagP kE).run y = 12 := by simp [enodeTagP, hy, ENode.fields]
    simp only [keyTemplateP, ifProgram_run, orBP_run, isNatProgram_run, ht]
    simp [refs2K, ref1K, numP_run, hy, ENode.fields, keyTemplate, nodeTextKeys, keyTok, constant_run]
  case bend a n =>
    have ht : (enodeTagP kE).run y = 13 := by simp [enodeTagP, hy, ENode.fields]
    simp only [keyTemplateP, ifProgram_run, orBP_run, isNatProgram_run, ht]
    simp [refs2K, ref1K, numP_run, hy, ENode.fields, keyTemplate, nodeTextKeys, keyTok, constant_run]
  case ident p =>
    have ht : (enodeTagP kE).run y = 14 := by simp [enodeTagP, hy, ENode.fields]
    simp only [keyTemplateP, ifProgram_run, orBP_run, isNatProgram_run, ht]
    simp [refs2K, ref1K, numP_run, hy, ENode.fields, keyTemplate, nodeTextKeys, keyTok, constant_run]

end SymPlGH.Paper.Section14Record
