module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelTestTemplates
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledPassProgram
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerLinePrograms

/-!
# The test templates of a step as programs

Lemmas 17.26 and 12.8 (Local
step: the comparison and the next norm are complete tests of the templates).

The operations on labelled templates are programs: the copies reading one tuple (`whichELProg`), the wires put to the
left of an entry (`prependLProg`), the label references of letters bent back (`bentLabsProg`), the shift of a
template (`shiftTLProg`), its rotation (`rotTLProg`, through the closed form `rotTL_closed`), its mirror
(`mirrorTLProg`), and so the comparison template (`compareTLProg`) and the norm template (`normTLProg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured Strand

section Entries

variable {m R nA nC : ℕ}

abbrev LabelTemplatePrograms.EB (m R nA nC : ℕ) := refEntryLBits m R nA nC
open LabelTemplatePrograms
abbrev AB (nA nC : ℕ) := prodBitEncoding (finBitEncoding nA) (tagRefsLBits nC)
abbrev LabelTemplatePrograms.LB (nC : ℕ) := listBitEncoding (labRefBits nC)

/-- Assemble a labelled entry from its parts. -/
def mkEntryL {X : Type} {xb : BitEncoding X} (code : Program X (MoveCode m) xb (moveCodeBits m))
    (tabbed : Program X Bool xb boolBitEncoding) (atom : Program X (Fin nA × TagRefsL nC) xb (AB nA nC))
    (κ : Program X (Fin R) xb (finBitEncoding R)) : Program X (RefEntryL m R nA nC) xb (EB m R nA nC) :=
  code.fanout (tabbed.fanout (atom.fanout κ))

/-- The labelled entry constructor program assembles its components. -/
@[simp] theorem mkEntryL_run {X : Type} {xb : BitEncoding X} (code : Program X (MoveCode m) xb (moveCodeBits m))
    (tabbed : Program X Bool xb boolBitEncoding) (atom : Program X (Fin nA × TagRefsL nC) xb (AB nA nC))
    (κ : Program X (Fin R) xb (finBitEncoding R)) (x : X) :
    (mkEntryL code tabbed atom κ).run x = (code.run x, (tabbed.run x, (atom.run x, κ.run x))) := rfl

/-- The parts of a labelled entry. -/
def eCodeL : Program (RefEntryL m R nA nC) (MoveCode m) (EB m R nA nC) (moveCodeBits m) :=
  projectFirst _ _
/-- The projection of a reference entry to its table flag. -/
def eTabL : Program (RefEntryL m R nA nC) Bool (EB m R nA nC) boolBitEncoding :=
  (projectFirst _ _).comp (projectSecond (moveCodeBits m) _)
/-- The projection of a reference entry to its atom and tag references. -/
def eAtomL : Program (RefEntryL m R nA nC) (Fin nA × TagRefsL nC) (EB m R nA nC) (AB nA nC) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond (moveCodeBits m) _))
/-- The projection of a reference entry to its `κ` index. -/
def eKappaL : Program (RefEntryL m R nA nC) (Fin R) (EB m R nA nC) (finBitEncoding R) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond (moveCodeBits m) _))

/-- `whichLabRef b` as a program. -/
def whichLabRefProg (b : Bool) : Program (LabRef nC) (LabRef nC) (labRefBits nC) (labRefBits nC) := by
  let CB := prodBitEncoding (finBitEncoding nC) boolBitEncoding
  let rest := projectSecond boolBitEncoding (prodBitEncoding tagRefBits CB)
  let tr := (projectFirst tagRefBits CB).comp rest
  let cb := (projectSecond tagRefBits CB).comp rest
  let tr' := (constant (labRefBits nC) boolBitEncoding b).fanout
    ((projectSecond boolBitEncoding natBitEncoding).comp tr)
  exact (projectFirst boolBitEncoding (prodBitEncoding tagRefBits CB)).fanout (tr'.fanout cb)

/-- The selection program selects a label reference. -/
theorem whichLabRefProg_run (b : Bool) (r : LabRef nC) : (whichLabRefProg b).run r = whichLabRef b r := rfl

/-- `whichRefsL b` as a program. -/
def whichRefsLProg (b : Bool) : Program (TagRefsL nC) (TagRefsL nC) (tagRefsLBits nC) (tagRefsLBits nC) := by
  let rs := projectFirst tagRefsBits (prodBitEncoding (LB nC) (LB nC))
  let ls := (projectFirst (LB nC) (LB nC)).comp (projectSecond tagRefsBits (prodBitEncoding (LB nC) (LB nC)))
  let ins := (projectSecond (LB nC) (LB nC)).comp (projectSecond tagRefsBits (prodBitEncoding (LB nC) (LB nC)))
  let r1 := (projectFirst _ _).comp rs
  let r2 := (projectFirst _ _).comp ((projectSecond _ _).comp rs)
  let r3 := (projectSecond _ _).comp ((projectSecond _ _).comp rs)
  let w := fun (r : Program (TagRefsL nC) TagRef (tagRefsLBits nC) tagRefBits) =>
    (constant (tagRefsLBits nC) boolBitEncoding b).fanout ((projectSecond boolBitEncoding natBitEncoding).comp r)
  exact ((w r1).fanout ((w r2).fanout (w r3))).fanout
    (((mapFramedList (whichLabRefProg b)).comp ls).fanout ((mapFramedList (whichLabRefProg b)).comp ins))

/-- The selection program selects the references. -/
theorem whichRefsLProg_run (b : Bool) (rs : TagRefsL nC) : (whichRefsLProg b).run rs = whichRefsL b rs := by
  simp only [whichRefsLProg, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    constant_run, mapFramedList_run]
  rfl

/-- `whichEL b` as a program. -/
def whichELProg (b : Bool) : Program (RefEntryL m R nA nC) (RefEntryL m R nA nC) (EB m R nA nC) (EB m R nA nC) :=
  mkEntryL eCodeL eTabL (((projectFirst (finBitEncoding nA) (tagRefsLBits nC)).comp eAtomL).fanout
    ((whichRefsLProg b).comp ((projectSecond (finBitEncoding nA) (tagRefsLBits nC)).comp eAtomL))) eKappaL

/-- The selection program selects a labelled entry. -/
theorem whichELProg_run (b : Bool) (e : RefEntryL m R nA nC) : (whichELProg b).run e = whichEL b e := by
  simp only [whichELProg, mkEntryL_run, Program.fanout_run, Program.comp_run, whichRefsLProg_run]
  rfl

/-- The selection program computes the selection function. -/
theorem whichELProg_run_fun (b : Bool) :
    (whichELProg (m := m) (R := R) (nA := nA) (nC := nC) b).run = whichEL b :=
  funext (whichELProg_run b)

/-- `prependL` as a program. -/
def prependLProg : Program (List (LabRef nC) × RefEntryL m R nA nC) (RefEntryL m R nA nC)
    (prodBitEncoding (LB nC) (EB m R nA nC)) (EB m R nA nC) := by
  let ctx := projectFirst (LB nC) (EB m R nA nC)
  let e := projectSecond (LB nC) (EB m R nA nC)
  let a := eAtomL.comp e
  let rs := (projectSecond (finBitEncoding nA) (tagRefsLBits nC)).comp a
  let refs := (projectFirst tagRefsBits (prodBitEncoding (LB nC) (LB nC))).comp rs
  let ls := (projectFirst (LB nC) (LB nC)).comp ((projectSecond tagRefsBits (prodBitEncoding (LB nC) (LB nC))).comp rs)
  let ins := (projectSecond (LB nC) (LB nC)).comp
    ((projectSecond tagRefsBits (prodBitEncoding (LB nC) (LB nC))).comp rs)
  let ls' := (appendFramedList (labRefBits nC)).comp (ctx.fanout ls)
  exact mkEntryL (eCodeL.comp e) (eTabL.comp e)
    (((projectFirst (finBitEncoding nA) (tagRefsLBits nC)).comp a).fanout (refs.fanout (ls'.fanout ins)))
    (eKappaL.comp e)

/-- The prepend program prepends a context to a labelled entry. -/
theorem prependLProg_run (ctx : List (LabRef nC)) (e : RefEntryL m R nA nC) :
    (prependLProg (m := m) (R := R) (nA := nA)).run (ctx, e) = prependL ctx e := by
  simp only [prependLProg, mkEntryL_run, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    appendFramedList_run]
  rfl

/-- `revLab` as a program. -/
def revLabProg : Program (LabRef nC) (LabRef nC) (labRefBits nC) (labRefBits nC) := by
  let CB := prodBitEncoding (finBitEncoding nC) boolBitEncoding
  let rest := projectSecond boolBitEncoding (prodBitEncoding tagRefBits CB)
  let tr := (projectFirst tagRefBits CB).comp rest
  let cb := (projectSecond tagRefBits CB).comp rest
  let c := (projectFirst (finBitEncoding nC) boolBitEncoding).comp cb
  let o := (ofFiniteDomain boolBitEncoding boolBitEncoding fun b : Bool => !b).comp
    ((projectSecond (finBitEncoding nC) boolBitEncoding).comp cb)
  exact (projectFirst boolBitEncoding (prodBitEncoding tagRefBits CB)).fanout (tr.fanout (c.fanout o))

/-- The reversal program reverses a label reference. -/
theorem revLabProg_run (r : LabRef nC) : (revLabProg (nC := nC)).run r = revLab r := by
  obtain ⟨a, b, c, o⟩ := r
  cases o <;> rfl

/-- `bentLabs` as a program. -/
def bentLabsProg : Program (List (LabRef nC)) (List (LabRef nC)) (LB nC) (LB nC) :=
  (reverseFramedList (labRefBits nC)).comp (mapFramedList revLabProg)

/-- The bent label program bends the label references. -/
theorem bentLabsProg_run (ls : List (LabRef nC)) : (bentLabsProg (nC := nC)).run ls = bentLabs ls := by
  simp only [bentLabsProg, Program.comp_run, mapFramedList_run, reverseFramedList_run, bentLabs]
  congr 1

/-- The label references of a list, all read from the tuple `b`. -/
def whichLabsProg (b : Bool) : Program (List (LabRef nC)) (List (LabRef nC)) (LB nC) (LB nC) :=
  mapFramedList (whichLabRefProg b)

/-- The selection program selects the label references. -/
theorem whichLabsProg_run (b : Bool) (ls : List (LabRef nC)) :
    (whichLabsProg (nC := nC) b).run ls = ls.map (whichLabRef b) := by
  simp [whichLabsProg, whichLabRefProg_run]

variable (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)

/-- `mirrorEL` as a program. -/
def mirrorELProg : Program (RefEntryL m R nA nC) (RefEntryL m R nA nC) (EB m R nA nC) (EB m R nA nC) := by
  let RB := prodBitEncoding natBitEncoding (prodBitEncoding (finBitEncoding m) zBits)
  let code := eCodeL (m := m) (R := R) (nA := nA) (nC := nC)
  let kind := (projectFirst (finBitEncoding 4) RB).comp code
  let slot := (projectFirst natBitEncoding (prodBitEncoding (finBitEncoding m) zBits)).comp
    ((projectSecond (finBitEncoding 4) RB).comp code)
  let letter := (projectFirst (finBitEncoding m) zBits).comp ((projectSecond natBitEncoding
    (prodBitEncoding (finBitEncoding m) zBits)).comp ((projectSecond (finBitEncoding 4) RB).comp code))
  let shift := (projectSecond (finBitEncoding m) zBits).comp ((projectSecond natBitEncoding
    (prodBitEncoding (finBitEncoding m) zBits)).comp ((projectSecond (finBitEncoding 4) RB).comp code))
  let kind' := (ofFiniteDomain (finBitEncoding 4) (finBitEncoding 4)
    (fun k : Fin 4 => if k = 2 then (3 : Fin 4) else if k = 3 then (2 : Fin 4) else k)).comp kind
  let letter' := (ofFiniteDomain (prodBitEncoding (finBitEncoding 4) (finBitEncoding m)) (finBitEncoding m)
    (fun p : Fin 4 × Fin m => if p.1 = 1 then adjLetter p.2 else if p.1 = 2 ∨ p.1 = 3 then conjLetter p.2
      else p.2)).comp (kind.fanout letter)
  let κ' := (ofFiniteDomain (prodBitEncoding (finBitEncoding 4) (finBitEncoding R)) (finBitEncoding R)
    (fun p : Fin 4 × Fin R => if p.1 = 1 then adjTab p.2 else if p.1 = 2 ∨ p.1 = 3 then conjTab p.2
      else p.2)).comp (kind.fanout eKappaL)
  exact mkEntryL (kind'.fanout (slot.fanout (letter'.fanout shift))) eTabL eAtomL κ'

/-- The mirror program mirrors a labelled entry. -/
theorem mirrorELProg_run (e : RefEntryL m R nA nC) :
    (mirrorELProg adjLetter conjLetter adjTab conjTab).run e = mirrorEL adjLetter conjLetter adjTab conjTab e := by
  obtain ⟨⟨a, b, c, f⟩, g, h, j⟩ := e
  fin_cases a <;> rfl

/-- `mirrorTL` as a program. -/
def mirrorTLProg : Program (List (RefEntryL m R nA nC)) (List (RefEntryL m R nA nC)) (listBitEncoding (EB m R nA nC))
    (listBitEncoding (EB m R nA nC)) :=
  (reverseFramedList (EB m R nA nC)).comp (mapFramedList (mirrorELProg adjLetter conjLetter adjTab conjTab))

/-- The mirror program mirrors a labelled template. -/
theorem mirrorTLProg_run (S : List (RefEntryL m R nA nC)) :
    (mirrorTLProg adjLetter conjLetter adjTab conjTab).run S = mirrorTL adjLetter conjLetter adjTab conjTab S := by
  simp only [mirrorTLProg, Program.comp_run, mapFramedList_run, reverseFramedList_run, mirrorTL]
  congr 1
  exact List.map_congr_left fun e _ => mirrorELProg_run adjLetter conjLetter adjTab conjTab e

/-- `normTL` as a program. -/
def normTLProg : Program (List (RefEntryL m R nA nC)) (List (RefEntryL m R nA nC)) (listBitEncoding (EB m R nA nC))
    (listBitEncoding (EB m R nA nC)) :=
  (appendFramedList (EB m R nA nC)).comp ((Program.identity _).fanout
    (mirrorTLProg adjLetter conjLetter adjTab conjTab))

/-- The norm template program computes the norm template. -/
theorem normTLProg_run (S : List (RefEntryL m R nA nC)) :
    (normTLProg adjLetter conjLetter adjTab conjTab).run S = normTL adjLetter conjLetter adjTab conjTab S := by
  simp [normTLProg, mirrorTLProg_run, normTL]

end Entries

/-! ## Rotations -/

section Rotations

variable {m R nA nC : ℕ} [NeZero nA] [NeZero R] (idL : Fin m)

abbrev EB' (m R nA nC : ℕ) := refEntryLBits m R nA nC
abbrev TLB (m R nA nC : ℕ) := listBitEncoding (refEntryLBits m R nA nC)

/-- **The rotation of a template in closed form**: `k` identity cups, the template shifted by `k`, and `k` identity
caps in reverse order. -/
theorem rotTL_closed (S : List (RefEntryL m R nA nC)) : ∀ k : ℕ,
    rotTL idL k S = (List.range k).map (idCupEL idL) ++ S.map (shiftRefL k) ++
      (List.range k).map (fun i => idCapEL idL (k - 1 - i))
  | 0 => by
    have : S.map (shiftRefL 0) = S := by
      refine (List.map_congr_left fun e _ => ?_).trans (List.map_id S)
      obtain ⟨⟨a, b, c⟩, rest⟩ := e
      simp [shiftRefL]
    simp [rotTL, this]
  | k + 1 => by
    rw [rotTL, Function.iterate_succ_apply', ← rotTL, rotTL_closed S k, rot1TL]
    have h1 : (List.range (k + 1)).map (idCupEL (R := R) (nA := nA) (nC := nC) idL) =
        idCupEL idL 0 :: ((List.range k).map (idCupEL idL)).map (shiftRefL 1) := by
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp, idCupEL, plainRefL, shiftRefL, Prod.mk.injEq, and_true, true_and]
      omega
    have h2 : (List.range (k + 1)).map (fun i => idCapEL (R := R) (nA := nA) (nC := nC) idL (k + 1 - 1 - i)) =
        ((List.range k).map (fun i => idCapEL idL (k - 1 - i))).map (shiftRefL 1) ++ [idCapEL idL 0] := by
      simp only [List.range_succ, List.map_append, List.map_map, List.map_cons, List.map_nil]
      congr 1
      · refine List.map_congr_left fun i hi => ?_
        have := List.mem_range.mp hi
        simp only [Function.comp, idCapEL, plainRefL, shiftRefL, Prod.mk.injEq, and_true, true_and]
        omega
      · simp
    have h3 : (S.map (shiftRefL k)).map (shiftRefL 1) = S.map (shiftRefL (k + 1)) := by
      simp only [List.map_map]
      refine List.map_congr_left fun e _ => ?_
      obtain ⟨⟨a, b, c⟩, rest⟩ := e
      simp only [Function.comp, shiftRefL, Prod.mk.injEq, and_true, true_and]
      omega
    rw [h1, h2]
    simp only [List.map_append, h3, List.append_assoc, List.cons_append, List.nil_append]

/-- An identity cup (`kind = 2`) or cap (`kind = 3`) at a slot. -/
def idEntryProgL {X : Type} {xb : BitEncoding X} (kind : Fin 4) (slot : Program X ℕ xb natBitEncoding) :
    Program X (RefEntryL m R nA nC) xb (EB' m R nA nC) :=
  mkEntryL ((constant _ _ kind).fanout (slot.fanout ((constant _ _ idL).fanout (constant _ zBits 0))))
    (constant _ _ false) (constant _ _ (0, ((false, 0), (false, 0), (false, 0)), [], [])) (constant _ _ 0)

/-- `0, 1, …, k - 1`, read off a list of length at least `k`. -/
def rangeProgL : Program (ℕ × List (RefEntryL m R nA nC)) (List ℕ)
    (prodBitEncoding natBitEncoding (TLB m R nA nC)) natsBits :=
  (takeFramedList natBitEncoding).comp ((projectFirst _ _).fanout ((indicesProgram (EB' m R nA nC)).comp
    ((appendFramedList (EB' m R nA nC)).comp (((projectSecond natBitEncoding (TLB m R nA nC))).fanout
      ((appendFramedList (EB' m R nA nC)).comp ((projectSecond natBitEncoding (TLB m R nA nC)).fanout
        ((consFramedList (EB' m R nA nC)).comp ((idEntryProgL idL 2 (constant _ _ 0)).fanout
          ((singletonFramedList (EB' m R nA nC)).comp (idEntryProgL idL 2 (constant _ _ 0)))))))))))

/-- The range program lists the range. -/
theorem rangeProgL_run (k : ℕ) (S : List (RefEntryL m R nA nC)) (hk : k ≤ 2 * S.length + 2) :
    (rangeProgL idL).run (k, S) = List.range k := by
  simp only [rangeProgL, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    takeFramedList_run, indicesProgram_run, appendFramedList_run, consFramedList_run, singletonFramedList_run]
  simp only [List.length_append, List.length_cons, List.take_range]
  congr 1
  omega

/-- `S.map (shiftRefL k)`. -/
def shiftTLProg : Program (ℕ × List (RefEntryL m R nA nC)) (List (RefEntryL m R nA nC))
    (prodBitEncoding natBitEncoding (TLB m R nA nC)) (TLB m R nA nC) :=
  retainedWordRow Ribbon.shiftProgL

/-- The shift program shifts a labelled template. -/
theorem shiftTLProg_run (k : ℕ) (S : List (RefEntryL m R nA nC)) :
    (shiftTLProg (m := m) (R := R) (nA := nA) (nC := nC)).run (k, S) = S.map (shiftRefL k) := by
  simp [shiftTLProg, retainedWordRow_run, Ribbon.shiftProgL_run]

/-- `rotTL`, for a rotation by at most `2 |S| + 2`. -/
def rotTLProg : Program (ℕ × List (RefEntryL m R nA nC)) (List (RefEntryL m R nA nC))
    (prodBitEncoding natBitEncoding (TLB m R nA nC)) (TLB m R nA nC) := by
  let k := projectFirst natBitEncoding (TLB m R nA nC)
  let rg := rangeProgL (nA := nA) (nC := nC) (R := R) idL
  let cups := (mapFramedList (idEntryProgL (R := R) (nA := nA) (nC := nC) (xb := natBitEncoding) idL 2
    (Program.identity _))).comp rg
  let capC : Program (ℕ × ℕ) (RefEntryL m R nA nC) (prodBitEncoding natBitEncoding natBitEncoding)
      (EB' m R nA nC) :=
    idEntryProgL idL 3 (subtract.comp ((subtract.comp ((projectFirst _ _).fanout
      (constant _ natBitEncoding 1))).fanout (projectSecond _ _)))
  let caps := (retainedWordRow capC).comp (k.fanout rg)
  let sh : Program _ _ (prodBitEncoding natBitEncoding (TLB m R nA nC)) (TLB m R nA nC) := shiftTLProg
  exact (appendFramedList (EB' m R nA nC)).comp (((appendFramedList (EB' m R nA nC)).comp (cups.fanout sh)).fanout
    caps)

/-- The rotation program rotates a labelled template. -/
theorem rotTLProg_run (k : ℕ) (S : List (RefEntryL m R nA nC)) (hk : k ≤ 2 * S.length + 2) :
    (rotTLProg idL).run (k, S) = rotTL idL k S := by
  rw [rotTL_closed]
  simp only [rotTLProg, Program.comp_run, Program.fanout_run, projectFirst_run, appendFramedList_run,
    mapFramedList_run, retainedWordRow_run, rangeProgL_run idL k S hk, shiftTLProg_run]
  simp [idEntryProgL, idCupEL, idCapEL, plainRefL]

end Rotations

/-! ## The comparison template -/

section Compare

variable {m R nA nC : ℕ} [NeZero nA] [NeZero R] (idL : Fin m) (adjLetter conjLetter : Fin m → Fin m)
  (adjTab conjTab : Fin R → Fin R)

abbrev TLB' (m R nA nC : ℕ) := listBitEncoding (refEntryLBits m R nA nC)
abbrev LB' (nC : ℕ) := listBitEncoding (labRefBits nC)
/-- Bits of the input of the comparison template program. -/
abbrev cmpInBits (m R nA nC : ℕ) :=
  prodBitEncoding (TLB' m R nA nC) (prodBitEncoding (LB' nC) (prodBitEncoding (LB' nC)
    (prodBitEncoding natBitEncoding natBitEncoding)))

/-- **The comparison template as a program**, for rotations by at most `2 |P| + 2`. -/
def compareTLProg : Program (List (RefEntryL m R nA nC) × List (LabRef nC) × List (LabRef nC) × ℕ × ℕ)
    (List (RefEntryL m R nA nC)) (cmpInBits m R nA nC) (TLB' m R nA nC) := by
  let I := cmpInBits m R nA nC
  let NB := prodBitEncoding natBitEncoding natBitEncoding
  let P := projectFirst (TLB' m R nA nC) (prodBitEncoding (LB' nC) (prodBitEncoding (LB' nC) NB))
  let r1 := projectSecond (TLB' m R nA nC) (prodBitEncoding (LB' nC) (prodBitEncoding (LB' nC) NB))
  let Ls := (projectFirst (LB' nC) (prodBitEncoding (LB' nC) NB)).comp r1
  let r2 := (projectSecond (LB' nC) (prodBitEncoding (LB' nC) NB)).comp r1
  let Us := (projectFirst (LB' nC) NB).comp r2
  let r3 := (projectSecond (LB' nC) NB).comp r2
  let i := (projectFirst natBitEncoding natBitEncoding).comp r3
  let w := (projectSecond natBitEncoding natBitEncoding).comp r3
  let iw := add.comp (i.fanout w)
  let Pz := (mapFramedList (whichELProg (m := m) (R := R) (nA := nA) (nC := nC) false)).comp P
  let Pw := (mapFramedList (whichELProg (m := m) (R := R) (nA := nA) (nC := nC) true)).comp P
  let app := fun {α : Type} {ab : BitEncoding α} (x y : Program _ (List α) I (listBitEncoding ab)) =>
    (appendFramedList ab).comp (x.fanout y)
  let LsF := (whichLabsProg false).comp Ls
  let LsT := (whichLabsProg true).comp Ls
  let UsT := (whichLabsProg true).comp Us
  let ctx2 := app LsF (bentLabsProg.comp LsT)
  let LUsT := (whichLabsProg true).comp (app Ls Us)
  let ctx3 := app (app LsF UsT) (bentLabsProg.comp LUsT)
  let S2 := (retainedWordRow (prependLProg (m := m) (R := R) (nA := nA) (nC := nC))).comp (ctx2.fanout Pw)
  let S3 := (retainedWordRow (prependLProg (m := m) (R := R) (nA := nA) (nC := nC))).comp (ctx3.fanout Pw)
  let p2 := (shiftTLProg (m := m) (R := R) (nA := nA) (nC := nC)).comp (i.fanout ((rotTLProg idL).comp (i.fanout S2)))
  let p3 := (shiftTLProg (m := m) (R := R) (nA := nA) (nC := nC)).comp (iw.fanout
    ((mirrorTLProg adjLetter conjLetter adjTab conjTab).comp ((rotTLProg idL).comp (iw.fanout S3))))
  let p4 := (mirrorTLProg adjLetter conjLetter adjTab conjTab).comp Pz
  exact app (app (app Pz p2) p3) p4

/-- The comparison template program computes the comparison template. -/
theorem compareTLProg_run (P : List (RefEntryL m R nA nC)) (Ls Us : List (LabRef nC)) (i w : ℕ)
    (hi : i + w ≤ 2 * P.length + 2) :
    (compareTLProg idL adjLetter conjLetter adjTab conjTab).run (P, Ls, Us, i, w) =
      compareTL idL adjLetter conjLetter adjTab conjTab P Ls Us i w := by
  simp only [compareTLProg, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    appendFramedList_run, mapFramedList_run, whichELProg_run_fun, add_run, whichLabsProg_run, bentLabsProg_run,
    retainedWordRow_run, prependLProg_run, shiftTLProg_run, mirrorTLProg_run, compareTL]
  rw [rotTLProg_run idL i _ (by rw [List.length_map, List.length_map]; omega),
    rotTLProg_run idL (i + w) _ (by rw [List.length_map, List.length_map]; omega)]

end Compare

end SymPlGH.Evaluation.Ordinary.TypedRecord
