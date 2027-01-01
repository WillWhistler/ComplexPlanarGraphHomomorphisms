module

public import SymPlGH.Paper.Section14RecordProgramRotFace
public import SymPlGH.Paper.Section14RecordProgramShadedStrings

/-!
# The steps of the shaded doubled leaf by machines (proof of Lemma 14.23)

The juxtaposition with a form
(`slJuxtStep`), the box of a closed tree (`slBoxStep`) and a closing (`closeStep`) are computed by machines on every
input, from machines for the operations of the kit on forms (`LeafMachines`: the rotations at a node of a program, the
gathered wires, labels and scalars, the letter of a bank wire, the label of a base vector and the fixed scalar of a
box).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run
  entProgram entProgram_run eqP eqP_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run revProgram revProgram_run wordLensProgram wordLensProgram_run
  wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run addP addP_run getDP getDP_run
  notP notP_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **Machines for the operations of the kit on forms** used by the shaded doubled leaf: the rotations at a node of a
program, the gathered wires of a juxtaposition, its label and the index of its scalar, the letter of a bank wire, the
label of the base vector of a bank wire and the fixed scalar of a box. -/
structure LeafMachines (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) where
  rot : RotMachines ops
  gatherR : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) (Option ℕ) quadBits optNB
  gatherL : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) (Option ℕ) quadBits optNB
  gatherTag : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) ℕ quadBits NB
  gatherConst : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) ℕ quadBits NB
  wire : Program ℕ (ℕ × Bool) NB (prodBitEncoding NB BB)
  baseTag : Program ℕ ℕ NB NB
  scaleP : Program ℕ ℕ NB NB
  gatherR_run : ∀ R₁ L₁ R₂ L₂, gatherR.run (R₁, L₁, R₂, L₂) = ops.gatherR R₁ L₁ R₂ L₂
  gatherL_run : ∀ R₁ L₁ R₂ L₂, gatherL.run (R₁, L₁, R₂, L₂) = ops.gatherL R₁ L₁ R₂ L₂
  gatherTag_run : ∀ R₁ L₁ R₂ L₂, gatherTag.run (R₁, L₁, R₂, L₂) = ops.gatherTag R₁ L₁ R₂ L₂
  gatherConst_run : ∀ R₁ L₁ R₂ L₂, gatherConst.run (R₁, L₁, R₂, L₂) = ops.gatherConst R₁ L₁ R₂ L₂
  wire_run : ∀ b, wire.run b = K.wire b
  baseTag_run : ∀ b, baseTag.run b = ops.baseTag b
  scaleP_run : ∀ b, scaleP.run b = scale b

section Records

variable {J : Type} {eJ : BitEncoding J}

/-- A record with another program. -/
def withProgramP (r : Program J Record eJ recordData) (w : Program J WordProgram eJ programBits) :
    Program J Record eJ recordData :=
  recordP (graphP r) (vertexTreesP r) (stretchesP r) (facesP r) w (exprsP r) (formsP r) (qP r)

@[simp] theorem withProgramP_run (r : Program J Record eJ recordData) (w : Program J WordProgram eJ programBits)
    (j : J) : (withProgramP r w).run j = { r.run j with program := w.run j } := rfl

/-- A record with nodes appended to its expressions. -/
def pushP (r : Program J Record eJ recordData) (es : Program J (List ENode) eJ (listBitEncoding enodeBits)) :
    Program J Record eJ recordData :=
  recordP (graphP r) (vertexTreesP r) (stretchesP r) (facesP r) (programP r) (appP (exprsP r) es) (formsP r) (qP r)

@[simp] theorem pushP_run (r : Program J Record eJ recordData)
    (es : Program J (List ENode) eJ (listBitEncoding enodeBits)) (j : J) :
    (pushP r es).run j = (r.run j).pushExprs (es.run j) := by
  rw [Record.pushExprs_eq_with]; rfl

/-- A letter node of the program. -/
def letterNodeP (x : Program J (ℕ × Bool) eJ (prodBitEncoding NB BB)) : Program J (WordNode ℕ ℕ) eJ wordNodeBits :=
  castP wordNodeBits ((ifProgram ((projectSecond NB BB).comp x) (natProgram 2) (natProgram 1)).fanout
    (((projectFirst NB BB).comp x).fanout (natProgram 0))) (fun j => .letter (x.run j).1 (x.run j).2) fun j => by
      simp only [Program.fanout_run, ifProgram_run, natProgram_run, Program.comp_run, Function.comp_apply,
        projectSecond_run, projectFirst_run]
      cases (x.run j).2 <;> rfl

@[simp] theorem letterNodeP_run (x : Program J (ℕ × Bool) eJ (prodBitEncoding NB BB)) (j : J) :
    (letterNodeP x).run j = .letter (x.run j).1 (x.run j).2 := rfl

/-- The node `detached t w`. -/
def detachedP (t : Program J RTree eJ rtreeBits) (w : Program J ℕ eJ NB) : Program J ENode eJ enodeBits :=
  enodeP ((natProgram 10).fanout ((singleProgram w).fanout ((constant _ LNB []).fanout ((constant _ LNB []).fanout
    ((optionSome rtreeBits).comp t))))) (fun j => .detached (t.run j) (w.run j)) fun _ => by simp [ENode.fields]

/-- The node `apply m a`. -/
def applyNodeP (m a : Program J ℕ eJ NB) : Program J ENode eJ enodeBits :=
  enodeP ((natProgram 6).fanout ((SymPlGH.Evaluation.Odd.Record.EvenProg.consP m (singleProgram a)).fanout
    ((constant _ LNB []).fanout ((constant _ LNB []).fanout (constant _ (optionBitEncoding rtreeBits) none)))))
    (fun j => .apply (m.run j) (a.run j)) fun _ => by simp [ENode.fields]

@[simp] theorem detachedP_run (t : Program J RTree eJ rtreeBits) (w : Program J ℕ eJ NB) (j : J) :
    (detachedP t w).run j = .detached (t.run j) (w.run j) := rfl
@[simp] theorem applyNodeP_run (m a : Program J ℕ eJ NB) (j : J) : (applyNodeP m a).run j = .apply (m.run j) (a.run j) := rfl

end Records

/-! ## Letters of items -/

theorem slLetters_eq_sum (ws : WordProgram) (l : List (ℕ × Bool)) :
    slLetters ws l = (l.map fun x => (wordLens ws).getD x.1 0).sum := by
  unfold slLetters itemsString
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [length_crossWord, word_length]

section Letters

variable {J : Type} {eJ : BitEncoding J}

/-- **The letters of a list of items**, by the lengths of the words of the program. -/
def slLettersP (ws : Program J WordProgram eJ programBits) (l : Program J (List (ℕ × Bool)) eJ itemsBits) :
    Program J ℕ eJ NB :=
  sumP (mapWithProgram l (getDP (itFstP (entProgram strItemBits)) (inProgram (wordLensProgram.comp ws)) 0))

@[simp] theorem slLettersP_run (ws : Program J WordProgram eJ programBits)
    (l : Program J (List (ℕ × Bool)) eJ itemsBits) (j : J) :
    (slLettersP ws l).run j = slLetters (ws.run j) (l.run j) := by
  simp [slLettersP, slLetters_eq_sum, wordLensProgram_run]

/-- The items read backwards, each against its node. -/
def dualListP (l : Program J (List (ℕ × Bool)) eJ itemsBits) : Program J (List (ℕ × Bool)) eJ itemsBits :=
  mapWithProgram (revProgram l) ((itFstP (entProgram strItemBits)).fanout (notP (itSndP (entProgram strItemBits))))

@[simp] theorem dualListP_run (l : Program J (List (ℕ × Bool)) eJ itemsBits) (j : J) :
    (dualListP l).run j = dualList (l.run j) := by
  simp [dualListP, dualList]

end Letters

/-! ## The steps -/

section Steps

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
variable {J : Type} {eJ : BitEncoding J}

/-- The encoding of a record with a form. -/
abbrev rfBits : BitEncoding (Record × BVForm) := prodBitEncoding recordData bvformBits

/-- **The juxtaposition of the node of a form with the node of the form `f₂`** (`slJuxtStep`). -/
def slJuxtStepP (f₂ : Program J BVForm eJ bvformBits) (r : Program J Record eJ recordData)
    (f₁ : Program J BVForm eJ bvformBits) : Program J (Record × BVForm) eJ rfBits :=
  let q := quadP f₁ f₂
  let R := M.gatherR.comp q
  let L := M.gatherL.comp q
  let src := appP (optToListP R) (optToListP L)
  let tgt := appP (appP (optToListP (fRightP f₁)) (optToListP (fLeftP f₁)))
    (appP (optToListP (fRightP f₂)) (optToListP (fLeftP f₂)))
  let n₀ := lengthProgram (programP r)
  let g := lengthProgram (exprsP r)
  let r₁ := withProgramP r (appP (programP r) (mapWithProgram (appP src tgt) (letterNodeP (M.wire.comp (entProgram NB)))))
  (pushP r₁ (SymPlGH.Evaluation.Odd.Record.EvenProg.consP
      (fixedMapP (M.gatherTag.comp q) (mapWithProgram (indicesP src) (addP (inProgram n₀) (entProgram NB)))
        (mapWithProgram (indicesP tgt) (addP (addP (inProgram n₀) (inProgram (lengthProgram src))) (entProgram NB))))
      (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (mtensorP (fMapP f₁) (fMapP f₂))
        (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (mcompP g (addP g (natProgram 1)))
          (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (scalarP (M.gatherConst.comp q) (addP g (natProgram 2)))
            (singleProgram (juxtP (fNodeP f₁) (fNodeP f₂)))))))).fanout
    (bvformP (addP g (natProgram 4)) R L (addP g (natProgram 3)))

theorem slJuxtStepP_run (f₂ : Program J BVForm eJ bvformBits) (r : Program J Record eJ recordData)
    (f₁ : Program J BVForm eJ bvformBits) (j : J) :
    (slJuxtStepP M f₂ r f₁).run j = slJuxtStep ops (f₂.run j) (r.run j, f₁.run j) := by
  simp only [slJuxtStepP, slJuxtStep, Program.fanout_run, pushP_run, withProgramP_run, appP_run, programP_run,
    mapWithProgram_run, Program.comp_run, Function.comp_apply, entProgram_run, letterNodeP_run, M.wire_run, optToListP_run,
    quadP_run, M.gatherR_run, M.gatherL_run, fRightP_run, fLeftP_run,
    SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, fixedMapP_run, M.gatherTag_run, indicesP_run, addP_run,
    inProgram_run, lengthProgram_run, mtensorP_run, fMapP_run, mcompP_run, exprsP_run, natProgram_run, scalarP_run,
    M.gatherConst_run, singleProgram_run, juxtP_run, fNodeP_run, bvformP_run, slWireNodes, slOptWires, juxtNodes]
  rfl

/-- **The box of a closed tree** of the side `s` on the wire `N` (`slBoxStep`). -/
def slBoxStepP (s : Program J Bool eJ BB) (t : Program J RTree eJ rtreeBits) (N : Program J ℕ eJ NB)
    (r : Program J Record eJ recordData) : Program J (Record × BVForm) eJ rfBits :=
  let pw := lengthProgram (programP r)
  let n := lengthProgram (exprsP r)
  let r₁ := withProgramP r (appP (programP r) (singleProgram (letterNodeP (M.wire.comp N))))
  (pushP r₁ (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (fixedP (M.baseTag.comp N) (constant _ LNB []) (singleProgram pw))
      (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (detachedP t N)
        (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (scalarP (M.scaleP.comp N) (addP n (natProgram 1)))
          (singleProgram (applyNodeP (addP n (natProgram 2)) n)))))).fanout
    (bvformP (addP n (natProgram 3)) (ifProgram s ((optionSome NB).comp N) (constant _ optNB none))
      (ifProgram s (constant _ optNB none) ((optionSome NB).comp N)) (addP n (natProgram 2)))

theorem slBoxStepP_run (s : Program J Bool eJ BB) (t : Program J RTree eJ rtreeBits) (N : Program J ℕ eJ NB)
    (r : Program J Record eJ recordData) (j : J) :
    (slBoxStepP M s t N r).run j = slBoxStep ops scale (s.run j) (t.run j) (N.run j) (r.run j) := by
  simp only [slBoxStepP, slBoxStep, Program.fanout_run, pushP_run, withProgramP_run, appP_run, programP_run,
    singleProgram_run, letterNodeP_run, Program.comp_run, Function.comp_apply, M.wire_run,
    SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, fixedP_run, M.baseTag_run, constant_run, lengthProgram_run,
    detachedP_run, scalarP_run, M.scaleP_run, addP_run, exprsP_run, natProgram_run, applyNodeP_run, bvformP_run, ifProgram_run,
    optionSome_run]

/-- **A closing** of a node with its form (`closeStep`). -/
def closeStepProgram (i p : Program J ℕ eJ NB) (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits) :
    Program J (Record × BVForm) eJ rfBits :=
  (pushP r (closeNodesP f i p)).fanout
    (bvformP (addP (lengthProgram (exprsP r)) (natProgram 1)) (fRightP f) (fLeftP f) (lengthProgram (exprsP r)))

theorem closeStepP_run (i p : Program J ℕ eJ NB) (r : Program J Record eJ recordData)
    (f : Program J BVForm eJ bvformBits) (j : J) :
    (closeStepProgram i p r f).run j = closeStep (i.run j) (p.run j) (r.run j, f.run j) := by
  simp only [closeStepProgram, closeStep, Program.fanout_run, pushP_run, closeNodesP_run, bvformP_run, addP_run,
    lengthProgram_run, exprsP_run, natProgram_run, fRightP_run, fLeftP_run, closeNodes]

end Steps

end SymPlGH.Paper.Section14Record
