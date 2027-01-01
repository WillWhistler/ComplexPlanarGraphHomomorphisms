module

public import SymPlGH.Paper.Section14RecordProgramFormsMachines
public import SymPlGH.Paper.Section14RecordProgramFormsTree
public import SymPlGH.Paper.Section14RecordProgramEntranceSectors

/-!
# Writing contents with their forms by machines (proof of Lemma 14.21)

A content with its form whose boxes, numbers, words and shape are read from an input by machines (`PFTree`) is
written by one machine (`PFTree.emitP`), from an address: the nodes and the form of the tree at that address, as
`FTree.emit` writes them, when the word given at every rotation is the word of its node (`PFTree.emitP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run
  idxOfProgram idxOfProgram_run entProgram entProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run addP addP_run subP subP_run optMapProgram
  optMapProgram_run)

/-! ## Nodes, forms and bank nodes -/

section Nodes

variable {J : Type} {eJ : BitEncoding J}

/-- The node `transport p w inv`. -/
def transportP (p w : Program J ℕ eJ NB) (inv : Bool) : Program J ENode eJ enodeBits :=
  plainNodeP 9 (threeP p w (natProgram inv.toNat)) (fun j => .transport (p.run j) (w.run j) inv) fun _ => by
    simp [ENode.fields]

/-- The node `ident p`. -/
def identP (p : Program J ℕ eJ NB) : Program J ENode eJ enodeBits :=
  plainNodeP 14 (singleProgram p) (fun j => .ident (p.run j)) fun _ => by simp [ENode.fields]

/-- The node `rotMap tR tL m k`. -/
def rotMapP (a b m k : Program J ℕ eJ NB) : Program J ENode eJ enodeBits :=
  plainNodeP 15 (SymPlGH.Evaluation.Odd.Record.EvenProg.consP a (threeP b m k))
    (fun j => .rotMap (a.run j) (b.run j) (m.run j) (k.run j)) fun _ => by simp [ENode.fields]

/-- The node `mtensor a b`. -/
def mtensorP (a b : Program J ℕ eJ NB) : Program J ENode eJ enodeBits :=
  plainNodeP 11 (twoP a b) (fun j => .mtensor (a.run j) (b.run j)) fun _ => by simp [ENode.fields]

/-- The node `mcomp a b`. -/
def mcompP (a b : Program J ℕ eJ NB) : Program J ENode eJ enodeBits :=
  plainNodeP 12 (twoP a b) (fun j => .mcomp (a.run j) (b.run j)) fun _ => by simp [ENode.fields]

/-- The node `fixedMap t s g`. -/
def fixedMapP (t : Program J ℕ eJ NB) (src tgt : Program J (List ℕ) eJ LNB) : Program J ENode eJ enodeBits :=
  enodeP ((natProgram 8).fanout ((singleProgram t).fanout (src.fanout (tgt.fanout (constant _ (optionBitEncoding rtreeBits)
    none))))) (fun j => .fixedMap (t.run j) (src.run j) (tgt.run j)) fun _ => by simp [ENode.fields]

@[simp] theorem transportP_run (p w : Program J ℕ eJ NB) (inv : Bool) (j : J) :
    (transportP p w inv).run j = .transport (p.run j) (w.run j) inv := rfl
@[simp] theorem identP_run (p : Program J ℕ eJ NB) (j : J) : (identP p).run j = .ident (p.run j) := rfl
@[simp] theorem rotMapP_run (a b m k : Program J ℕ eJ NB) (j : J) :
    (rotMapP a b m k).run j = .rotMap (a.run j) (b.run j) (m.run j) (k.run j) := rfl
@[simp] theorem mtensorP_run (a b : Program J ℕ eJ NB) (j : J) : (mtensorP a b).run j = .mtensor (a.run j) (b.run j) :=
  rfl
@[simp] theorem mcompP_run (a b : Program J ℕ eJ NB) (j : J) : (mcompP a b).run j = .mcomp (a.run j) (b.run j) := rfl
@[simp] theorem fixedMapP_run (t : Program J ℕ eJ NB) (src tgt : Program J (List ℕ) eJ LNB) (j : J) :
    (fixedMapP t src tgt).run j = .fixedMap (t.run j) (src.run j) (tgt.run j) := rfl

/-- A form from its fields. -/
def bvformP (node : Program J ℕ eJ NB) (R L : Program J (Option ℕ) eJ optNB) (map : Program J ℕ eJ NB) :
    Program J BVForm eJ bvformBits :=
  castP bvformBits (node.fanout (R.fanout (L.fanout map))) (fun j => ⟨node.run j, R.run j, L.run j, map.run j⟩)
    fun _ => rfl

@[simp] theorem bvformP_run (node : Program J ℕ eJ NB) (R L : Program J (Option ℕ) eJ optNB)
    (map : Program J ℕ eJ NB) (j : J) : (bvformP node R L map).run j = ⟨node.run j, R.run j, L.run j, map.run j⟩ :=
  rfl

/-- The fields of a form. -/
def bvFieldsP (f : Program J BVForm eJ bvformBits) : Program J (ℕ × Option ℕ × Option ℕ × ℕ) eJ
    (prodBitEncoding NB (prodBitEncoding optNB (prodBitEncoding optNB NB))) :=
  (injOutP (prodBitEncoding NB (prodBitEncoding optNB (prodBitEncoding optNB NB))) BVForm.toFields
    BVForm.toFields_injective).comp f

/-- The node of a form. -/
def fNodeP (f : Program J BVForm eJ bvformBits) : Program J ℕ eJ NB := (projectFirst NB _).comp (bvFieldsP f)
/-- The right wire of a form. -/
def fRightP (f : Program J BVForm eJ bvformBits) : Program J (Option ℕ) eJ optNB :=
  (projectFirst optNB _).comp ((projectSecond NB _).comp (bvFieldsP f))
/-- The left wire of a form. -/
def fLeftP (f : Program J BVForm eJ bvformBits) : Program J (Option ℕ) eJ optNB :=
  (projectFirst optNB NB).comp ((projectSecond optNB _).comp ((projectSecond NB _).comp (bvFieldsP f)))
/-- The map of a form. -/
def fMapP (f : Program J BVForm eJ bvformBits) : Program J ℕ eJ NB :=
  (projectSecond optNB NB).comp ((projectSecond optNB _).comp ((projectSecond NB _).comp (bvFieldsP f)))

@[simp] theorem fNodeP_run (f : Program J BVForm eJ bvformBits) (j : J) : (fNodeP f).run j = (f.run j).node := rfl
@[simp] theorem fRightP_run (f : Program J BVForm eJ bvformBits) (j : J) : (fRightP f).run j = (f.run j).right := rfl
@[simp] theorem fLeftP_run (f : Program J BVForm eJ bvformBits) (j : J) : (fLeftP f).run j = (f.run j).left := rfl
@[simp] theorem fMapP_run (f : Program J BVForm eJ bvformBits) (j : J) : (fMapP f).run j = (f.run j).map := rfl

/-- The list of an optional number. -/
def optToListP (o : Program J (Option ℕ) eJ optNB) : Program J (List ℕ) eJ LNB :=
  ifProgram ((optionIsSome NB).comp o) (singleProgram ((optionGetD NB 0).comp o)) (constant _ _ [])

@[simp] theorem optToListP_run (o : Program J (Option ℕ) eJ optNB) (j : J) : (optToListP o).run j = (o.run j).toList := by
  simp only [optToListP, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, singleProgram_run,
    optionGetD_run, constant_run]
  cases o.run j <;> rfl

/-- The nodes of the program of the base vectors of two optional wires. -/
def bankNodesP (banks : Program J (List ℕ) eJ LNB) (base₀ : Program J ℕ eJ NB) (R L : Program J (Option ℕ) eJ optNB) :
    Program J (List ℕ) eJ LNB :=
  mapWithProgram (appP (optToListP R) (optToListP L)) (addP (inProgram base₀) (idxOfProgram (entProgram NB) (inProgram banks)))

@[simp] theorem bankNodesP_run (banks : Program J (List ℕ) eJ LNB) (base₀ : Program J ℕ eJ NB)
    (R L : Program J (Option ℕ) eJ optNB) (j : J) :
    (bankNodesP banks base₀ R L).run j = bankNodes (banks.run j) (base₀.run j) (R.run j) (L.run j) := by
  simp [bankNodesP, bankNodes]
  rfl

end Nodes

/-! ## The nodes of rotations and juxtapositions -/

section Steps

variable {C : EntranceCodes} {w : Bool → List ℕ → ℕ → ℕ} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {B : EntranceBoxData}
  (M : EntranceFormMachines C w K ops B)
variable {J : Type} {eJ : BitEncoding J}

/-- The wire carried across `Q` on the side `s`, for an optional wire. -/
def rotOptP (s : Bool) (Q : Program J Word eJ wordBits) (o : Program J (Option ℕ) eJ optNB) :
    Program J (Option ℕ) eJ optNB :=
  optMapProgram o Q (M.rotWire.comp ((constant _ BB s).fanout ((projectSecond NB wordBits).fanout
    (projectFirst NB wordBits)))) 0 0

@[simp] theorem rotOptP_run (s : Bool) (Q : Program J Word eJ wordBits) (o : Program J (Option ℕ) eJ optNB) (j : J) :
    (rotOptP M s Q o).run j = (o.run j).map (ops.rotWire s (Q.run j)) := by
  simp [rotOptP, M.rotWire_run]

/-- The node carrying one side of a form across `Q`. -/
def rotSideP (s : Bool) (Q : Program J Word eJ wordBits) (p : Program J ℕ eJ NB)
    (o : Program J (Option ℕ) eJ optNB) : Program J ENode eJ enodeBits :=
  ifProgram ((optionIsSome NB).comp o)
    (transportP p (M.rotWire.comp ((constant _ BB s).fanout (Q.fanout ((optionGetD NB 0).comp o)))) ops.rotInv)
    (identP p)

@[simp] theorem rotSideP_run (s : Bool) (Q : Program J Word eJ wordBits) (p : Program J ℕ eJ NB)
    (o : Program J (Option ℕ) eJ optNB) (j : J) :
    (rotSideP M s Q p o).run j = rotSideNode ops s (Q.run j) (p.run j) (o.run j) := by
  simp only [rotSideP, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, transportP_run,
    Program.fanout_run, constant_run, optionGetD_run, M.rotWire_run, identP_run]
  cases o.run j <;> rfl

/-- The four optional wires of two forms. -/
def quadP (f₁ f₂ : Program J BVForm eJ bvformBits) :
    Program J (Option ℕ × Option ℕ × Option ℕ × Option ℕ) eJ quadBits :=
  (fRightP f₁).fanout ((fLeftP f₁).fanout ((fRightP f₂).fanout (fLeftP f₂)))

@[simp] theorem quadP_run (f₁ f₂ : Program J BVForm eJ bvformBits) (j : J) :
    (quadP f₁ f₂).run j = ((f₁.run j).right, (f₁.run j).left, (f₂.run j).right, (f₂.run j).left) := rfl

/-- **The nodes of a rotation**, at the address `n`. -/
def rotNodesAtP (Q : Program J Word eJ wordBits) (n : Program J ℕ eJ NB) (f : Program J BVForm eJ bvformBits)
    (p k : Program J ℕ eJ NB) : Program J (List ENode) eJ (listBitEncoding enodeBits) :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.consP (rotSideP M true Q p (fRightP f))
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (rotSideP M false Q p (fLeftP f))
      (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (rotMapP n (addP n (natProgram 1)) (fMapP f) k)
        (SymPlGH.Evaluation.Odd.Record.EvenProg.consP
          (scalarP (M.rotConst.comp ((fRightP f).fanout ((fLeftP f).fanout Q))) (addP n (natProgram 2)))
          (singleProgram (rotateP (fNodeP f) k)))))

@[simp] theorem rotNodesAtP_run (Q : Program J Word eJ wordBits) (n : Program J ℕ eJ NB)
    (f : Program J BVForm eJ bvformBits) (p k : Program J ℕ eJ NB) (j : J) :
    (rotNodesAtP M Q n f p k).run j = rotNodesAt ops (Q.run j) (n.run j) (f.run j) (p.run j) (k.run j) := by
  simp [rotNodesAtP, rotNodesAt, M.rotConst_run]

/-- **The form of a rotation**, at the address `n`. -/
def rotFormAtP (Q : Program J Word eJ wordBits) (n : Program J ℕ eJ NB) (f : Program J BVForm eJ bvformBits) :
    Program J BVForm eJ bvformBits :=
  bvformP (addP n (natProgram 4)) (rotOptP M true Q (fRightP f)) (rotOptP M false Q (fLeftP f)) (addP n (natProgram 3))

@[simp] theorem rotFormAtP_run (Q : Program J Word eJ wordBits) (n : Program J ℕ eJ NB)
    (f : Program J BVForm eJ bvformBits) (j : J) :
    (rotFormAtP M Q n f).run j = rotFormAt ops (Q.run j) (n.run j) (f.run j) := by
  simp [rotFormAtP, rotFormAt]

/-- **The nodes of a juxtaposition**, at the address `n`. -/
def juxtNodesAtP (banks : Program J (List ℕ) eJ LNB) (base₀ : Program J ℕ eJ NB) (n : Program J ℕ eJ NB)
    (f₁ f₂ : Program J BVForm eJ bvformBits) : Program J (List ENode) eJ (listBitEncoding enodeBits) :=
  let q := quadP f₁ f₂
  SymPlGH.Evaluation.Odd.Record.EvenProg.consP
    (fixedMapP (M.gatherTag.comp q) (bankNodesP banks base₀ (M.gatherR.comp q) (M.gatherL.comp q))
      (appP (bankNodesP banks base₀ (fRightP f₁) (fLeftP f₁)) (bankNodesP banks base₀ (fRightP f₂) (fLeftP f₂))))
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (mtensorP (fMapP f₁) (fMapP f₂))
      (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (mcompP n (addP n (natProgram 1)))
        (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (scalarP (M.gatherConst.comp q) (addP n (natProgram 2)))
          (singleProgram (juxtP (fNodeP f₁) (fNodeP f₂))))))

@[simp] theorem juxtNodesAtP_run (banks : Program J (List ℕ) eJ LNB) (base₀ : Program J ℕ eJ NB)
    (n : Program J ℕ eJ NB) (f₁ f₂ : Program J BVForm eJ bvformBits) (j : J) :
    (juxtNodesAtP M banks base₀ n f₁ f₂).run j =
      juxtNodesAt ops (banks.run j) (base₀.run j) (n.run j) (f₁.run j) (f₂.run j) := by
  simp [juxtNodesAtP, juxtNodesAt, juxtNodes, M.gatherTag_run, M.gatherR_run, M.gatherL_run, M.gatherConst_run]

/-- **The form of a juxtaposition**, at the address `n`. -/
def juxtFormAtP (n : Program J ℕ eJ NB) (f₁ f₂ : Program J BVForm eJ bvformBits) : Program J BVForm eJ bvformBits :=
  bvformP (addP n (natProgram 4)) (M.gatherR.comp (quadP f₁ f₂)) (M.gatherL.comp (quadP f₁ f₂)) (addP n (natProgram 3))

@[simp] theorem juxtFormAtP_run (n : Program J ℕ eJ NB) (f₁ f₂ : Program J BVForm eJ bvformBits) (j : J) :
    (juxtFormAtP M n f₁ f₂).run j = juxtFormAt ops (n.run j) (f₁.run j) (f₂.run j) := by
  simp [juxtFormAtP, juxtFormAt, M.gatherR_run, M.gatherL_run]

end Steps

end SymPlGH.Paper.Section14Record
