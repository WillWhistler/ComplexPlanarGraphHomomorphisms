module

public import SymPlGH.Paper.Section14RecordProgramOpsM2Code
public import SymPlGH.Paper.Section14RecordProgramEntrance

/-!
# The cups of the contraction by machines (Lemma 14.8 on records)

The items of a dart of a face after the contraction (`m2ItemsOf`, the entries `E` of `m2Core`), the face of `ra` and
the stored form of its content, the letter position of the moved interval in the reading of that face (`m2CupPos`,
the letters of the items read through the lengths of the words of the program), and the nested cups of the pieces
(`cupChain`, in closed form `cupChain_eq`), each computed by a machine on a record of the shape `opShape`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run flattenProgram flattenProgram_run takeP takeP_run
  dropP dropP_run idxOfProgram idxOfProgram_run memP memP_run eqP eqP_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  flatMapWithProgram flatMapWithProgram_run revProgram revProgram_run wordLens wordLensProgram wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  subP subP_run isNatProgram isNatProgram_run consP consP_run)

/-! ## The nested cups in closed form -/

/-- **The nested cups in closed form**: the cup `j` places the piece node `j` on the node `a` (the first) or on the
node `n + j - 1`, at the letter `i` moved past the strings of the pieces before it. -/
theorem cupChain_eq (ws : WordProgram) : ∀ (ps : List ℕ) (a i n : ℕ), cupChain ws ps a i n =
    (List.range ps.length).map fun j => ENode.placeCup (ps.getD j 0) (if j = 0 then a else n + j - 1)
      (i + ((ps.take j).map fun p => (ws.word p).length).sum)
  | [], _, _, _ => rfl
  | p :: ps, a, i, n => by
      rw [cupChain, cupChain_eq ws ps n (i + (ws.word p).length) (n + 1), List.length_cons, List.range_succ_eq_map,
        List.map_cons, List.map_map]
      congr 1
      simp
      intro j _
      omega

namespace M2

/-! ## The items of a dart after the contraction -/

/-- **The items of the dart `i` of the face `f` after the contraction at `d`** (the entries `E` of `m2Core`). -/
def m2ItemsOf (r : Record) (d : ℕ) (f : M2Face) (i : ℕ) : List RItem :=
  fuseSteps (r.m2St d) (m2Entry (fun j => (faceItems f j).map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)))
    (r.graph.L (r.graph.R (r.m2z d))) (r.graph.R (r.graph.L (r.m2z d))) (r.m2Ra d)
    (r.stretchItems (r.graph.R (r.m2Ra d))).length (r.stretchItems (r.graph.L (r.m2z d))).length
    (intervalItems (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 i)

theorem m2CupE_eq (r : Record) (d i : ℕ) : r.m2CupE d i = m2ItemsOf r d (r.m2CupFace d) i := rfl

theorem dartItemsP_run (i : ℕ) (f : M2Face) (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    dartItemsP.run (i, (f, x)) = m2ItemsOf x.1 x.2 f i := by
  have hra := raProgram_run x h
  have htx := txP_run x h
  have hkeys : newKeysP.run x = (x.1.m2Tx x.2).keys ++ (x.1.m2Tx' x.2).keys := by
    rw [newKeysP_run, htx, tx'P_run]; rfl
  have hsteps : stepsAllP.run x = x.1.m2St x.2 := by
    rw [stepsAllP_run, nfProgram_run, psP_run, K₀P_run, wyP_run, htx, tx'P_run]; rfl
  have hna : naP.run x = (x.1.stretchItems (x.1.graph.R (x.1.m2Ra x.2))).length := by
    simp only [naP, lengthProgram_run, stretchItemsP_run, aP, RP_run, gP, graphP_run, m2rP, projectFirst_run, hra]; rfl
  have hnc : ncP.run x = (x.1.stretchItems (x.1.graph.L (x.1.m2z x.2))).length := by
    simp only [ncP, lengthProgram_run, stretchItemsP_run, LP_run, gP, graphP_run, m2rP, projectFirst_run, m2zSP_run]
  simp only [dartItemsP, fuseItemsP_run, upD, upF, inProgram_run, hsteps, m2ItemsOf]
  congr 1
  simp only [m2EntryP, ifProgram_run, eqP_run, entProgram_run, inProgram_run, LbP_run, hra, appP_run, oldP_run, singleProgram_run,
    dropP_run, takeP_run, hnc, hna, rcP_run, movedP_run, sideItemP, ritemP_run, K₀P_run, constant_run,
    Program.comp_run, Function.comp_apply, projectSecond_run, wyP_run, upD, upF, m2BP_run, hkeys, m2Entry,
    decide_eq_true_eq]
  rfl

/-! ## The face of `ra` and its form -/

/-- The faces through `ra`. -/
def raFacesP : Program M2In (List M2Face) rdBits (listBitEncoding faceBits) :=
  flatMapWithProgram (facesP m2rP) (ifProgram (memP (inProgram raProgram) ((projectFirst LNB _).comp (entProgram faceBits)))
    (singleProgram (entProgram faceBits)) (constant _ (listBitEncoding faceBits) []))

/-- **The face of `ra`** (`find?` with its default). -/
def cupFaceP : Program M2In M2Face rdBits faceBits :=
  ifProgram (isNatProgram (lengthProgram raFacesP) 0) (constant _ faceBits ([], [], 0)) (getDP (natProgram 0) raFacesP ([], [], 0))

theorem cupFaceP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    cupFaceP.run x = x.1.m2CupFace x.2 := by
  have hf : raFacesP.run x = x.1.faces.filter fun f => decide (x.1.m2Ra x.2 ∈ f.1) := by
    simp only [raFacesP, flatMapWithProgram_run, facesP_run, m2rP, projectFirst_run, ifProgram_run, memP_run, inProgram_run,
      raProgram_run x h, Program.comp_run, Function.comp_apply, entProgram_run, singleProgram_run, constant_run]
    exact M2Close.flatMap_ite_eq_filter_gen _ _
  rw [Record.m2CupFace, M2Close.find?_eq_filter_head, ← hf]
  simp only [cupFaceP, ifProgram_run, isNatProgram_run, lengthProgram_run, constant_run, getDP_run, natProgram_run, decide_eq_true_eq]

/-- The content of the face of `ra`. -/
def cupContentP : Program M2In ℕ rdBits NB := (projectSecond _ NB).comp ((projectSecond LNB _).comp cupFaceP)

theorem cupContentP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    cupContentP.run x = (x.1.m2CupFace x.2).2.2 := by
  simp only [cupContentP, Program.comp_run, Function.comp_apply, projectSecond_run, cupFaceP_run x h]

section Form

variable {I : Type} {eI : BitEncoding I}

/-- **The stored form of a node** among a list of forms (`find?` with its default). -/
def formOfP (top : Program I ℕ eI NB) (fs : Program I (List BVForm) eI (listBitEncoding bvformBits)) :
    Program I BVForm eI bvformBits :=
  let m := flatMapWithProgram fs (ifProgram (eqP (M2Close.clFNodeP (entProgram bvformBits)) (inProgram top)) (singleProgram (entProgram bvformBits))
    (constant _ (listBitEncoding bvformBits) []))
  ifProgram (eqP (lengthProgram m) (natProgram 0)) (M2Close.clMkFormP top (constant _ _ none) (constant _ _ none) top)
    (getDP (natProgram 0) m ⟨0, none, none, 0⟩)

theorem formOfP_run (top : Program I ℕ eI NB) (fs : Program I (List BVForm) eI (listBitEncoding bvformBits)) (i : I) :
    (formOfP top fs).run i = ((fs.run i).find? fun fm => fm.node == top.run i).getD ⟨top.run i, none, none, top.run i⟩ := by
  have hm : (flatMapWithProgram fs (ifProgram (eqP (M2Close.clFNodeP (entProgram bvformBits)) (inProgram top)) (singleProgram (entProgram bvformBits))
      (constant _ (listBitEncoding bvformBits) []))).run i = (fs.run i).filter fun fm => fm.node == top.run i := by
    simp only [flatMapWithProgram_run, ifProgram_run, eqP_run, M2Close.clFNodeP_run, entProgram_run, inProgram_run, singleProgram_run,
      constant_run]
    rw [← M2Close.flatMap_ite_eq_filter_gen]
    congr 1
  rw [M2Close.find?_eq_filter_head]
  simp only [formOfP, ifProgram_run, eqP_run, lengthProgram_run, natProgram_run, hm, getDP_run, M2Close.clMkFormP_run, constant_run]
  split_ifs <;> simp_all

/-- The forms of a list but those of a node. -/
def formsWithoutP (top : Program I ℕ eI NB) (fs : Program I (List BVForm) eI (listBitEncoding bvformBits)) :
    Program I (List BVForm) eI (listBitEncoding bvformBits) :=
  flatMapWithProgram fs (ifProgram (eqP (M2Close.clFNodeP (entProgram bvformBits)) (inProgram top)) (constant _ (listBitEncoding bvformBits) [])
    (singleProgram (entProgram bvformBits)))

theorem flatMap_ite_nil_eq_filter {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.flatMap fun a => if p a then [] else [a]) = l.filter fun a => !p a
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, List.filter_cons, flatMap_ite_nil_eq_filter p l]
      cases p a <;> rfl

theorem formsWithoutP_run (top : Program I ℕ eI NB) (fs : Program I (List BVForm) eI (listBitEncoding bvformBits))
    (i : I) : (formsWithoutP top fs).run i = (fs.run i).filter fun fm => decide (fm.node ≠ top.run i) := by
  simp only [formsWithoutP, flatMapWithProgram_run, ifProgram_run, eqP_run, M2Close.clFNodeP_run, entProgram_run, inProgram_run,
    singleProgram_run, constant_run]
  induction fs.run i with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      by_cases h : a.node = top.run i <;> simp [h]

end Form

/-- The form of the content of the face of `ra`. -/
def cupFormP : Program M2In BVForm rdBits bvformBits := formOfP cupContentP (formsP m2rP)

theorem cupFormP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    cupFormP.run x = x.1.m2Form x.2 := by
  simp only [cupFormP, formOfP_run, formsP_run, m2rP, projectFirst_run, cupContentP_run x h, Record.m2Form]

/-! ## The letter of the cups -/

/-- The program after the normal form. -/
def nfProgP : Program M2In WordProgram rdBits programBits :=
  (projectFirst programBits NB).comp ((projectFirst normSBits _).comp ((projectSecond rtreeBits _).comp nfProgram))

theorem nfProgP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    nfProgP.run x = (x.1.m2Nf x.2).2.1.1 := by
  simp only [nfProgP, Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run, nfProgram_run, psP_run,
    K₀P_run, wyP_run, txP_run x h, tx'P_run]
  rfl

/-- The lengths of the words of the program after the normal form. -/
def lensP : Program M2In (List ℕ) rdBits LNB := wordLensProgram.comp nfProgP

theorem lensP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    lensP.run x = wordLens (x.1.m2Nf x.2).2.1.1 := by
  simp only [lensP, Program.comp_run, Function.comp_apply, wordLensProgram_run, nfProgP_run x h]

section Letters

variable {I : Type} {eI : BitEncoding I}

/-- The node of an item. -/
def itemNodeP (it : Program I RItem eI ritemBits) : Program I ℕ eI NB :=
  (projectSecond _ NB).comp ((projectSecond NB _).comp ((injOutP _ RItem.toFields RItem.toFields_injective).comp it))

@[simp] theorem itemNodeP_run (it : Program I RItem eI ritemBits) (i : I) : (itemNodeP it).run i = (it.run i).node :=
  rfl

/-- **The letters of a list of items**, read through the lengths of the words. -/
def lettersP (lens : Program I (List ℕ) eI LNB) (l : Program I (List RItem) eI (listBitEncoding ritemBits)) :
    Program I ℕ eI NB :=
  sumP (mapWithProgram l (getDP (itemNodeP (entProgram ritemBits)) (inProgram lens) 0))

theorem lettersP_run (ws : WordProgram) (lens : Program I (List ℕ) eI LNB)
    (l : Program I (List RItem) eI (listBitEncoding ritemBits)) (i : I) (hl : lens.run i = wordLens ws) :
    (lettersP lens l).run i = itemLetters ws (l.run i) := by
  simp only [lettersP, sumP_run, mapWithProgram_run, getDP_run, itemNodeP_run, entProgram_run, inProgram_run, hl, itemLetters,
    word_length]

end Letters

/-- The dart `ra`, read with a face. -/
abbrev raFP : Program FRD ℕ frdBits NB := upF raProgram

/-- **The letter of the moved interval in the reading of a face**, read with the face (`m2CupPos`). -/
def cupPosFP : Program FRD ℕ frdBits NB :=
  let tail : Program FRD (List ℕ) frdBits LNB := revProgram (dropP (addP (idxOfProgram raFP keptP) (natProgram 1)) keptP)
  addP (lettersP (upF lensP) (flatMapWithProgram tail dartItemsP))
    (lettersP (upF lensP) (takeP (upF naP) (dartItemsP.comp (raFP.fanout (Program.identity frdBits)))))

theorem cupPosFP_run (f : M2Face) (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    cupPosFP.run (f, x) = m2CupPos (x.1.m2Nf x.2).2.1.1 (f.1.filter (x.1.graph.m2Keep (x.1.m2z x.2)))
      (m2ItemsOf x.1 x.2 f) (x.1.m2Ra x.2) (x.1.stretchItems (x.1.graph.R (x.1.m2Ra x.2))).length := by
  have hl : (upF lensP).run (f, x) = wordLens (x.1.m2Nf x.2).2.1.1 := by
    simp only [upF, inProgram_run, lensP_run x h]
  have hra : raFP.run (f, x) = x.1.m2Ra x.2 := by simp only [raFP, upF, inProgram_run, raProgram_run x h]; rfl
  have hna : (upF naP).run (f, x) = (x.1.stretchItems (x.1.graph.R (x.1.m2Ra x.2))).length := by
    simp only [upF, inProgram_run, naP, lengthProgram_run, stretchItemsP_run, aP, RP_run, gP, graphP_run, m2rP,
      projectFirst_run, raProgram_run x h]; rfl
  simp only [cupPosFP, addP_run]
  rw [lettersP_run _ _ _ _ hl, lettersP_run _ _ _ _ hl]
  simp only [m2CupPos, flatMapWithProgram_run, revProgram_run, dropP_run, addP_run, idxOfProgram_run, keptP_run, natProgram_run, hra,
    takeP_run, hna, Program.comp_run, Function.comp_apply, Program.fanout_run, Program.identity_run,
    dartItemsP_run _ f x h]

end M2

end SymPlGH.Paper.Section14Record
