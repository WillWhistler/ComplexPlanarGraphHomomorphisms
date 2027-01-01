module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintSpecEq
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSelectionProgram

/-!
# The printed trees of a shaped input in numbers

Theorem 15.20 and Lemma 15.24 (the tree state `u` and the cup state compressed to
the selected word, `v′ = P_U v`, printed in polynomial time).

The compressed cup tree adds at every position with a selecting reader slot a reader node
(`vPrimeTree`); on coded trees this is a fold over the positions with the slots read from the coded
vertices (`vStepN`, `vPrimeN`, `codeA_vPrimeTree`). The physical node numbers of the flat tokens
(`physN`), of the roots and of the zero trees (`zeroN`) give the two printed trees
(`rawPrintN`, `printTrees_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open DTree TreeFold
open SymPlGH.Evaluation.Odd.Phase (PTree)

variable (T : PTables)

/-- **One position of the compressed cup tree**: a reader node for the last recorded slot. -/
def vStepN (vsc : List XCode) (w : List ℕ) (A : List ℕ × List ℕ) (q : ℕ) : List ℕ × List ℕ :=
  if lastCode (readerAtC vsc q) = 0 then A
  else if lastCode (readerAtC vsc q) - 1 < T.rcNat (w.getD q 0) then
    substFTN (T.twistN T.one) (letterPosN q A.2) (T.readN (w.getD q 0) (lastCode (readerAtC vsc q) - 1))
      (canonN [w.getD q 0]) A
  else A

/-- **The coded compressed cup tree.** -/
def vPrimeN (vsc : List XCode) (w : List ℕ) (A : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (List.range w.length).foldl (vStepN T vsc w) A

/-- The physical node number of a flat token of the tree `s` (`0` for `u`, `1` for `v′`). -/
def physN (s t : ℕ) : ℕ := if t % 2 = 0 then 2 + 6 * (s + 2 * (t / 2)) else 1 + 6 * (s + 2 * (t / 2))

/-- The node numbers of the zero tree of a word in preorder, with its root. -/
def zeroN (s : ℕ) (w : List ℕ) : List ℕ := 6 * s :: (w.flatMap (fun a => [3, 5 + 6 * a]) ++ [4])

/-- **The two printed trees in numbers.** -/
def rawPrintN (vsc : List XCode) (w : List ℕ) (tu cu : Option (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  match tu, cu with
  | some A, some B => (0 :: A.1.map (physN 0), 6 :: (vPrimeN T vsc w B).1.map (physN 1))
  | _, _ => (zeroN 0 w, zeroN 1 w)

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
  {d : ℕ} (code : R.Perms ↪ Fin d) {T}

/-- The last code of a reader list is its last entry plus one, or zero when empty. -/
theorem lastCode_eq (rs : List ℕ) :
    lastCode rs = match rs.getLast? with | none => 0 | some i => i + 1 := rfl

/-- **The compressed cup tree in codes.** -/
theorem codeA_vPrimeTree (hT : R.PSpec code T) {w : List (Fin R.letters)}
    (vs : List (TreeVertex R.signature R.Perms)) :
    ∀ (qs : List (Fin w.length)) (acc : DTree (DNode R) × List (Option (Fin R.letters)))
      (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K), R.TreeRep laws M (some acc) →
      R.codeA code (R.vPrimeTree laws vs qs acc) =
        (qs.map Fin.val).foldl (vStepN T (vs.map (codeX code)) (w.map Fin.val)) (R.codeA code acc)
  | [], _, _, _ => rfl
  | q :: qs, acc, M, hM => by
    simp only [vPrimeTree, List.map_cons, List.foldl_cons]
    have hrs : R.readSlot vs q.val = (treeReaderAt vs q.val).getLast? := rfl
    have hwq : (w.map Fin.val).getD q.val 0 = w[q].val := by simp
    cases hs : R.readSlot vs q.val with
    | none =>
      rw [hrs] at hs
      have h0 : lastCode (readerAtC (vs.map (codeX code)) q.val) = 0 := by
        rw [readerAtC_codeX, lastCode_eq, hs]
      rw [codeA_vPrimeTree hT vs qs acc M hM]
      congr 1
      simp [vStepN, h0]
    | some i =>
      rw [hrs] at hs
      have h0 : lastCode (readerAtC (vs.map (codeX code)) q.val) = i + 1 := by
        rw [readerAtC_codeX, lastCode_eq, hs]
      obtain ⟨M', hM', -⟩ := R.rep_readOne laws M M acc hM q i
      rw [codeA_vPrimeTree hT vs qs _ M' hM']
      congr 1
      simp only [vStepN, h0, Nat.add_sub_cancel, hwq, hT.rc, show i + 1 ≠ 0 by omega, ite_false]
      unfold readOne
      split_ifs with hi
      · obtain ⟨T₀, ts⟩ := acc
        obtain ⟨s, rfl, -, hlv, -⟩ := hM
        have hp : letterPos q.val (R.slotTypes s) < T₀.leaves := by
          rw [hlv]
          exact (letterPos_lt _ _ (by rw [R.countSome_slotTypes s]; exact q.isLt)).1
        unfold growAt
        rw [R.codeA_step laws _ _ (T₀, R.slotTypes s) _ hp hlv _ (R.dOutputs_length_read _ _), hT.one,
          hT.twistN, letterPos_eq_letterPosN R.ocode R.ocode_eq_zero]
        simp only [PTables.readN, dcode, dtag, dpay, hT.nL]
        rfl
      · rfl

/-- The numeric physical code of a token code is the code of the physical token. -/
theorem physN_tokCode (s : Bool) (t : Option (Fin R.letters) ⊕ DNode R) :
    physN s.toNat (R.tokCode code t) = R.pcode code (R.physTok s t) := by
  cases t with
  | inl o =>
    simp [physN, tokCode, physTok, pcode, ptag, ppay, Nat.mul_mod_right]
  | inr ν =>
    have h1 : (2 * R.dcode code ν + 1) % 2 = 1 := by omega
    have h2 : (2 * R.dcode code ν + 1) / 2 = R.dcode code ν := by omega
    simp [physN, tokCode, physTok, pcode, ptag, ppay, h1, h2]

/-- The coded preorder of the zero tree lists the letter codes between markers. -/
theorem preorder_zeroTree (w : List (Fin R.letters)) :
    (R.zeroTree w).preorder.map (R.pcode code) =
      w.flatMap (fun a => [3, 5 + 6 * a.val]) ++ [4] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change R.pcode code .blankJoin :: R.pcode code (.blankLetter a) ::
      ((R.zeroTree w).preorder ++ []).map (R.pcode code) = _
    rw [List.append_nil, ih]
    simp [pcode, ptag, ppay]

/-- The coded preorder of the zero root is the numeric zero root. -/
theorem preorder_zeroRoot (s : Bool) (w : List (Fin R.letters)) :
    (R.zeroRoot s w).preorder.map (R.pcode code) = zeroN s.toNat (w.map Fin.val) := by
  change R.pcode code (.root s) :: ((R.zeroTree w).preorder ++ []).map (R.pcode code) = _
  rw [List.append_nil, R.preorder_zeroTree code]
  simp [zeroN, pcode, ptag, ppay, List.flatMap_map]

/-- The coded preorder of a physical root is the root code followed by the numeric physical codes.
-/
theorem preorder_physRootOf (s : Bool) (A : DTree (DNode R) × List (Option (Fin R.letters))) :
    (R.physRootOf s A.1 A.2).preorder.map (R.pcode code) =
      6 * s.toNat :: (R.codeA code A).1.map (physN s.toNat) := by
  change R.pcode code (.root s) :: ((R.physOf s A.1 A.2).preorder ++ []).map (R.pcode code) = _
  rw [List.append_nil, R.preorder_physOf, List.map_map]
  simp only [codeA, List.map_map]
  congr 1
  · simp [pcode, ptag, ppay]
  · exact List.map_congr_left fun t _ => (R.physN_tokCode code s t).symm

variable (R) in
/-- The node numbers of two physical trees in preorder. -/
def pcodePair (P : PTree (PNode R) × PTree (PNode R)) : List ℕ × List ℕ :=
  (P.1.preorder.map (R.pcode code), P.2.preorder.map (R.pcode code))

/-- **The two printed trees of a tree state without grows and a cap system** are the numbers
`rawPrintN` computes from the coded trees, the coded vertices and the word. -/
theorem printTrees_eq (hT : R.PSpec code T) (hpc : Function.Injective code)
    {w : List (Fin R.letters)} {t : Expr R.signature [] w} {c : Expr R.signature w []}
    (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c) (ℓt : Expr.Labels R.Perms R.readerCount t)
    (ℓc : Expr.Labels R.Perms R.readerCount c) (act : R.Perms → Fin R.letters → ℕ → ℕ) :
    R.pcodePair code (match R.treeOf laws t ℓt, R.cupTreeOf laws c ℓc with
      | some A, some B =>
          let B' := R.vPrimeTree laws (w := w) (treeVertices act t ℓt) (List.finRange w.length) B
          (R.physRootOf false A.1 A.2, R.physRootOf true B'.1 B'.2)
      | _, _ => (R.zeroRoot false w, R.zeroRoot true w)) =
      rawPrintN T ((treeVertices act t ℓt).map (codeX code)) (w.map Fin.val)
        (R.treeFlat T code t ℓt) (R.cupTreeFlat T code c ℓc) := by
  rw [R.treeFlat_eq laws hT hpc ht, R.cupTreeFlat_eq laws hT hpc hc]
  unfold pcodePair
  have hcup := R.cupRep_treeRep laws _ _ (R.cupTreeOf_rep laws hc ℓc)
  cases hA : R.treeOf laws t ℓt with
  | none =>
    simp only [Option.map_none, rawPrintN]
    rw [R.preorder_zeroRoot code, R.preorder_zeroRoot code]
    rfl
  | some A =>
    cases hB : R.cupTreeOf laws c ℓc with
    | none =>
      simp only [Option.map_some, Option.map_none, rawPrintN]
      rw [R.preorder_zeroRoot code, R.preorder_zeroRoot code]
      rfl
    | some B =>
      rw [hB] at hcup
      simp only [Option.map_some, rawPrintN]
      rw [R.preorder_physRootOf code, R.preorder_physRootOf code, R.codeA_vPrimeTree laws code hT _ _ B _ hcup]
      simp [vPrimeN]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
