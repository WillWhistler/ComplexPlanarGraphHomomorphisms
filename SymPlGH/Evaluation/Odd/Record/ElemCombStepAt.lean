module

public import SymPlGH.Evaluation.Odd.Record.ElemCombStep
public import SymPlGH.Evaluation.Odd.Record.ElemCombAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerCombColsAt
public import SymPlGH.Evaluation.Odd.Record.ZeroCombJoin
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerRankAt
public import SymPlGH.Evaluation.Odd.Record.FamilyCodesAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fold along a comb computes the chain of open-end elements, at a family of members

See Section 15.

Along the comb over the prefixes of a letter function, read at the member `i₀` of a family of the phase calculation
over an abstract action, the fold with the extension `combX` computes at every prefix the tables of its corner family
at the static keys, the candidate keys, the hatted passage keys and the actions of the flagged members of the chain of
the prefixes after the hatted passage keys, and a record whose levels are the relations of that chain at every level
whose prefix keeps its readers at the member (`PhaseWire.ElemInv`).

* `PhaseWire.blocksOf_derived`, `PhaseWire.blocksOf_derivedC`: the derived key of a flagged operator has the tables of
  the action of the flagged member of the chain; `PhaseWire.getD_candIdx_of_hops`: the candidate keys of a join are
  the actions of the chain at the candidates; `PhaseWire.flagTab_eq`, `PhaseWire.flagTab_eqC`: the table of a node at
  the key of a flagged member is the table of the action of that member.
* `PhaseWire.blocksOfC_hatKey_colCut`, `PhaseWire.semTabC_nodeList_colCut`, `PhaseWire.semTabC_letterOps_colCut`: on a
  family cut by a central element the hatted passage keys after the cut have the tables of the hatted passage keys (the
  passage keys of the comb are cut by the members at the ends of a join, where the cabling of the passage holds).
* `PhaseWire.flagsOK_new`: the flags of a new level index the identity and the candidates;
  `PhaseWire.isOE_zN`: the flagged members of the chain are open-end elements cut by the member;
  `PhaseWire.schemeSplitsC_layouts`: the schemes of a join split the keys of its children in their layouts;
  `PhaseWire.sAct_nmor_mul_eq`, `PhaseWire.adj_sAct_nmor`, `PhaseWire.isCornerFamily_sAct_nmor`,
  `PhaseWire.map_proj_sAct_nmor`: the opened action of an actual state is its matrix.
* `PhaseWire.elemInv_step`, `PhaseWire.elemInv_base`, `PhaseWire.elemInv_combTreeK`: **the invariant at every
  prefix**; at every join also the facts of the family of the join (`PhaseWire.NodeFacts`). At a join whose node the
  member reaches (`PhaseWire.elemInv_step_read`) the join is computed by the keys of its children; at a join whose node
  it does not reach (`PhaseWire.elemInv_step_zero`), one child has zero tables (the prefix is not reached, or the
  letter is dead at the member reached), and the join is the node of the empty family (a dead boundary has zero
  physical span).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators Kronecker
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

namespace PhaseWire

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerShared R laws} {A : PhaseAction V}

/-! ## The keys of a join over the chain of the prefixes -/

section Derived

variable (Wa : PhaseWire A) (C : PhaseComp A) (a : ℕ → Fin V.pieces) (Dc : ∀ k, A.St (pfx a k))
  (xs : (b : Fin V.pieces) → ℕ → A.St [b])

/-- **The derived key of a flagged operator** (Section 15): when the operators `ops` of a join are the identity and, at
every later index `o`, the action of the projected tensor of the flagged member `(o - 1) / d` of the previous level
with the letter member `(o - 1) % d`, the product of the flagged operator `c` with any key has, on a family fixed by
the self-adjoint corner `𝔇`, the tables of the product of the action of the flagged member `c` of the chain. -/
theorem blocksOf_derived (d k : ℕ) (hist : List (CChain.Entry L.K)) (hlen : hist.length = k) {m : ℕ}
    (f : Fin m → Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) (R.Reg × Unit) L.K)
    (h𝔇 : R.adj (Wa.sAct (pfx a (k + 1)) (Dc (k + 1))) = Wa.sAct (pfx a (k + 1)) (Dc (k + 1)))
    (hf : ∀ i, Wa.sAct (pfx a (k + 1)) (Dc (k + 1)) * f i = f i)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) L.K))
    (h0 : ops.getD 0 0 = 1)
    (hops : ∀ o, 0 < o → o < ops.length → ops.getD o 0 = Wa.sAct (pfx a (k + 1))
      (C.elemT a Dc xs k ((o - 1) % d) (CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) hist k ((o - 1) / d))))
    (Γ : List (List L.K)) (c : Fin (CombExt.opSel f ops).length)
    (M : Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) L.K) :
    blocksOf R f (ops.get ((CombExt.opSel f ops).get c) * M) =
      blocksOf R f (Wa.sAct (pfx a (k + 1)) (CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc)
        (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]) (k + 1) c) * M) := by
  have hget : (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]).getD k ([], []) =
      ((CombExt.opSel f ops).map Fin.val, Γ) := by
    rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
    rfl
  have hc : (c : ℕ) < CChain.nAt (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]) (k + 1) := by
    rw [CChain.nAt, hget, List.length_map]
    exact c.isLt
  have hsig : (CChain.sigAt (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]) k).getD c 0 =
      ((CombExt.opSel f ops).get c).val := by
    rw [CChain.sigAt, hget, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
    rfl
  have hzk : ∀ e, CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc)
      (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)])
      k e = CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) hist k e :=
    CChain.zN_append d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) hist _ k (by omega)
  have hgetops : ops.get ((CombExt.opSel f ops).get c) = ops.getD ((CombExt.opSel f ops).get c).val 0 := by
    rw [List.get_eq_getElem, List.getD_eq_getElem _ _ ((CombExt.opSel f ops).get c).isLt]
  rw [CChain.zN]
  simp only [hc, ↓reduceIte, hsig, hzk]
  rw [hgetops]
  by_cases hσ : ((CombExt.opSel f ops).get c).val = 0
  · simp only [hσ, ↓reduceIte]
    rw [h0, Matrix.one_mul]
    exact (blocksOf_proj_mul f _ M h𝔇 hf).symm
  · simp only [hσ, ↓reduceIte]
    rw [hops _ (Nat.pos_of_ne_zero hσ) ((CombExt.opSel f ops).get c).isLt]

/-- **The candidate keys of a join** are the actions of the projected tensors of the flagged members of the previous
level with the letter members, read from the operators at every later index. -/
theorem getD_candIdx_of_hops (d k : ℕ) (hd : 0 < d) (hist : List (CChain.Entry L.K))
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) L.K))
    (hlen : ops.length = 1 + CChain.nAt hist k * d)
    (hops : ∀ o, 0 < o → o < ops.length → ops.getD o 0 = Wa.sAct (pfx a (k + 1))
      (C.elemT a Dc xs k ((o - 1) % d) (CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) hist k ((o - 1) / d)))) :
    ∀ e < CChain.nAt hist k, ∀ g < d, ops.getD (CChain.candIdx d e g) 0 =
      Wa.sAct (pfx a (k + 1))
        (C.elemT a Dc xs k g (CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) hist k e)) := by
  intro e he g hg
  have hsub : CChain.candIdx d e g - 1 = g + e * d := by
    unfold CChain.candIdx
    omega
  have h1 : (CChain.candIdx d e g - 1) / d = e := by
    rw [hsub, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hg, Nat.zero_add]
  have h2 : (CChain.candIdx d e g - 1) % d = g := by
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]
  have hlt : CChain.candIdx d e g < ops.length := by
    rw [hlen]
    unfold CChain.candIdx
    have : e * d + g < CChain.nAt hist k * d := by
      calc e * d + g < e * d + d := by omega
        _ = (e + 1) * d := by ring
        _ ≤ CChain.nAt hist k * d := Nat.mul_le_mul_right _ he
    omega
  rw [hops _ (by unfold CChain.candIdx; omega) hlt, h1, h2]

/-- **The derived key on columns of a flagged operator** (Section 15): under the hypotheses of `blocksOf_derived`, the
product of the flagged operator `c` with a key on columns has, on a family fixed by the self-adjoint corner `𝔇`, the
tables of the product of the action of the flagged member `c` of the chain with the key. -/
theorem blocksOf_derivedC (d k : ℕ) (hist : List (CChain.Entry L.K)) (hlen : hist.length = k) {m : ℕ}
    (f : Fin m → Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) (R.Reg × Unit) L.K)
    (h𝔇 : R.adj (Wa.sAct (pfx a (k + 1)) (Dc (k + 1))) = Wa.sAct (pfx a (k + 1)) (Dc (k + 1)))
    (hf : ∀ i, Wa.sAct (pfx a (k + 1)) (Dc (k + 1)) * f i = f i)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) L.K))
    (h0 : ops.getD 0 0 = 1)
    (hops : ∀ o, 0 < o → o < ops.length → ops.getD o 0 = Wa.sAct (pfx a (k + 1))
      (C.elemT a Dc xs k ((o - 1) % d) (CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) hist k ((o - 1) / d))))
    (Γ : List (List L.K)) (c : Fin (CombExt.opSel f ops).length)
    (K : ColKey R (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base))) :
    blocksOfC R f (mkey R (ops.get ((CombExt.opSel f ops).get c)) * K) =
      blocksOfC R f (mkey R (Wa.sAct (pfx a (k + 1)) (CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc)
        (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]) (k + 1) c)) * K) := by
  have hget : (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]).getD k ([], []) =
      ((CombExt.opSel f ops).map Fin.val, Γ) := by
    rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
    rfl
  have hc : (c : ℕ) < CChain.nAt (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]) (k + 1) := by
    rw [CChain.nAt, hget, List.length_map]
    exact c.isLt
  have hsig : (CChain.sigAt (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]) k).getD c 0 =
      ((CombExt.opSel f ops).get c).val := by
    rw [CChain.sigAt, hget, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
    rfl
  have hzk : ∀ e, CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc)
      (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)])
      k e = CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) hist k e :=
    CChain.zN_append d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) hist _ k (by omega)
  have hgetops : ops.get ((CombExt.opSel f ops).get c) = ops.getD ((CombExt.opSel f ops).get c).val 0 := by
    rw [List.get_eq_getElem, List.getD_eq_getElem _ _ ((CombExt.opSel f ops).get c).isLt]
  rw [CChain.zN]
  simp only [hc, ↓reduceIte, hsig, hzk]
  rw [hgetops]
  by_cases hσ : ((CombExt.opSel f ops).get c).val = 0
  · simp only [hσ, ↓reduceIte]
    rw [h0, mkey_one, one_mul]
    exact (blocksOfC_proj_mul f _ K h𝔇 hf).symm
  · simp only [hσ, ↓reduceIte]
    rw [hops _ (Nat.pos_of_ne_zero hσ) ((CombExt.opSel f ops).get c).isLt]

/-- **The tables of the flagged members of a join, at keys on columns** (Section 15): under the hypotheses of
`flagTab_eq`, with the static keys `S` and the candidate keys `Cs` read as keys on columns, the table of the node at
the key after the static keys given by the flag of the member `c` is the table of the action of the flagged member `c`
of the chain. -/
theorem flagTab_eqC (d k : ℕ) (hist : List (CChain.Entry L.K)) (hlen : hist.length = k) {m : ℕ}
    (f : Fin m → Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) (R.Reg × Unit) L.K)
    (h𝔇 : R.adj (Wa.sAct (pfx a (k + 1)) (Dc (k + 1))) = Wa.sAct (pfx a (k + 1)) (Dc (k + 1)))
    (hf : ∀ i, Wa.sAct (pfx a (k + 1)) (Dc (k + 1)) * f i = f i)
    (ops Cs : List (Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) L.K))
    (hCs : ops = 1 :: Cs.map fun X => Wa.sAct (pfx a (k + 1)) (Dc (k + 1)) * X * Wa.sAct (pfx a (k + 1)) (Dc (k + 1)))
    (hops : ∀ o, 0 < o → o < ops.length → ops.getD o 0 = Wa.sAct (pfx a (k + 1))
      (C.elemT a Dc xs k ((o - 1) % d) (CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) hist k ((o - 1) / d))))
    {p d' n : ℕ} (S : List (Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) L.K))
    (C' : List (ColKey R (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)))) (hC' : C' = Cs.map (mkey R))
    (Pi : Fin p → Fin d' → Fin d' → ColKey R (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)))
    (Dr : Fin n → Fin p → Fin d' → Fin d' → ColKey R (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)))
    (Γ : List (List L.K)) (c : ℕ) (hc : c < (CombExt.opSel f ops).length) :
    (semTabC R f (CombExt.nodeList (S.map (mkey R)) C' Pi Dr [])).getD
        (S.length + ((CombExt.opSel f ops).map Fin.val).getD c 0) [] =
      encBlk (blocksOf R f (Wa.sAct (pfx a (k + 1)) (CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc)
        (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]) (k + 1) c))) := by
  subst hC'
  have hσc : ((CombExt.opSel f ops).map Fin.val).getD c 0 = ((CombExt.opSel f ops).get ⟨c, hc⟩).val := by
    rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]
    rfl
  have hlen' : ops.length = 1 + Cs.length := by
    rw [hCs, List.length_cons, List.length_map]
    omega
  have hlt : ((CombExt.opSel f ops).get ⟨c, hc⟩).val < 1 + Cs.length := by
    have := ((CombExt.opSel f ops).get ⟨c, hc⟩).isLt
    omega
  have hnl : S.length + ((CombExt.opSel f ops).get ⟨c, hc⟩).val <
      (CombExt.nodeList (S.map (mkey R)) (Cs.map (mkey R)) Pi Dr []).length := by
    simp only [CombExt.nodeList, List.length_append, List.length_cons, List.length_map]
    omega
  have h0 : ops.getD 0 0 = 1 := by rw [hCs]; rfl
  have hder := blocksOf_derived Wa C a Dc xs d k hist hlen f h𝔇 hf ops h0 hops Γ ⟨c, hc⟩ 1
  rw [Matrix.mul_one, Matrix.mul_one] at hder
  have hgetops : ops.get ((CombExt.opSel f ops).get ⟨c, hc⟩) = ops.getD ((CombExt.opSel f ops).get ⟨c, hc⟩).val 0 := by
    rw [List.get_eq_getElem, List.getD_eq_getElem _ _ ((CombExt.opSel f ops).get ⟨c, hc⟩).isLt]
  have hhead := getD_nodeList_head (S.map (mkey R)) (Cs.map (mkey R)) Pi Dr []
    (o := ((CombExt.opSel f ops).get ⟨c, hc⟩).val) (by rw [List.length_map]; exact hlt)
  rw [List.length_map] at hhead
  rw [hσc, semTabC_getD f _ hnl, hhead, blocksOfC_getD_cons_map, ← hder, hgetops,
    ← blocksOf_getD_proj f _ h𝔇 hf Cs, ← hCs]

end Derived

/-! ## Passage keys after a cut, on a cut family -/

section Cut

variable {w : List (Fin R.letters)}

/-- The semantic tables agree when the blocks agree. -/
theorem semTabC_eq_of_blocks {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    {Ks Ks' : List (ColKey R m)} (h : Ks.map (blocksOfC R f) = Ks'.map (blocksOfC R f)) :
    semTabC R f Ks = semTabC R f Ks' := by
  have e : ∀ Ls : List (ColKey R m), semTabC R f Ls = (Ls.map (blocksOfC R f)).map encBlk := fun Ls => by
    simp only [semTabC, List.map_map, Function.comp_def]
  rw [e, e, h]

/-- **A hatted key after the cut has the tables of the hatted key** on a family cut by the central element. -/
theorem blocksOfC_hatKey_colCut {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (z : R.Reg → L.K) (hf : ∀ j, colCut R z w * f j = f j)
    (P : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) :
    blocksOfC R f (hatKey R laws w (P * colCut R z w)) = blocksOfC R f (hatKey R laws w P) := by
  funext i j t t'
  simp only [blocksOfC, hatKey_apply, Matrix.mul_assoc, hf j]

/-- **A key after a hatted key after the cut** has the tables of the key after the hatted key, on a family cut by the
central element. -/
theorem blocksOfC_mul_hatKey_colCut {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (z : R.Reg → L.K)
    (hf : ∀ j, colCut R z w * f j = f j) (K : ColKey R (R.Reg × WordIdx R.letterDim w))
    (P : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) :
    blocksOfC R f (K * hatKey R laws w (P * colCut R z w)) = blocksOfC R f (K * hatKey R laws w P) := by
  funext i j t t'
  simp only [blocksOfC, Module.End.mul_apply, hatKey_apply, Matrix.mul_assoc, hf j]

/-- **The tables of a node with its passage keys after the cut**, on a family cut by the central element, are those
with its passage keys. -/
theorem semTabC_nodeList_colCut {n k p d : ℕ}
    (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (z : R.Reg → L.K)
    (hf : ∀ j, colCut R z w * f j = f j) (S Cs Ls : List (ColKey R (R.Reg × WordIdx R.letterDim w)))
    (P : Fin p → Fin d → Fin d → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (Dr : Fin n → Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim w)) :
    semTabC R f (CombExt.nodeList S Cs (fun a k' g => hatKey R laws w (P a k' g * colCut R z w)) Dr Ls) =
      semTabC R f (CombExt.nodeList S Cs (fun a k' g => hatKey R laws w (P a k' g)) Dr Ls) := by
  refine semTabC_eq_of_blocks f ?_
  simp only [CombExt.nodeList, List.map_append, List.map_cons, CombExt.piList_map,
    blocksOfC_hatKey_colCut f z hf]

/-- **The tables of a node with its passage keys and derived keys after the cut**, on a family cut by the central
element, are those with its passage keys and derived keys. -/
theorem semTabC_nodeList_colCut₂ {n k p d : ℕ}
    (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (z : R.Reg → L.K)
    (hf : ∀ j, colCut R z w * f j = f j) (S Cs Ls : List (ColKey R (R.Reg × WordIdx R.letterDim w)))
    (P : Fin p → Fin d → Fin d → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (Kd : Fin n → ColKey R (R.Reg × WordIdx R.letterDim w)) :
    semTabC R f (CombExt.nodeList S Cs (fun a k' g => hatKey R laws w (P a k' g * colCut R z w))
        (fun c a k' g => Kd c * hatKey R laws w (P a k' g * colCut R z w)) Ls) =
      semTabC R f (CombExt.nodeList S Cs (fun a k' g => hatKey R laws w (P a k' g))
        (fun c a k' g => Kd c * hatKey R laws w (P a k' g)) Ls) := by
  refine semTabC_eq_of_blocks f ?_
  simp only [CombExt.nodeList, List.map_append, List.map_cons, CombExt.piList_map, CombExt.derList_map,
    blocksOfC_hatKey_colCut f z hf, blocksOfC_mul_hatKey_colCut f z hf]

/-- **The tables of a letter with its passage keys after the cut**, on a family cut by the central element, are those
with its passage keys (also in its line-inserted keys). -/
theorem semTabC_letterOps_colCut {n k p d c : ℕ}
    (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (z : R.Reg → L.K)
    (hf : ∀ j, colCut R z w * f j = f j) (lineIns : Fin c → Fin c → ColKey R (R.Reg × WordIdx R.letterDim w))
    (S : List (ColKey R (R.Reg × WordIdx R.letterDim w))) (Xs : Fin d → ColKey R (R.Reg × WordIdx R.letterDim w))
    (P : Fin p → Fin d → Fin d → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (Dr : Fin n → Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim w)) :
    semTabC R f (CombExt.letterOps lineIns S Xs (fun a k'' k' => hatKey R laws w (P a k'' k' * colCut R z w)) Dr) =
      semTabC R f (CombExt.letterOps lineIns S Xs (fun a k'' k' => hatKey R laws w (P a k'' k')) Dr) := by
  refine semTabC_eq_of_blocks f ?_
  simp only [CombExt.letterOps, CombExt.nodeList, CombExt.lineList, List.map_append, List.map_cons,
    List.map_flatMap, CombExt.piList_map, blocksOfC_hatKey_colCut f z hf, blocksOfC_mul_hatKey_colCut f z hf]

/-- **The action of an actual state is cut by its member.** -/
theorem colCut_stateMat (hA : A.Laws) {C : PhaseComp A} {U : List (Fin V.pieces)} (D : C.NMor [] U) :
    colCut R C.comp (U.map V.base) * PhaseComp.stateMat U D = PhaseComp.stateMat U D := by
  have h : A.act U D.1 = ocut R C.comp (A.act U D.1) := by
    rw [← hA.act_ocut U C.comp_central, C.actual_cut _ _ _ D.2]
  simp only [PhaseComp.stateMat]
  conv_rhs => rw [h]
  rw [atUnit_ocut]

/-- The product of two elements at a member is cut by the member. -/
theorem ocut_sMul {C : PhaseComp A} (K : List (Fin V.pieces)) (x y : A.St K) :
    ocut R C.comp (C.sMul K x y) = C.sMul K x y := by
  rw [PhaseComp.sMul, ocut_ocomp, C.actual_cut _ _ _ (PhaseComp.NMor.wordMul C K).2]

end Cut

/-! ## The flags of a new level -/

/-- **The flags of a new level index the identity and the candidates**: when the new entry consists of the flags and
coordinates of operators `ops`, the identity first and then `d` candidates for every flagged member of the previous
level, the flags of the new level are below `1 + n d`. -/
theorem flagsOK_new {w : List (Fin R.letters)} (d k : ℕ) (hist : List (CChain.Entry L.K)) (hlen : hist.length = k)
    {m : ℕ} (f : Fin m → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K))
    (hops : ops.length = 1 + CChain.nAt hist k * d) :
    CChain.FlagsOK d (hist ++ [((CombExt.opSel f ops).map Fin.val, CombExt.opCoordL f ops)]) k := by
  have hget : (hist ++ [((CombExt.opSel f ops).map Fin.val, CombExt.opCoordL f ops)]).getD k ([], []) =
      ((CombExt.opSel f ops).map Fin.val, CombExt.opCoordL f ops) := by
    rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
    rfl
  have hn1 : CChain.nAt (hist ++ [((CombExt.opSel f ops).map Fin.val, CombExt.opCoordL f ops)]) (k + 1) =
      (CombExt.opSel f ops).length := by
    rw [CChain.nAt, hget, List.length_map]
  have hn0 : CChain.nAt (hist ++ [((CombExt.opSel f ops).map Fin.val, CombExt.opCoordL f ops)]) k =
      CChain.nAt hist k := CChain.nAt_append hist _ k (by omega)
  intro c hc
  rw [hn1] at hc
  rw [CChain.sigAt, hget, hn0]
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]
  exact lt_of_lt_of_eq ((CombExt.opSel f ops).get ⟨c, hc⟩).isLt hops

/-! ## The nodes of the comb -/

variable (Wa : PhaseWire A) {F : PhaseFamily A} {i₀ : F.ι} {Cl : Type} [Fintype Cl] [DecidableEq Cl] {d : ℕ}

open VerificationData (length_sel₁_le opSel_length_le)
open VerShared (letterCls clsL_clsPfx letterCls_clsR_clsPfx schemeSplitsC_mkey)
open VerShared (opCoords classAverageOp chainOn candFam clsL clsR)

local notation "c₀" => Fintype.card R.Reg

variable {Wa} in
/-- **The flagged members of the chain of the prefixes are open-end elements cut by the member.** -/
theorem isOE_zN {St : F.ElemStatic i₀ Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl}
    {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (Λ : ElemLaws Wa St a cl Dn xs) (hist : List (CChain.Entry L.K)) :
    ∀ k c, A.IsOE (pfx a k)
        (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) hist k c) ∧
      ocut R (F.F i₀).comp
        (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) hist k c) =
        CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) hist k c
  | 0, c => by
    simp only [CChain.zN]
    split_ifs
    · exact ⟨PhaseComp.isOE_nmor Λ.hA (Dn 0), (F.F i₀).actual_cut _ _ _ (Dn 0).2⟩
    · exact ⟨PhaseAction.isOE_zero _, ocut_zero _⟩
  | k + 1, c => by
    simp only [CChain.zN]
    split_ifs
    · exact ⟨PhaseComp.isOE_nmor Λ.hA (Dn (k + 1)), (F.F i₀).actual_cut _ _ _ (Dn (k + 1)).2⟩
    · refine ⟨?_, ocut_sMul _ _ _⟩
      exact PhaseComp.isOE_sMul Λ.hA _ (PhaseComp.isOE_sMul Λ.hA _ (PhaseComp.isOE_nmor Λ.hA (Dn (k + 1)))
        (PhaseAction.isOE_sTen Λ.hA (isOE_zN Λ hist k _).1 (Λ.isOE_xs _ _))) (PhaseComp.isOE_nmor Λ.hA (Dn (k + 1)))
    · exact ⟨PhaseAction.isOE_zero _, ocut_zero _⟩

/-- **The facts of the family of a join of the comb** (Lemma 15.24: independent columns of the product are kept): the
letter `a (k + 1)` is read at the member reached at the right end of the prefix, at a corner `D₂` of its piece with a
corner family of labels `ℓ₂`, the labels of its value; the family of the node of length `k + 2` (the labels of `v`) is
linearly independent, each of its members is a projected candidate of the family of the prefix of length `k + 1` (the
labels of `v₁`) and of the family of the letter, each of its labels is a label of the prefix followed by a label
of the letter, the members flagged at the join are at most the square of its labels, and its tables are those of the
family at the keys of the join with the candidates `A_{z_e ⊗ x_g}` of the flagged members `z_e` of the prefix as
candidate keys. -/
def NodeFacts (St : F.ElemStatic i₀ Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k))
    (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (k : ℕ) (v₁ v : NodeVal L.K × CombExt.CombE L.K) : Prop :=
  ∃ (D₂ : (F.F (St.jOf (pfx a (k + 1)))).NMor [] [a (k + 1)]) (ℓ₂ : List (List (ℕ × ℕ))),
    D₂.ω = opCoords (V := V) [a (k + 1)] (V.classAverageOp [a (k + 1)] fun _ => cl (k + 1)) ∧
    (∀ ℓ ∈ ℓ₂, ℓ.length = [a (k + 1)].length) ∧
    IsCornerFamily laws (PhaseComp.stateMat [a (k + 1)] D₂) (PhaseComp.labelFamily [a (k + 1)] D₂ ℓ₂) ∧
    (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).1.2.2 = ℓ₂ ∧
    LinearIndependent L.K (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) v.1.2.2) ∧
    (∀ s, ∃ α, PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) v.1.2.2 s =
      PhaseComp.stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) *
        candFam (V := V) (pfx a (k + 1)) [a (k + 1)]
          (PhaseComp.labelFamily (pfx a (k + 1)) (Dn (k + 1)) v₁.1.2.2)
          (PhaseComp.labelFamily [a (k + 1)] D₂ ℓ₂) α) ∧
    (∀ ℓ ∈ v.1.2.2, ∃ x ∈ v₁.1.2.2, ∃ y ∈ ℓ₂, ℓ = x ++ y) ∧
    CChain.nAt v.2.2.2 (k + 2) ≤ v.1.2.2.length * v.1.2.2.length ∧
    ∃ n₁ n : ℕ, n₁ = CChain.nAt v₁.2.2.2 (k + 1) ∧ n = CChain.nAt v.2.2.2 (k + 2) ∧
      v.1.1 = semTabC R (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) v.1.2.2)
        (CombExt.nodeList ((St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).map (mkey R))
          ((CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
            Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs)
              (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e) (xs (a (k + 1)) g))).map (mkey R))
          (fun a' k' g => hatKey R laws ((pfx a (k + 2)).map V.base) (St.Pi (pfx a (k + 2)) a' k' g))
          (fun (c : Fin n) a' k' g => mkey R (Wa.sAct (pfx a (k + 2))
            (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v.2.2.2
              (k + 2) c)) * hatKey R laws ((pfx a (k + 2)).map V.base) (St.Pi (pfx a (k + 2)) a' k' g)) [])


/-- **The schemes of a join split the keys of its children in their layouts** when they split their static keys: the
static keys come first in the layout `nodeList` of the left child and in the layout `letterOps` of the letter. -/
theorem schemeSplitsC_layouts (A₁ B : List (Fin V.pieces)) {p d' n₁ n₂ c : ℕ}
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim ((A₁ ++ B).map V.base))))
    (S₁ C₁ Ls₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (A₁.map V.base))))
    (Pi₁ : Fin p → Fin d' → Fin d' → ColKey R (R.Reg × WordIdx R.letterDim (A₁.map V.base)))
    (Dr₁ : Fin n₁ → Fin p → Fin d' → Fin d' → ColKey R (R.Reg × WordIdx R.letterDim (A₁.map V.base)))
    (lineIns : Fin c → Fin c → ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base)))
    (S₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base))))
    (Xs : Fin d' → ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base)))
    (Pi₂ : Fin p → Fin d' → Fin d' → ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base)))
    (Dr₂ : Fin n₂ → Fin p → Fin d' → Fin d' → ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base)))
    (sch : List (List Term)) (h : V.SchemeSplitsC A₁ B Ks S₁ S₂ sch)
    (hb : ∀ s ∈ sch, ∀ e ∈ s, e.1 < S₁.length ∧ e.2.2.2 < S₂.length) :
    V.SchemeSplitsC A₁ B Ks (CombExt.nodeList S₁ C₁ Pi₁ Dr₁ Ls₁) (CombExt.letterOps lineIns S₂ Xs Pi₂ Dr₂) sch := by
  unfold CombExt.letterOps CombExt.nodeList
  simp only [List.append_assoc]
  exact VerShared.schemeSplitsC_extend (V := V) A₁ B Ks S₁ _ S₂ _ sch h hb

/-! ## The action of the actual states -/

section Actual

variable {C : PhaseComp A} {K : List (Fin V.pieces)}

/-- A vector fixed by the matrix of an actual state is fixed by its action. -/
theorem sAct_nmor_mul_eq (hW : Wa.Laws) (y : C.NMor [] K) {n : Type} [Fintype n]
    {X : Matrix (R.Reg × WordIdx R.letterDim (K.map V.base)) n L.K} (hX : PhaseComp.stateMat K y * X = X) :
    Wa.sAct K y.1 * X = X := by
  rw [Wa.sAct_nmor hW y]
  exact hX

/-- The action of an actual state is self-adjoint when its matrix is. -/
theorem adj_sAct_nmor (hW : Wa.Laws) (y : C.NMor [] K)
    (h : R.adj (PhaseComp.stateMat K y) = PhaseComp.stateMat K y) : R.adj (Wa.sAct K y.1) = Wa.sAct K y.1 := by
  rw [Wa.sAct_nmor hW y]
  exact h

/-- A corner family of the matrix of an actual state is a corner family of its action. -/
theorem isCornerFamily_sAct_nmor (hW : Wa.Laws) (y : C.NMor [] K) {n : ℕ}
    {f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (K.map V.base)) (R.Reg × Unit) L.K}
    (h : IsCornerFamily laws (PhaseComp.stateMat K y) f) : IsCornerFamily laws (Wa.sAct K y.1) f := by
  rw [Wa.sAct_nmor hW y]
  exact h

/-- The projections by the matrix of an actual state are the projections by its action. -/
theorem map_proj_sAct_nmor (hW : Wa.Laws) (y : C.NMor [] K)
    (Cs : List (Matrix (R.Reg × WordIdx R.letterDim (K.map V.base)) (R.Reg × WordIdx R.letterDim (K.map V.base)) L.K)) :
    Cs.map (fun X => PhaseComp.stateMat K y * X * PhaseComp.stateMat K y) =
      Cs.map (fun X => Wa.sAct K y.1 * X * Wa.sAct K y.1) := by
  rw [Wa.sAct_nmor hW y]

end Actual

variable {Wa} in
/-- **One join of the comb at a node the member reaches** (Lemma 15.24): from the invariant of the
prefix of length `k + 1`, the join with the letter `a (k + 1)` at the member reached at the right end of the prefix
gives the invariant of the prefix of length `k + 2`, with the facts of the family of the join (`NodeFacts`), when the
member `i₀` reaches a member along the prefix of length `k + 2`; the passage keys of the join split by the receiver
split (Lemma 15.24: the passage coefficients). -/
theorem elemInv_step_read {St : F.ElemStatic i₀ Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl}
    {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (Λ : ElemLaws Wa St a cl Dn xs) (hd : 0 < d) (k : ℕ) (v₁ : NodeVal L.K × CombExt.CombE L.K)
    (h₁ : ElemInv Wa St a cl Dn xs (k + 1) v₁) (hs : (F.trm i₀ (pfx a (k + 2))).isSome) :
    ElemInv Wa St a cl Dn xs (k + 2)
      (JoinProg.joinValX R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)
        (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) v₁
        (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)))) ∧
    NodeFacts Wa St a cl Dn xs k v₁
      (JoinProg.joinValX R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)
        (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) v₁
        (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)))) := by
  classical
  obtain ⟨hlen₁, hlev₁, hfl₁, labs₁, Cs₁, n₁, hn₁, hℓ₁, hf₁, hv₁, he₁a, he₁b, he₁c, -⟩ := h₁
  have hs₁ : (F.trm i₀ (pfx a (k + 1))).isSome := by
    rw [PhaseFamily.trm_left_of_isSome Λ.hF i₀ (pfx a (k + 1)) [a (k + 1)] hs]
    rfl
  have hcR : clsR (V := V) (pfx a (k + 1)) [a (k + 1)] (clsPfx cl a (k + 2)) = fun _ => cl (k + 1) := by
    funext x
    have hx : x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
      have h1 := x.isLt
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at h1
      exact h1)
    rw [hx]
    exact letterCls_clsR_clsPfx cl a (k + 1)
  -- the letter at the member reached at the right end of the prefix
  obtain ⟨D₂, hD₂⟩ := PhaseComp.cornerFacts (C := F.F (St.jOf (pfx a (k + 1)))) [a (k + 1)] Cl
    (fun _ => cl (k + 1)) (fun x y _ => by
      have hx : x = y := Fin.ext (by
        have h1 := x.isLt
        have h2 := y.isLt
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at h1 h2
        rw [h1, h2])
      rw [hx]) (Λ.live k)
  obtain ⟨ℓ₂, n₂, Dr₂, hlen₂, hf₂, hv₂, he₂a, he₂b, he₂c, he₂d⟩ :=
    St.rval_spec (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)) D₂ hD₂
  obtain ⟨ts, gm, hts, hgm, hgram, hW1, hW2⟩ := St.tests_spec (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))
    (Λ.trm (k + 1) hs) (clsPfx_refines cl a Λ.hcl (k + 2)) (Λ.liveP (k + 2))
  have hD₂' : D₂.ω = opCoords (V := V) [a (k + 1)]
      (V.classAverageOp [a (k + 1)] (clsR (V := V) (pfx a (k + 1)) [a (k + 1)] (clsPfx cl a (k + 2)))) := by
    rw [hcR]
    exact hD₂
  have hsch := St.sch_spec (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)) (cl (k + 1)) (Λ.trm k hs₁)
    (letterCls_clsR_clsPfx cl a (k + 1))
  have hvs := St.vsch_spec (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)) (cl (k + 1)) (Λ.trm k hs₁)
    (letterCls_clsR_clsPfx cl a (k + 1))
  -- the keys of the children, on columns
  have hsC := schemeSplitsC_mkey (V := V) (pfx a (k + 1)) [a (k + 1)]
    (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))) (St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1)))
    (St.rops (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)))
    (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) hsch.1
  have hsS := schemeSplitsC_layouts (pfx a (k + 1)) [a (k + 1)]
    ((St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).map (mkey R))
    ((St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1))).map (mkey R)) (Cs₁.map (mkey R)) []
    (fun a' k' g => hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g))
    (fun (c : Fin n₁) a' k' g => mkey R (Wa.sAct (pfx a (k + 1))
      (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) c)) * hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g))
    (fun s s' => mkey R (R.lineInsert (lineUnit R s s')))
    ((St.rops (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).map (mkey R))
    (fun g => mkey R (St.Xs (a (k + 1)) g))
    (fun a' k'' k' => hatKey R laws ([a (k + 1)].map V.base) (St.Pi [a (k + 1)] a' k'' k'))
    Dr₂ (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) hsC
    (fun s hs e he => by
      rw [List.length_map, List.length_map]
      exact hsch.2 s hs e he)
  have hv₁' : v₁ = ((((semTabC R (PhaseComp.labelFamily (pfx a (k + 1)) (Dn (k + 1)) labs₁)
      (CombExt.nodeList ((St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1))).map (mkey R)) (Cs₁.map (mkey R))
        (fun a' k' g => hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g))
        (fun (c : Fin n₁) a' k' g => mkey R (Wa.sAct (pfx a (k + 1))
          (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2
            (k + 1) c)) * hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g)) []),
      vTab R (PhaseComp.labelFamily (pfx a (k + 1)) (Dn (k + 1)) labs₁) (St.vops (pfx a (k + 1)) (clsPfx cl a (k + 1))),
      labs₁) : NodeVal (recPres L).K), v₁.2) :
        NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E) := by
    exact Prod.ext hv₁ rfl
  have hv₂' : St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)) =
      ((((semTabC R (PhaseComp.labelFamily [a (k + 1)] D₂ ℓ₂)
        (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s')))
          ((St.rops (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).map (mkey R))
          (fun g => mkey R (St.Xs (a (k + 1)) g))
          (fun a' k'' k' => hatKey R laws ([a (k + 1)].map V.base) (St.Pi [a (k + 1)] a' k'' k'))
          Dr₂),
        vTab R (PhaseComp.labelFamily [a (k + 1)] D₂ ℓ₂)
          (St.rvops (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))), ℓ₂) : NodeVal (recPres L).K),
        (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).2) :
          NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E) := by
    exact Prod.ext hv₂ rfl
  have h𝔇 := PhaseComp.stateMat_corner_adj (Λ.hAL i₀) (clsPfx cl a (k + 2)) (clsPfx_refines cl a Λ.hcl (k + 2))
    (Dn (k + 2)) (Λ.hD (k + 2))
  obtain ⟨labs, hlen, hfam, heq, hli, hrep, hcat⟩ := PhaseFamily.combNode_evalC Λ.hA Λ.hF Λ.hAL i₀
    (St.jOf (pfx a (k + 1))) (pfx a (k + 1)) (a (k + 1)) (Λ.trm k hs₁) (clsPfx cl a (k + 2))
    (clsPfx_refines cl a Λ.hcl (k + 2)) (Λ.liveP (k + 2)) (Λ.live k) (Dn (k + 2)) (Λ.hD (k + 2))
    (Dn (k + 1)) (Λ.hD (k + 1)) D₂ hD₂' labs₁ ℓ₂ hℓ₁ hlen₂ hf₁ hf₂
    ((St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1))).map (mkey R)) (Cs₁.map (mkey R)) []
    (fun a' k' g => hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g))
    (fun (c : Fin n₁) a' k' g => mkey R (Wa.sAct (pfx a (k + 1))
      (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) c)) * hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g))
    ((St.rops (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).map (mkey R))
    (fun g => mkey R (St.Xs (a (k + 1)) g))
    (fun a' k'' k' => hatKey R laws ([a (k + 1)].map V.base) (St.Pi [a (k + 1)] a' k'' k'))
    Dr₂ v₁.2 (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).2
    ⟨by rw [List.length_map]; exact he₁a, by rw [List.length_map]; exact he₁b, he₁c⟩
    ⟨by rw [List.length_map]; exact he₂a, he₂b, he₂c, he₂d⟩
    (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))) (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) hsS
    (St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2))) (St.vops (pfx a (k + 1)) (clsPfx cl a (k + 1)))
    (St.rvops (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)))
    (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) hvs ts gm hgram hW1 hW2
    (fun (e : Fin n₁) (g : Fin d) => Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
      (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) e) (xs (a (k + 1)) g)))
    (fun a' k'' k₀ => hatKey R laws ((pfx a (k + 1) ++ [a (k + 1)]).map V.base)
      (St.Pi (pfx a (k + 1) ++ [a (k + 1)]) a' k'' k₀))
    (fun e g X₁ X₂ h1 h2 => Λ.split k _ g (isOE_zN Λ v₁.2.2.2 (k + 1) e).1 (isOE_zN Λ v₁.2.2.2 (k + 1) e).2
      X₁ X₂ h1 h2 hs₁)
    (fun a' k'' k₀ X₁ X₂ h1 h2 => by
      simp only [hatKey_apply]
      exact Λ.receiver k a' k'' k₀ X₁ X₂ h1 h2)
    (fun e g v hv => Λ.rightLin k _ g (isOE_zN Λ v₁.2.2.2 (k + 1) e).1 v hv)
    (PhaseComp.stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2))) rfl
    (fun a' k' k₀ v hv hfix => by
      simp only [hatKey_apply]
      exact ⟨rightLinVec_renew laws _ _, Λ.corner (k + 2) a' k' k₀ v hv hfix⟩) h𝔇
  have h𝔇W := adj_sAct_nmor Wa Λ.hW (Dn (k + 2)) h𝔇
  have hfW : ∀ i, Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 *
      PhaseComp.labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) labs i =
        PhaseComp.labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) labs i :=
    fun i => sAct_nmor_mul_eq Wa Λ.hW (Dn (k + 2)) (hfam.1 i).2
  -- the operators of the join: the identity, then the projected candidates
  have hopsLen : (1 :: CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
      PhaseComp.stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) *
      Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
        (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2
          (k + 1) e) (xs (a (k + 1)) g)) * PhaseComp.stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2))).length =
      1 + CChain.nAt v₁.2.2.2 (k + 1) * d := by
    rw [List.length_cons, CombExt.length_candList, hn₁]
    omega
  have hops : ∀ o, 0 < o → o < (1 :: CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
      PhaseComp.stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) * Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
        (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2
          (k + 1) e) (xs (a (k + 1)) g)) * PhaseComp.stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2))).length →
      (1 :: CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
        PhaseComp.stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) * Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
          (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2
            (k + 1) e) (xs (a (k + 1)) g)) * PhaseComp.stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2))).getD o 0 =
      Wa.sAct (pfx a (k + 1 + 1)) ((F.F i₀).elemT a (fun j => (Dn j).1) xs (k + 1) ((o - 1) % d)
        (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2
          (k + 1) ((o - 1) / d))) := by
    intro o ho hlt
    rw [List.length_cons, CombExt.length_candList] at hlt
    obtain ⟨o', rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
    rw [List.getD_cons_succ, Nat.add_sub_cancel]
    have he : o' / d < n₁ := by
      rw [Nat.div_lt_iff_lt_mul hd]
      omega
    have hg : o' % d < d := Nat.mod_lt _ hd
    have ho' : o' = ((⟨o' / d, he⟩ : Fin n₁) : ℕ) * d + ((⟨o' % d, hg⟩ : Fin d) : ℕ) := by
      show o' = o' / d * d + o' % d
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod o' d).symm
    conv_lhs => rw [ho']
    rw [getD_candList]
    exact (Λ.proj (k + 1) (o' % d) _ (isOE_zN Λ v₁.2.2.2 (k + 1) (o' / d)).1).symm
  have hcm := CombExt.candList_map (fun (e : Fin n₁) (g : Fin d) =>
    Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
      (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) e) (xs (a (k + 1)) g))) (mkey R)
  have hCs := (congrArg (List.cons 1) (CombExt.candList_map (fun (e : Fin n₁) (g : Fin d) =>
      Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs)
        (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e) (xs (a (k + 1)) g)))
      (fun X => PhaseComp.stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) * X *
        PhaseComp.stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)))).symm).trans
    (congrArg (List.cons 1) (map_proj_sAct_nmor Wa Λ.hW (Dn (k + 2)) _))
  -- the facts of the family of the join
  have hlabsv : (JoinProg.joinValX R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)
      (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
      (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
      (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
      (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) v₁
      (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)))).1.2.2 = labs := by
    rw [hv₁', hv₂', ← hts, ← hgm]
    exact congrArg (fun x => x.1.2.2) heq
  have hl₁ : v₁.1.2.2 = labs₁ := congrArg (fun x => x.2.2) hv₁
  have hl₂ : (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).1.2.2 = ℓ₂ := congrArg (fun x => x.2.2) hv₂
  refine ⟨?_, D₂, ℓ₂, hD₂, hlen₂, hf₂, hl₂, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · rw [hlabsv]
    exact hli
  · rw [hlabsv, hl₁]
    exact hrep
  · rw [hlabsv, hl₁]
    exact hcat
  · -- the members flagged at the join: the flagged operators of the projected candidates on the family of the node
    have hB : ∀ X ∈ (1 :: CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
        PhaseComp.stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) *
        Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
          (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2
            (k + 1) e) (xs (a (k + 1)) g)) * PhaseComp.stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2))),
        ∀ v ∈ Submodule.span L.K (Set.range (PhaseComp.labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) labs)),
          X * v ∈ Submodule.span L.K
            (Set.range (PhaseComp.labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) labs)) := by
      intro X hX v hv
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp hv
      rw [Matrix.mul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Matrix.mul_smul]
      refine Submodule.smul_mem _ _ ?_
      rcases List.mem_cons.mp hX with rfl | hX
      · rw [Matrix.one_mul]
        exact Submodule.subset_span ⟨i, rfl⟩
      · unfold CombExt.candList at hX
        obtain ⟨e, -, hX⟩ := List.mem_flatMap.mp hX
        obtain ⟨g, -, rfl⟩ := List.mem_map.mp hX
        rw [Matrix.mul_assoc, (hfam.1 i).2, Matrix.mul_assoc]
        exact hfam.2 _ (Λ.rightLin k _ g (isOE_zN Λ v₁.2.2.2 (k + 1) e).1 _ (hfam.1 i).1)
    rw [hlabsv, hv₁', hv₂', ← hts, ← hgm]
    refine (congrArg (fun x : NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E =>
      CChain.nAt x.2.2.2 (k + 2) ≤ labs.length * labs.length) heq).mpr ?_
    dsimp only
    rw [CChain.nAt, List.getD_append_right _ _ _ _ (by omega), hlen₁, Nat.sub_self, List.getD_cons_zero,
      List.length_map]
    exact (opSel_length_le laws _ _ hB).trans (Nat.mul_le_mul (length_sel₁_le _) (length_sel₁_le _))
  · -- the tables of the join, with the candidates of the flagged members of the prefix as candidate keys
    rw [hv₁', hv₂', ← hts, ← hgm]
    refine (congrArg (fun x : NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E =>
      ∃ n₁' n : ℕ, n₁' = CChain.nAt v₁.2.2.2 (k + 1) ∧ n = CChain.nAt x.2.2.2 (k + 2) ∧
        x.1.1 = semTabC R (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) x.1.2.2)
          (CombExt.nodeList ((St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).map (mkey R))
            ((CombExt.candList fun (e : Fin n₁') (g : Fin d) =>
              Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs)
                (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e) (xs (a (k + 1)) g))).map (mkey R))
            (fun a' k' g => hatKey R laws ((pfx a (k + 2)).map V.base) (St.Pi (pfx a (k + 2)) a' k' g))
            (fun (c : Fin n) a' k' g => mkey R (Wa.sAct (pfx a (k + 2))
              (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) x.2.2.2
                (k + 2) c)) * hatKey R laws ((pfx a (k + 2)).map V.base) (St.Pi (pfx a (k + 2)) a' k' g)) []))
      heq).mpr ?_
    refine ⟨n₁, ?_, hn₁, ?_, ?_⟩
    rotate_left 2
    · dsimp only
      rw [← hcm]
      exact semTabC_nodeList_congr _ _ _ _ _ _ _ fun c a' k' g =>
        blocksOf_derivedC Wa (F.F i₀) a (fun j => (Dn j).1) xs d (k + 1) v₁.2.2.2 hlen₁ _ h𝔇W hfW _
          List.getD_cons_zero hops _ c _
    · dsimp only
      rw [CChain.nAt, List.getD_append_right _ _ _ _ (by omega), hlen₁, Nat.sub_self, List.getD_cons_zero,
        List.length_map]
      rfl
  clear hlabsv hl₁ hl₂ hli hrep hcat
  rw [hv₁', hv₂', ← hts, ← hgm]
  refine (congrArg (ElemInv Wa St a cl Dn xs (k + 2)) heq).mpr ?_
  have hcand := getD_candIdx_of_hops Wa (F.F i₀) a (fun j => (Dn j).1) xs d (k + 1) hd v₁.2.2.2 _ hopsLen hops
  refine ⟨?_, fun j hj hg => ?_, fun j hj => ?_, labs, CombExt.candList (fun (e : Fin n₁) (g : Fin d) =>
    Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
      (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) e) (xs (a (k + 1)) g))), _, ?_, hlen, hfam, ?_, rfl, (CombExt.length_candList _).symm,
    List.length_map _, ?_⟩
  · dsimp only
    rw [List.length_append, hlen₁, List.length_singleton]
  · dsimp only
    by_cases hjk : j < k + 1
    · exact CChain.levelOK_append d _ _ v₁.2.2.2 _ (by omega) (hlev₁ j hjk hg)
    · obtain rfl : j = k + 1 := by omega
      exact (Wa.levelOK_new a (fun j => (Dn j).1) xs d (k + 1) hd v₁.2.2.2 hlen₁ _
        (isCornerFamily_sAct_nmor Wa Λ.hW (Dn (k + 2)) hfam) _ hopsLen List.getD_cons_zero hcand
        (Λ.corner_one (k + 2) hg) (fun e _ g _ => Λ.cornerT (k + 1) g _ (isOE_zN Λ v₁.2.2.2 (k + 1) e).1 hg)
        (fun y hy hX => Λ.faith (k + 2) y hg hy fun X hX1 hX2 =>
          hX X hX1 (sAct_nmor_mul_eq Wa Λ.hW (Dn (k + 2)) hX2))).1
  · dsimp only
    by_cases hjk : j < k + 1
    · exact CChain.flagsOK_append d v₁.2.2.2 _ (by omega) (hfl₁ j hjk)
    · obtain rfl : j = k + 1 := by omega
      exact flagsOK_new d (k + 1) v₁.2.2.2 hlen₁ _ _ hopsLen
  · dsimp only
    rw [CChain.nAt, List.getD_append_right _ _ _ _ (by omega), hlen₁, Nat.sub_self]
    simp
  · dsimp only
    refine Prod.ext ?_ rfl
    rw [← hcm]
    exact semTabC_nodeList_congr _ _ _ _ _ _ _ fun c a' k' g =>
      blocksOf_derivedC Wa (F.F i₀) a (fun j => (Dn j).1) xs d (k + 1) v₁.2.2.2 hlen₁ _ h𝔇W hfW _
        List.getD_cons_zero hops _ c _
  · dsimp only
    intro c hc
    exact flagTab_eqC Wa (F.F i₀) a (fun j => (Dn j).1) xs d (k + 1) v₁.2.2.2 hlen₁ _ h𝔇W hfW _ _ hCs hops _ _
      hcm.symm _ _ _ c hc

variable {Wa} in
/-- **One join of the comb at a node the member does not reach** (Lemma 15.24; a dead boundary has
zero physical span): when the member `i₀` reaches no member along the prefix of length `k + 2`, the join of the prefix
of length `k + 1` with the letter `a (k + 1)` has the invariant of the prefix of length `k + 2`, with no labels, and
the facts of the family of the join. One child has zero tables: the prefix, when `i₀` reaches no member along it
(its corner projection vanishes); else the letter, dead at the member reached; the join is the node of the empty
family (`CombExt.joinValX_combX_zero`). -/
theorem elemInv_step_zero {St : F.ElemStatic i₀ Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl}
    {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (Λ : ElemLaws Wa St a cl Dn xs) (k : ℕ) (v₁ : NodeVal L.K × CombExt.CombE L.K)
    (h₁ : ElemInv Wa St a cl Dn xs (k + 1) v₁) (hs : F.trm i₀ (pfx a (k + 2)) = none) :
    ElemInv Wa St a cl Dn xs (k + 2)
      (JoinProg.joinValX R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)
        (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) v₁
        (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)))) ∧
    NodeFacts Wa St a cl Dn xs k v₁
      (JoinProg.joinValX R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)
        (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) v₁
        (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)))) := by
  classical
  obtain ⟨hlen₁, hlev₁, hfl₁, _labs₁, _Cs₁, n₁, hn₁, -, -, hv₁, -, -, he₁c, -⟩ := h₁
  obtain ⟨hlenS, hlenV, htests, hgram⟩ := Λ.shape k
  -- the letter at the member reached at the right end of the prefix
  obtain ⟨D₂, hD₂⟩ := PhaseComp.cornerFacts (C := F.F (St.jOf (pfx a (k + 1)))) [a (k + 1)] Cl
    (fun _ => cl (k + 1)) (fun x y _ => by
      have hx : x = y := Fin.ext (by
        have h1 := x.isLt
        have h2 := y.isLt
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at h1 h2
        rw [h1, h2])
      rw [hx]) (Λ.live k)
  obtain ⟨ℓ₂, _n₂, _Dr₂, hlen₂, hf₂, hv₂, -, -, -, -⟩ :=
    St.rval_spec (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)) D₂ hD₂
  -- the node is not reached: its corner projection vanishes, and the empty family is a corner family
  have hΘ : ocut R (F.F i₀).comp (readerWord laws V.reader (pfx a (k + 2))) = 0 := Λ.hF.trm_none i₀ _ hs
  have h𝔇0 : PhaseComp.stateMat (pfx a (k + 2)) (Dn (k + 2)) = 0 :=
    PhaseComp.stateMat_eq_zero_of_readers Λ.hA (Dn (k + 2)) hΘ
  have hn0 : ([] : List (List (ℕ × ℕ))).length = 0 := rfl
  have hE : IsEmpty (Fin ([] : List (List (ℕ × ℕ))).length) := Fin.isEmpty'
  have hfam : IsCornerFamily laws (PhaseComp.stateMat (pfx a (k + 2)) (Dn (k + 2)))
      (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) []) :=
    ⟨fun i => (hE.false i).elim, fun X _ => by
      simp only [h𝔇0, Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
      exact Matrix.zero_mul X⟩
  -- one child has zero tables: the prefix, when it is not reached; else the letter, dead at the member reached
  have hz : ZeroTab v₁.1.1 ∨ ZeroTab (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).1.1 := by
    cases h1 : F.trm i₀ (pfx a (k + 1)) with
    | none =>
      left
      have h0 := PhaseComp.stateMat_eq_zero_of_readers Λ.hA (Dn (k + 1)) (Λ.hF.trm_none i₀ _ h1)
      rw [hv₁]
      exact zeroTab_semTabC _ (fun j => by simp only [PhaseComp.labelFamily, h0, Matrix.zero_mul]) _
    | some j =>
      right
      have hj : St.jOf (pfx a (k + 1)) = j :=
        Option.some_injective _ ((Λ.trm k (by rw [h1]; rfl)).symm.trans h1)
      have h2 := Λ.hF.trm_append i₀ (pfx a (k + 1)) [a (k + 1)]
      rw [h1] at h2
      simp only [Option.bind_some] at h2
      have hdead : F.trm (St.jOf (pfx a (k + 1))) [a (k + 1)] = none := by
        rw [hj]
        exact h2.symm.trans hs
      have h0 := PhaseComp.stateMat_eq_zero_of_readers Λ.hA D₂ (Λ.hF.trm_none _ _ hdead)
      rw [hv₂]
      exact zeroTab_semTabC _ (fun j' => by simp only [PhaseComp.labelFamily, h0, Matrix.zero_mul]) _
  -- the join is the node of the empty family
  have h𝔇 := PhaseComp.stateMat_corner_adj (Λ.hAL i₀) (clsPfx cl a (k + 2)) (clsPfx_refines cl a Λ.hcl (k + 2))
    (Dn (k + 2)) (Λ.hD (k + 2))
  have heq := CombExt.joinValX_combX_zero laws (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) []) hn0 _ h𝔇
    hfam v₁ (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))) hz he₁c
    (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))) _ hlenS (St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2))) _ hlenV
    _ _ htests hgram
    (fun (e : Fin n₁) (g : Fin d) => Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
      (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) e) (xs (a (k + 1)) g)))
    (fun a' k' g => hatKey R laws ((pfx a (k + 2)).map V.base) (St.Pi (pfx a (k + 2)) a' k' g))
    (fun e g v hv => Λ.rightLin k _ g (isOE_zN Λ v₁.2.2.2 (k + 1) e).1 v hv)
  rw [heq]
  have hnew : ∀ (s : List ℕ) (c : List (List L.K)), CChain.nAt (v₁.2.2.2 ++ [(s, c)]) (k + 2) = s.length := by
    intro s c
    rw [CChain.nAt, List.getD_append_right _ _ _ _ (by omega), hlen₁, Nat.sub_self, List.getD_cons_zero]
  -- the candidate keys of the join, in the two layouts
  have hC := fun (X : Fin n₁ → Fin d → Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 2)).map V.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 2)).map V.base)) L.K) =>
    (congrArg List.length (CombExt.candList_map X (mkey R))).symm
  refine ⟨⟨?_, fun j hj hg => ?_, fun j hj => ?_, [], CombExt.candList (fun (e : Fin n₁) (g : Fin d) =>
    Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
      (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) e) (xs (a (k + 1)) g))), _, ?_, fun ℓ hℓ => absurd hℓ List.not_mem_nil, hfam, ?_, rfl,
    (CombExt.length_candList _).symm, List.length_map _, ?_⟩,
    D₂, ℓ₂, hD₂, hlen₂, hf₂, congrArg (fun x => x.2.2) hv₂, linearIndependent_empty_type,
    fun s => (hE.false s).elim, fun ℓ hℓ => absurd hℓ List.not_mem_nil, ?_, n₁, _, hn₁, rfl, ?_⟩
  · -- the length of the record
    dsimp only
    rw [List.length_append, hlen₁, List.length_singleton]
  · -- the relations of the levels: inherited below the node, vacuous at the node, whose readers vanish
    dsimp only
    by_cases hjk : j < k + 1
    · exact CChain.levelOK_append d _ _ v₁.2.2.2 _ (by omega) (hlev₁ j hjk hg)
    · obtain rfl : j = k + 1 := by omega
      exact absurd hΘ hg
  · -- the flag bounds
    dsimp only
    by_cases hjk : j < k + 1
    · exact CChain.flagsOK_append d v₁.2.2.2 _ (by omega) (hfl₁ j hjk)
    · obtain rfl : j = k + 1 := by omega
      exact flagsOK_new d (k + 1) v₁.2.2.2 hlen₁ _ _ (by rw [List.length_cons, CombExt.length_candList, hn₁]; omega)
  · -- the number of flagged members
    dsimp only
    rw [hnew, List.length_map]
  · -- the tables and the vector tables: those of the empty family
    dsimp only
    refine Prod.ext ?_ rfl
    exact CombExt.semTabC_nodeList_of_isEmpty _ hn0 _ _ _ _ _ _ _ _ _ (hC _) rfl rfl
  · -- no member is flagged, so the flag table is empty
    dsimp only
    intro c hc
    rw [CombExt.opSel_of_isEmpty laws _ hn0, List.length_nil] at hc
    exact absurd hc (Nat.not_lt_zero c)
  · -- the members flagged at the join
    dsimp only
    rw [hnew, List.length_map, CombExt.opSel_of_isEmpty laws _ hn0]
    exact Nat.zero_le _
  · -- the tables of the join
    dsimp only
    exact CombExt.semTabC_nodeList_of_isEmpty _ hn0 _ _ _ _ _ _ _ _ _ (hC _)
      ((hnew _ _).trans (List.length_map _)).symm rfl

variable {Wa} in
/-- **One join of the comb** (Section 15): from the invariant of the prefix of length `k + 1`, the
join with the letter `a (k + 1)` at the member reached at the right end of the prefix gives the invariant of the prefix
of length `k + 2`, with the facts of the family of the join (`NodeFacts`): by `elemInv_step_read` when the member `i₀`
reaches a member along the prefix of length `k + 2`, by `elemInv_step_zero` when it does not. -/
theorem elemInv_step {St : F.ElemStatic i₀ Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl}
    {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (Λ : ElemLaws Wa St a cl Dn xs) (hd : 0 < d) (k : ℕ) (v₁ : NodeVal L.K × CombExt.CombE L.K)
    (h₁ : ElemInv Wa St a cl Dn xs (k + 1) v₁) :
    ElemInv Wa St a cl Dn xs (k + 2)
      (JoinProg.joinValX R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)
        (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) v₁
        (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)))) ∧
    NodeFacts Wa St a cl Dn xs k v₁
      (JoinProg.joinValX R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)
        (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) v₁
        (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)))) := by
  cases hs : F.trm i₀ (pfx a (k + 2)) with
  | none => exact elemInv_step_zero Λ k v₁ h₁ hs
  | some j => exact elemInv_step_read Λ hd k v₁ h₁ (by rw [hs]; rfl)

variable {Wa} in
/-- **The first letter of the comb** (Section 15): the value of the first letter is the invariant of the prefix
of length one. -/
theorem elemInv_base {St : F.ElemStatic i₀ Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl}
    {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (Λ : ElemLaws Wa St a cl Dn xs) (hd : 0 < d) : ElemInv Wa St a cl Dn xs 1 (St.fval (a 0) (cl 0)) := by
  classical
  have hcls1 : clsPfx cl a 1 = fun _ => cl 0 := by
    funext i
    have h1 : (pfx a 1).length = 1 := length_pfx a 1
    have hi := i.isLt
    show cl i.val = cl 0
    rw [show i.val = 0 by omega]
  have hD1 : (Dn 1).ω = opCoords (V := V) [a 0] (V.classAverageOp [a 0] fun _ => cl 0) := by
    have h := Λ.hD 1
    rw [hcls1] at h
    exact h
  obtain ⟨labs, hℓ, hf, hv1, hv2⟩ := St.fval_spec (a 0) (cl 0) (Dn 1) hD1
  generalize St.fval (a 0) (cl 0) = v at hv1 hv2 ⊢
  obtain ⟨x, e⟩ := v
  dsimp only at hv1 hv2
  subst hv1 hv2
  have h𝔇 := PhaseComp.stateMat_corner_adj (Λ.hAL i₀) (clsPfx cl a 1) (clsPfx_refines cl a Λ.hcl 1) (Dn 1)
    (Λ.hD 1)
  have h𝔇W := adj_sAct_nmor Wa Λ.hW (Dn 1) h𝔇
  have hfW : ∀ i, Wa.sAct [a 0] (Dn 1).1 * PhaseComp.labelFamily [a 0] (Dn 1) labs i =
      PhaseComp.labelFamily [a 0] (Dn 1) labs i :=
    fun i => sAct_nmor_mul_eq Wa Λ.hW (Dn 1) (hf.1 i).2
  have hopsLen : (1 :: List.ofFn fun g => PhaseComp.stateMat [a 0] (Dn 1) * St.Xs (a 0) g *
      PhaseComp.stateMat [a 0] (Dn 1)).length = 1 + CChain.nAt ([] : List (CChain.Entry L.K)) 0 * d := by
    rw [List.length_cons, List.length_ofFn]
    simp only [CChain.nAt]
    omega
  have hops : ∀ o, 0 < o → o < (1 :: List.ofFn fun g => PhaseComp.stateMat [a 0] (Dn 1) * St.Xs (a 0) g *
      PhaseComp.stateMat [a 0] (Dn 1)).length →
      (1 :: List.ofFn fun g => PhaseComp.stateMat [a 0] (Dn 1) * St.Xs (a 0) g *
        PhaseComp.stateMat [a 0] (Dn 1)).getD o 0 =
      Wa.sAct (pfx a (0 + 1)) ((F.F i₀).elemT a (fun j => (Dn j).1) xs 0 ((o - 1) % d)
        (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) [] 0
          ((o - 1) / d))) := by
    intro o ho hlt
    rw [List.length_cons, List.length_ofFn] at hlt
    obtain ⟨o', rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
    have hg : o' < d := by omega
    rw [List.getD_cons_succ, Nat.add_sub_cancel, Nat.div_eq_of_lt hg, Nat.mod_eq_of_lt hg,
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hg), List.getElem_ofFn]
    have hz : CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1))
        ([] : List (CChain.Entry L.K)) 0 0 = (Dn 0).1 := by
      simp only [CChain.zN, ↓reduceIte]
      rfl
    rw [hz]
    exact ((Λ.proj 0 o' _ (PhaseComp.isOE_nmor Λ.hA (Dn 0))).trans (Λ.leaf ⟨o', hg⟩)).symm
  have hcand := getD_candIdx_of_hops Wa (F.F i₀) a (fun j => (Dn j).1) xs d 0 hd [] _ hopsLen hops
  have hCs := (congrArg (List.cons 1) (List.map_ofFn (f := St.Xs (a 0))
      (g := fun X => PhaseComp.stateMat [a 0] (Dn 1) * X * PhaseComp.stateMat [a 0] (Dn 1))).symm).trans
    (congrArg (List.cons 1) (map_proj_sAct_nmor Wa Λ.hW (Dn 1) _))
  refine ⟨?_, fun j hj hg => ?_, fun j hj => ?_, labs, List.ofFn (St.Xs (a 0)), _, ?_, hℓ, hf, ?_, ?_, ?_,
    List.length_map _, ?_⟩
  · rfl
  · obtain rfl : j = 0 := by omega
    have hnew := Wa.levelOK_new a (fun j => (Dn j).1) xs d 0 hd [] rfl _
      (isCornerFamily_sAct_nmor Wa Λ.hW (Dn 1) hf) _ hopsLen List.getD_cons_zero hcand
      (Λ.corner_one 1 hg) (fun e _ g _ => Λ.cornerT 0 g _ (isOE_zN Λ [] 0 e).1 hg)
      (fun y hy hX => Λ.faith 1 y hg hy fun X hX1 hX2 => hX X hX1 (sAct_nmor_mul_eq Wa Λ.hW (Dn 1) hX2))
    rw [List.nil_append] at hnew
    exact hnew.1
  · obtain rfl : j = 0 := by omega
    have hnew := flagsOK_new d 0 [] rfl (PhaseComp.labelFamily [a 0] (Dn 1) labs) _ hopsLen
    rw [List.nil_append] at hnew
    exact hnew
  · dsimp only [CombExt.letterRec]
    simp [CChain.nAt]
  · refine Prod.ext ?_ ?_
    · rw [hcls1]
      exact semTabC_nodeList_congr _ _ _ _ _ _ _ fun c a' k' g =>
        blocksOf_derivedC Wa (F.F i₀) a (fun j => (Dn j).1) xs d 0 [] rfl _ h𝔇W hfW _ List.getD_cons_zero
          hops _ c _
    · rw [hcls1]
      rfl
  · dsimp only [CombExt.letterRec]
    rw [hcls1]
    rfl
  · dsimp only [CombExt.letterRec]
    exact List.length_ofFn.symm
  · dsimp only [CombExt.letterRec]
    intro c hc
    exact flagTab_eqC Wa (F.F i₀) a (fun j => (Dn j).1) xs d 0 [] rfl _ h𝔇W hfW _ _ hCs hops _ _ rfl _ _ _ c hc

variable {Wa} in
/-- **The fold along the comb computes the chain of elements** (Section 15): at every prefix of the
letter function, the value of the comb is the invariant `ElemInv`. -/
theorem elemInv_combTreeK {St : F.ElemStatic i₀ Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl}
    {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (Λ : ElemLaws Wa St a cl Dn xs) (hd : 0 < d) :
    ∀ k, ElemInv Wa St a cl Dn xs (k + 1)
      ((PhaseFamily.combTreeK St a cl (k + 1)).eval R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces))
  | 0 => elemInv_base Λ hd
  | k + 1 => (elemInv_step Λ hd k _ (elemInv_combTreeK Λ hd k)).1

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
