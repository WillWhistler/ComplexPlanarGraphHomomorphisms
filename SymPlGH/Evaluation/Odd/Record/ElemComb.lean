module

public import SymPlGH.Evaluation.Odd.Record.ElemHist

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fold along a comb as a chain of elements

See Section 15.

Along the comb over the prefixes of a letter function, the record of every node is the record of a chain of elements
(`CChain`): its flagged members are the projected generalized monomials `zN` of the chain of the prefixes (`elemT`),
the derived keys of the node are the actions of these elements after the hatted passage coefficients, and the
coordinates of every level are the relations of the chain (`LevelOK`). The element laws used are bundled in `ElemLaws`:
the split of the action of a tensor with a letter element over chain composites (the first factor after the hatted
coefficient), the receiver split of the hatted coefficients and the corner preservation of their outputs, the action of
a projected tensor, the corner elements of the chain and the faithfulness of the action on them. The hat `N_U` returns
the value of a column to the word `U` (Lemma 15.24; `RecordDatum.renew`).

* `semTab_nodeList_congr`, `semTabC_nodeList_congr`: keys with the same tables give the same tables in the layout
  `nodeList`; `blocksOf_proj_sandwich`, `blocksOf_getD_proj`, `blocksOfC_getD_cons_map`, `blocksOfC_proj_mul`: projected
  keys have the tables of the keys on a corner family.
* `ElemLaws`, `ElemInv`: the laws and the invariant of the nodes of the comb.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

section Congr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **Keys on columns with the same tables give the same tables in the layout `nodeList`.** -/
theorem semTabC_nodeList_congr {m : Type} [Fintype m] {k n p d : ℕ}
    (f : Fin k → Matrix m (R.Reg × Unit) L.K) (S Cs : List (ColKey R m))
    (Pi : Fin p → Fin d → Fin d → ColKey R m) (Dr Dr' : Fin n → Fin p → Fin d → Fin d → ColKey R m)
    (Ls : List (ColKey R m)) (h : ∀ c a k' g, blocksOfC R f (Dr c a k' g) = blocksOfC R f (Dr' c a k' g)) :
    semTabC R f (CombExt.nodeList S Cs Pi Dr Ls) = semTabC R f (CombExt.nodeList S Cs Pi Dr' Ls) := by
  unfold semTabC CombExt.nodeList
  simp only [List.map_append, CombExt.derList_map]
  congr 3
  funext c a k' g
  rw [h c a k' g]

/-- The candidate list has `X e g` at position `e d + g`. -/
theorem getD_candList {M : Type} [Zero M] {n d : ℕ} (X : Fin n → Fin d → M) (e : Fin n) (g : Fin d) :
    (CombExt.candList X).getD (e * d + g) 0 = X e g := by
  unfold CombExt.candList
  rw [CombExt.getD_flatMap_uniform _ _ d (fun e => by simp) e g (by simp) g.isLt]
  simp

/-- The table at a key on columns of the list. -/
theorem semTabC_getD {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (Ks : List (ColKey R m)) {i : ℕ} (hi : i < Ks.length) :
    (semTabC R f Ks).getD i [] = encBlk (blocksOfC R f (Ks.getD i 0)) := by
  rw [List.getD_eq_getElem _ _ (by simpa [semTabC] using hi), List.getD_eq_getElem _ _ hi]
  simp [semTabC]

/-- The identity and the candidate keys sit after the static keys in the layout `nodeList`. -/
theorem getD_nodeList_head {M : Type} [Zero M] [One M] {n p d : ℕ} (S C : List M) (Pi : Fin p → Fin d → Fin d → M)
    (Dr : Fin n → Fin p → Fin d → Fin d → M) (Ls : List M) {o : ℕ} (ho : o < 1 + C.length) :
    (CombExt.nodeList S C Pi Dr Ls).getD (S.length + o) 0 = (1 :: C).getD o 0 := by
  unfold CombExt.nodeList
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
    List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  cases o with
  | zero => rfl
  | succ o =>
    rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_append _ _ _ _ (by omega)]

/-- **On a family fixed by a self-adjoint projection `𝔇`**, the tables of `𝔇 X 𝔇` are those of `X`. -/
theorem blocksOf_proj_sandwich {w : List (Fin R.letters)} {k : ℕ}
    (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (𝔇 X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) (h𝔇 : R.adj 𝔇 = 𝔇)
    (hf : ∀ i, 𝔇 * f i = f i) : blocksOf R f (𝔇 * X * 𝔇) = blocksOf R f X := by
  rw [Matrix.mul_assoc, blocksOf_proj_mul f 𝔇 _ h𝔇 hf]
  funext i j t t'
  simp only [blocksOf]
  rw [show R.adj (f i) * (X * 𝔇) * f j = R.adj (f i) * X * (𝔇 * f j) by simp only [Matrix.mul_assoc], hf j]

/-- **The identity followed by projected keys has the tables of the identity followed by the keys**, at every index,
on a family fixed by a self-adjoint projection `𝔇`. -/
theorem blocksOf_getD_proj {w : List (Fin R.letters)} {k : ℕ}
    (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) (h𝔇 : R.adj 𝔇 = 𝔇)
    (hf : ∀ i, 𝔇 * f i = f i) (Cs : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K))
    (o : ℕ) : blocksOf R f ((1 :: Cs.map fun X => 𝔇 * X * 𝔇).getD o 0) = blocksOf R f ((1 :: Cs).getD o 0) := by
  cases o with
  | zero => rfl
  | succ o =>
    rw [List.getD_cons_succ, List.getD_cons_succ]
    by_cases ho : o < Cs.length
    · rw [List.getD_eq_getElem _ _ (by simpa using ho), List.getElem_map, List.getD_eq_getElem _ _ ho]
      exact blocksOf_proj_sandwich f 𝔇 _ h𝔇 hf
    · rw [List.getD_eq_default _ _ (by simpa using ho), List.getD_eq_default _ _ (by omega)]

/-- The identity followed by the keys of matrices has the tables of the identity followed by the matrices. -/
theorem blocksOfC_getD_cons_map {m : Type} [Fintype m] [DecidableEq m] {k : ℕ}
    (f : Fin k → Matrix m (R.Reg × Unit) L.K) (Cs : List (Matrix m m L.K)) (o : ℕ) :
    blocksOfC R f ((1 :: Cs.map (mkey R)).getD o 0) = blocksOf R f ((1 :: Cs).getD o 0) := by
  cases o with
  | zero => exact blocksOfC_one f
  | succ o =>
    rw [List.getD_cons_succ, List.getD_cons_succ, getD_map_mkey, blocksOfC_mkey]

/-- **On a family fixed by a self-adjoint projection `𝔇`**, the tables of a key on columns after `𝔇` are those of the
key. -/
theorem blocksOfC_proj_mul {w : List (Fin R.letters)} {k : ℕ}
    (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (K : ColKey R (R.Reg × WordIdx R.letterDim w)) (h𝔇 : R.adj 𝔇 = 𝔇)
    (hf : ∀ i, 𝔇 * f i = f i) : blocksOfC R f (mkey R 𝔇 * K) = blocksOfC R f K := by
  funext i j t t'
  have hi : R.adj (f i) * 𝔇 = R.adj (f i) := by
    conv_lhs => rw [← h𝔇]
    rw [← R.adj_mul, hf i]
  simp only [blocksOfC, Module.End.mul_apply, mkey_apply]
  rw [← Matrix.mul_assoc, hi]

end Congr

namespace VerificationData
open VerShared (chainOn classAverageOp opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
variable {Fam : VerFamily V.toLetters} {i₀ : Fam.ι} {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

local notation "W" => V.memberOf Fam i₀

/-- **The element laws along a comb** (Lemma 15.24: the passage coefficients and the return to columns) for the
letter function `a`, the class function `cl` (refining the letters), the corner projections `Dn`
of the prefixes (the class averages of `cl`) and the letter elements `xs`, read at the member `i₀`: the action of a
tensor of an open-end element with a letter element splits over chain composites into the action of the element after
the hatted passage coefficients `N_A(Π X₁)` and the actions of the letter family; it keeps right-linear vectors
right-linear; the hatted passage coefficients split by the receiver split and their outputs on the right-linear vectors
of a corner stay in the corner; the action of the projected tensor is the projected action; the corner identities and
projected tensors are corner elements; the action is faithful on corner elements; the corners of the prefixes are read
at the member, and every prefix is read from `i₀` to the member `St.jOf` of the prefix (Lemma 15.17), at which the next
letter is live. -/
structure ElemLaws (St : V.ElemStatic Fam i₀ C d) (a : ℕ → Fin V.pieces) (cl : ℕ → C)
    (Dn : ∀ k, (W).NMor [] (pfx a k)) (xs : (b : Fin V.pieces) → ℕ → (W).St laws [b]) : Prop where
  hcl : ∀ i j, cl i = cl j → a i = a j
  hD : ∀ k, (Dn k).ω = opCoords (V := (W).toShared) (pfx a k) ((W).classAverageOp (pfx a k) (clsPfx cl a k))
  hM : (W).ActMul
  hA : (W).ActAdj
  hJ : ∀ k, ocomp laws (pieceProj laws V.reader (Fam.F i₀).comp (pfx a k)) (act laws V.pass (pfx a k) (Dn k).1) =
    act laws V.pass (pfx a k) (Dn k).1
  trm : ∀ k, Fam.trm i₀ (pfx a (k + 1)) = some (St.jOf (pfx a (k + 1)))
  live : ∀ k, (Fam.F (St.jOf (pfx a (k + 1)))).LiveWord [a (k + 1)]
  split : ∀ (A : List (Fin V.pieces)) (b : Fin V.pieces) (y : (W).St laws A) (g : Fin d), (W).IsOE A y →
    ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      (W).sAct (A ++ [b]) ((W).sTen y (xs b g)) * chainOn (V := V.toShared) A [b] X₁ X₂ =
        ∑ k', chainOn (V := V.toShared) A [b] ((W).sAct A y * renew laws (A.map V.base) (St.Pi A b k' g * X₁))
          (St.Xs b k' * X₂)
  rightLin : ∀ (A : List (Fin V.pieces)) (b : Fin V.pieces) (y : (W).St laws A) (g : Fin d), (W).IsOE A y →
    ∀ v : Matrix (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base)) (R.Reg × Unit) L.K,
      R.RightLinVec laws v → R.RightLinVec laws ((W).sAct (A ++ [b]) ((W).sTen y (xs b g)) * v)
  receiver : ∀ A b a' k'' k X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
    renew laws ((A ++ [b]).map V.base) (St.Pi (A ++ [b]) a' k'' k * chainOn (V := V.toShared) A [b] X₁ X₂) =
      ∑ k', chainOn (V := V.toShared) A [b] (renew laws (A.map V.base) (St.Pi A a' k' k * X₁))
        (renew laws ([b].map V.base) (St.Pi [b] a' k'' k' * X₂))
  corner : ∀ k a' k' k'' (v : Matrix (R.Reg × WordIdx R.letterDim ((pfx a k).map V.base)) (R.Reg × Unit) L.K),
    R.RightLinVec laws v → (W).stateMat (pfx a k) (Dn k) * v = v →
      (W).stateMat (pfx a k) (Dn k) * renew laws ((pfx a k).map V.base) (St.Pi (pfx a k) a' k' k'' * v) =
        renew laws ((pfx a k).map V.base) (St.Pi (pfx a k) a' k' k'' * v)
  proj : ∀ k g (y : (W).St laws (pfx a k)), (W).IsOE (pfx a k) y →
    (W).sAct (pfx a (k + 1)) ((W).elemT a (fun j => (Dn j).1) xs k g y) =
      (W).stateMat (pfx a (k + 1)) (Dn (k + 1)) * (W).sAct (pfx a (k + 1)) ((W).sTen y (xs (a k) g)) *
        (W).stateMat (pfx a (k + 1)) (Dn (k + 1))
  leaf : ∀ g : Fin d, (W).stateMat [a 0] (Dn 1) * (W).sAct [a 0] ((W).sTen (Dn 0).1 (xs (a 0) g)) *
      (W).stateMat [a 0] (Dn 1) = (W).stateMat [a 0] (Dn 1) * St.Xs (a 0) g * (W).stateMat [a 0] (Dn 1)
  corner_one : ∀ k, (W).CornerEl (pfx a k) (Dn k).1 (Dn k).1
  cornerT : ∀ k g (y : (W).St laws (pfx a k)), (W).IsOE (pfx a k) y →
    (W).CornerEl (pfx a (k + 1)) (Dn (k + 1)).1 ((W).elemT a (fun j => (Dn j).1) xs k g y)
  faith : ∀ k (y : (W).St laws (pfx a k)), (W).CornerEl (pfx a k) (Dn k).1 y →
    (∀ X : Matrix (R.Reg × WordIdx R.letterDim ((pfx a k).map V.base)) (R.Reg × Unit) L.K,
      R.RightLinVec laws X → (W).stateMat (pfx a k) (Dn k) * X = X → (W).sAct (pfx a k) y * X = 0) → y = 0

/-- **The invariant of the node over the prefix of length `k`** (Section 15): its record has `k`
entries satisfying the relations and the flag bounds of the chain of the prefixes at every level below `k`; its tables
are those of a corner family of the corner projection of the prefix at the static keys, the candidate keys `Cs`, the
hatted passage keys and the derived keys `zN · N(Π ·)` (the actions of the flagged members of the chain after the
hatted passage coefficients), and its record counts these keys; the table at the key after the static keys given by the
flag of a flagged member is the table of the action of that member. -/
def ElemInv (St : V.ElemStatic Fam i₀ C d) (a : ℕ → Fin V.pieces) (cl : ℕ → C) (Dn : ∀ k, (W).NMor [] (pfx a k))
    (xs : (b : Fin V.pieces) → ℕ → (W).St laws [b]) (k : ℕ) (v : NodeVal L.K × CombExt.CombE L.K) : Prop :=
  v.2.2.2.length = k ∧
    (∀ j < k, CChain.LevelOK d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v.2.2.2 j) ∧
    (∀ j < k, CChain.FlagsOK d v.2.2.2 j) ∧
    ∃ (labs : List (List (ℕ × ℕ)))
      (Cs : List (Matrix (R.Reg × WordIdx R.letterDim ((pfx a k).map V.base))
        (R.Reg × WordIdx R.letterDim ((pfx a k).map V.base)) L.K)) (n : ℕ),
      n = CChain.nAt v.2.2.2 k ∧ (∀ ℓ ∈ labs, ℓ.length = (pfx a k).length) ∧
      IsCornerFamily laws ((W).stateMat (pfx a k) (Dn k)) ((W).labelFamily (pfx a k) (Dn k) labs) ∧
      v.1 = (semTabC R ((W).labelFamily (pfx a k) (Dn k) labs)
          (CombExt.nodeList ((St.ops (pfx a k) (clsPfx cl a k)).map (mkey R)) (Cs.map (mkey R))
            (fun a' k' g => hatKey R laws ((pfx a k).map V.base) (St.Pi (pfx a k) a' k' g))
            (fun (c : Fin n) a' k' g => mkey R ((W).sAct (pfx a k) (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs)
              ((W).elemOne a (fun j => (Dn j).1)) v.2.2.2 k c)) *
                hatKey R laws ((pfx a k).map V.base) (St.Pi (pfx a k) a' k' g)) []),
        vTab R ((W).labelFamily (pfx a k) (Dn k) labs) (St.vops (pfx a k) (clsPfx cl a k)), labs) ∧
      v.2.1.1 = (St.ops (pfx a k) (clsPfx cl a k)).length ∧ v.2.1.2.1 = Cs.length ∧ v.2.2.1.length = n ∧
      ∀ c < n, v.1.1.getD (v.2.1.1 + v.2.2.1.getD c 0) [] =
        encBlk (blocksOf R ((W).labelFamily (pfx a k) (Dn k) labs) ((W).sAct (pfx a k)
          (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v.2.2.2 k c)))

end VerificationData

end SymPlGH.Evaluation.Odd.Record
