module

public import SymPlGH.Evaluation.Odd.Record.ElemComb

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fold along a comb computes the chain of elements

See Section 15.

Along the comb over the prefixes of a letter function, read at one member, the fold with the extension `combX`
computes at every prefix the tables of its corner family at the static keys, the candidate keys, the hatted passage
keys and the actions of the flagged members of the chain of the prefixes after the hatted passage keys, and a record
whose levels are the relations of that chain (`ElemInv`).

* `blocksOf_derived`, `blocksOf_derivedC`: the derived key of a flagged operator has the tables of the action of the
  flagged member of the chain;
* `getD_candIdx_of_hops`: the candidate keys of a join are the actions of the chain at the candidates;
* `flagTab_eq`, `flagTab_eqC`: the table of a node at the key of a flagged member is the table of the action of that
  member;
* `elemInv_step`, `elemInv_base`, `elemInv_combTreeK`: **the invariant at every prefix**; at every join also the facts
  of the family of the join (`NodeFacts`: linear independence, projected candidates, concatenated labels).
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

namespace VerificationData
open VerShared (candFam classAverageOp clsL clsR opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The keys of a join over the chain of the prefixes -/

section Derived

variable (W : VerificationData R laws) (a : ℕ → Fin W.pieces) (Dc : ∀ k, W.St laws (pfx a k))
  (xs : (b : Fin W.pieces) → ℕ → W.St laws [b])

/-- **The derived key of a flagged operator** (Section 15): when the operators `ops` of a join are the identity and, at
every later index `o`, the action of the projected tensor of the flagged member `(o - 1) / d` of the previous level
with the letter member `(o - 1) % d`, the product of the flagged operator `c` with any key has, on a family fixed by
the self-adjoint corner `𝔇`, the tables of the product of the action of the flagged member `c` of the chain. -/
theorem blocksOf_derived (d k : ℕ) (hist : List (CChain.Entry L.K)) (hlen : hist.length = k) {m : ℕ}
    (f : Fin m → Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)) (R.Reg × Unit) L.K)
    (h𝔇 : R.adj (W.sAct (pfx a (k + 1)) (Dc (k + 1))) = W.sAct (pfx a (k + 1)) (Dc (k + 1)))
    (hf : ∀ i, W.sAct (pfx a (k + 1)) (Dc (k + 1)) * f i = f i)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)) L.K))
    (h0 : ops.getD 0 0 = 1)
    (hops : ∀ o, 0 < o → o < ops.length → ops.getD o 0 = W.sAct (pfx a (k + 1))
      (W.elemT a Dc xs k ((o - 1) % d) (CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) hist k ((o - 1) / d))))
    (Γ : List (List L.K)) (c : Fin (CombExt.opSel f ops).length)
    (M : Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)) L.K) :
    blocksOf R f (ops.get ((CombExt.opSel f ops).get c) * M) =
      blocksOf R f (W.sAct (pfx a (k + 1)) (CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc)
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
  have hzk : ∀ e, CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)])
      k e = CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) hist k e :=
    CChain.zN_append d (W.elemT a Dc xs) (W.elemOne a Dc) hist _ k (by omega)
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
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)) L.K))
    (hlen : ops.length = 1 + CChain.nAt hist k * d)
    (hops : ∀ o, 0 < o → o < ops.length → ops.getD o 0 = W.sAct (pfx a (k + 1))
      (W.elemT a Dc xs k ((o - 1) % d) (CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) hist k ((o - 1) / d)))) :
    ∀ e < CChain.nAt hist k, ∀ g < d, ops.getD (CChain.candIdx d e g) 0 =
      W.sAct (pfx a (k + 1)) (W.elemT a Dc xs k g (CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) hist k e)) := by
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
    (f : Fin m → Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)) (R.Reg × Unit) L.K)
    (h𝔇 : R.adj (W.sAct (pfx a (k + 1)) (Dc (k + 1))) = W.sAct (pfx a (k + 1)) (Dc (k + 1)))
    (hf : ∀ i, W.sAct (pfx a (k + 1)) (Dc (k + 1)) * f i = f i)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)) L.K))
    (h0 : ops.getD 0 0 = 1)
    (hops : ∀ o, 0 < o → o < ops.length → ops.getD o 0 = W.sAct (pfx a (k + 1))
      (W.elemT a Dc xs k ((o - 1) % d) (CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) hist k ((o - 1) / d))))
    (Γ : List (List L.K)) (c : Fin (CombExt.opSel f ops).length)
    (K : ColKey R (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base))) :
    blocksOfC R f (mkey R (ops.get ((CombExt.opSel f ops).get c)) * K) =
      blocksOfC R f (mkey R (W.sAct (pfx a (k + 1)) (CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc)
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
  have hzk : ∀ e, CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)])
      k e = CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) hist k e :=
    CChain.zN_append d (W.elemT a Dc xs) (W.elemOne a Dc) hist _ k (by omega)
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
    (f : Fin m → Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)) (R.Reg × Unit) L.K)
    (h𝔇 : R.adj (W.sAct (pfx a (k + 1)) (Dc (k + 1))) = W.sAct (pfx a (k + 1)) (Dc (k + 1)))
    (hf : ∀ i, W.sAct (pfx a (k + 1)) (Dc (k + 1)) * f i = f i)
    (ops Cs : List (Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)) L.K))
    (hCs : ops = 1 :: Cs.map fun X => W.sAct (pfx a (k + 1)) (Dc (k + 1)) * X * W.sAct (pfx a (k + 1)) (Dc (k + 1)))
    (hops : ∀ o, 0 < o → o < ops.length → ops.getD o 0 = W.sAct (pfx a (k + 1))
      (W.elemT a Dc xs k ((o - 1) % d) (CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) hist k ((o - 1) / d))))
    {p d' n : ℕ} (S : List (Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)) L.K))
    (C' : List (ColKey R (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)))) (hC' : C' = Cs.map (mkey R))
    (Pi : Fin p → Fin d' → Fin d' → ColKey R (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)))
    (Dr : Fin n → Fin p → Fin d' → Fin d' → ColKey R (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)))
    (Γ : List (List L.K)) (c : ℕ) (hc : c < (CombExt.opSel f ops).length) :
    (semTabC R f (CombExt.nodeList (S.map (mkey R)) C' Pi Dr [])).getD
        (S.length + ((CombExt.opSel f ops).map Fin.val).getD c 0) [] =
      encBlk (blocksOf R f (W.sAct (pfx a (k + 1)) (CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc)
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
  have hder := blocksOf_derived W a Dc xs d k hist hlen f h𝔇 hf ops h0 hops Γ ⟨c, hc⟩ 1
  rw [Matrix.mul_one, Matrix.mul_one] at hder
  have hgetops : ops.get ((CombExt.opSel f ops).get ⟨c, hc⟩) = ops.getD ((CombExt.opSel f ops).get ⟨c, hc⟩).val 0 := by
    rw [List.get_eq_getElem, List.getD_eq_getElem _ _ ((CombExt.opSel f ops).get ⟨c, hc⟩).isLt]
  have hhead := getD_nodeList_head (S.map (mkey R)) (Cs.map (mkey R)) Pi Dr []
    (o := ((CombExt.opSel f ops).get ⟨c, hc⟩).val) (by rw [List.length_map]; exact hlt)
  rw [List.length_map] at hhead
  rw [hσc, semTabC_getD f _ hnl, hhead, blocksOfC_getD_cons_map, ← hder, hgetops,
    ← blocksOf_getD_proj f _ h𝔇 hf Cs, ← hCs]

end Derived

/-! ## The number of flagged operators -/

/-- The flagged members of a family are at most its members. -/
theorem length_sel₁_le {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K) :
    (sel₁ (blocksOf R f 1)).length ≤ n := by
  unfold sel₁ flagSel
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

/-- **The number of flagged operators** is at most the square of the number of flagged members of the family, when the
operators map the span of the family to itself: the stacked operators lie in the image of the coefficient matrices
`c ↦ (∑_l c_{i l} h_l)_i`. -/
theorem opSel_length_le (laws : R.Laws) {w : List (Fin R.letters)} {k : ℕ}
    (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K))
    (hB : ∀ X ∈ ops, ∀ v ∈ Submodule.span L.K (Set.range f), X * v ∈ Submodule.span L.K (Set.range f)) :
    (CombExt.opSel f ops).length ≤ (sel₁ (blocksOf R f 1)).length * (sel₁ (blocksOf R f 1)).length := by
  classical
  have hspan := VerificationData.span_selFam (laws := laws) f
  let Φ : (Fin (sel₁ (blocksOf R f 1)).length → Fin (sel₁ (blocksOf R f 1)).length → L.K) →ₗ[L.K]
      Matrix (Fin (sel₁ (blocksOf R f 1)).length × (R.Reg × WordIdx R.letterDim w)) (R.Reg × Unit) L.K :=
    { toFun := fun c => Matrix.of fun ip q => (∑ l, c ip.1 l • VerificationData.selFam f l) ip.2 q
      map_add' := fun c c' => by
        ext ip q
        simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun a c => by
        ext ip q
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, mul_smul]
        rw [← Finset.smul_sum, Matrix.smul_apply, smul_eq_mul] }
  have hmem : ∀ o : Fin ops.length, opStack R (VerificationData.selFam f) (ops.get o) ∈ LinearMap.range Φ := fun o => by
    have hc : ∀ i, ∃ c : Fin (sel₁ (blocksOf R f 1)).length → L.K,
        ∑ l, c l • VerificationData.selFam f l = ops.get o * VerificationData.selFam f i := fun i => by
      have hv : ops.get o * VerificationData.selFam f i ∈
          Submodule.span L.K (Set.range (VerificationData.selFam f)) := by
        rw [hspan]
        exact hB _ (List.get_mem _ _) _ (Submodule.subset_span ⟨_, rfl⟩)
      exact (Submodule.mem_span_range_iff_exists_fun L.K).mp hv
    choose c hc using hc
    refine ⟨c, ?_⟩
    ext ip q
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hc, opStack]
  have hli := VerificationData.linearIndependent_selFam fun o : Fin ops.length =>
    opStack R (VerificationData.selFam f) (ops.get o)
  have hle : Submodule.span L.K (Set.range (VerificationData.selFam fun o : Fin ops.length =>
      opStack R (VerificationData.selFam f) (ops.get o))) ≤ LinearMap.range Φ :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hmem _)
  have h1 := (finrank_span_eq_card hli).trans (Fintype.card_fin _)
  have h2 := Submodule.finrank_mono hle
  have h3 := LinearMap.finrank_range_le Φ
  have h4 : Module.finrank L.K (Fin (sel₁ (blocksOf R f 1)).length → Fin (sel₁ (blocksOf R f 1)).length → L.K) =
      (sel₁ (blocksOf R f 1)).length * (sel₁ (blocksOf R f 1)).length := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fintype_fun_eq_card]
  unfold CombExt.opSel
  omega

/-! ## The nodes of the comb -/

variable {V : VerificationData R laws}
variable {Fam : VerFamily V.toLetters} {i₀ : Fam.ι} {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

local notation "W" => V.memberOf Fam i₀

local notation "c₀" => Fintype.card R.Reg

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {V : VerShared R laws}
variable {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}
local notation "c₀" => Fintype.card R.Reg

omit [Fintype C] [DecidableEq C] in
/-- The left classes of the next prefix are the prefix classes. -/
theorem clsL_clsPfx (cl : ℕ → C) (a : ℕ → Fin V.pieces) (k : ℕ) :
    clsL (pfx a k) [a k] (clsPfx cl a (k + 1)) = clsPfx cl a k := by
  funext i
  rfl

omit [Fintype C] [DecidableEq C] in
/-- The letter class of the right classes of the prefix of length `k + 1` is the class `cl k`. -/
theorem letterCls_clsR_clsPfx (cl : ℕ → C) (a : ℕ → Fin V.pieces) (k : ℕ) :
    letterCls (clsR (pfx a k) [a k] (clsPfx cl a (k + 1))) = cl k := by
  show cl ((pfx a k).length + 0) = cl k
  rw [length_pfx, Nat.add_zero]

end VerShared

namespace VerificationData
open VerShared (letterCls_clsR_clsPfx schemeSplitsC_mkey)

open VerShared (candFam classAverageOp clsL clsR opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {V : VerificationData R laws}
variable {Fam : VerFamily V.toLetters} {i₀ : Fam.ι} {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}
local notation "W" => V.memberOf Fam i₀
local notation "c₀" => Fintype.card R.Reg

/-- **The flagged members of the chain of the prefixes are open-end elements.** -/
theorem isOE_zN {St : V.ElemStatic Fam i₀ C d} {a : ℕ → Fin V.pieces} {cl : ℕ → C} {Dn : ∀ k, (W).NMor [] (pfx a k)}
    {xs : (b : Fin V.pieces) → ℕ → (W).St laws [b]} (Λ : ElemLaws St a cl Dn xs) (hist : List (CChain.Entry L.K)) :
    ∀ k c, (W).IsOE (pfx a k)
      (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) hist k c)
  | 0, c => by
    simp only [CChain.zN]
    split_ifs
    · exact (Λ.corner_one 0).1
    · exact (W).isOE_zero _
  | k + 1, c => by
    simp only [CChain.zN]
    split_ifs
    · exact (Λ.corner_one (k + 1)).1
    · exact (Λ.cornerT k _ _ (isOE_zN Λ hist k _)).1
    · exact (W).isOE_zero _

/-- **The facts of the family of a join of the comb** (Lemma 15.24: independent columns of the product are kept): the
letter `a (k + 1)` is read at the member reached at the right end of the prefix, at a corner `D₂` of its piece with a
corner family of labels `ℓ₂`, the labels of its value; the family of the node of length `k + 2` (the labels of `v`) is
linearly independent, each of its members is a projected candidate of the family of the prefix of length `k + 1` (the
labels of `v₁`) and of the family of the letter, each of its labels is a label of the prefix followed by a label
of the letter, the members flagged at the join are at most the square of its labels, and its tables are those of the
family at the keys of the join with the candidates `A_{z_e ⊗ x_g}` of the flagged members `z_e` of the prefix as
candidate keys. -/
def NodeFacts (St : V.ElemStatic Fam i₀ C d) (a : ℕ → Fin V.pieces) (cl : ℕ → C) (Dn : ∀ k, (W).NMor [] (pfx a k))
    (xs : (b : Fin V.pieces) → ℕ → (W).St laws [b]) (k : ℕ) (v₁ v : NodeVal L.K × CombExt.CombE L.K) : Prop :=
  ∃ (D₂ : (V.memberOf Fam (St.jOf (pfx a (k + 1)))).NMor [] [a (k + 1)]) (ℓ₂ : List (List (ℕ × ℕ))),
    D₂.ω = opCoords (V := (V.memberOf Fam (St.jOf (pfx a (k + 1)))).toShared) [a (k + 1)]
      ((V.memberOf Fam (St.jOf (pfx a (k + 1)))).classAverageOp [a (k + 1)] fun _ => cl (k + 1)) ∧
    (∀ ℓ ∈ ℓ₂, ℓ.length = [a (k + 1)].length) ∧
    IsCornerFamily laws ((V.memberOf Fam (St.jOf (pfx a (k + 1)))).stateMat [a (k + 1)] D₂)
      ((V.memberOf Fam (St.jOf (pfx a (k + 1)))).labelFamily [a (k + 1)] D₂ ℓ₂) ∧
    (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).1.2.2 = ℓ₂ ∧
    LinearIndependent L.K ((W).labelFamily (pfx a (k + 2)) (Dn (k + 2)) v.1.2.2) ∧
    (∀ s, ∃ α, (W).labelFamily (pfx a (k + 2)) (Dn (k + 2)) v.1.2.2 s =
      (W).stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) * candFam (V := V.toShared) (pfx a (k + 1)) [a (k + 1)]
        ((W).labelFamily (pfx a (k + 1)) (Dn (k + 1)) v₁.1.2.2)
        ((V.memberOf Fam (St.jOf (pfx a (k + 1)))).labelFamily [a (k + 1)] D₂ ℓ₂) α) ∧
    (∀ ℓ ∈ v.1.2.2, ∃ x ∈ v₁.1.2.2, ∃ y ∈ ℓ₂, ℓ = x ++ y) ∧
    CChain.nAt v.2.2.2 (k + 2) ≤ v.1.2.2.length * v.1.2.2.length ∧
    ∃ n₁ n : ℕ, n₁ = CChain.nAt v₁.2.2.2 (k + 1) ∧ n = CChain.nAt v.2.2.2 (k + 2) ∧
      v.1.1 = semTabC R ((W).labelFamily (pfx a (k + 2)) (Dn (k + 2)) v.1.2.2)
        (CombExt.nodeList ((St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).map (mkey R))
          ((CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
            (W).sAct (pfx a (k + 1) ++ [a (k + 1)]) ((W).sTen (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs)
              ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e) (xs (a (k + 1)) g))).map (mkey R))
          (fun a' k' g => hatKey R laws ((pfx a (k + 2)).map V.base) (St.Pi (pfx a (k + 2)) a' k' g))
          (fun (c : Fin n) a' k' g => mkey R ((W).sAct (pfx a (k + 2))
            (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v.2.2.2 (k + 2) c)) *
              hatKey R laws ((pfx a (k + 2)).map V.base) (St.Pi (pfx a (k + 2)) a' k' g)) [])

/-- **One join of the comb** (Section 15): from the invariant of the prefix of length `k + 1`, the
join with the letter `a (k + 1)` at the member reached at the right end of the prefix gives the invariant of the prefix
of length `k + 2`, with the facts of the family of the join (`NodeFacts`). -/
theorem elemInv_step (hcp : Fam.ClassParity) {St : V.ElemStatic Fam i₀ C d} {a : ℕ → Fin V.pieces} {cl : ℕ → C}
    {Dn : ∀ k, (W).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → (W).St laws [b]}
    (Λ : ElemLaws St a cl Dn xs) (hd : 0 < d) (k : ℕ) (v₁ : NodeVal L.K × CombExt.CombE L.K)
    (h₁ : ElemInv St a cl Dn xs (k + 1) v₁) :
    ElemInv St a cl Dn xs (k + 2)
      (JoinProg.joinValX R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)
        (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) v₁
        (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)))) ∧
    NodeFacts St a cl Dn xs k v₁
      (JoinProg.joinValX R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)
        (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) v₁
        (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)))) := by
  classical
  obtain ⟨hlen₁, hlev₁, hfl₁, labs₁, Cs₁, n₁, hn₁, hℓ₁, hf₁, hv₁, he₁a, he₁b, he₁c, -⟩ := h₁
  have hcR : clsR (V := V.toShared) (pfx a (k + 1)) [a (k + 1)] (clsPfx cl a (k + 2)) = fun _ => cl (k + 1) := by
    funext x
    have hx : x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
      have h1 := x.isLt
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at h1
      exact h1)
    rw [hx]
    exact letterCls_clsR_clsPfx cl a (k + 1)
  -- the letter at the member reached at the right end of the prefix
  obtain ⟨D₂, hD₂⟩ := cornerFacts (V.memberOf Fam (St.jOf (pfx a (k + 1)))) [a (k + 1)] C (fun _ => cl (k + 1))
    (fun x y _ => by
      have hx : x = y := Fin.ext (by
        have h1 := x.isLt
        have h2 := y.isLt
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at h1 h2
        rw [h1, h2])
      rw [hx]) (Λ.live k)
  obtain ⟨ℓ₂, n₂, Dr₂, hlen₂, hf₂, hv₂, he₂a, he₂b, he₂c, he₂d⟩ :=
    St.rval_spec (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)) D₂ hD₂
  obtain ⟨ts, gm, hts, hgm, hgram, hW1, hW2⟩ := St.tests_spec (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))
    (clsPfx_refines cl a Λ.hcl (k + 2))
    (liveWord_of_corner (V := V.memberOf Fam i₀) (clsPfx_refines cl a Λ.hcl (k + 2)) (Λ.hD (k + 2)))
  have hD₂' : D₂.ω = opCoords (V := (V.memberOf Fam (St.jOf (pfx a (k + 1)))).toShared) [a (k + 1)]
      ((V.memberOf Fam (St.jOf (pfx a (k + 1)))).classAverageOp [a (k + 1)]
        (clsR (V := V.toShared) (pfx a (k + 1)) [a (k + 1)] (clsPfx cl a (k + 2)))) := by
    rw [hcR]
    exact hD₂
  have hsch := St.sch_spec (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)) (cl (k + 1))
    (letterCls_clsR_clsPfx cl a (k + 1))
  have hvs := St.vsch_spec (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)) (cl (k + 1))
    (letterCls_clsR_clsPfx cl a (k + 1))
  -- the keys of the children, on columns
  have hsC := schemeSplitsC_mkey (V := (W).toShared) (pfx a (k + 1)) [a (k + 1)]
    (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))) (St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1)))
    (St.rops (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)))
    (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) hsch.1
  have hsS := VerShared.schemeSplitsC_extend (V := (W).toShared) (pfx a (k + 1)) [a (k + 1)]
    ((St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).map (mkey R))
    ((St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1))).map (mkey R))
    ((1 :: (Cs₁.map (mkey R) ++ CombExt.piList (fun a' k' g =>
        hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g)))) ++
      CombExt.derList (fun (c : Fin n₁) a' k' g => mkey R ((W).sAct (pfx a (k + 1))
        (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) c)) *
          hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g)) ++ [])
    ((St.rops (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).map (mkey R))
    ((1 :: (List.ofFn (fun g => mkey R (St.Xs (a (k + 1)) g)) ++ CombExt.piList (fun a' k'' k' =>
        hatKey R laws ([a (k + 1)].map V.base) (St.Pi [a (k + 1)] a' k'' k')))) ++ CombExt.derList Dr₂ ++
      CombExt.lineList (fun s s' => mkey R (R.lineInsert (lineUnit R s s')) * 1)
        (fun s s' k' => mkey R (R.lineInsert (lineUnit R s s')) * mkey R (St.Xs (a (k + 1)) k'))
        (fun s s' a' k'' k' => mkey R (R.lineInsert (lineUnit R s s')) *
          hatKey R laws ([a (k + 1)].map V.base) (St.Pi [a (k + 1)] a' k'' k')))
    (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) hsC
    (fun s hs e he => by
      rw [List.length_map, List.length_map]
      exact hsch.2 s hs e he)
  have e₁ : CombExt.nodeList ((St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1))).map (mkey R)) (Cs₁.map (mkey R))
      (fun a' k' g => hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g))
      (fun (c : Fin n₁) a' k' g => mkey R ((W).sAct (pfx a (k + 1))
        (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) c)) *
          hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g)) [] =
      (St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1))).map (mkey R) ++
        ((1 :: (Cs₁.map (mkey R) ++ CombExt.piList (fun a' k' g =>
          hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g)))) ++
        CombExt.derList (fun (c : Fin n₁) a' k' g => mkey R ((W).sAct (pfx a (k + 1))
          (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) c)) *
            hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g)) ++ []) := by
    simp only [CombExt.nodeList, List.append_assoc]
  have e₂ : CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s')))
      ((St.rops (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).map (mkey R))
      (fun g => mkey R (St.Xs (a (k + 1)) g))
      (fun a' k'' k' => hatKey R laws ([a (k + 1)].map V.base) (St.Pi [a (k + 1)] a' k'' k')) Dr₂ =
      (St.rops (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).map (mkey R) ++
        ((1 :: (List.ofFn (fun g => mkey R (St.Xs (a (k + 1)) g)) ++ CombExt.piList (fun a' k'' k' =>
          hatKey R laws ([a (k + 1)].map V.base) (St.Pi [a (k + 1)] a' k'' k')))) ++ CombExt.derList Dr₂ ++
        CombExt.lineList (fun s s' => mkey R (R.lineInsert (lineUnit R s s')) * 1)
          (fun s s' k' => mkey R (R.lineInsert (lineUnit R s s')) * mkey R (St.Xs (a (k + 1)) k'))
          (fun s s' a' k'' k' => mkey R (R.lineInsert (lineUnit R s s')) *
            hatKey R laws ([a (k + 1)].map V.base) (St.Pi [a (k + 1)] a' k'' k'))) := by
    simp only [CombExt.letterOps, CombExt.nodeList, List.append_assoc]
  rw [← e₁, ← e₂] at hsS
  have hv₁' : v₁ = ((((semTabC R ((W).labelFamily (pfx a (k + 1)) (Dn (k + 1)) labs₁)
      (CombExt.nodeList ((St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1))).map (mkey R)) (Cs₁.map (mkey R))
        (fun a' k' g => hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g))
        (fun (c : Fin n₁) a' k' g => mkey R ((W).sAct (pfx a (k + 1))
          (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) c)) *
            hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g)) []),
      vTab R ((W).labelFamily (pfx a (k + 1)) (Dn (k + 1)) labs₁) (St.vops (pfx a (k + 1)) (clsPfx cl a (k + 1))),
      labs₁) : NodeVal (recPres L).K), v₁.2) :
        NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E) :=
    Prod.ext hv₁ rfl
  have hv₂' : St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)) =
      ((((semTabC R ((V.memberOf Fam (St.jOf (pfx a (k + 1)))).labelFamily [a (k + 1)] D₂ ℓ₂)
        (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s')))
          ((St.rops (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).map (mkey R))
          (fun g => mkey R (St.Xs (a (k + 1)) g))
          (fun a' k'' k' => hatKey R laws ([a (k + 1)].map V.base) (St.Pi [a (k + 1)] a' k'' k')) Dr₂),
        vTab R ((V.memberOf Fam (St.jOf (pfx a (k + 1)))).labelFamily [a (k + 1)] D₂ ℓ₂)
          (St.rvops (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))), ℓ₂) : NodeVal (recPres L).K),
        (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).2) :
          NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E) :=
    Prod.ext hv₂ rfl
  have h𝔇 := stateMat_corner_adj Λ.hA (clsPfx cl a (k + 2)) (clsPfx_refines cl a Λ.hcl (k + 2)) (Dn (k + 2))
    (Λ.hD (k + 2))
  obtain ⟨labs, hlen, hfam, heq, hli, hrep, hcat⟩ := combNode_evalC Fam hcp i₀ (St.jOf (pfx a (k + 1))) Λ.hM Λ.hA
    (pfx a (k + 1))
    (a (k + 1)) (Λ.trm k) (clsPfx cl a (k + 2)) (clsPfx_refines cl a Λ.hcl (k + 2)) (Dn (k + 2)) (Λ.hD (k + 2))
    (Dn (k + 1)) (Λ.hD (k + 1)) (Λ.hJ (k + 1)) D₂ hD₂' labs₁ ℓ₂ hℓ₁ hlen₂ hf₁ hf₂
    ((St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1))).map (mkey R)) (Cs₁.map (mkey R)) []
    (fun a' k' g => hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g))
    (fun (c : Fin n₁) a' k' g => mkey R ((W).sAct (pfx a (k + 1))
      (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) c)) *
        hatKey R laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' g))
    ((St.rops (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).map (mkey R))
    (fun g => mkey R (St.Xs (a (k + 1)) g))
    (fun a' k'' k' => hatKey R laws ([a (k + 1)].map V.base) (St.Pi [a (k + 1)] a' k'' k')) Dr₂ v₁.2
    (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).2
    ⟨by rw [List.length_map]; exact he₁a, by rw [List.length_map]; exact he₁b, he₁c⟩
    ⟨by rw [List.length_map]; exact he₂a, he₂b, he₂c, he₂d⟩
    (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))) (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) hsS
    (St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2))) (St.vops (pfx a (k + 1)) (clsPfx cl a (k + 1)))
    (St.rvops (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1)))
    (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) hvs ts gm hgram hW1 hW2
    (fun (e : Fin n₁) (g : Fin d) => (W).sAct (pfx a (k + 1) ++ [a (k + 1)]) ((W).sTen
      (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e)
      (xs (a (k + 1)) g)))
    (fun a' k'' k₀ => hatKey R laws ((pfx a (k + 2)).map V.base) (St.Pi (pfx a (k + 2)) a' k'' k₀))
    (fun e g X₁ X₂ h1 h2 => Λ.split (pfx a (k + 1)) (a (k + 1)) _ g (isOE_zN Λ v₁.2.2.2 (k + 1) e) X₁ X₂ h1 h2)
    (fun a' k'' k₀ X₁ X₂ h1 h2 => Λ.receiver (pfx a (k + 1)) (a (k + 1)) a' k'' k₀ X₁ X₂ h1 h2)
    (fun e g v hv => Λ.rightLin (pfx a (k + 1)) (a (k + 1)) _ g (isOE_zN Λ v₁.2.2.2 (k + 1) e) v hv)
    ((W).stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2))) rfl
    (fun a' k' k₀ v hv hfix => ⟨rightLinVec_renew laws _ _, Λ.corner (k + 2) a' k' k₀ v hv hfix⟩) h𝔇
  -- the operators of the join: the identity, then the projected candidates
  have hopsLen : (1 :: CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
      (W).stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) *
      (W).sAct (pfx a (k + 1) ++ [a (k + 1)]) ((W).sTen
        (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e)
        (xs (a (k + 1)) g)) * (W).stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2))).length =
      1 + CChain.nAt v₁.2.2.2 (k + 1) * d := by
    rw [List.length_cons, CombExt.length_candList, hn₁]
    omega
  have hops : ∀ o, 0 < o → o < (1 :: CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
      (W).stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) * (W).sAct (pfx a (k + 1) ++ [a (k + 1)]) ((W).sTen
        (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e)
        (xs (a (k + 1)) g)) * (W).stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2))).length →
      (1 :: CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
        (W).stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) * (W).sAct (pfx a (k + 1) ++ [a (k + 1)]) ((W).sTen
          (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e)
          (xs (a (k + 1)) g)) * (W).stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2))).getD o 0 =
      (W).sAct (pfx a (k + 1 + 1)) ((W).elemT a (fun j => (Dn j).1) xs (k + 1) ((o - 1) % d)
        (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1)
          ((o - 1) / d))) := by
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
    exact (Λ.proj (k + 1) (o' % d) _ (isOE_zN Λ v₁.2.2.2 (k + 1) (o' / d))).symm
  have hcm := CombExt.candList_map (fun (e : Fin n₁) (g : Fin d) =>
    (W).sAct (pfx a (k + 1) ++ [a (k + 1)]) ((W).sTen
      (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e)
      (xs (a (k + 1)) g))) (mkey R)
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
        (W).stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) *
        (W).sAct (pfx a (k + 1) ++ [a (k + 1)]) ((W).sTen
          (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e)
          (xs (a (k + 1)) g)) * (W).stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2))),
        ∀ v ∈ Submodule.span L.K (Set.range ((W).labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) labs)),
          X * v ∈ Submodule.span L.K (Set.range ((W).labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) labs)) := by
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
        exact hfam.2 _ (Λ.rightLin (pfx a (k + 1)) (a (k + 1)) _ g (isOE_zN Λ v₁.2.2.2 (k + 1) e) _ (hfam.1 i).1)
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
        x.1.1 = semTabC R ((W).labelFamily (pfx a (k + 2)) (Dn (k + 2)) x.1.2.2)
          (CombExt.nodeList ((St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).map (mkey R))
            ((CombExt.candList fun (e : Fin n₁') (g : Fin d) =>
              (W).sAct (pfx a (k + 1) ++ [a (k + 1)]) ((W).sTen (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs)
                ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e) (xs (a (k + 1)) g))).map (mkey R))
            (fun a' k' g => hatKey R laws ((pfx a (k + 2)).map V.base) (St.Pi (pfx a (k + 2)) a' k' g))
            (fun (c : Fin n) a' k' g => mkey R ((W).sAct (pfx a (k + 2))
              (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) x.2.2.2 (k + 2)
                c)) * hatKey R laws ((pfx a (k + 2)).map V.base) (St.Pi (pfx a (k + 2)) a' k' g)) [])) heq).mpr ?_
    refine ⟨n₁, ?_, hn₁, ?_, ?_⟩
    rotate_left 2
    · dsimp only
      rw [← hcm]
      exact semTabC_nodeList_congr _ _ _ _ _ _ _ fun c a' k' g =>
        blocksOf_derivedC (W) a (fun j => (Dn j).1) xs d (k + 1) v₁.2.2.2 hlen₁ _ h𝔇 (fun i => (hfam.1 i).2) _
          List.getD_cons_zero hops _ c _
    · dsimp only
      rw [CChain.nAt, List.getD_append_right _ _ _ _ (by omega), hlen₁, Nat.sub_self, List.getD_cons_zero,
        List.length_map]
      rfl
  clear hlabsv hl₁ hl₂ hli hrep hcat
  rw [hv₁', hv₂', ← hts, ← hgm]
  refine (congrArg (ElemInv St a cl Dn xs (k + 2)) heq).mpr ?_
  have hcand := getD_candIdx_of_hops (W) a (fun j => (Dn j).1) xs d (k + 1) hd v₁.2.2.2 _ hopsLen hops
  have hnew := (W).levelOK_new a (fun j => (Dn j).1) xs d (k + 1) hd v₁.2.2.2 hlen₁
    ((W).labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) labs) hfam _ hopsLen List.getD_cons_zero hcand
    (Λ.corner_one (k + 2)) (fun e _ g _ => Λ.cornerT (k + 1) g _ (isOE_zN Λ v₁.2.2.2 (k + 1) e)) (Λ.faith (k + 2))
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_, labs, CombExt.candList (fun (e : Fin n₁) (g : Fin d) =>
    (W).sAct (pfx a (k + 1) ++ [a (k + 1)]) ((W).sTen
      (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e)
      (xs (a (k + 1)) g))), _, ?_, hlen, hfam, ?_, rfl, (CombExt.length_candList _).symm, List.length_map _, ?_⟩
  · dsimp only
    rw [List.length_append, hlen₁, List.length_singleton]
  · dsimp only
    by_cases hjk : j < k + 1
    · exact CChain.levelOK_append d _ _ v₁.2.2.2 _ (by omega) (hlev₁ j hjk)
    · obtain rfl : j = k + 1 := by omega
      exact hnew.1
  · dsimp only
    by_cases hjk : j < k + 1
    · exact CChain.flagsOK_append d v₁.2.2.2 _ (by omega) (hfl₁ j hjk)
    · obtain rfl : j = k + 1 := by omega
      exact hnew.2
  · dsimp only
    rw [CChain.nAt, List.getD_append_right _ _ _ _ (by omega), hlen₁, Nat.sub_self]
    simp
  · dsimp only
    refine Prod.ext ?_ rfl
    rw [← hcm]
    exact semTabC_nodeList_congr _ _ _ _ _ _ _ fun c a' k' g =>
      blocksOf_derivedC (W) a (fun j => (Dn j).1) xs d (k + 1) v₁.2.2.2 hlen₁ _ h𝔇 (fun i => (hfam.1 i).2) _
        List.getD_cons_zero hops _ c _
  · dsimp only
    intro c hc
    exact flagTab_eqC (W) a (fun j => (Dn j).1) xs d (k + 1) v₁.2.2.2 hlen₁ _ h𝔇 (fun i => (hfam.1 i).2) _ _
      (by
        congr 1
        exact (CombExt.candList_map (fun (e : Fin n₁) (g : Fin d) => (W).sAct (pfx a (k + 1) ++ [a (k + 1)])
          ((W).sTen (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) v₁.2.2.2
            (k + 1) e) (xs (a (k + 1)) g)))
          (fun X => (W).stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)) * X *
            (W).stateMat (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)))).symm) hops _ _ hcm.symm _ _ _ c hc

/-- **The first letter of the comb** (Section 15): the value of the first letter is the invariant of the prefix
of length one. -/
theorem elemInv_base {St : V.ElemStatic Fam i₀ C d} {a : ℕ → Fin V.pieces} {cl : ℕ → C}
    {Dn : ∀ k, (W).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → (W).St laws [b]}
    (Λ : ElemLaws St a cl Dn xs) (hd : 0 < d) : ElemInv St a cl Dn xs 1 (St.fval (a 0) (cl 0)) := by
  classical
  have hcls1 : clsPfx cl a 1 = fun _ => cl 0 := by
    funext i
    have h1 : (pfx a 1).length = 1 := length_pfx a 1
    have hi := i.isLt
    show cl i.val = cl 0
    rw [show i.val = 0 by omega]
  have hD1 : (Dn 1).ω = opCoords (V := (W).toShared) [a 0] ((W).classAverageOp [a 0] fun _ => cl 0) := by
    have h := Λ.hD 1
    rw [hcls1] at h
    exact h
  obtain ⟨labs, hℓ, hf, hv1, hv2⟩ := St.fval_spec (a 0) (cl 0) (Dn 1) hD1
  generalize St.fval (a 0) (cl 0) = v at hv1 hv2 ⊢
  obtain ⟨x, e⟩ := v
  dsimp only at hv1 hv2
  subst hv1 hv2
  have h𝔇 := stateMat_corner_adj Λ.hA (clsPfx cl a 1) (clsPfx_refines cl a Λ.hcl 1) (Dn 1) (Λ.hD 1)
  have hopsLen : (1 :: List.ofFn fun g => (W).stateMat [a 0] (Dn 1) * St.Xs (a 0) g *
      (W).stateMat [a 0] (Dn 1)).length = 1 + CChain.nAt ([] : List (CChain.Entry L.K)) 0 * d := by
    rw [List.length_cons, List.length_ofFn]
    simp only [CChain.nAt]
    omega
  have hops : ∀ o, 0 < o → o < (1 :: List.ofFn fun g => (W).stateMat [a 0] (Dn 1) * St.Xs (a 0) g *
      (W).stateMat [a 0] (Dn 1)).length →
      (1 :: List.ofFn fun g => (W).stateMat [a 0] (Dn 1) * St.Xs (a 0) g * (W).stateMat [a 0] (Dn 1)).getD o 0 =
      (W).sAct (pfx a (0 + 1)) ((W).elemT a (fun j => (Dn j).1) xs 0 ((o - 1) % d)
        (CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1)) [] 0 ((o - 1) / d))) := by
    intro o ho hlt
    rw [List.length_cons, List.length_ofFn] at hlt
    obtain ⟨o', rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
    have hg : o' < d := by omega
    rw [List.getD_cons_succ, Nat.add_sub_cancel, Nat.div_eq_of_lt hg, Nat.mod_eq_of_lt hg,
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hg), List.getElem_ofFn]
    have hz : CChain.zN d ((W).elemT a (fun j => (Dn j).1) xs) ((W).elemOne a (fun j => (Dn j).1))
        ([] : List (CChain.Entry L.K)) 0 0 = (Dn 0).1 := by
      simp only [CChain.zN, ↓reduceIte]
      rfl
    rw [hz]
    exact ((Λ.proj 0 o' _ (Λ.corner_one 0).1).trans (Λ.leaf ⟨o', hg⟩)).symm
  have hcand := getD_candIdx_of_hops (W) a (fun j => (Dn j).1) xs d 0 hd [] _ hopsLen hops
  have hnew := (W).levelOK_new a (fun j => (Dn j).1) xs d 0 hd [] rfl
    ((W).labelFamily [a 0] (Dn 1) labs) hf _ hopsLen List.getD_cons_zero hcand
    (Λ.corner_one 1) (fun e _ g _ => Λ.cornerT 0 g _ (isOE_zN Λ [] 0 e)) (Λ.faith 1)
  rw [List.nil_append] at hnew
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_, labs, List.ofFn (St.Xs (a 0)), _, ?_, hℓ, hf, ?_, ?_, ?_,
    List.length_map _, ?_⟩
  · rfl
  · obtain rfl : j = 0 := by omega
    exact hnew.1
  · obtain rfl : j = 0 := by omega
    exact hnew.2
  · dsimp only [CombExt.letterRec]
    simp [CChain.nAt]
  · refine Prod.ext ?_ ?_
    · rw [hcls1]
      exact semTabC_nodeList_congr _ _ _ _ _ _ _ fun c a' k' g =>
        blocksOf_derivedC (W) a (fun j => (Dn j).1) xs d 0 [] rfl _ h𝔇 (fun i => (hf.1 i).2) _ List.getD_cons_zero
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
    exact flagTab_eqC (W) a (fun j => (Dn j).1) xs d 0 [] rfl _ h𝔇 (fun i => (hf.1 i).2) _ _
      (by
        congr 1
        exact (List.map_ofFn (f := St.Xs (a 0))
          (g := fun X => (W).stateMat [a 0] (Dn 1) * X * (W).stateMat [a 0] (Dn 1))).symm) hops _ _ rfl _ _ _ c hc

/-- **The fold along the comb computes the chain of elements** (Section 15): at every prefix of the
letter function, the value of the comb is the invariant `ElemInv`. -/
theorem elemInv_combTreeK (hcp : Fam.ClassParity) {St : V.ElemStatic Fam i₀ C d} {a : ℕ → Fin V.pieces} {cl : ℕ → C}
    {Dn : ∀ k, (W).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → (W).St laws [b]}
    (Λ : ElemLaws St a cl Dn xs) (hd : 0 < d) :
    ∀ k, ElemInv St a cl Dn xs (k + 1)
      ((combTreeK St a cl (k + 1)).eval R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces))
  | 0 => elemInv_base Λ hd
  | k + 1 => (elemInv_step (hcp := hcp) Λ hd k _ (elemInv_combTreeK (hcp := hcp) Λ hd k)).1

end VerificationData

end SymPlGH.Evaluation.Odd.Record
