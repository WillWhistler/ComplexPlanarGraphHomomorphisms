module

public import SymPlGH.Evaluation.Odd.Record.ElemHist
public import SymPlGH.Evaluation.Odd.Record.OpenEndAt
public import SymPlGH.Evaluation.Odd.Record.CombElemAt

/-!
# The records along a comb as relations between open-end elements, at a member

See Section 15.

At a member `C` of the phase calculation over an abstract action, with the action of the elements through an opened
action `Wa`: the chain of the prefixes (`PhaseComp.elemT`, `PhaseComp.elemOne`) is a chain of `CChain` on the open-end
elements of the prefixes, `elemT` the projected tensor `Y ↦ D (Y ⊗ x) D` with the products of the member; its corner
elements (`PhaseComp.CornerEl`) are closed under linear combinations; when a level of the record consists of the flags
and coordinates of the operators of a join on a corner family, and the action is faithful on corner elements, the record
satisfies the relations of that level (`PhaseWire.levelOK_new`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerShared R laws} {A : PhaseAction V}

namespace PhaseComp

variable (C : PhaseComp A) (a : ℕ → Fin V.pieces) (Dc : ∀ k, A.St (pfx a k)) (xs : (b : Fin V.pieces) → ℕ → A.St [b])

/-- **The chain of the prefixes**: the projected tensor with the member `g` of the letter `a k`. -/
def elemT (k : ℕ) (g : ℕ) : A.St (pfx a k) →ₗ[L.K] A.St (pfx a (k + 1)) :=
  C.projTen (K := pfx a k) (b := a k) (Dc (k + 1)) (xs (a k) g)

/-- The corner identities of the prefixes. -/
def elemOne (k : ℕ) : A.St (pfx a k) := Dc k

/-- **The corner elements of a prefix**: open-end elements fixed by the projection with `D` at the member. -/
def CornerEl (K : List (Fin V.pieces)) (D y : A.St K) : Prop :=
  A.IsOE K y ∧ C.sMul K (C.sMul K D y) D = y

variable {C}

/-- Corner elements at a member are closed under addition. -/
theorem cornerEl_add {K : List (Fin V.pieces)} {D x y : A.St K} (hx : C.CornerEl K D x) (hy : C.CornerEl K D y) :
    C.CornerEl K D (x + y) :=
  ⟨PhaseAction.isOE_add hx.1 hy.1, by rw [sMul_add_right, sMul_add_left, hx.2, hy.2]⟩

/-- Corner elements at a member are closed under scalar multiplication. -/
theorem cornerEl_smul {K : List (Fin V.pieces)} {D x : A.St K} (c : L.K) (hx : C.CornerEl K D x) :
    C.CornerEl K D (c • x) :=
  ⟨PhaseAction.isOE_smul c hx.1, by rw [sMul_smul_right, sMul_smul_left, hx.2]⟩

/-- Zero is a corner element at a member. -/
theorem cornerEl_zero (K : List (Fin V.pieces)) (D : A.St K) : C.CornerEl K D 0 := by
  refine ⟨PhaseAction.isOE_zero K, ?_⟩
  have h0 : ∀ z : A.St K, C.sMul K z 0 = 0 := fun z => by
    have := sMul_smul_right (C := C) K (0 : L.K) z 0
    simpa using this
  have h1 : ∀ z : A.St K, C.sMul K 0 z = 0 := fun z => by
    have := sMul_smul_left (C := C) K (0 : L.K) 0 z
    simpa using this
  rw [h0, h1]

/-- Corner elements at a member are closed under finite sums. -/
theorem cornerEl_sum {K : List (Fin V.pieces)} {D : A.St K} {ι : Type} (s : Finset ι) (z : ι → A.St K)
    (c : ι → L.K) (hz : ∀ i ∈ s, C.CornerEl K D (z i)) : C.CornerEl K D (∑ i ∈ s, c i • z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cornerEl_zero (C := C) K D
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact cornerEl_add (cornerEl_smul (c i) (hz i (Finset.mem_insert_self i s)))
      (ih fun j hj => hz j (Finset.mem_insert_of_mem hj))

/-- Corner elements at a member are closed under subtraction. -/
theorem cornerEl_sub {K : List (Fin V.pieces)} {D x y : A.St K} (hx : C.CornerEl K D x) (hy : C.CornerEl K D y) :
    C.CornerEl K D (x - y) := by
  rw [sub_eq_add_neg, ← neg_one_smul L.K y]
  exact cornerEl_add hx (cornerEl_smul (-1) hy)

end PhaseComp

namespace PhaseWire

variable (Wa : PhaseWire A) {C : PhaseComp A} (a : ℕ → Fin V.pieces) (Dc : ∀ k, A.St (pfx a k))
  (xs : (b : Fin V.pieces) → ℕ → A.St [b])

/-- **The relations of a new level of the record** (Section 15): when the new entry consists of the
flags and coordinates of operators `ops` on a corner family `f` of the corner projection of the prefix of length
`k + 1` (`opSel`, `opCoordL`), with the identity first and the candidate `(e, g)` acting as the projected tensor of the
flagged member `e` of level `k` with the member `g` of the letter, and the action is faithful on corner elements, then
the record with the new entry satisfies the relations of level `k` and its flags index the candidates. -/
theorem levelOK_new (d k : ℕ) (hd : 0 < d) (hist : List (CChain.Entry L.K)) (hlen : hist.length = k) {m : ℕ}
    (f : Fin m → Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) (R.Reg × Unit) L.K)
    (hf : IsCornerFamily laws (Wa.sAct (pfx a (k + 1)) (Dc (k + 1))) f)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) L.K))
    (hops : ops.length = 1 + CChain.nAt hist k * d) (h0 : ops.getD 0 0 = 1)
    (hcand : ∀ e < CChain.nAt hist k, ∀ g < d, ops.getD (CChain.candIdx d e g) 0 =
      Wa.sAct (pfx a (k + 1)) (C.elemT a Dc xs k g (CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) hist k e)))
    (hone : C.CornerEl (pfx a (k + 1)) (Dc (k + 1)) (Dc (k + 1)))
    (hT : ∀ e < CChain.nAt hist k, ∀ g < d, C.CornerEl (pfx a (k + 1)) (Dc (k + 1))
      (C.elemT a Dc xs k g (CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) hist k e)))
    (hfaith : ∀ y, C.CornerEl (pfx a (k + 1)) (Dc (k + 1)) y →
      (∀ X, R.RightLinVec laws X → Wa.sAct (pfx a (k + 1)) (Dc (k + 1)) * X = X →
        Wa.sAct (pfx a (k + 1)) y * X = 0) → y = 0) :
    CChain.LevelOK d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc)
        (hist ++ [((CombExt.opSel f ops).map Fin.val, CombExt.opCoordL f ops)]) k ∧
      CChain.FlagsOK d (hist ++ [((CombExt.opSel f ops).map Fin.val, CombExt.opCoordL f ops)]) k := by
  classical
  obtain ⟨new, hnew⟩ : ∃ e : CChain.Entry L.K, e = ((CombExt.opSel f ops).map Fin.val, CombExt.opCoordL f ops) :=
    ⟨_, rfl⟩
  rw [← hnew]
  have hget : (hist ++ [new]).getD k ([], []) = new := by
    rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
    rfl
  have hsig : CChain.sigAt (hist ++ [new]) k = (CombExt.opSel f ops).map Fin.val := by
    rw [CChain.sigAt, hget, hnew]
  have hgam : CChain.gamAt (hist ++ [new]) k = CombExt.opCoordL f ops := by
    rw [CChain.gamAt, hget, hnew]
  have hn1 : CChain.nAt (hist ++ [new]) (k + 1) = (CombExt.opSel f ops).length := by
    rw [CChain.nAt, hget, hnew, List.length_map]
  have hn0 : CChain.nAt (hist ++ [new]) k = CChain.nAt hist k := CChain.nAt_append hist [new] k (by omega)
  have hzk : ∀ e, CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) (hist ++ [new]) k e =
      CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) hist k e :=
    CChain.zN_append d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) hist [new] k (by omega)
  -- the flags index the identity and the candidates
  have hflag : ∀ c (hc : c < (CombExt.opSel f ops).length), ((CombExt.opSel f ops).get ⟨c, hc⟩).val < ops.length :=
    fun c hc => ((CombExt.opSel f ops).get ⟨c, hc⟩).isLt
  have hsigc : ∀ c (hc : c < (CombExt.opSel f ops).length),
      ((CombExt.opSel f ops).map Fin.val).getD c 0 = ((CombExt.opSel f ops).get ⟨c, hc⟩).val := by
    intro c hc
    rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]
    rfl
  refine ⟨?_, ?_⟩
  swap
  · intro c hc
    rw [hn1] at hc
    rw [hsig, hsigc c hc, hn0]
    have := hflag c hc
    omega
  -- the flagged elements of the new level and their actions on the corner range
  have hz : ∀ c (hc : c < (CombExt.opSel f ops).length),
      C.CornerEl (pfx a (k + 1)) (Dc (k + 1))
        (CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) (hist ++ [new]) (k + 1) c) ∧
      ∀ (X : Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) (R.Reg × Unit) L.K),
        Wa.sAct (pfx a (k + 1)) (Dc (k + 1)) * X = X →
        Wa.sAct (pfx a (k + 1)) (CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) (hist ++ [new]) (k + 1) c) *
            X = ops.get ⟨((CombExt.opSel f ops).get ⟨c, hc⟩).val, hflag c hc⟩ * X := by
    intro c hc
    have hc' : c < CChain.nAt (hist ++ [new]) (k + 1) := by rw [hn1]; exact hc
    have hzc : CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) (hist ++ [new]) (k + 1) c =
        if ((CombExt.opSel f ops).get ⟨c, hc⟩).val = 0 then Dc (k + 1)
        else C.elemT a Dc xs k ((((CombExt.opSel f ops).get ⟨c, hc⟩).val - 1) % d)
          (CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) hist k
            ((((CombExt.opSel f ops).get ⟨c, hc⟩).val - 1) / d)) := by
      rw [CChain.zN]
      simp only [hc', ↓reduceIte]
      rw [hsig, hsigc c hc, hzk]
      rfl
    have hlt := hflag c hc
    by_cases h0' : ((CombExt.opSel f ops).get ⟨c, hc⟩).val = 0
    · rw [hzc]
      simp only [h0', ↓reduceIte]
      refine ⟨hone, fun X hX => ?_⟩
      have hg0 : ∀ h : 0 < ops.length, ops.get ⟨0, h⟩ = 1 := fun h => by
        rw [← h0, List.get_eq_getElem, List.getD_eq_getElem _ _ h]
      rw [hg0, Matrix.one_mul, hX]
    · set o := ((CombExt.opSel f ops).get ⟨c, hc⟩).val with ho
      have he : (o - 1) / d < CChain.nAt hist k := by
        rw [Nat.div_lt_iff_lt_mul hd]
        omega
      have hg : (o - 1) % d < d := Nat.mod_lt _ hd
      have hoc : o = CChain.candIdx d ((o - 1) / d) ((o - 1) % d) := by
        unfold CChain.candIdx
        have := Nat.div_add_mod (o - 1) d
        rw [Nat.mul_comm] at this
        omega
      rw [hzc]
      simp only [h0', ↓reduceIte]
      refine ⟨hT _ he _ hg, fun X _ => ?_⟩
      have hgc : ops.get ⟨o, hlt⟩ = ops.getD (CChain.candIdx d ((o - 1) / d) ((o - 1) % d)) 0 := by
        rw [← hoc, List.get_eq_getElem, List.getD_eq_getElem _ _ hlt]
      rw [hgc, hcand _ he _ hg]
  -- the corner range lies in the span of the flagged members
  have hspan : ∀ X, R.RightLinVec laws X → Wa.sAct (pfx a (k + 1)) (Dc (k + 1)) * X = X →
      X ∈ Submodule.span L.K (Set.range (VerificationData.selFam f)) := by
    intro X hX hfix
    rw [VerificationData.span_selFam (laws := laws)]
    have := hf.2 X hX
    exact hfix ▸ this
  -- the coordinates
  have hcoord : ∀ (o : Fin ops.length) (c : ℕ) (hc : c < (CombExt.opSel f ops).length),
      ((CombExt.opCoordL f ops).getD o.val []).getD c 0 =
        ((gramMat R (VerificationData.selFam fun o => opStack R (VerificationData.selFam f) (ops.get o)))⁻¹ *ᵥ
          fun k' => trForm R (VerificationData.selFam (fun o => opStack R (VerificationData.selFam f) (ops.get o)) k')
            (opStack R (VerificationData.selFam f) (ops.get o))) ⟨c, hc⟩ := by
    intro o c hc
    have hrow : (CombExt.opCoordL f ops).getD o.val [] = List.ofFn
        ((gramMat R (VerificationData.selFam fun o => opStack R (VerificationData.selFam f) (ops.get o)))⁻¹ *ᵥ
          fun k' => trForm R (VerificationData.selFam (fun o => opStack R (VerificationData.selFam f) (ops.get o)) k')
            (opStack R (VerificationData.selFam f) (ops.get o))) := by
      rw [List.getD_eq_getElem _ _ (by simp [CombExt.opCoordL])]
      simp [CombExt.opCoordL]
    rw [hrow, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hc), List.getElem_ofFn]
  -- one relation of the level from the flagged identity of `mul_eq_sum_flagged`
  have hrel : ∀ (o : Fin ops.length) (y : A.St (pfx a (k + 1))), C.CornerEl (pfx a (k + 1)) (Dc (k + 1)) y →
      (∀ (X : Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map V.base)) (R.Reg × Unit) L.K),
        Wa.sAct (pfx a (k + 1)) (Dc (k + 1)) * X = X →
        Wa.sAct (pfx a (k + 1)) y * X = ops.get o * X) →
      y = ∑ c ∈ Finset.range (CombExt.opSel f ops).length, ((CombExt.opCoordL f ops).getD o.val []).getD c 0 •
        CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) (hist ++ [new]) (k + 1) c := by
    intro o y hy hact
    have hsumc : C.CornerEl (pfx a (k + 1)) (Dc (k + 1)) (∑ c ∈ Finset.range (CombExt.opSel f ops).length,
        ((CombExt.opCoordL f ops).getD o.val []).getD c 0 •
          CChain.zN d (C.elemT a Dc xs) (PhaseComp.elemOne a Dc) (hist ++ [new]) (k + 1) c) :=
      PhaseComp.cornerEl_sum _ _ _ fun c hc => (hz c (Finset.mem_range.mp hc)).1
    refine sub_eq_zero.mp (hfaith _ (PhaseComp.cornerEl_sub hy hsumc) fun X hX hfix => ?_)
    have hfl := mul_eq_sum_flagged laws (VerificationData.selFam f) (fun o => ops.get o) o X (hspan X hX hfix)
    rw [← sActL_apply, map_sub, map_sum, Matrix.sub_mul, Matrix.sum_mul, sActL_apply, hact X hfix, hfl,
      Finset.sum_range, sub_eq_zero]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, sActL_apply, Matrix.smul_mul, (hz c c.isLt).2 X hfix, hcoord o c c.isLt]
  constructor
  · rw [hn1, hgam]
    have h0lt : 0 < ops.length := by omega
    have h := hrel ⟨0, h0lt⟩ (Dc (k + 1)) hone fun X hX => by
      have hg0 : ops.get ⟨0, h0lt⟩ = 1 := by
        rw [← h0, List.get_eq_getElem, List.getD_eq_getElem _ _ h0lt]
      rw [hg0, Matrix.one_mul, hX]
    exact h
  · intro e he g hg
    rw [hn0] at he
    rw [hn1, hgam, hzk]
    have hlt : CChain.candIdx d e g < ops.length := by
      rw [hops]
      unfold CChain.candIdx
      have : e * d + g < CChain.nAt hist k * d := by
        calc e * d + g < e * d + d := by omega
          _ = (e + 1) * d := by ring
          _ ≤ CChain.nAt hist k * d := Nat.mul_le_mul_right _ he
      omega
    exact hrel ⟨CChain.candIdx d e g, hlt⟩ _ (hT e he g hg) fun X _ => by
      rw [List.get_eq_getElem, ← List.getD_eq_getElem _ 0 hlt, hcand e he g hg]

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
