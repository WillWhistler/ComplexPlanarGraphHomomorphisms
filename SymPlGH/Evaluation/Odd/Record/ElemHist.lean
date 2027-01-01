module

public import SymPlGH.Evaluation.Odd.Record.CombElem
public import SymPlGH.Evaluation.Odd.Record.OpFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# The records along a comb as relations between elements

See Section 15.

Entries added at the end of a record do not change its earlier levels: the flagged members (`zN_append`) and the
relations of the levels (`levelOK_append`, `flagsOK_append`) persist. On a family fixed by a self-adjoint projection
`𝔇` the operators `X` and `𝔇 X` have the same tables (`blocksOf_proj_mul`), so the derived keys of a node may use `𝔇`
for its flagged identity. The chain of the prefixes (`elemT`, `elemOne`) is a chain of `CChain` on the elements of the
prefixes; its corner elements (`CornerEl`) are closed under linear combinations; when a level of the record consists of
the flags and coordinates of the operators of a join on a corner family, and the action is faithful on corner
elements, the record satisfies the relations of that level (`levelOK_new`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

namespace CChain

section Append

variable {K : Type} [CommRing K]

omit [CommRing K] in
/-- The counts of an extended history agree on the old part. -/
theorem nAt_append (hist es : List (Entry K)) : ∀ k ≤ hist.length, nAt (hist ++ es) k = nAt hist k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [nAt]
    rw [List.getD_append _ _ _ _ (by omega)]

omit [CommRing K] in
/-- The signatures of an extended history agree on the old part. -/
theorem sigAt_append (hist es : List (Entry K)) {k : ℕ} (hk : k < hist.length) :
    sigAt (hist ++ es) k = sigAt hist k := by
  simp only [sigAt]
  rw [List.getD_append _ _ _ _ hk]

omit [CommRing K] in
/-- The coefficients of an extended history agree on the old part. -/
theorem gamAt_append (hist es : List (Entry K)) {k : ℕ} (hk : k < hist.length) :
    gamAt (hist ++ es) k = gamAt hist k := by
  simp only [gamAt]
  rw [List.getD_append _ _ _ _ hk]

end Append

section AppendSem

variable {K : Type} [Field K] {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, Module K (M k)]
variable (d : ℕ) (T : ∀ k, ℕ → M k →ₗ[K] M (k + 1)) (one : ∀ k, M k)

/-- The coordinates of an extended history agree on the old part. -/
theorem zN_append (hist es : List (Entry K)) :
    ∀ k ≤ hist.length, ∀ c, zN d T one (hist ++ es) k c = zN d T one hist k c
  | 0, _, c => rfl
  | k + 1, hk, c => by
    simp only [zN]
    rw [nAt_append hist es (k + 1) hk, sigAt_append hist es (by omega : k < hist.length),
      zN_append hist es k (by omega)]

/-- **The relations of a level persist** when entries are appended to the record. -/
theorem levelOK_append (hist es : List (Entry K)) {k : ℕ} (hk : k < hist.length) (h : LevelOK d T one hist k) :
    LevelOK d T one (hist ++ es) k := by
  unfold LevelOK
  rw [nAt_append hist es (k + 1) hk, nAt_append hist es k (by omega), gamAt_append hist es hk]
  have hz1 : ∀ c, zN d T one (hist ++ es) (k + 1) c = zN d T one hist (k + 1) c := zN_append d T one hist es (k + 1) hk
  have hz0 : ∀ c, zN d T one (hist ++ es) k c = zN d T one hist k c := zN_append d T one hist es k (by omega)
  simp only [hz1, hz0]
  exact h

omit [Field K] in
/-- The flag condition at a position of the history persists when entries are appended. -/
theorem flagsOK_append (hist es : List (Entry K)) {k : ℕ} (hk : k < hist.length) (h : FlagsOK d hist k) :
    FlagsOK d (hist ++ es) k := by
  unfold FlagsOK
  rw [nAt_append hist es (k + 1) hk, nAt_append hist es k (by omega), sigAt_append hist es hk]
  exact h

end AppendSem

end CChain

/-! ## Tables after the identity and after a self-adjoint projection -/

section Proj

variable {L : ExactFieldPresentation} {R : RecordDatum L} {w : List (Fin R.letters)}

/-- **On a family fixed by a self-adjoint projection `𝔇`**, the tables after `𝔇 X` are those after `X`. -/
theorem blocksOf_proj_mul {k : ℕ} (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (𝔇 X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) (h𝔇 : R.adj 𝔇 = 𝔇)
    (hf : ∀ i, 𝔇 * f i = f i) : blocksOf R f (𝔇 * X) = blocksOf R f X := by
  funext i j t t'
  have hi : R.adj (f i) * 𝔇 = R.adj (f i) := by
    conv_lhs => rw [← h𝔇]
    rw [← R.adj_mul, hf i]
  simp only [blocksOf]
  rw [show R.adj (f i) * (𝔇 * X) * f j = (R.adj (f i) * 𝔇) * X * f j by simp only [Matrix.mul_assoc], hi]

end Proj

/-! ## The chain of the elements of the prefixes -/

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : VerificationData R laws)

/-- **The action of the elements of a word** as a linear map. -/
def sActL (K : List (Fin W.pieces)) :
    W.St laws K →ₗ[L.K] Matrix (R.Reg × WordIdx R.letterDim (K.map W.base)) (R.Reg × WordIdx R.letterDim (K.map W.base)) L.K
    where
  toFun y := W.sAct K y
  map_add' y y' := by
    have h : RecordDatum.act laws W.pass K (y + y') =
        RecordDatum.act laws W.pass K y + RecordDatum.act laws W.pass K y' := by
      unfold RecordDatum.act
      rw [ocomp_add_right, otensor_add_left, ocast_add, ocomp_add_right, ocast_add]
    ext p q
    simp only [sAct, h, atUnit, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    have h : RecordDatum.act laws W.pass K (c • y) = c • RecordDatum.act laws W.pass K y := by
      unfold RecordDatum.act
      rw [ocomp_smul_right, otensor_smul_left, ocast_smul, ocomp_smul_right, ocast_smul]
    ext p q
    simp only [sAct, h, atUnit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring

/-- The left state action is the state action. -/
theorem sActL_apply (K : List (Fin W.pieces)) (y : W.St laws K) : W.sActL K y = W.sAct K y := rfl

variable (a : ℕ → Fin W.pieces) (Dc : ∀ k, W.St laws (pfx a k)) (xs : (b : Fin W.pieces) → ℕ → W.St laws [b])

/-- **The chain of the prefixes**: the projected tensor with the member `g` of the letter `a k`. -/
def elemT (k : ℕ) (g : ℕ) : W.St laws (pfx a k) →ₗ[L.K] W.St laws (pfx a (k + 1)) :=
  W.projTen (K := pfx a k) (b := a k) (Dc (k + 1)) (xs (a k) g)

/-- The corner identities of the prefixes. -/
def elemOne (k : ℕ) : W.St laws (pfx a k) := Dc k

/-- **The corner elements of a prefix**: open-end elements fixed by the projection with `D`. -/
def CornerEl (K : List (Fin W.pieces)) (D y : W.St laws K) : Prop :=
  W.IsOE K y ∧ W.sMul K (W.sMul K D y) D = y

/-! ## Closure of the corner elements -/

omit W in
/-- The value at the unit is additive. -/
theorem atUnit_add' {V' Y : Type} [Fintype Y] [DecidableEq Y] [Fintype V'] [DecidableEq V']
    (X X' : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y) L.K) :
    atUnit (R.regAlgebra laws) (X + X') = atUnit (R.regAlgebra laws) X + atUnit (R.regAlgebra laws) X' := by
  ext p q
  simp [atUnit, mul_add, Finset.sum_add_distrib]

omit W in
/-- The value at the unit is homogeneous. -/
theorem atUnit_smul' {V' Y : Type} [Fintype Y] [DecidableEq Y] [Fintype V'] [DecidableEq V'] (c : L.K)
    (X : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y) L.K) :
    atUnit (R.regAlgebra laws) (c • X) = c • atUnit (R.regAlgebra laws) X := by
  ext p q
  simp [atUnit, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- Open-end elements are closed under addition. -/
theorem isOE_add {K : List (Fin W.pieces)} {x y : W.St laws K} (hx : W.IsOE K x) (hy : W.IsOE K y) :
    W.IsOE K (x + y) := by
  refine ⟨fun z => ?_, fun z => ?_, ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_add, hx.1 z, hy.1 z]
  · rw [atUnit_add', Matrix.mul_add, Matrix.add_mul, hx.2.1 z, hy.2.1 z]
  · rw [ocomp_add_right, hx.2.2, hy.2.2]

/-- Open-end elements are closed under scalar multiplication. -/
theorem isOE_smul {K : List (Fin W.pieces)} (c : L.K) {x : W.St laws K} (hx : W.IsOE K x) : W.IsOE K (c • x) := by
  refine ⟨fun z => ?_, fun z => ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, hx.1 z]
  · rw [atUnit_smul', Matrix.mul_smul, Matrix.smul_mul, hx.2.1 z]
  · rw [ocomp_smul_right, hx.2.2]

/-- Zero is an open-end element. -/
theorem isOE_zero (K : List (Fin W.pieces)) : W.IsOE K 0 := by
  refine ⟨fun z => by simp, fun z => ?_, ?_⟩
  · have h : atUnit (R.regAlgebra laws) (0 : W.St laws K) = 0 := by ext p q; simp [atUnit]
    rw [h, Matrix.mul_zero, Matrix.zero_mul]
  · have h := ocomp_smul_right (laws := laws) (0 : L.K) (projWord laws W.proj K) (0 : W.St laws K)
    simpa using h

/-- Corner elements are closed under addition. -/
theorem cornerEl_add {K : List (Fin W.pieces)} {D x y : W.St laws K} (hx : W.CornerEl K D x) (hy : W.CornerEl K D y) :
    W.CornerEl K D (x + y) :=
  ⟨W.isOE_add hx.1 hy.1, by rw [sMul_add_right, sMul_add_left, hx.2, hy.2]⟩

/-- Corner elements are closed under scalar multiplication. -/
theorem cornerEl_smul {K : List (Fin W.pieces)} {D x : W.St laws K} (c : L.K) (hx : W.CornerEl K D x) :
    W.CornerEl K D (c • x) :=
  ⟨W.isOE_smul c hx.1, by rw [sMul_smul_right, sMul_smul_left, hx.2]⟩

/-- Zero is a corner element. -/
theorem cornerEl_zero (K : List (Fin W.pieces)) (D : W.St laws K) : W.CornerEl K D 0 := by
  refine ⟨W.isOE_zero K, ?_⟩
  have h0 : ∀ z : W.St laws K, W.sMul K z 0 = 0 := fun z => by
    have := W.sMul_smul_right K (0 : L.K) z 0
    simpa using this
  have h1 : ∀ z : W.St laws K, W.sMul K 0 z = 0 := fun z => by
    have := W.sMul_smul_left K (0 : L.K) 0 z
    simpa using this
  rw [h0, h1]

/-- Corner elements are closed under finite sums. -/
theorem cornerEl_sum {K : List (Fin W.pieces)} {D : W.St laws K} {ι : Type} (s : Finset ι) (z : ι → W.St laws K)
    (c : ι → L.K) (hz : ∀ i ∈ s, W.CornerEl K D (z i)) : W.CornerEl K D (∑ i ∈ s, c i • z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using W.cornerEl_zero K D
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact W.cornerEl_add (W.cornerEl_smul (c i) (hz i (Finset.mem_insert_self i s)))
      (ih fun j hj => hz j (Finset.mem_insert_of_mem hj))

/-- Corner elements are closed under subtraction. -/
theorem cornerEl_sub {K : List (Fin W.pieces)} {D x y : W.St laws K} (hx : W.CornerEl K D x) (hy : W.CornerEl K D y) :
    W.CornerEl K D (x - y) := by
  rw [sub_eq_add_neg, ← neg_one_smul L.K y]
  exact W.cornerEl_add hx (W.cornerEl_smul (-1) hy)

/-! ## The relations of a new level -/

/-- **The relations of a new level of the record** (Section 15): when the new entry consists of the
flags and coordinates of operators `ops` on a corner family `f` of the corner projection of the prefix of length
`k + 1` (`opSel`, `opCoordL`), with the identity first and the candidate `(e, g)` acting as the projected tensor of the
flagged member `e` of level `k` with the member `g` of the letter, and the action is faithful on corner elements, then
the record with the new entry satisfies the relations of level `k` and its flags index the candidates. -/
theorem levelOK_new (d k : ℕ) (hd : 0 < d) (hist : List (CChain.Entry L.K)) (hlen : hist.length = k) {m : ℕ}
    (f : Fin m → Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)) (R.Reg × Unit) L.K)
    (hf : IsCornerFamily laws (W.sAct (pfx a (k + 1)) (Dc (k + 1))) f)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)) L.K))
    (hops : ops.length = 1 + CChain.nAt hist k * d) (h0 : ops.getD 0 0 = 1)
    (hcand : ∀ e < CChain.nAt hist k, ∀ g < d, ops.getD (CChain.candIdx d e g) 0 =
      W.sAct (pfx a (k + 1)) (W.elemT a Dc xs k g (CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) hist k e)))
    (hone : W.CornerEl (pfx a (k + 1)) (Dc (k + 1)) (Dc (k + 1)))
    (hT : ∀ e < CChain.nAt hist k, ∀ g < d, W.CornerEl (pfx a (k + 1)) (Dc (k + 1))
      (W.elemT a Dc xs k g (CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) hist k e)))
    (hfaith : ∀ y, W.CornerEl (pfx a (k + 1)) (Dc (k + 1)) y →
      (∀ X, R.RightLinVec laws X → W.sAct (pfx a (k + 1)) (Dc (k + 1)) * X = X →
        W.sAct (pfx a (k + 1)) y * X = 0) → y = 0) :
    CChain.LevelOK d (W.elemT a Dc xs) (W.elemOne a Dc)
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
  have hzk : ∀ e, CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) (hist ++ [new]) k e =
      CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) hist k e :=
    CChain.zN_append d (W.elemT a Dc xs) (W.elemOne a Dc) hist [new] k (by omega)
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
      W.CornerEl (pfx a (k + 1)) (Dc (k + 1))
        (CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) (hist ++ [new]) (k + 1) c) ∧
      ∀ (X : Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)) (R.Reg × Unit) L.K),
        W.sAct (pfx a (k + 1)) (Dc (k + 1)) * X = X →
        W.sAct (pfx a (k + 1)) (CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) (hist ++ [new]) (k + 1) c) * X =
          ops.get ⟨((CombExt.opSel f ops).get ⟨c, hc⟩).val, hflag c hc⟩ * X := by
    intro c hc
    have hc' : c < CChain.nAt (hist ++ [new]) (k + 1) := by rw [hn1]; exact hc
    have hzc : CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) (hist ++ [new]) (k + 1) c =
        if ((CombExt.opSel f ops).get ⟨c, hc⟩).val = 0 then Dc (k + 1)
        else W.elemT a Dc xs k ((((CombExt.opSel f ops).get ⟨c, hc⟩).val - 1) % d)
          (CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) hist k ((((CombExt.opSel f ops).get ⟨c, hc⟩).val - 1) / d)) := by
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
  have hspan : ∀ X, R.RightLinVec laws X → W.sAct (pfx a (k + 1)) (Dc (k + 1)) * X = X →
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
  have hrel : ∀ (o : Fin ops.length) (y : W.St laws (pfx a (k + 1))), W.CornerEl (pfx a (k + 1)) (Dc (k + 1)) y →
      (∀ (X : Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1)).map W.base)) (R.Reg × Unit) L.K),
        W.sAct (pfx a (k + 1)) (Dc (k + 1)) * X = X →
        W.sAct (pfx a (k + 1)) y * X = ops.get o * X) →
      y = ∑ c ∈ Finset.range (CombExt.opSel f ops).length, ((CombExt.opCoordL f ops).getD o.val []).getD c 0 •
        CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) (hist ++ [new]) (k + 1) c := by
    intro o y hy hact
    have hsumc : W.CornerEl (pfx a (k + 1)) (Dc (k + 1)) (∑ c ∈ Finset.range (CombExt.opSel f ops).length,
        ((CombExt.opCoordL f ops).getD o.val []).getD c 0 •
          CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) (hist ++ [new]) (k + 1) c) :=
      W.cornerEl_sum _ _ _ fun c hc => (hz c (Finset.mem_range.mp hc)).1
    refine sub_eq_zero.mp (hfaith _ (W.cornerEl_sub hy hsumc) fun X hX hfix => ?_)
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

end VerificationData

end SymPlGH.Evaluation.Odd.Record
