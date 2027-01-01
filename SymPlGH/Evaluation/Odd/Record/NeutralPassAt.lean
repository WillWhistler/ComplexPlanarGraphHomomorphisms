module

public import SymPlGH.Evaluation.Odd.Record.NeutralWireRAt
public import SymPlGH.Evaluation.Odd.Record.OpenEndSplit
public import SymPlGH.Evaluation.Odd.Record.Wire.WireWindow

/-!
# The passage of the letter elements across the neutral words at a member

Lemma 15.24 (a moving list of one letter splits the receiver and passes the letter across its children in
sequence; the passage coefficients `p(g_k ⊗_R v) = ∑_l Π_{lk}(v) ⊗_R g'_l`, the frame `g'_l` the projected
unit-coordinate columns; the return to columns).

At a member `C` of the phase calculation over an abstract action:

* `PhaseComp.nwFrameCount`, `PhaseComp.nwFrameEnum`, `PhaseComp.frameIdx`: the outgoing coordinates of a letter on its
  neutral word, enumerated by the members of a letter family (injective, and onto when the family is large enough);
* `PhaseComp.nPass C ν a x`: **the passage of a letter element** `x` of `a` across the neutral values of `ν`,
  `σ_{[a],ν} ∘ (x ⊗ id_ν) : H_ν → H_ν H_[a]`; `PhaseComp.passRows`: its rows at an outgoing coordinate, the passage
  coefficients; `PhaseComp.nPi`, `PhaseComp.nXs`: the passage coefficients and the left multiplications of a letter
  family whose members below the frame count are the frames;
* `PhaseComp.nAct_sTen_chainOn`: **the split** of the left multiplication by `y ⊗ x` on a chain composite `X₁ ⋆ X₂`
  over a word `P b` of read pieces: `∑_t (y · N(Π_t X₁)) ⋆ (g'_t · X₂)`, `Π_t` the passage coefficients of `x` across
  `P` and `g'_t` the frames of `b`; `PhaseComp.nAct_sTen_chainOn_fin`: the same summed over a letter family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## The frames of a letter enumerated -/

variable (A) in
/-- The number of outgoing coordinates of a letter on its neutral word. -/
def nwFrameCount (b : Fin V.pieces) : ℕ := Fintype.card (WordIdx R.letterDim (A.nw [b]))

variable (A) in
/-- **The outgoing coordinates of a letter enumerated.** -/
def nwFrameEnum (b : Fin V.pieces) : Fin (nwFrameCount A b) ≃ WordIdx R.letterDim (A.nw [b]) :=
  (Fintype.equivFin _).symm

variable (A) in
/-- **The frame index of a member of a letter family**: the `k`-th outgoing coordinate below the frame count, none
above. -/
def frameIdx (d : ℕ) (b : Fin V.pieces) (k : Fin d) : Option (WordIdx R.letterDim (A.nw [b])) :=
  if h : k.val < nwFrameCount A b then some (nwFrameEnum A b ⟨k.val, h⟩) else none

/-- When the frame index of `k` is `t`, `k` is below the frame count and the frame enumeration at
`k` is `t`. -/
theorem frameIdx_eq_some {d : ℕ} {b : Fin V.pieces} {k : Fin d} {t : WordIdx R.letterDim (A.nw [b])}
    (h : frameIdx A d b k = some t) : ∃ hk : k.val < nwFrameCount A b, nwFrameEnum A b ⟨k.val, hk⟩ = t := by
  by_cases hk : k.val < nwFrameCount A b
  · simp only [frameIdx, hk, ↓reduceDIte, Option.some.injEq] at h
    exact ⟨hk, h⟩
  · simp only [frameIdx, hk, ↓reduceDIte, reduceCtorEq] at h

/-- **The frame index is injective on its values.** -/
theorem frameIdx_inj {d : ℕ} {b : Fin V.pieces} {k k' : Fin d} {t : WordIdx R.letterDim (A.nw [b])}
    (h : frameIdx A d b k = some t) (h' : frameIdx A d b k' = some t) : k = k' := by
  obtain ⟨hk, e⟩ := frameIdx_eq_some h
  obtain ⟨hk', e'⟩ := frameIdx_eq_some h'
  have := (nwFrameEnum A b).injective (e.trans e'.symm)
  exact Fin.ext (Fin.mk.inj this)

/-- **The frame index is onto when the letter family is at least as large as the frame count.** -/
theorem frameIdx_onto {d : ℕ} {b : Fin V.pieces} (hd : nwFrameCount A b ≤ d) (t : WordIdx R.letterDim (A.nw [b])) :
    ∃ k : Fin d, frameIdx A d b k = some t := by
  refine ⟨⟨((nwFrameEnum A b).symm t).val, lt_of_lt_of_le ((nwFrameEnum A b).symm t).isLt hd⟩, ?_⟩
  have hk : ((nwFrameEnum A b).symm t).val < nwFrameCount A b := ((nwFrameEnum A b).symm t).isLt
  simp only [frameIdx, hk, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]

/-- **A sum over a letter family is the sum over the frames**, when the terms beyond the frames vanish and those below
are the terms of the frames. -/
theorem sum_fin_eq_sum_frameIdx {M : Type} [AddCommMonoid M] {d : ℕ} (b : Fin V.pieces)
    (hd : nwFrameCount A b ≤ d) (G : Fin d → M) (F : WordIdx R.letterDim (A.nw [b]) → M)
    (hG : ∀ k t, frameIdx A d b k = some t → G k = F t) (hz : ∀ k, frameIdx A d b k = none → G k = 0) :
    ∑ k, G k = ∑ t, F t := by
  classical
  have e : ∀ k, G k = ∑ t, if frameIdx A d b k = some t then F t else 0 := by
    intro k
    cases hk : frameIdx A d b k with
    | none =>
      rw [hz k hk]
      exact (Finset.sum_eq_zero fun t _ => by rw [ite_eq_right (by simp)]).symm
    | some t₀ =>
      rw [hG k t₀ hk, Finset.sum_eq_single t₀ (fun t _ ht => ite_eq_right (fun h => ht (Option.some.inj h).symm))
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨k₀, hk₀⟩ := frameIdx_onto hd t
  rw [Finset.sum_eq_single k₀ (fun k _ hk => ite_eq_right (fun h => hk (frameIdx_inj h hk₀)))
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left hk₀]

/-! ## The passage of a letter element -/

variable (C) in
/-- **The passage of a letter element across a word** at the member (Lemma 15.24, the passage coefficients): the
element `x` of the letter `a` entering on the left of the neutral values of `ν` and carried across them by the
symmetry, `σ_{[a],ν} ∘ (x ⊗ id_ν) : H_ν → H_ν H_[a]`. -/
def nPass (ν : List (Fin V.pieces)) (a : Fin V.pieces) (x : A.St [a]) : R.OMap (A.nw ν) (A.nw ν ++ A.nw [a]) :=
  ocomp laws (ocast R (A.nw_append [a] ν) (A.nw_append ν [a]) (NMor.moveBlock C [a] ν).1)
    (otensor laws (ocast R A.nw_nil rfl x) (NMor.id C ν).1)

variable (C) in
/-- **The passage coefficients** of a letter element `x` of `a` across `ν` at the outgoing coordinate `t`: the rows
`(·, (·, t))` of the matrix of the passage. -/
def passRows (ν : List (Fin V.pieces)) (a : Fin V.pieces) (x : A.St [a]) (t : WordIdx R.letterDim (A.nw [a])) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw ν)) (R.Reg × WordIdx R.letterDim (A.nw ν)) L.K :=
  (atUnit (R.regAlgebra laws) (nPass C ν a x)).submatrix
    (fun q => (q.1, (appendEquiv R.letterDim (A.nw ν) (A.nw [a])).symm (q.2, t))) id

variable (C) in
/-- **The passage coefficients of a letter family** across `ν`: from the member `g` to the member `k` of the family of
`a`, the passage coefficients of `xs a g` at the frame of `k`, and `0` when `k` is beyond the frames. -/
def nPi {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (ν : List (Fin V.pieces)) (a : Fin V.pieces) (k g : Fin d) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw ν)) (R.Reg × WordIdx R.letterDim (A.nw ν)) L.K :=
  match frameIdx A d a k with
  | some t => passRows C ν a (xs a g) t
  | none => 0

variable (C) in
/-- **The left multiplications of a letter family** on the neutral values of its letter. -/
def nXs {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (b : Fin V.pieces) (g : Fin d) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × WordIdx R.letterDim (A.nw [b])) L.K :=
  nAct C [b] (xs b g)

/-! ## Absorptions by actual maps -/

/-- **An actual map absorbs the neutral projection of the left factor of its source**: for `f` actual on `M I`,
`f ∘ (π_M ⊗ 1_I) = f`. -/
theorem actual_ocomp_projWord_otensor_oid (hA : A.Laws) {M I Y : List (Fin V.pieces)}
    {f : R.OMap (A.nw (M ++ I)) (A.nw Y)} (hf : f ∈ C.actual (M ++ I) Y) {y : List (Fin R.letters)}
    (hy : A.nw Y = y) :
    ocomp laws (ocast R (A.nw_append M I) hy f) (otensor laws (A.projWord M) (oid laws (A.nw I))) =
      ocast R (A.nw_append M I) hy f := by
  have hPM := hA.obimod_projWord M
  have hPI := hA.obimod_projWord I
  have key : ∀ {u u' v' : List (Fin R.letters)} (h : u = u') (hv : A.nw Y = v') (g : R.OMap u (A.nw Y))
      (T : R.OMap u' u'), ocast R h hv (ocomp laws g (ocast R h.symm h.symm T)) = ocomp laws (ocast R h hv g) T := by
    intro u u' v' h hv g T
    subst h hv
    rfl
  have e1 : ocast R (A.nw_append M I) hy f =
      ocomp laws (ocast R (A.nw_append M I) hy f) (otensor laws (A.projWord M) (A.projWord I)) := by
    have h := (PhaseWire.projWord_comp_actual hA hf).2
    rw [hA.projWord_append M I] at h
    conv_lhs => rw [← h]
    exact key (A.nw_append M I) hy f _
  rw [e1, ← ocomp_assoc, otensor_ocomp laws _ _ _ _ hPM.2.2 hPI.2.1, hA.projWord_idem, ocomp_oid_right]

/-- **The left multiplication in split words**: `y · W = m_P' ∘ (y ⊗ W)`, the word product read on `H_P H_P`. -/
theorem lmul_eq_split (U : List (Fin V.pieces)) (y : A.St U) (W : R.OMap [] (A.nw U)) :
    lmul C U y W = ocomp laws (ocast R (A.nw_append U U) rfl (NMor.wordMul C U).1)
      (otensor laws (ocast R A.nw_nil rfl y) W) := by
  apply eq_of_heq
  refine heq_ocomp rfl (A.nw_append U U) rfl (heq_ocast _ _ _).symm ?_
  refine (heq_ocast _ _ _).trans ?_
  exact heq_otensor A.nw_nil rfl rfl rfl (heq_ocast _ _ _).symm HEq.rfl

/-- **The word product absorbs the identity of the word beside a left factor**: `m (y ⊗ id W) = m (y ⊗ W)`, on a word
of read pieces. -/
theorem split_absorb_id (hA : A.Laws) (U : List (Fin V.pieces)) (hU : C.LiveWord U) {y : R.OMap [] (A.nw U)}
    (hy : R.OLin laws y) (hyl : R.LeftLinear y) (W : R.OMap [] (A.nw U)) :
    ocomp laws (ocast R (A.nw_append U U) rfl (NMor.wordMul C U).1)
        (otensor laws y (ocomp laws (NMor.id C U).1 W)) =
      ocomp laws (ocast R (A.nw_append U U) rfl (NMor.wordMul C U).1) (otensor laws y W) := by
  have hi := C.actual_bimodule _ (NMor.id C U).2
  have e : otensor laws y (ocomp laws (NMor.id C U).1 W) =
      ocomp laws (otensor laws (oid laws (A.nw U)) (NMor.id C U).1) (otensor laws y W) := by
    rw [otensor_ocomp laws _ _ _ _ hy hi.2.1, ocomp_oid_left laws _ hyl]
  rw [e, ocomp_assoc, actual_ocomp_oid_otensor_id hA (LiveWord.append hU hU) (NMor.wordMul C U).2 rfl]

/-- The left multiplication of a state applied to a column, on the neutral values of a word of read pieces. -/
theorem atUnit_split (hA : A.Laws) (U : List (Fin V.pieces)) (hU : C.LiveWord U) {y : A.St U} (hy : A.IsOE U y)
    (X : Matrix (R.Reg × WordIdx R.letterDim (A.nw U)) (R.Reg × Unit) L.K) :
    atUnit (R.regAlgebra laws) (ocomp laws (ocast R (A.nw_append U U) rfl (NMor.wordMul C U).1)
        (otensor laws (ocast R A.nw_nil rfl y) (leftExtend (R.regAlgebra laws) X : R.OMap [] (A.nw U)))) =
      nAct C U y * X := by
  rw [← split_absorb_id hA U hU (olin_ocast _ _ hy.2.1) (leftLinear_ocast _ _ hy.1), ← lmul_eq_split, nAct_eq,
    ← lmul_ocomp U y _ _ (C.actual_bimodule _ (NMor.id C U).2).2.1 (R.leftLinear_leftExtend laws X), atUnit_ocomp',
    atUnit_leftExtend]

/-! ## Split words -/

variable (C) in
/-- The word product of a word on its neutral word split in two. -/
def splitMul (U : List (Fin V.pieces)) : R.OMap (A.nw U ++ A.nw U) (A.nw U) :=
  ocast R (A.nw_append U U) rfl (NMor.wordMul C U).1

variable (C) in
/-- The symmetry carrying `Q` past `P`, on the split neutral words. -/
def splitSymm (Q P : List (Fin V.pieces)) : R.OMap (A.nw Q ++ A.nw P) (A.nw P ++ A.nw Q) :=
  ocast R (A.nw_append Q P) (A.nw_append P Q) (NMor.moveBlock C Q P).1

/-- A state of a word read as a column. -/
def stCol {U : List (Fin V.pieces)} (y : A.St U) : R.OMap [] (A.nw U) := ocast R A.nw_nil rfl y

/-- The neutral passage of a state across `ν` is the split symmetry composed with the state tensored
with the identity of `ν`. -/
theorem nPass_eq (ν : List (Fin V.pieces)) (a : Fin V.pieces) (x : A.St [a]) :
    nPass C ν a x = ocomp laws (splitSymm C [a] ν) (otensor laws (stCol x) (NMor.id C ν).1) := rfl

/-- The split product of a word is a bimodule map. -/
theorem obimod_splitMul (U : List (Fin V.pieces)) : R.OBimod laws (splitMul C U) :=
  obimod_ocast _ _ (C.actual_bimodule _ (NMor.wordMul C U).2)

/-- The split symmetry of two words is a bimodule map. -/
theorem obimod_splitSymm (Q P : List (Fin V.pieces)) : R.OBimod laws (splitSymm C Q P) :=
  obimod_ocast _ _ (C.actual_bimodule _ (NMor.moveBlock C Q P).2)

/-- The column of an opened element is right linear. -/
theorem olin_stCol {U : List (Fin V.pieces)} {y : A.St U} (hy : A.IsOE U y) : R.OLin laws (stCol y) :=
  olin_ocast _ _ hy.2.1

/-- The column of an opened element is left linear. -/
theorem leftLinear_stCol {U : List (Fin V.pieces)} {y : A.St U} (hy : A.IsOE U y) : R.LeftLinear (stCol y) :=
  leftLinear_ocast _ _ hy.1

/-- Regrouping identity for the neutral words of `P` and `Q`, used to reassociate the passage. -/
theorem nw_re_eq (P Q : List (Fin V.pieces)) :
    A.nw P ++ ((A.nw Q ++ A.nw P) ++ A.nw Q) = (A.nw P ++ A.nw Q) ++ (A.nw P ++ A.nw Q) := by
  simp only [List.append_assoc]

/-- Regrouping identity for the neutral words of `P` and `Q`, used to reassociate the product. -/
theorem nw_mid_eq (P Q : List (Fin V.pieces)) :
    A.nw P ++ ((A.nw P ++ A.nw Q) ++ A.nw Q) = (A.nw P ++ A.nw P) ++ (A.nw Q ++ A.nw Q) := by
  simp only [List.append_assoc]

/-- **The word product of a concatenation on split words** (`NMor.wordMul_append`):
`m_{PQ} = (m_P ⊗ m_Q) ∘ (1_P ⊗ σ_{Q,P} ⊗ 1_Q)` on `(H_P H_Q)(H_P H_Q)`. -/
theorem splitMul_append (hA : A.Laws) (P Q : List (Fin V.pieces)) :
    ocast R (by rw [A.nw_append, A.nw_append]) (A.nw_append P Q) (NMor.wordMul C (P ++ Q)).1 =
      ocomp laws (otensor laws (splitMul C P) (splitMul C Q))
        (ocast R (nw_re_eq P Q) (nw_mid_eq P Q)
          (otensor laws (NMor.id C P).1 (otensor laws (splitSymm C Q P) (NMor.id C Q).1))) := by
  apply eq_of_heq
  rw [NMor.wordMul_append hA P Q]
  refine (heq_ocast _ _ _).trans ?_
  refine (NMor.heq_castSrc _ _).trans ?_
  refine heq_ocomp (by simp only [A.nw_append, List.append_assoc]) (by simp only [A.nw_append, List.append_assoc])
    (A.nw_append P Q) ?_ ?_
  · refine (NMor.heq_castSrc _ _).trans ?_
    refine (heq_ocast _ _ _).trans ?_
    exact heq_otensor (A.nw_append P P) rfl (A.nw_append Q Q) rfl (heq_ocast _ _ _).symm (heq_ocast _ _ _).symm
  · refine HEq.trans ?_ (heq_ocast _ _ _).symm
    refine (heq_ocast _ _ _).trans ?_
    refine heq_otensor rfl rfl (by simp only [A.nw_append]) (by simp only [A.nw_append]) HEq.rfl ?_
    refine (heq_ocast _ _ _).trans ?_
    exact heq_otensor (A.nw_append Q P) (A.nw_append P Q) rfl rfl (heq_ocast _ _ _).symm HEq.rfl

/-- Composition with a transported map is the transport of the composition. -/
theorem ocomp_ocast_src_tgt {u v v' w w' : List (Fin R.letters)} (hv : v = v') (hw : w = w') (g : R.OMap v w)
    (f : R.OMap u v') : ocomp laws (ocast R hv hw g) f = ocast R rfl hw (ocomp laws g (ocast R rfl hv.symm f)) := by
  subst hv hw
  rfl

/-- The tensor product of four columns regrouped. -/
theorem ocast_otensor_regroup {a b c d : List (Fin R.letters)} (F₁ : R.OMap [] a) (F₂ : R.OMap [] b)
    (F₃ : R.OMap [] c) (F₄ : R.OMap [] d) (h : (a ++ b) ++ (c ++ d) = a ++ ((b ++ c) ++ d)) :
    ocast R rfl h (otensor laws (otensor laws F₁ F₂) (otensor laws F₃ F₄)) =
      otensor laws F₁ (otensor laws (otensor laws F₂ F₃) F₄) := by
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans ((heq_otensor_assoc F₁ F₂ (otensor laws F₃ F₄)).trans ?_)
  exact heq_otensor rfl rfl rfl (List.append_assoc b c d).symm HEq.rfl (heq_otensor_assoc F₂ F₃ F₄).symm

/-- The tensor product of four columns regrouped back. -/
theorem ocast_otensor_regroup' {a b c d : List (Fin R.letters)} (F₁ : R.OMap [] a) (F₂ : R.OMap [] b)
    (F₃ : R.OMap [] c) (F₄ : R.OMap [] d) (h : a ++ ((b ++ c) ++ d) = (a ++ b) ++ (c ++ d)) :
    ocast R rfl h (otensor laws F₁ (otensor laws (otensor laws F₂ F₃) F₄)) =
      otensor laws (otensor laws F₁ F₂) (otensor laws F₃ F₄) := by
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_otensor_assoc F₁ F₂ (otensor laws F₃ F₄)).symm)
  exact heq_otensor rfl rfl rfl (List.append_assoc b c d) HEq.rfl (heq_otensor_assoc F₂ F₃ F₄)

variable (A) in
/-- **The chain composite on the neutral words**: the chain composite of the neutral word map, on the columns of the
neutral word of `P Q`. -/
def nChain (P Q : List (Fin V.pieces)) (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw P)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw Q)) (R.Reg × Unit) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw (P ++ Q))) (R.Reg × Unit) L.K :=
  (WordMap.neut A).chainOn P Q X₁ X₂

/-- **The chain composite on the neutral words is the value at the unit of the tensor product of the columns.** -/
theorem nChain_eq_atUnit (P Q : List (Fin V.pieces))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw P)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw Q)) (R.Reg × Unit) L.K) :
    nChain A P Q X₁ X₂ = atUnit (R.regAlgebra laws) (ocast R rfl (A.nw_append P Q).symm
      (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.nw P))
        (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw Q)))) := by
  rw [atUnit_ocast_right, ← chainComp_eq_atUnit]
  rfl

/-- **The value at the unit of a tensor product of left-linear columns is their chain composite.** -/
theorem atUnit_otensor_cols {w₁ w₂ : List (Fin R.letters)} (F₁ : R.OMap [] w₁) (F₂ : R.OMap [] w₂)
    (h₁ : R.LeftLinear F₁) (h₂ : R.LeftLinear F₂) :
    atUnit (R.regAlgebra laws) (otensor laws F₁ F₂) =
      R.chainComp (atUnit (R.regAlgebra laws) F₁) (atUnit (R.regAlgebra laws) F₂) := by
  rw [chainComp_eq_atUnit, ← R.eq_leftExtend_atUnit laws h₁, ← R.eq_leftExtend_atUnit laws h₂]

/-- **The identity of `P Q` on a tensor product of columns** is the tensor product of the identities, on a word of
read pieces. -/
theorem id_append_ocomp_cols (P Q : List (Fin V.pieces)) (hPQ : C.LiveWord (P ++ Q)) (F₁ : R.OMap [] (A.nw P))
    (F₂ : R.OMap [] (A.nw Q)) (h₁ : R.OLin laws F₁) :
    ocomp laws (NMor.id C (P ++ Q)).1 (ocast R rfl (A.nw_append P Q).symm (otensor laws F₁ F₂)) =
      ocast R rfl (A.nw_append P Q).symm
        (otensor laws (ocomp laws (NMor.id C P).1 F₁) (ocomp laws (NMor.id C Q).1 F₂)) := by
  rw [← id_tensor_id_eq P Q hPQ]
  show ocomp laws (ocast R (A.nw_append P Q).symm (A.nw_append P Q).symm
    (otensor laws (NMor.id C P).1 (NMor.id C Q).1)) (ocast R rfl (A.nw_append P Q).symm (otensor laws F₁ F₂)) = _
  rw [ocomp_ocast_src_tgt, ocast_ocast, ocast_self,
    otensor_ocomp laws _ _ _ _ h₁ (C.actual_bimodule _ (NMor.id C Q).2).2.1]

/-- The column `x ⊗ (id W)` is the passage map applied to `W`: `x ⊗ (id_P ∘ W) = (x ⊗ id_P) ∘ W`. -/
theorem otensor_ocomp_id_col {Q P : List (Fin V.pieces)} {u : List (Fin R.letters)} (x : R.OMap [] (A.nw Q))
    (W : R.OMap u (A.nw P)) (hW : R.LeftLinear W) :
    otensor laws x (ocomp laws (NMor.id C P).1 W) = ocomp laws (otensor laws x (NMor.id C P).1) W := by
  have hi := C.actual_bimodule _ (NMor.id C P).2
  have e : ocomp laws (otensor laws x (NMor.id C P).1) (otensor laws (oid laws []) W) =
      otensor laws (ocomp laws x (oid laws [])) (ocomp laws (NMor.id C P).1 W) :=
    otensor_ocomp laws _ _ _ _ (olin_oid _) hi.2.1
  rw [ocomp_oid_right, oid_nil_otensor laws W hW] at e
  exact e.symm

/-- **The split of the word product on a tensor of states and a tensor of columns**, in split words. -/
theorem lmul_sTen_split (hA : A.Laws) (P Q : List (Fin V.pieces)) (y : A.St P) (x : A.St Q)
    (A₁ : R.OMap [] (A.nw P)) (U₂ : R.OMap [] (A.nw Q)) :
    lmul C (P ++ Q) (A.sTen y x) (ocast R rfl (A.nw_append P Q).symm (otensor laws A₁ U₂)) =
      ocast R rfl (A.nw_append P Q).symm (ocomp laws (otensor laws (splitMul C P) (splitMul C Q))
        (ocast R rfl (nw_mid_eq P Q)
          (ocomp laws (otensor laws (NMor.id C P).1 (otensor laws (splitSymm C Q P) (NMor.id C Q).1))
            (otensor laws (stCol y) (otensor laws (otensor laws (stCol x) A₁) U₂))))) := by
  have hm : (NMor.wordMul C (P ++ Q)).1 = ocast R (by rw [A.nw_append, A.nw_append]) (A.nw_append P Q).symm
      (ocomp laws (otensor laws (splitMul C P) (splitMul C Q))
        (ocast R (nw_re_eq P Q) (nw_mid_eq P Q)
          (otensor laws (NMor.id C P).1 (otensor laws (splitSymm C Q P) (NMor.id C Q).1)))) := by
    rw [← splitMul_append hA P Q, ocast_ocast, ocast_self]
  have hin : ocast R rfl (by rw [A.nw_append, A.nw_append] : A.nw ((P ++ Q) ++ (P ++ Q)) =
        (A.nw P ++ A.nw Q) ++ (A.nw P ++ A.nw Q))
      (ocast R (by rw [A.nw_nil]; rfl) (A.nw_append (P ++ Q) (P ++ Q)).symm
        (otensor laws (A.sTen y x) (ocast R rfl (A.nw_append P Q).symm (otensor laws A₁ U₂)))) =
      otensor laws (otensor laws (stCol y) (stCol x)) (otensor laws A₁ U₂) := by
    apply eq_of_heq
    refine (heq_ocast _ _ _).trans ((heq_ocast _ _ _).trans ?_)
    refine heq_otensor (by rw [A.nw_nil]; rfl) (A.nw_append P Q) rfl (A.nw_append P Q) ?_ (heq_ocast _ _ _)
    refine (heq_ocast _ _ _).trans ?_
    exact heq_otensor A.nw_nil rfl A.nw_nil rfl (heq_ocast _ _ _).symm (heq_ocast _ _ _).symm
  rw [lmul, hm, ocomp_ocast_src_tgt, hin, ← ocomp_assoc, ocomp_ocast_src_tgt,
    ocast_otensor_regroup (stCol y) (stCol x) A₁ U₂]

/-- **The passage of the letter element across the left word**, inside the split product: the middle factor of
`(1_P ⊗ σ ⊗ 1_b)(y ⊗ ((x ⊗ id_P W) ⊗ U))` is the passage map applied to `W`. -/
theorem split_middle (P : List (Fin V.pieces)) (b : Fin V.pieces) {y : A.St P} (hy : A.IsOE P y)
    (hyc : ocut R C.comp y = y) {x : A.St [b]} (hx : A.IsOE [b] x) (W : R.OMap [] (A.nw P))
    (hW : R.LeftLinear W) (hWr : R.OLin laws W) (U₂ : R.OMap [] (A.nw [b]))
    (hU : ocomp laws (NMor.id C [b]).1 U₂ = U₂) :
    ocomp laws (otensor laws (NMor.id C P).1 (otensor laws (splitSymm C [b] P) (NMor.id C [b]).1))
        (otensor laws (stCol y) (otensor laws (otensor laws (stCol x) (ocomp laws (NMor.id C P).1 W)) U₂)) =
      otensor laws (stCol y) (otensor laws (ocomp laws (nPass C P b x) W) U₂) := by
  have hi := C.actual_bimodule _ (NMor.id C P).2
  have hib := C.actual_bimodule _ (NMor.id C [b]).2
  have hσ := obimod_splitSymm (C := C) [b] P
  have hyi : ocomp laws (NMor.id C P).1 (stCol y) = stCol y := by
    show ocomp laws (NMor.id C P).1 (ocast R A.nw_nil rfl y) = ocast R A.nw_nil rfl y
    rw [ocomp_ocast_src, id_ocomp_of_cut hy hyc]
  have hxW : R.OLin laws (otensor laws (stCol x) (ocomp laws (NMor.id C P).1 W)) :=
    olin_otensor (olin_stCol hx) (olin_ocomp hi.2.2 hWr)
  rw [otensor_ocomp laws _ _ _ _ (olin_stCol hy) (obimod_otensor hσ hib).2.1, hyi,
    otensor_ocomp laws _ _ _ _ hxW hib.2.1, hU, otensor_ocomp_id_col (stCol x) W hW, ocomp_assoc, nPass_eq]

/-! ## The split -/

/-- The left multiplication of a state applied to the value at the unit of a left-linear map. -/
theorem nAct_mul_atUnit (U : List (Fin V.pieces)) (z : A.St U) {B : List (Fin R.letters)} (G : R.OMap B (A.nw U))
    (hG : R.LeftLinear G) :
    nAct C U z * atUnit (R.regAlgebra laws) G =
      atUnit (R.regAlgebra laws) (lmul C U z (ocomp laws (NMor.id C U).1 G)) := by
  rw [nAct_eq, ← atUnit_ocomp', lmul_ocomp U z _ _ (C.actual_bimodule _ (NMor.id C U).2).2.1 hG]

/-- At a live word, the unit reading of the split product of an opened element with the left
extension of `X` is the neutral action of the element times `X`. -/
theorem atUnit_splitMul (hA : A.Laws) (U : List (Fin V.pieces)) (hU : C.LiveWord U) {y : A.St U}
    (hy : A.IsOE U y) (X : Matrix (R.Reg × WordIdx R.letterDim (A.nw U)) (R.Reg × Unit) L.K) :
    atUnit (R.regAlgebra laws) (ocomp laws (splitMul C U)
        (otensor laws (stCol y) (leftExtend (R.regAlgebra laws) X : R.OMap [] (A.nw U)))) = nAct C U y * X :=
  atUnit_split hA U hU hy X

/-- The split product absorbs the identity of the word in its second factor. -/
theorem split_absorb_id' (hA : A.Laws) (U : List (Fin V.pieces)) (hU : C.LiveWord U) {y : A.St U}
    (hy : A.IsOE U y) (W : R.OMap [] (A.nw U)) :
    ocomp laws (splitMul C U) (otensor laws (stCol y) (ocomp laws (NMor.id C U).1 W)) =
      ocomp laws (splitMul C U) (otensor laws (stCol y) W) :=
  split_absorb_id hA U hU (olin_stCol hy) (leftLinear_stCol hy) W

/-- The frame of a letter read as a column: the neutral projection of a unit-coordinate column. -/
theorem stCol_frameAt (b : Fin V.pieces) (t : WordIdx R.letterDim (A.nw [b])) :
    stCol (A.frameAt b t) = ocomp laws (A.projWord [b]) (leftExtend (R.regAlgebra laws)
      (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [b])) (RightLinVec.unitVec t)) :
        R.OMap [] (A.nw [b])) := by
  show ocast R A.nw_nil rfl (ocast R _ rfl _) = _
  rw [ocast_ocast, ocast_self]
  rfl

/-- **The frame factor of the split**: the word product of the letter after a unit-coordinate column is the left
multiplication by the frame, on a word of read pieces. -/
theorem split_frame (hA : A.Laws) (b : Fin V.pieces) (hb : C.LiveWord [b]) (t : WordIdx R.letterDim (A.nw [b]))
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K) :
    ocomp laws (splitMul C [b]) (otensor laws (leftExtend (R.regAlgebra laws)
        (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [b])) (RightLinVec.unitVec t)) :
          R.OMap [] (A.nw [b])) (ocomp laws (NMor.id C [b]).1 (leftExtend (R.regAlgebra laws) X₂ :
            R.OMap [] (A.nw [b])))) =
      (leftExtend (R.regAlgebra laws) (nAct C [b] (A.frameAt b t) * X₂) : R.OMap [] (A.nw [b])) := by
  have hε : R.OLin laws (leftExtend (R.regAlgebra laws)
      (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [b])) (RightLinVec.unitVec t)) :
        R.OMap [] (A.nw [b])) := olin_leftExtend_state (RightLinVec.rightLin_extend laws _ _)
  have hUl : R.LeftLinear (ocomp laws (NMor.id C [b]).1 (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b]))) :=
    R.leftLinear_compNode laws (C.actual_bimodule _ (NMor.id C [b]).2).1 _
  have hf := PhaseAction.isOE_frameAt hA b t
  have e1 : otensor laws (ocomp laws (A.projWord [b]) (leftExtend (R.regAlgebra laws)
      (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [b])) (RightLinVec.unitVec t)) :
        R.OMap [] (A.nw [b]))) (ocomp laws (NMor.id C [b]).1 (leftExtend (R.regAlgebra laws) X₂ :
          R.OMap [] (A.nw [b]))) =
      ocomp laws (otensor laws (A.projWord [b]) (oid laws (A.nw [b]))) (otensor laws (leftExtend (R.regAlgebra laws)
        (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [b])) (RightLinVec.unitVec t)) :
          R.OMap [] (A.nw [b])) (ocomp laws (NMor.id C [b]).1 (leftExtend (R.regAlgebra laws) X₂ :
            R.OMap [] (A.nw [b])))) := by
    rw [otensor_ocomp laws _ _ _ _ hε (obimod_oid laws _).2.1, ocomp_oid_left laws _ hUl]
  have hab : ocomp laws (splitMul C [b]) (otensor laws (A.projWord [b]) (oid laws (A.nw [b]))) = splitMul C [b] :=
    actual_ocomp_projWord_otensor_oid hA (NMor.wordMul C [b]).2 rfl
  have e2 : ocomp laws (splitMul C [b]) (otensor laws (stCol (A.frameAt b t))
      (ocomp laws (NMor.id C [b]).1 (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b])))) =
      ocomp laws (splitMul C [b]) (otensor laws (leftExtend (R.regAlgebra laws)
        (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [b])) (RightLinVec.unitVec t)) :
          R.OMap [] (A.nw [b])) (ocomp laws (NMor.id C [b]).1 (leftExtend (R.regAlgebra laws) X₂ :
            R.OMap [] (A.nw [b])))) := by
    rw [stCol_frameAt, e1, ocomp_assoc, hab]
  have hL : R.LeftLinear (ocomp laws (splitMul C [b]) (otensor laws (stCol (A.frameAt b t))
      (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b])))) :=
    R.leftLinear_compNode laws (obimod_splitMul (C := C) [b]).1 _
  rw [← e2, split_absorb_id' hA [b] hb hf, R.eq_leftExtend_atUnit laws hL, atUnit_splitMul hA [b] hb hf X₂]

/-- **The expansion of the split product** over the outgoing coordinates of the letter, on a word of read pieces. -/
theorem split_expand (hA : A.Laws) (P : List (Fin V.pieces)) (b : Fin V.pieces) (hP : C.LiveWord P)
    (hb : C.LiveWord [b]) {y : A.St P} (hy : A.IsOE P y) {x : A.St [b]} (hx : A.IsOE [b] x)
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw P)) (R.Reg × Unit) L.K} (hX₁ : R.RightLinVec laws X₁)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K) :
    ocomp laws (otensor laws (splitMul C P) (splitMul C [b])) (ocast R rfl (nw_mid_eq P [b])
        (otensor laws (stCol y) (otensor laws (ocomp laws (nPass C P b x)
          (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.nw P)))
            (ocomp laws (NMor.id C [b]).1 (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b])))))) =
      ∑ t, otensor laws (leftExtend (R.regAlgebra laws)
          (nAct C P y * renew laws (A.nw P) (passRows C P b x t * X₁)) : R.OMap [] (A.nw P))
        (leftExtend (R.regAlgebra laws) (nAct C [b] (A.frameAt b t) * X₂) : R.OMap [] (A.nw [b])) := by
  have hσ := obimod_splitSymm (C := C) [b] P
  have hi := C.actual_bimodule _ (NMor.id C P).2
  have hVl : R.LeftLinear (nPass C P b x) := R.leftLinear_compNode laws hσ.1 _
  have hV : R.OLin laws (nPass C P b x) := olin_ocomp hσ.2.2 (olin_otensor (olin_stCol hx) hi.2.2)
  rw [ocomp_leftExtend_expand hVl hV hX₁, otensor_sum_left, otensor_sum_right, ocast_sum, ocomp_sum_right]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hL : R.LeftLinear (ocomp laws (splitMul C P) (otensor laws (stCol y)
      (leftExtend (R.regAlgebra laws) (renew laws (A.nw P) (passRows C P b x t * X₁)) : R.OMap [] (A.nw P)))) :=
    R.leftLinear_compNode laws (obimod_splitMul (C := C) P).1 _
  rw [ocast_otensor_regroup', otensor_ocomp laws _ _ _ _
    (olin_otensor (olin_stCol hy) (olin_leftExtend_state (rightLinVec_renew laws _ _)))
    (obimod_splitMul (C := C) [b]).2.1, split_frame hA b hb t X₂]
  congr 1
  exact (R.eq_leftExtend_atUnit laws hL).trans (congrArg (leftExtend (R.regAlgebra laws))
    (atUnit_splitMul hA P hP hy _))

/-- **The split of the left multiplication by `y ⊗ x` over a chain composite** (Lemma 15.24, the passage
coefficients and the return to columns): on a word `P b` of read pieces, for an open-end element `y` of `P`
cut by the member, an open-end element `x` of `b` and a right-linear column `X₁`,
`(y ⊗ x)(X₁ ⋆ X₂) = ∑_t (y · N(Π_t X₁)) ⋆ (g'_t · X₂)`, `Π_t` the passage coefficients of `x` across `P` and `g'_t`
the frames of `b`. -/
theorem nAct_sTen_chainOn (hA : A.Laws) {P : List (Fin V.pieces)} {b : Fin V.pieces} (hPb : C.LiveWord (P ++ [b]))
    {y : A.St P} (hy : A.IsOE P y) (hyc : ocut R C.comp y = y) {x : A.St [b]} (hx : A.IsOE [b] x)
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw P)) (R.Reg × Unit) L.K} (hX₁ : R.RightLinVec laws X₁)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K) :
    nAct C (P ++ [b]) (A.sTen y x) * nChain A P [b] X₁ X₂ =
      ∑ t, nChain A P [b] (nAct C P y * renew laws (A.nw P) (passRows C P b x t * X₁))
        (nAct C [b] (A.frameAt b t) * X₂) := by
  have hP : C.LiveWord P := LiveWord.left hPb
  have hb : C.LiveWord [b] := LiveWord.right hPb
  have hU : ocomp laws (NMor.id C [b]).1 (ocomp laws (NMor.id C [b]).1
      (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b]))) =
      ocomp laws (NMor.id C [b]).1 (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b])) := by
    rw [ocomp_assoc, id_ocomp_actual hA (NMor.id C [b]).2]
  rw [nChain_eq_atUnit, nAct_mul_atUnit _ _ _ (leftLinear_ocast _ _ (leftLinear_otensor laws _ _)),
    id_append_ocomp_cols P [b] hPb _ _ (olin_leftExtend_state hX₁), lmul_sTen_split hA,
    split_middle P b hy hyc hx _ (R.leftLinear_leftExtend laws X₁) (olin_leftExtend_state hX₁) _ hU,
    split_expand hA P b hP hb hy hx hX₁ X₂, ocast_sum, atUnit_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [nChain_eq_atUnit]

/-- The renewal of zero is zero. -/
theorem renew_zero' (w : List (Fin R.letters)) :
    renew laws w (0 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) = 0 := by
  have h := renew_smul (laws := laws) w (0 : L.K) 0
  rwa [zero_smul, zero_smul] at h

/-- The chain composite with zero on the left is zero. -/
theorem chainComp_zero_left' {w₁ w₂ : List (Fin R.letters)}
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) :
    R.chainComp (0 : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K) X₂ = 0 := by
  ext p q
  simp [RecordDatum.chainComp]

/-- The neutral chain with zero on the left is zero. -/
theorem nChain_zero_left (P Q : List (Fin V.pieces))
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw Q)) (R.Reg × Unit) L.K) :
    nChain A P Q (0 : Matrix (R.Reg × WordIdx R.letterDim (A.nw P)) (R.Reg × Unit) L.K) X₂ = 0 := by
  show ((R.chainComp (0 : Matrix (R.Reg × WordIdx R.letterDim (A.nw P)) (R.Reg × Unit) L.K) X₂).submatrix _ id) = 0
  rw [chainComp_zero_left']
  rfl

/-- **The split over a letter family** (the field `split` of the element laws at the neutral representation): when
the members of the family below the frame count are the frames and the family is at least as large as the frame count,
`(y ⊗ x_g)(X₁ ⋆ X₂) = ∑_k (y · N(Π_{kg} X₁)) ⋆ (X_k X₂)`. -/
theorem nAct_sTen_chainOn_fin (hA : A.Laws) {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → A.St [b])
    (hxs : ∀ b k t, frameIdx A d b k = some t → xs b k = A.frameAt b t) {P : List (Fin V.pieces)}
    {b : Fin V.pieces} (hd : nwFrameCount A b ≤ d) (hPb : C.LiveWord (P ++ [b])) {y : A.St P} (hy : A.IsOE P y)
    (hyc : ocut R C.comp y = y) (g : Fin d) (hxg : A.IsOE [b] (xs b g))
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw P)) (R.Reg × Unit) L.K} (hX₁ : R.RightLinVec laws X₁)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K) :
    nAct C (P ++ [b]) (A.sTen y (xs b g)) * nChain A P [b] X₁ X₂ =
      ∑ k : Fin d, nChain A P [b] (nAct C P y * renew laws (A.nw P) (nPi C xs P b k g * X₁))
        (nXs C xs b k * X₂) := by
  rw [nAct_sTen_chainOn hA hPb hy hyc hxg hX₁ X₂]
  symm
  refine sum_fin_eq_sum_frameIdx b hd _ _ (fun k t hk => ?_) (fun k hk => ?_)
  · simp only [nPi, nXs, hk]
    rw [hxs b k t hk]
  · simp only [nPi, hk, Matrix.zero_mul, renew_zero', Matrix.mul_zero, nChain_zero_left]

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
