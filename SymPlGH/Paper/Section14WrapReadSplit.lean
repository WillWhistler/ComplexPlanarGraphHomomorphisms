module

public import SymPlGH.Paper.Section14WrapRule
public import SymPlGH.Even.Direct.GateRange

/-!
# The map `Ω` of a wrap whose gate reads the port of the wrapped disc (Lemma 14.51)

When the gate of a wrap ends with readers at some positions of the port of the wrapped disc (the read crossings of the
colours at `D⁺` read the colour at its output), the map `Ω` of the wrap reads the value of the wrapped disc only at the
selected words of its port that agree with those readers: `Ω_{E Γ'} G = Ω_{Γ'} (π G)`, with `E` the readers at the
positions and `π` the restriction of a probe row to the selected words of the input that agree with them
(`wrapMap_selAtO_mul`). The restriction keeps the space `𝓜` of the station (`rowsOn_mem_stationSpace`). So when `Ω_{Γ'}`
is injective or zero on `𝓜`, the value of the wrap does not vanish exactly when `Ω_{Γ'}` does not vanish on `𝓜` and the
restriction of the value of the wrapped disc does not vanish (`wrapMap_selAtO_ne_zero_iff`).

* `RecordDatum.selAt_mul_selAtO_eq_zero`: readers at positions that disagree with the optional positions kill them;
* `MultLines.basisCoef_selAtO`: the basis coefficients after the readers at optional positions;
* `wrapOuter_support_of`: the tensor steps of a wrap keep the support of the row in the middle;
* `rowsOn`: the restriction of a probe row to the selected words of its input satisfying a predicate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

/-- **Readers at positions disagreeing with optional positions kill them**: when some optional position is a number
different from the position of the reading, the transported readers of the word at its positions and at the optional
positions multiply to zero. -/
theorem selAt_mul_selAtO_eq_zero (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (p : ℕ → ℕ) (o : ℕ → Option ℕ),
    ¬ SubPos u p o → R.selAt laws u p * R.selAtO laws u o = 0
  | [], _, _, h => absurd (fun k hk => absurd hk (by simp)) h
  | a :: u, p, o, h => by
      have hl : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
          R.selAt laws u (fun k => p (k + 1)) = R.selAt laws u (fun k => p (k + 1)) *
            (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) :=
        fun x => R.selAt_leftLinear laws u _ x
      have hcomm := R.firstOn_passOn_comm (W := WordIdx R.letterDim u) (R.refPassage laws a)
        (R.readerAtO_rightLin laws a (o 0)) hl
      have e : R.selAt laws (a :: u) p * R.selAtO laws (a :: u) o =
          firstOn (R.readerAt a (p 0) * R.readerAtO a (o 0)) (WordIdx R.letterDim u) *
            passOn (R.refPassage laws a) (R.selAt laws u (fun k => p (k + 1)) *
              R.selAtO laws u (fun k => o (k + 1))) := by
        simp only [selAt, selAtO]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (passOn _ _), ← hcomm]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (firstOn (R.readerAt a (p 0)) _), firstOn_mul, passOn_mul]
      rw [e]
      by_cases h0 : o 0 = none ∨ o 0 = some (p 0)
      · have ht : ¬ SubPos u (fun k => p (k + 1)) (fun k => o (k + 1)) := by
          intro hs
          apply h
          intro k hk
          rcases k with _ | k
          · exact h0
          · exact hs k (by simp at hk; omega)
        rw [selAt_mul_selAtO_eq_zero laws u _ _ ht]
        have hz : passOn (R.refPassage laws a) (0 : Matrix (R.Reg × WordIdx R.letterDim u)
            (R.Reg × WordIdx R.letterDim u) L.K) = 0 := by
          have h2 : onSecond (Fin (R.letterDim a)) (0 : Matrix (R.Reg × WordIdx R.letterDim u)
              (R.Reg × WordIdx R.letterDim u) L.K) = 0 := by
            ext ⟨y, p⟩ ⟨y', q⟩
            simp [onSecond]
          rw [passOn, h2, Matrix.mul_zero, Matrix.zero_mul]
        rw [hz, Matrix.mul_zero]
      · push Not at h0
        obtain ⟨hn, hs⟩ := h0
        obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hn
        have hr : R.readerAt a (p 0) * R.readerAtO a (o 0) = 0 := by
          rw [hm]
          change R.readerAt a (p 0) * R.readerAt a m = 0
          rw [R.readerAt_mul laws]
          split_ifs with e
          · exact absurd (by rw [hm, e]) hs
          · rfl
        rw [hr]
        have hz : firstOn (0 : Matrix (R.Reg × Fin (R.letterDim a)) (R.Reg × Fin (R.letterDim a)) L.K)
            (WordIdx R.letterDim u) = 0 := by
          ext ⟨i, y, w⟩ ⟨b, z, x⟩
          simp [firstOn]
        rw [hz, Matrix.zero_mul]

open Classical in
/-- **The readers at optional positions before the readers at positions**: the readers at the positions when they
agree with the optional positions, and zero otherwise. -/
theorem selAtO_mul_selAt (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (p : ℕ → ℕ) (o : ℕ → Option ℕ),
    R.selAtO laws u o * R.selAt laws u p = if SubPos u p o then R.selAt laws u p else 0
  | [], p, o => by
      have h : SubPos (R := R) [] p o := fun k hk => absurd hk (by simp)
      simp [selAt, selAtO, h]
  | a :: u, p, o => by
      have hl : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
          R.selAtO laws u (fun k => o (k + 1)) = R.selAtO laws u (fun k => o (k + 1)) *
            (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) :=
        fun x => R.selAtO_leftLinear laws u _ x
      have hcomm := R.firstOn_passOn_comm (W := WordIdx R.letterDim u) (R.refPassage laws a)
        (R.readerAt_rightLin laws a (p 0)) hl
      have e : R.selAtO laws (a :: u) o * R.selAt laws (a :: u) p =
          firstOn (R.readerAtO a (o 0) * R.readerAt a (p 0)) (WordIdx R.letterDim u) *
            passOn (R.refPassage laws a) (R.selAtO laws u (fun k => o (k + 1)) *
              R.selAt laws u (fun k => p (k + 1))) := by
        simp only [selAt, selAtO]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (passOn _ _), ← hcomm]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (firstOn (R.readerAtO a (o 0)) _), firstOn_mul, passOn_mul]
      have htail := selAtO_mul_selAt laws u (fun k => p (k + 1)) (fun k => o (k + 1))
      have hz₁ : passOn (R.refPassage laws a) (0 : Matrix (R.Reg × WordIdx R.letterDim u)
          (R.Reg × WordIdx R.letterDim u) L.K) = 0 := by
        have h2 : onSecond (Fin (R.letterDim a)) (0 : Matrix (R.Reg × WordIdx R.letterDim u)
            (R.Reg × WordIdx R.letterDim u) L.K) = 0 := by
          ext ⟨y, p⟩ ⟨y', q⟩
          simp [onSecond]
        rw [passOn, h2, Matrix.mul_zero, Matrix.zero_mul]
      have hz₂ : firstOn (0 : Matrix (R.Reg × Fin (R.letterDim a)) (R.Reg × Fin (R.letterDim a)) L.K)
          (WordIdx R.letterDim u) = 0 := by
        ext ⟨i, y, w⟩ ⟨b, z, x⟩
        simp [firstOn]
      rw [e, htail]
      by_cases h0 : o 0 = none ∨ o 0 = some (p 0)
      · have hhead : R.readerAtO a (o 0) * R.readerAt a (p 0) = R.readerAt a (p 0) := by
          rcases h0 with h0 | h0
          · rw [h0]; exact Matrix.one_mul _
          · rw [h0]
            change R.readerAt a (p 0) * R.readerAt a (p 0) = R.readerAt a (p 0)
            rw [R.readerAt_mul laws, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        rw [hhead]
        by_cases ht : SubPos u (fun k => p (k + 1)) (fun k => o (k + 1))
        · have hs : SubPos (a :: u) p o := by
            intro k hk
            rcases k with _ | k
            · exact h0
            · exact ht k (by simp at hk; omega)
          simp only [ht, hs, ↓reduceIte]
          rfl
        · have hs : ¬ SubPos (a :: u) p o := fun hs => ht fun k hk => hs (k + 1) (by simp; omega)
          simp only [ht, hs, ↓reduceIte]
          rw [hz₁, Matrix.mul_zero]
      · have hs : ¬ SubPos (a :: u) p o := fun hs => h0 (hs 0 (by simp))
        push Not at h0
        obtain ⟨hn, hs'⟩ := h0
        obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hn
        have hr : R.readerAtO a (o 0) * R.readerAt a (p 0) = 0 := by
          rw [hm]
          change R.readerAt a m * R.readerAt a (p 0) = 0
          rw [R.readerAt_mul laws]
          split_ifs with e
          · exact absurd (by rw [hm, e]) hs'
          · rfl
        simp only [hs, ↓reduceIte]
        rw [hr, hz₂, Matrix.zero_mul]

end RecordDatum

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

open Classical in
/-- **The basis coefficients after the readers at optional positions**: the coefficient at a basis index whose
positions agree with the optional positions, and zero otherwise. -/
theorem basisCoef_selAtO {v : List (Fin R.letters)} (o : ℕ → Option ℕ) (r : M.BasisIdx v)
    (x : R.Reg × WordIdx R.letterDim v → L.K) :
    ML.basisCoef r (R.selAtO laws v o *ᵥ x) =
      if RecordDatum.SubPos v (R.posOf r.1.1) o then ML.basisCoef r x else 0 := by
  have hv : SelWord.letters r.1.1 = v := r.1.2
  unfold basisCoef
  rw [Matrix.mulVec_mulVec]
  split_ifs with h
  · have e := R.selAt_mul_selAtO laws v (R.posOf r.1.1) o h
    rw [e]
  · have e := R.selAt_mul_selAtO_eq_zero laws v (R.posOf r.1.1) o h
    rw [e, Matrix.zero_mulVec]
    simp [RecordDatum.inner]

include ML in
open Classical in
/-- **The readers at optional positions on a basis vector**: the basis vector when its positions agree with the
optional positions, and zero otherwise. -/
theorem selAtO_basisVec {v : List (Fin R.letters)} (o : ℕ → Option ℕ) (p : M.BasisIdx v) :
    R.selAtO laws v o *ᵥ M.basisVec hsize p =
      if RecordDatum.SubPos v (R.posOf p.1.1) o then M.basisVec hsize p else 0 := by
  have hv : SelWord.letters p.1.1 = v := p.1.2
  conv_lhs => rw [← ML.selAt_basisVec p]
  rw [Matrix.mulVec_mulVec, R.selAtO_mul_selAt laws]
  split_ifs
  · exact ML.selAt_basisVec p
  · exact Matrix.zero_mulVec _

end MultLines

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section ReadSplit

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {act : H → R.Perms → R.Perms}

/-- **The tensor steps of a wrap keep the support of the row in the middle**: a nonzero entry sits at a selected word
of the input that reads the far letter at its number moved back by the list `g`, then a selected word at which the row
has a nonzero entry, then the dual letter at its number. -/
theorem wrapOuter_support_of (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ lR : H) (g : R.Perms) (fa da : Fin n) (uX : List (Fin n))
    (i : Fin (readers fa)) (j : Fin (readers da)) (c c₂ : Fin M.blocks) (G : M.PRow) (Q : SelWord R → Prop)
    (hG : ∀ p o q, G p o q ≠ 0 → Q p.2.1.1)
    (p : Σ w : List (Fin R.letters), M.BasisIdx w) (o q : M.UnitIdx)
    (hne : wrapOuter ML T mat A readers hreaders ρ lR g fa da uX i j c c₂ G p o q ≠ 0) :
    ∃ σ : SelWord R, p.2.1.1 = T.selWord readers hreaders
        (T.moveSel readers hreaders g⁻¹ (leftLift T.σ [fa] lR) [⟨fa, i⟩]) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ++
      (σ ++ [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j]) ∧ Q σ ∧
      SelWord.letters σ = T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ)) := by
  rw [wrapOuter_apply] at hne
  simp only [Finset.sum_apply] at hne
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨w', r⟩ := p
  have hw : w' = T.word [fa] (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ++
      T.word (uX ++ [da]) (leftLift T.σ (uX ++ [da]) ρ) := by
    by_contra hw
    unfold MoritaLines.tensP at hb
    simp only [hw, ↓reduceDIte] at hb
    exact hb rfl
  subst hw
  obtain ⟨m, h₁, h₂⟩ := MultLines.tensP_ne_zero_pair b _ _ r o q hb
  have ht : (leftLift T.σ [fa] lR)⁻¹ * leftLift T.σ ([fa] ++ (uX ++ [da])) ρ = lR⁻¹ * leftLift T.σ (uX ++ [da]) ρ := by
    rw [leftLift_append]
    simp only [leftLift, _root_.mul_inv_rev]
    group
  unfold wrapFar at h₁
  have hfar := T.mrow_typedVal_id_support (S := S) (mat := mat) ML hA hT hR
    (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) lR [fa] (leftLift T.σ [fa] lR) rfl (1 : R.Perms) rfl g
    (lR⁻¹ * leftLift T.σ (uX ++ [da]) ρ) ht [⟨fa, i⟩] rfl rfl b _ o ⟨b, m⟩ h₁
  generalize hP₂ : (⟨T.word (uX ++ [da]) (leftLift T.σ (uX ++ [da]) ρ),
    M.pairRight (M.pairOfBasis r) ⟨0, hsize _⟩⟩ : Σ w : List (Fin R.letters), M.BasisIdx w) = P₂ at h₂
  obtain ⟨w₂, r₂⟩ := P₂
  have hw₂ : w₂ = T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ)) ++ T.word [da] (leftLift T.σ [da] ρ) := by
    by_contra hw₂
    unfold MoritaLines.tensP at h₂
    simp only [hw₂, ↓reduceDIte] at h₂
    exact h₂ rfl
  subst hw₂
  obtain ⟨m', hGm, h₃⟩ := MultLines.tensP_ne_zero_pair c₂ _ _ r₂ _ q h₂
  unfold wrapDual at h₃
  have hdual := mrow_one_support ML (wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j)
    (wd := T.word [da] (leftLift T.σ [da] ρ)) rfl c _ ⟨c₂, m'⟩ q h₃
  refine ⟨(M.pairOfBasis r₂).1.1, ?_, hG _ _ _ hGm, (M.pairOfBasis r₂).1.2⟩
  have hr1 : r.1.1 = (M.pairOfBasis r).1.1 ++ (M.pairOfBasis r).2.1.1 :=
    (congrArg (fun p : M.BasisIdx (T.word [fa] (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ++
      T.word (uX ++ [da]) (leftLift T.σ (uX ++ [da]) ρ)) => p.1.1) (M.basisOfPair_pairOfBasis r)).symm
  have hr2 : (M.pairOfBasis r).2.1.1 = r₂.1.1 :=
    congrArg (fun P : Σ w : List (Fin R.letters), M.BasisIdx w => P.2.1.1) hP₂
  have hr3 : r₂.1.1 = (M.pairOfBasis r₂).1.1 ++ (M.pairOfBasis r₂).2.1.1 :=
    (congrArg (fun p : M.BasisIdx (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ)) ++
      T.word [da] (leftLift T.σ [da] ρ)) => p.1.1) (M.basisOfPair_pairOfBasis r₂)).symm
  change r.1.1 = _
  rw [hr1, hr2, hr3]
  exact congrArg₂ (· ++ ·) hfar (congrArg (_ ++ ·) hdual)

/-- **A gate followed by readers**, the product `E Γ'` of matrices. -/
def readsThen {α β : Type} [Fintype α] (E : Matrix α α L.K) (Γ' : Matrix α β L.K) : Matrix α β L.K := E * Γ'

/-- **A map followed on its input by readers**, the product `V E` of matrices. -/
def thenReads {α β : Type} [Fintype β] (V : Matrix α β L.K) (E : Matrix β β L.K) : Matrix α β L.K := V * E

variable (M) in
open Classical in
/-- **The restriction of a probe row to the selected words of its input satisfying a predicate.** -/
def rowsOn (Q : SelWord R → Prop) : M.PRow →ₗ[L.K] M.PRow where
  toFun G := fun p o q => if Q p.2.1.1 then G p o q else 0
  map_add' G G' := by
    funext p o q
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a G := by
    funext p o q
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

open Classical in
theorem rowsOn_apply (Q : SelWord R → Prop) (G : M.PRow) (p : Σ w : List (Fin R.letters), M.BasisIdx w)
    (o q : M.UnitIdx) : rowsOn M Q G p o q = if Q p.2.1.1 then G p o q else 0 := rfl

open Classical in
/-- **The tensor steps of a wrap after the restriction of the row**: the tensor steps of the row, restricted to the
selected words of the input whose middle satisfies the predicate. -/
theorem wrapOuter_rowsOn (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ lR : H) (g : R.Perms) (fa da : Fin n) (uX : List (Fin n))
    (i : Fin (readers fa)) (j : Fin (readers da)) (c c₂ : Fin M.blocks) (G : M.PRow) (Q Qf : SelWord R → Prop)
    (hQf : ∀ σ : SelWord R, SelWord.letters σ = T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ)) →
      (Qf (T.selWord readers hreaders (T.moveSel readers hreaders g⁻¹ (leftLift T.σ [fa] lR) [⟨fa, i⟩])
        (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ++ (σ ++ [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j])) ↔
        Q σ))
    (p : Σ w : List (Fin R.letters), M.BasisIdx w) (o q : M.UnitIdx) :
    wrapOuter ML T mat A readers hreaders ρ lR g fa da uX i j c c₂ (rowsOn M Q G) p o q =
      if Qf p.2.1.1 then wrapOuter ML T mat A readers hreaders ρ lR g fa da uX i j c c₂ G p o q else 0 := by
  have hsplit : wrapOuter ML T mat A readers hreaders ρ lR g fa da uX i j c c₂ G =
      wrapOuter ML T mat A readers hreaders ρ lR g fa da uX i j c c₂ (rowsOn M Q G) +
        wrapOuter ML T mat A readers hreaders ρ lR g fa da uX i j c c₂ (G - rowsOn M Q G) := by
    rw [← map_add, add_sub_cancel]
  split_ifs with hq
  · rw [hsplit, Pi.add_apply, Pi.add_apply, Pi.add_apply, left_eq_add]
    by_contra hne
    obtain ⟨σ, hs, hnQ, hlet⟩ := wrapOuter_support_of hA hT hR ρ lR g fa da uX i j c c₂ (G - rowsOn M Q G)
      (fun σ => ¬ Q σ) (fun p o q h hQ => h (by simp [rowsOn_apply, hQ])) p o q hne
    rw [hs] at hq
    exact hnQ ((hQf σ hlet).mp hq)
  · by_contra hne
    obtain ⟨σ, hs, hQ, hlet⟩ := wrapOuter_support_of hA hT hR ρ lR g fa da uX i j c c₂ (rowsOn M Q G)
      Q (fun p o q h => by
        by_contra hQ
        exact h (by simp [rowsOn_apply, hQ])) p o q hne
    apply hq
    rw [hs]
    exact (hQf σ hlet).mpr hQ

open Classical in
/-- **`Ω` of a gate ending with readers at some positions of its output** (Lemma 14.51): it is `Ω` of the gate
without the readers at the restriction of the row to the selected words whose middle agrees with the positions. -/
theorem wrapMap_selAtO_mul (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ lR : H) (g : R.Perms) (fa da : Fin n) (uX : List (Fin n))
    (i : Fin (readers fa)) (j : Fin (readers da)) (c c₂ : Fin M.blocks) {Pw : List (Fin R.letters)}
    (Γ' : Matrix (R.Reg × WordIdx R.letterDim (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)))
      (R.Reg × WordIdx R.letterDim Pw) L.K) (o : ℕ → Option ℕ) (Q : SelWord R → Prop)
    (hQ : ∀ σ : SelWord R, SelWord.letters σ = T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ)) →
      (SubPos (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))
        (R.posOf (T.selWord readers hreaders (T.moveSel readers hreaders g⁻¹ (leftLift T.σ [fa] lR) [⟨fa, i⟩])
          (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ++ (σ ++ [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j])))
        o ↔ Q σ))
    (G : M.PRow) :
    wrapMap ML T mat A readers hreaders
        (ML.lmatM (readsThen (R.selAtO laws (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)) o)
          Γ')) ρ lR g fa da uX i j c c₂ G =
      wrapMap ML T mat A readers hreaders (ML.lmatM Γ') ρ lR g fa da uX i j c c₂ (rowsOn M Q G) := by
  rw [wrapMap_apply, wrapMap_apply]
  funext ⟨u', p⟩ o' q'
  unfold MoritaLines.compP
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [wrapOuter_rowsOn hA hT hR ρ lR g fa da uX i j c c₂ G Q
    (fun s => SubPos (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)) (R.posOf s) o) hQ]
  by_cases hu : u' = Pw
  · subst hu
    rw [ML.lmatM_mk, ML.lmatM_mk]
    have hb : ML.basisRow (readsThen (R.selAtO laws
        (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)) o) Γ') p r =
        if SubPos (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)) (R.posOf r.1.1) o then
          ML.basisRow Γ' p r else 0 := by
      unfold MultLines.basisRow readsThen
      rw [← Matrix.mulVec_mulVec, ML.basisCoef_selAtO]
    rw [hb]
    split_ifs <;> simp
  · have h0 : ∀ V : Matrix (R.Reg × WordIdx R.letterDim (T.word ([fa] ++ (uX ++ [da]))
        (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))) (R.Reg × WordIdx R.letterDim Pw) L.K,
        ML.lmatM V ⟨u', p⟩ ⟨_, r⟩ = 0 := fun V => by
      unfold MultLines.lmatM
      exact dite_eq_right hu
    rw [h0, h0, mul_zero, mul_zero]

/-- **The positions of a selected word of a wrap**: after the far letter, the positions of the middle; a reading of
the middle at the optional positions moved by one, with the far and the dual letter unread. -/
theorem subPos_wrap_iff (F σ : SelWord R) (d : Σ b : Fin R.letters, Fin (R.readerCount b)) (hF : F.length = 1)
    (W U : List (Fin R.letters)) (hW : W.length = U.length + 2) (hσ : σ.length = U.length) (o : ℕ → Option ℕ)
    (h0 : o 0 = none) (hl : o (U.length + 1) = none) :
    SubPos W (R.posOf (F ++ (σ ++ [d]))) o ↔ SubPos U (R.posOf σ) (fun k => o (k + 1)) := by
  have hpos : ∀ k < σ.length, R.posOf (F ++ (σ ++ [d])) (k + 1) = R.posOf σ k := by
    intro k hk
    unfold RecordDatum.posOf
    rw [List.getElem?_append_right (by omega), show k + 1 - F.length = k by omega,
      List.getElem?_append_left hk]
  constructor
  · intro h k hk
    have := h (k + 1) (by omega)
    rwa [hpos k (by omega)] at this
  · intro h k hk
    rcases k with _ | k
    · exact Or.inl h0
    · by_cases hk' : k < U.length
      · have := h k hk'
        rwa [hpos k (by omega)]
      · have e : k = U.length := by omega
        subst e
        exact Or.inl hl

/-- The readers at optional positions commute with the left action, in the coordinates of the untyped word. -/
theorem leftMul_kron_one_submatrix {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (f : Y ≃ Z) (x : R.Reg → L.K) :
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Z Z L.K)).submatrix (Equiv.prodCongr (Equiv.refl _) f)
      (Equiv.prodCongr (Equiv.refl _) f) = leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K) := by
  ext ⟨a, y⟩ ⟨b, y'⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, f.injective.eq_iff]

open Classical in
/-- **The restriction to the selected words agreeing with optional positions keeps the space `𝓜` of the station**:
the restricted row is the row of the map followed by the readers at the positions, a map of bimodules with the same
twist. -/
theorem rowsOn_mem_stationSpace (hA : TwistLaws R A act) (ρ₂ : H) {uX wX : List (Fin n)} (tX : TSel readers)
    (htX : tX.letters = wX) (g : R.Perms) (c₂ : Fin M.blocks) (o' : ℕ → Option ℕ) {G : M.PRow}
    (hG : G ∈ stationSpace ML T A readers hreaders ρ₂ uX wX tX htX g c₂) :
    rowsOn M (fun σ => SubPos (T.word uX (leftLift T.σ uX ρ₂)) (R.posOf σ) o') G ∈
      stationSpace ML T A readers hreaders ρ₂ uX wX tX htX g c₂ := by
  obtain ⟨U, hUr, hUt, rfl⟩ := hG
  set e := Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv uX (leftLift T.σ uX ρ₂)) with he
  set E := R.selAtO laws (T.word uX (leftLift T.σ uX ρ₂)) o' with hE
  set e' := Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv uX (leftLift T.σ uX ρ₂)).symm with he'
  let Eu : Matrix (R.Reg × WordIdx T.dim uX) (R.Reg × WordIdx T.dim uX) L.K := E.submatrix e' e'
  have hview : ∀ z, passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) uX (leftLift T.σ uX ρ₂)) z =
      (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word uX (leftLift T.σ uX ρ₂))) z).submatrix
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv uX (leftLift T.σ uX ρ₂)).symm)
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv uX (leftLift T.σ uX ρ₂)).symm) := by
    intro z
    rw [WordLines.passRightAct_wordPassage_view (laws := laws) T uX _ z, Matrix.submatrix_submatrix]
    ext ⟨a, y⟩ ⟨b, y'⟩
    simp
  have hEu : RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) uX (leftLift T.σ uX ρ₂))
      (wordPassageAt T.σ (T.passage laws) uX (leftLift T.σ uX ρ₂)) Eu :=
    RightLin.reindex (T.wordEquiv uX (leftLift T.σ uX ρ₂)).symm (T.wordEquiv uX (leftLift T.σ uX ρ₂)).symm
      hview hview (R.selAtO_rightLin laws _ o')
  have hcomm : ∀ x, Eu * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim uX) (WordIdx T.dim uX) L.K)) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim uX) (WordIdx T.dim uX) L.K)) * Eu := by
    intro x
    have hk := leftMul_kron_one_submatrix (laws := laws) (T.wordEquiv uX (leftLift T.σ uX ρ₂)).symm x
    have h := R.selAtO_leftLinear laws (T.word uX (leftLift T.σ uX ρ₂)) o' x
    rw [← hk]
    change E.submatrix e' e' * _ = _ * E.submatrix e' e'
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← h]
  refine ⟨thenReads U Eu, fun z => ?_, fun x => ?_, ?_⟩
  · unfold thenReads
    rw [Matrix.mul_assoc, hEu z, ← Matrix.mul_assoc, hUr z, Matrix.mul_assoc]
  · unfold thenReads
    rw [Matrix.mul_assoc, hcomm x, ← Matrix.mul_assoc, hUt x, Matrix.mul_assoc]
  · have ht : typedOf T A (leftLift T.σ uX ρ₂) ρ₂ (thenReads U Eu) 1 1 =
        thenReads (typedOf T A (leftLift T.σ uX ρ₂) ρ₂ U 1 1) E := by
      rw [typedOf_one (laws := laws) T A hA, typedOf_one (laws := laws) T A hA]
      unfold thenReads
      rw [← Matrix.submatrix_mul_equiv U Eu _ e]
      congr 1
      change (E.submatrix e' e').submatrix e e = E
      rw [Matrix.submatrix_submatrix]
      ext ⟨a, y⟩ ⟨b, y'⟩
      simp [e, e']
    rw [ht]
    funext ⟨w, p⟩ o q
    rw [rowsOn_apply]
    by_cases hw : w = T.word uX (leftLift T.σ uX ρ₂)
    · subst hw
      rw [ML.mrow_mk, ML.mrow_mk]
      have hb : ∀ r, ML.basisRow (thenReads (typedOf T A (leftLift T.σ uX ρ₂) ρ₂ U 1 1) E) p r =
          if SubPos (T.word uX (leftLift T.σ uX ρ₂)) (R.posOf p.1.1) o' then
            ML.basisRow (typedOf T A (leftLift T.σ uX ρ₂) ρ₂ U 1 1) p r else 0 := by
        intro r
        unfold MultLines.basisRow thenReads
        rw [← Matrix.mulVec_mulVec, ML.selAtO_basisVec]
        split_ifs
        · rfl
        · rw [Matrix.mulVec_zero, ML.basisCoef_zero]
      simp only [hb]
      split_ifs <;> rfl
    · have h0 : ∀ V : Matrix (R.Reg × WordIdx R.letterDim (T.word wX (leftLift T.σ wX ρ₂)))
          (R.Reg × WordIdx R.letterDim (T.word uX (leftLift T.σ uX ρ₂))) L.K,
          ML.mrow V (T.selWord readers hreaders tX (leftLift T.σ wX ρ₂)) (T.letters_selWord readers hreaders tX _ htX)
            c₂ ⟨w, p⟩ o q = 0 := fun V => ML.mrow_other _ _ _ c₂ ⟨w, p⟩ hw o q
      rw [h0, h0]
      simp

open Classical in
/-- **Rule 2 at a gate ending with readers on the port of the wrapped disc** (Lemma 14.51): when `Ω` of the gate
without the readers is injective or zero on the space `𝓜` of the station, the value of the wrap does not vanish
exactly when `Ω` of the gate without the readers does not vanish on `𝓜` and the restriction of the row `y` of the
wrapped disc to the selected words of its port agreeing with the readers does not vanish. -/
theorem wrapMap_selAtO_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {uX wX : List (Fin n)} (fa da : Fin n)
    (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX) (g : R.Perms)
    (c c₂ : Fin M.blocks) {Pw : List (Fin R.letters)}
    (Γ' : Matrix (R.Reg × WordIdx R.letterDim (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)))
      (R.Reg × WordIdx R.letterDim Pw) L.K) (o : ℕ → Option ℕ) (h0 : o 0 = none) (hl : o (uX.length + 1) = none)
    (hd : Set.InjOn (wrapMap ML T mat A readers hreaders (ML.lmatM Γ') ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j
        c c₂) (stationSpace ML T A readers hreaders (leftLift T.σ [da] ρ) uX wX tX htX g c₂) ∨
      ∀ z ∈ stationSpace ML T A readers hreaders (leftLift T.σ [da] ρ) uX wX tX htX g c₂,
        wrapMap ML T mat A readers hreaders (ML.lmatM Γ') ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂ z = 0)
    {y : M.PRow} (hy : y ∈ stationSpace ML T A readers hreaders (leftLift T.σ [da] ρ) uX wX tX htX g c₂) :
    wrapMap ML T mat A readers hreaders
        (ML.lmatM (readsThen (R.selAtO laws (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)) o)
          Γ')) ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂ y ≠ 0 ↔
      (∃ z ∈ stationSpace ML T A readers hreaders (leftLift T.σ [da] ρ) uX wX tX htX g c₂,
        wrapMap ML T mat A readers hreaders (ML.lmatM Γ') ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂ z ≠ 0) ∧
      rowsOn M (fun σ => SubPos (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ))) (R.posOf σ)
        (fun k => o (k + 1))) y ≠ 0 := by
  rw [wrapMap_selAtO_mul hA hT hR ρ _ g fa da uX i j c c₂ Γ' o
    (fun σ => SubPos (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ))) (R.posOf σ) (fun k => o (k + 1)))
    (fun σ hσ => subPos_wrap_iff _ σ _ rfl
    (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))
    (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ)))
    (by rw [T.length_word, T.length_word]; simp)
    (by rw [← hσ]; simp [SelWord.letters])
    o h0 (by rw [T.length_word]; exact hl))]
  have hyQ := rowsOn_mem_stationSpace hA (leftLift T.σ [da] ρ) tX htX g c₂ (fun k => o (k + 1)) hy
  constructor
  · intro h
    exact ⟨⟨_, hyQ, h⟩, fun h0' => h (by rw [h0', map_zero])⟩
  · rintro ⟨⟨z, hz, hΩz⟩, hy0⟩
    rcases hd with hinj | hzero
    · intro h0'
      exact hy0 (hinj hyQ (Submodule.zero_mem _) (h0'.trans (map_zero _).symm))
    · exact absurd (hzero z hz) hΩz

/-- **`Ω` of a wrap is injective on the rows of `𝓜` at the selected words satisfying a predicate** (Lemma 14.51): the
form of `wrapMap_injOn` for a gate that kills no nonzero row reading the far letter at its number moved back by `g`,
then a selected word satisfying the predicate, then the dual letter at its number. -/
theorem wrapMap_injOn_rowsOn (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {uX wX : List (Fin n)}
    (fa da : Fin n) (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX)
    (g : R.Perms) (Q : SelWord R → Prop) (Γ : M.LMat)
    (hinj : ∀ G : M.PRow, (∀ r o q, G ⟨T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++
        (uX ++ [da])) ρ), r⟩ o q ≠ 0 →
        ∃ σ : SelWord R, r.1.1 = T.selWord readers hreaders (T.moveSel readers hreaders g⁻¹
          (leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ)) [⟨fa, i⟩]) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ++
          (σ ++ [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j]) ∧ Q σ) →
      M.compP (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)) Γ G = 0 →
      ∀ r o q, G ⟨T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ), r⟩ o q = 0)
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ),
      M.isLine x.1)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin (R.readerCount b)) c, ∃ c', 0 < M.mult b i c c') (c c₂ : Fin M.blocks)
    (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j] c = some c₂) :
    Set.InjOn (wrapMap ML T mat A readers hreaders Γ ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂)
      {G | G ∈ stationSpace ML T A readers hreaders (leftLift T.σ [da] ρ) uX wX tX htX g c₂ ∧ rowsOn M Q G = G} := by
  have hsplit := T.selWord_outer_split readers hreaders ρ fa da i j tX htX
  have hlines := fun x hx => hl x (hsplit ▸ hx)
  obtain ⟨b, hb⟩ := leftOf_lines_total hrow _ hl c
  rw [hsplit, MoritaLines.leftOf_append, MoritaLines.leftOf_append] at hb
  change ((M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j] c).bind
    (M.leftOf (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ))))).bind
      (M.leftOf [wrapSlot T readers hreaders (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa i]) = some b at hb
  rw [hc₂] at hb
  rcases hc₁ : M.leftOf (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ))) c₂ with _ | c₁
  · rw [Option.bind_some, hc₁] at hb
    exact absurd hb (by simp)
  rw [Option.bind_some, hc₁, Option.bind_some] at hb
  have hc₁' : M.leftOf (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
      [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j]) c = some c₁ := by
    rw [MoritaLines.leftOf_append, hc₂]
    exact hc₁
  have evX : (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ))).letters =
      T.word wX (leftLift T.σ wX (leftLift T.σ [da] ρ)) := T.letters_selWord readers hreaders tX _ htX
  have ev₂ : SelWord.letters (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
      [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j]) =
        T.word (wX ++ [da]) (leftLift T.σ (wX ++ [da]) ρ) := by
    rw [SelWord.letters_append, evX, T.word_append' wX [da] _ (leftLift T.σ [da] ρ)
      (wordPerm_mul_leftLift_append T.σ wX [da] ρ).symm, leftLift_append]
    rfl
  have ev₁ : SelWord.letters [wrapSlot T readers hreaders (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa i] =
      T.word [fa] (leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ)) := by
    rw [← leftLift_append]
    rfl
  have evF : SelWord.letters ([wrapSlot T readers hreaders (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa i] ++
      (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
        [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j])) =
      T.word ([fa] ++ (wX ++ [da])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) := by
    rw [← hsplit]
    exact T.letters_selWord readers hreaders _ _ (wrapFront_letters readers fa da i j tX htX)
  have hlF : ∀ x ∈ [wrapSlot T readers hreaders (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa i], M.isLine x.1 :=
    fun x hx => hlines x (List.mem_append_left _ hx)
  have hlR : ∀ x ∈ T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
      [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j], M.isLine x.1 :=
    fun x hx => hlines x (List.mem_append_right _ hx)
  -- the identities of the two letters
  have h1d : R.TwistedBy laws (R.slotAction 1 * A (nodeTwist T.σ [da] [da] ρ))
      (1 : Matrix (R.Reg × WordIdx T.dim [da]) (R.Reg × WordIdx T.dim [da]) L.K) := by
    rw [nodeTwist_self, laws.slotAction_one, hA.one, Matrix.mul_one]
    intro x
    simp
  have h1f : RightLin (R.regAlgebra laws)
      (wordPassageAt T.σ (T.passage laws) [fa] (leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ)))
      (wordPassageAt T.σ (T.passage laws) [fa] (leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ)))
      (1 : Matrix (R.Reg × WordIdx T.dim [fa]) (R.Reg × WordIdx T.dim [fa]) L.K) := fun z => by simp
  have hlin' : leftLift T.σ ([fa] ++ (uX ++ [da])) ρ * (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹ =
      leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ) := by
    simp only [leftLift, nodeTwist, wordPerm_append]
    group
  have hker : ∀ G ∈ stationSpace ML T A readers hreaders (leftLift T.σ [da] ρ) uX wX tX htX g c₂,
      rowsOn M Q G = G →
      wrapMap ML T mat A readers hreaders Γ ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂ G = 0 → G = 0 := by
    rintro G ⟨U, hUr, hUt, rfl⟩ hfix h0
    -- the gate kills no row of the wrap
    have hO : wrapOuter ML T mat A readers hreaders ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂
        (ML.mrow (typedOf T A (leftLift T.σ uX (leftLift T.σ [da] ρ)) (leftLift T.σ [da] ρ) U 1 1)
          (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)))
          (T.letters_selWord readers hreaders tX _ htX) c₂) = 0 := by
      have hr := hinj _ (fun r o q hne => by
        obtain ⟨σ, hs, hq, -⟩ := wrapOuter_support_of hA hT hR ρ _ g fa da uX i j c c₂ _ Q
          (fun p o' q' h => by
            rw [← hfix] at h
            by_contra hQ
            exact h (by simp [rowsOn_apply, hQ])) ⟨_, r⟩ o q hne
        exact ⟨σ, hs, hq⟩) h0
      funext p o q
      obtain ⟨w, r⟩ := p
      by_cases hw : w = T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)
      · subst hw
        exact hr r o q
      · rw [wrapOuter_apply]
        simp only [Finset.sum_apply, Pi.zero_apply]
        refine Finset.sum_eq_zero fun b _ => ?_
        unfold MoritaLines.tensP
        rw [dite_eq_right_iff]
        intro he
        apply absurd _ hw
        refine he.trans ?_
        have hwd := T.word_tensorIn [fa] (uX ++ [da]) ρ 1
        simp only [mul_one] at hwd
        exact hwd.symm
    -- the map beside the dual letter and its twist
    have hit : R.TwistedBy laws (R.slotAction g * A (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ))
        (tensU laws T ρ U (1 : Matrix (R.Reg × WordIdx T.dim [da]) (R.Reg × WordIdx T.dim [da]) L.K)) := by
      have h := tensU_twistedBy T A hA hT ρ U 1 _ 1 hUt h1d
      rw [nodeTwist_self, laws.slotAction_one, hA.one, Matrix.mul_one, Matrix.mul_one] at h
      rwa [T.nodeTwist_append_right uX wX [da] ρ]
    -- the tensor step with the dual letter
    have h4 : M.tensP hsize (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ))) (T.word [da] (leftLift T.σ [da] ρ)) c₂
        (ML.mrow (typedOf T A (leftLift T.σ uX (leftLift T.σ [da] ρ)) (leftLift T.σ [da] ρ) U 1 1)
          (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)))
          (T.letters_selWord readers hreaders tX _ htX) c₂)
        (wrapDual ML T readers hreaders ρ da j c) =
        ML.mrow (typedOf T A (leftLift T.σ (uX ++ [da]) ρ) ρ (tensU laws T ρ U (1 : Matrix
            (R.Reg × WordIdx T.dim [da]) (R.Reg × WordIdx T.dim [da]) L.K)) 1 1)
          (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
            [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j]) ev₂ c := by
      rw [mrow_typedOf_lin_congr ML T A (mul_one (leftLift T.σ (uX ++ [da]) ρ)).symm,
        mrow_typedOf_tensor ML T A hA hT ρ U 1 1 hUr h1d 1 1 _ _ evX rfl
          (fun x hx => hlR x (List.mem_append_left _ hx)) (fun x hx => hlR x (List.mem_append_right _ hx)) ev₂ c c₂
          hc₂]
      have hlinX : leftLift T.σ (uX ++ [da]) ρ * 1 = leftLift T.σ uX (leftLift T.σ [da] ρ) := by
        rw [mul_one, leftLift_append]
      have hlinD : leftLift T.σ [da] ρ * 1 = leftLift T.σ [da] ρ := mul_one _
      rw [hlinX, hlinD, nodeTwist_self, RecordDatum.act_one_right laws hA, mul_one, mul_one,
        typedOf_id_one (laws := laws) T A hA ρ [da]]
      rfl
    -- the tensor steps of the wrap are the row of the identities around the map
    have h6 : wrapOuter ML T mat A readers hreaders ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂
        (ML.mrow (typedOf T A (leftLift T.σ uX (leftLift T.σ [da] ρ)) (leftLift T.σ [da] ρ) U 1 1)
          (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)))
          (T.letters_selWord readers hreaders tX _ htX) c₂) =
        ML.mrow (typedOf T A (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ρ (tensU laws T ρ (1 : Matrix
            (R.Reg × WordIdx T.dim [fa]) (R.Reg × WordIdx T.dim [fa]) L.K) (tensU laws T ρ U (1 : Matrix
                (R.Reg × WordIdx T.dim [da]) (R.Reg × WordIdx T.dim [da]) L.K))) 1 1)
          ([wrapSlot T readers hreaders (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa i] ++
            (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
              [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j])) evF c := by
      have hYsupp : ∀ p o q, M.tensP hsize (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ)))
          (T.word [da] (leftLift T.σ [da] ρ)) c₂
          (ML.mrow (typedOf T A (leftLift T.σ uX (leftLift T.σ [da] ρ)) (leftLift T.σ [da] ρ) U 1 1)
            (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)))
            (T.letters_selWord readers hreaders tX _ htX) c₂)
          (wrapDual ML T readers hreaders ρ da j c) p o q ≠ 0 → o.1 = c₁ := by
        refine tensP_left_block _ _ _ c₁ _ _ fun p o q hne => ?_
        obtain ⟨-, hq, hb'⟩ := ML.mrow_ne_zero _ _ _ c₂ p o q hne
        rw [hq, hc₁] at hb'
        exact (Option.some.inj hb').symm
      rw [wrapOuter_apply, sum_tensP_of_left _ _ _ _ c₁ hYsupp, h4,
        mrow_typedOf_lin_congr ML T A (mul_one (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)).symm,
        mrow_typedOf_tensor ML T A hA hT ρ (1 : Matrix (R.Reg × WordIdx T.dim [fa]) (R.Reg × WordIdx T.dim [fa]) L.K)
            (tensU laws T ρ U (1 : Matrix (R.Reg × WordIdx T.dim [da])
                (R.Reg × WordIdx T.dim [da]) L.K)) g h1f hit 1 1 _ _ ev₁ ev₂ hlF hlR evF c c₁ hc₁']
      refine (tensP_congr_words (by rw [mul_one]) (by rw [mul_one]) _ _ _).trans
        (congrArg₂ (M.tensP hsize _ _ c₁) ?_ ?_)
      · unfold wrapFar
        have hid : T.typedVal laws mat A readers hreaders (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)
            (leftLift T.σ (wX ++ [da]) ρ) (Expr.id (S := S) [fa]) (1 : R.Perms) g
            ((leftLift T.σ (wX ++ [da]) ρ)⁻¹ * leftLift T.σ (uX ++ [da]) ρ) =
            typedOf T A (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) (leftLift T.σ (wX ++ [da]) ρ)
              (1 : Matrix (R.Reg × WordIdx T.dim [fa]) (R.Reg × WordIdx T.dim [fa]) L.K) g
              ((leftLift T.σ (wX ++ [da]) ρ)⁻¹ * leftLift T.σ (uX ++ [da]) ρ) := by
          unfold LiftedLetters.typedVal typedOf
          rw [T.unitL_id (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA _ [fa]
            (1 : R.Perms) rfl]
        rw [hid, RecordDatum.act_one_right laws hA, mul_one, mul_one, mul_one]
        unfold nodeTwist
        exact ML.mrow_congr_sel _ (by rw [leftLift_append T.σ [fa] (wX ++ [da]) ρ]) _ _ c₁
      · exact (mrow_typedOf_lin_congr ML T A (mul_one _) _ _ _ _ _ _ _).symm
    -- after the inverse input list: the far identity and a left linear rest
    have h2 : R.TwistedBy laws 1 (typedOf T A (leftLift T.σ (uX ++ [da]) ρ) ρ (tensU laws T ρ U (1 : Matrix
        (R.Reg × WordIdx T.dim [da]) (R.Reg × WordIdx T.dim [da]) L.K)) 1 1 *
        T.twistMat A (uX ++ [da]) (leftLift T.σ (uX ++ [da]) ρ)
          (leftLift T.σ (uX ++ [da]) ρ * (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹)
          (act (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹ g⁻¹) (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹) := by
      rw [← typedOf_eq_mul_twistMat (laws := laws) T A hA]
      exact typedOf_twistedBy_one T A hA _ ρ _ _ hit _ _ (LiftedLetters.storedList_mul_inv (laws := laws) hA g _)
    have h5 : ML.mrow (typedOf T A (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ρ
          (tensU laws T ρ (1 : Matrix (R.Reg × WordIdx T.dim [fa]) (R.Reg × WordIdx T.dim [fa]) L.K) (tensU laws T ρ U
              (1 : Matrix (R.Reg × WordIdx T.dim [da]) (R.Reg × WordIdx T.dim [da]) L.K))) 1 1 *
          T.twistMat A ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)
            (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ * (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹)
            (act (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹ g⁻¹) (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹)
          ([wrapSlot T readers hreaders (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa i] ++
            (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
              [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j])) evF c =
        M.tensP hsize (T.word [fa] (leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ)))
          (T.word (uX ++ [da]) (leftLift T.σ (uX ++ [da]) ρ * (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹)) c₁
          (ML.mrow (1 : Matrix
            (R.Reg × WordIdx R.letterDim (T.word [fa] (leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ))))
            (R.Reg × WordIdx R.letterDim (T.word [fa] (leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ)))) L.K)
            [wrapSlot T readers hreaders (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa i] ev₁ c₁)
          (ML.mrow (typedOf T A (leftLift T.σ (uX ++ [da]) ρ) ρ (tensU laws T ρ U (1 : Matrix
              (R.Reg × WordIdx T.dim [da]) (R.Reg × WordIdx T.dim [da]) L.K)) 1 1 *
            T.twistMat A (uX ++ [da]) (leftLift T.σ (uX ++ [da]) ρ)
              (leftLift T.σ (uX ++ [da]) ρ * (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹)
              (act (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹ g⁻¹) (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹)
            (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
              [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j]) ev₂ c) := by
      rw [← typedOf_eq_mul_twistMat (laws := laws) T A hA, ← typedOf_eq_mul_twistMat (laws := laws) T A hA,
        mrow_typedOf_tensor ML T A hA hT ρ (1 : Matrix (R.Reg × WordIdx T.dim [fa]) (R.Reg × WordIdx T.dim [fa]) L.K)
            (tensU laws T ρ U (1 : Matrix (R.Reg × WordIdx T.dim [da])
                (R.Reg × WordIdx T.dim [da]) L.K)) g h1f hit _ _ _ _ ev₁ ev₂ hlF hlR evF c c₁ hc₁']
      have hh : g * act (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)
          (act (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹ g⁻¹) = 1 := by
        rw [RecordDatum.act_act laws hA, mul_inv_cancel, RecordDatum.one_act laws hA, mul_inv_cancel]
      refine (tensP_congr_words (congrArg (T.word [fa]) hlin') rfl _ _ _).trans
        (congrArg₂ (M.tensP hsize _ _ c₁) ?_ rfl)
      rw [hh, mul_inv_cancel, mrow_typedOf_lin_congr ML T A hlin',
        typedOf_id_one (laws := laws) T A hA (leftLift T.σ (wX ++ [da]) ρ) [fa]]
    -- the chain of kernels
    rw [h6] at hO
    have h5' := h5
    rw [(ML.mrow_mul_eq_zero_iff _ _ _ (T.twistMat_mul_inv (laws := laws) hA _ _ _ _ _) _ _ c).mpr hO] at h5'
    have hWK := (by
      by_contra hne
      exact ((ML.tensP_oneLeft_ne_zero_iff _ h2 _ ev₂ _ ev₁ c c₁ hc₁').mpr ⟨⟨b, hb⟩, hne⟩) h5'.symm :
      ML.mrow (typedOf T A (leftLift T.σ (uX ++ [da]) ρ) ρ (tensU laws T ρ U (1 : Matrix (R.Reg × WordIdx T.dim [da])
          (R.Reg × WordIdx T.dim [da]) L.K)) 1 1 *
        T.twistMat A (uX ++ [da]) (leftLift T.σ (uX ++ [da]) ρ)
          (leftLift T.σ (uX ++ [da]) ρ * (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹)
          (act (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹ g⁻¹) (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹)
        (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
          [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j]) ev₂ c = 0)
    have hW0 := (ML.mrow_mul_eq_zero_iff _ _ _ (T.twistMat_mul_inv (laws := laws) hA _ _ _ _ _) _ _ c).mp hWK
    rw [← h4] at hW0
    by_contra hne
    exact ((ML.tensP_oneRight_ne_zero_iff _ (typedOf_rightLin T A hA (leftLift T.σ [da] ρ) U hUr) _ _ _ rfl c c₂
      hc₂).mpr hne) hW0
  intro G hG G' hG' he
  rw [← sub_eq_zero]
  refine hker _ (Submodule.sub_mem _ hG.1 hG'.1) (by rw [map_sub, hG.2, hG'.2]) ?_
  rw [map_sub, he, sub_self]

/-- **The selected words read by the tensor steps of a wrap with the middle satisfying a predicate**: the far letter
at its number moved back by the list `g`, a selected word satisfying the predicate, then the dual letter at its
number. -/
def WrapSelQ (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
    (ρ : H) (uX wX : List (Fin n)) (fa da : Fin n) (i : Fin (readers fa)) (j : Fin (readers da)) (g : R.Perms)
    (Q : SelWord R → Prop)
    (s : SelOver R (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))) : Prop :=
  ∃ σ : SelWord R, s.1 = T.selWord readers hreaders (T.moveSel readers hreaders g⁻¹
    (leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ)) [⟨fa, i⟩]) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ++
    (σ ++ [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j]) ∧ Q σ

open Classical in
/-- The restriction of a row is idempotent. -/
theorem rowsOn_rowsOn (Q : SelWord R → Prop) (G : M.PRow) : rowsOn M Q (rowsOn M Q G) = rowsOn M Q G := by
  funext p o q
  simp only [rowsOn_apply]
  split_ifs <;> rfl

open Classical in
/-- **`Ω` reads only the rows at the selected words satisfying a predicate** when the summed readers of the selected
words of the wrap whose middle fails it kill the gate. -/
theorem wrapMap_eq_rowsOn (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {uX wX : List (Fin n)} (fa da : Fin n)
    (i : Fin (readers fa)) (j : Fin (readers da)) (g : R.Perms) (c c₂ : Fin M.blocks) {Pw : List (Fin R.letters)}
    (Γ : Matrix (R.Reg × WordIdx R.letterDim (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)))
      (R.Reg × WordIdx R.letterDim Pw) L.K) (Q : SelWord R → Prop)
    (hK : R.selOn laws _ (WrapSelQ T readers hreaders ρ uX wX fa da i j g (fun σ => ¬ Q σ)) * Γ = 0) (G : M.PRow) :
    wrapMap ML T mat A readers hreaders (ML.lmatM Γ) ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂ G =
      wrapMap ML T mat A readers hreaders (ML.lmatM Γ) ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂
        (rowsOn M Q G) := by
  rw [← sub_eq_zero, ← map_sub, wrapMap_apply]
  refine ML.compProgram_lmatM_eq_zero_of_kill Γ _ hK _ fun r o q hne => ?_
  obtain ⟨σ, hs, hq, -⟩ := wrapOuter_support_of hA hT hR ρ _ g fa da uX i j c c₂ (G - rowsOn M Q G)
    (fun σ => ¬ Q σ) (fun p o q h hQ => h (by simp [rowsOn_apply, hQ])) ⟨_, r⟩ o q hne
  exact ⟨σ, hs, hq⟩

open Classical in
/-- **`Ω` is injective or zero on the restricted rows of `𝓜`** (Lemma 14.51), from the range or the kill of the gate
for the summed readers of the selected words of the wrap whose middle satisfies the predicate. -/
theorem wrapMap_rowsOn_injOn_or_zero (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {uX wX : List (Fin n)} (fa da : Fin n)
    (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX) (g : R.Perms)
    {Pw : List (Fin R.letters)}
    (Γ : Matrix (R.Reg × WordIdx R.letterDim (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)))
      (R.Reg × WordIdx R.letterDim Pw) L.K) (Q : SelWord R → Prop)
    (hd : (∃ Z : Matrix (R.Reg × WordIdx R.letterDim Pw)
        (R.Reg × WordIdx R.letterDim (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))) L.K,
        R.selOn laws _ (WrapSelQ T readers hreaders ρ uX wX fa da i j g Q) * (Γ * Z) =
          R.selOn laws _ (WrapSelQ T readers hreaders ρ uX wX fa da i j g Q)) ∨
      R.selOn laws _ (WrapSelQ T readers hreaders ρ uX wX fa da i j g Q) * Γ = 0)
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ),
      M.isLine x.1)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin (R.readerCount b)) c, ∃ c', 0 < M.mult b i c c') (c c₂ : Fin M.blocks)
    (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j] c = some c₂) :
    Set.InjOn (wrapMap ML T mat A readers hreaders (ML.lmatM Γ) ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂)
        {G | G ∈ stationSpace ML T A readers hreaders (leftLift T.σ [da] ρ) uX wX tX htX g c₂ ∧ rowsOn M Q G = G} ∨
      ∀ z ∈ stationSpace ML T A readers hreaders (leftLift T.σ [da] ρ) uX wX tX htX g c₂, rowsOn M Q z = z →
        wrapMap ML T mat A readers hreaders (ML.lmatM Γ) ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂ z = 0 := by
  rcases hd with ⟨Z, hZ⟩ | hK
  · exact Or.inl (wrapMap_injOn_rowsOn hA hT hR ρ fa da i j tX htX g Q _
      (fun G hG h0 => ML.compProgram_lmatM_eq_zero_of_range Γ _ Z hZ G hG h0) hl hrow c c₂ hc₂)
  · refine Or.inr fun z _ hfix => ?_
    rw [wrapMap_apply]
    refine ML.compProgram_lmatM_eq_zero_of_kill Γ _ hK _ fun r o q hne => ?_
    obtain ⟨σ, hs, hq, -⟩ := wrapOuter_support_of hA hT hR ρ _ g fa da uX i j c c₂ z Q
      (fun p o' q' h => by
        rw [← hfix] at h
        by_contra hQ
        exact h (by simp [rowsOn_apply, hQ])) ⟨_, r⟩ o q hne
    exact ⟨σ, hs, hq⟩

open Classical in
/-- **Rule 2 at a gate reading the port of the wrapped disc** (Lemma 14.51, the value of the wrapped disc taken at the
current on its colour wires): when the gate kills the selected words of the wrap whose middle disagrees with the
readers `o'` of the port, and factors or is killed at those that agree, the value of the wrap does not vanish exactly
when `Ω` does not vanish on the restricted rows of `𝓜` and the restriction of the row `y` of the wrapped disc does
not vanish. -/
theorem wrapMap_rowsOn_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {uX wX : List (Fin n)} (fa da : Fin n)
    (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX) (g : R.Perms)
    {Pw : List (Fin R.letters)}
    (Γ : Matrix (R.Reg × WordIdx R.letterDim (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)))
      (R.Reg × WordIdx R.letterDim Pw) L.K) (o' : ℕ → Option ℕ)
    (hK : R.selOn laws _ (WrapSelQ T readers hreaders ρ uX wX fa da i j g
      (fun σ => ¬ SubPos (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ))) (R.posOf σ) o')) * Γ = 0)
    (hd : (∃ Z : Matrix (R.Reg × WordIdx R.letterDim Pw)
        (R.Reg × WordIdx R.letterDim (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))) L.K,
        R.selOn laws _ (WrapSelQ T readers hreaders ρ uX wX fa da i j g
          (fun σ => SubPos (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ))) (R.posOf σ) o')) * (Γ * Z) =
          R.selOn laws _ (WrapSelQ T readers hreaders ρ uX wX fa da i j g
            (fun σ => SubPos (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ))) (R.posOf σ) o'))) ∨
      R.selOn laws _ (WrapSelQ T readers hreaders ρ uX wX fa da i j g
        (fun σ => SubPos (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ))) (R.posOf σ) o')) * Γ = 0)
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ),
      M.isLine x.1)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin (R.readerCount b)) c, ∃ c', 0 < M.mult b i c c') (c c₂ : Fin M.blocks)
    (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j] c = some c₂)
    {y : M.PRow} (hy : y ∈ stationSpace ML T A readers hreaders (leftLift T.σ [da] ρ) uX wX tX htX g c₂) :
    wrapMap ML T mat A readers hreaders (ML.lmatM Γ) ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂ y ≠ 0 ↔
      (∃ z ∈ stationSpace ML T A readers hreaders (leftLift T.σ [da] ρ) uX wX tX htX g c₂,
        rowsOn M (fun σ => SubPos (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ))) (R.posOf σ) o') z = z ∧
        wrapMap ML T mat A readers hreaders (ML.lmatM Γ) ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂ z ≠ 0) ∧
      rowsOn M (fun σ => SubPos (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ))) (R.posOf σ) o') y ≠ 0 := by
  set Q : SelWord R → Prop := fun σ => SubPos (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ))) (R.posOf σ) o'
    with hQ
  rw [wrapMap_eq_rowsOn hA hT hR ρ fa da i j g c c₂ Γ Q hK y]
  have hyQ := rowsOn_mem_stationSpace hA (leftLift T.σ [da] ρ) tX htX g c₂ o' hy
  have hfix := rowsOn_rowsOn Q y
  rcases wrapMap_rowsOn_injOn_or_zero hA hT hR ρ fa da i j tX htX g Γ Q hd hl hrow c c₂ hc₂ with hinj | hzero
  · constructor
    · intro h
      exact ⟨⟨_, hyQ, hfix, h⟩, fun h0 => h (by rw [h0, map_zero])⟩
    · rintro ⟨-, hy0⟩ h0
      refine hy0 (hinj ⟨hyQ, hfix⟩ ⟨Submodule.zero_mem _, map_zero _⟩ (h0.trans (map_zero _).symm))
  · constructor
    · intro h
      exact absurd (hzero _ hyQ hfix) h
    · rintro ⟨⟨z, hz, hzf, hΩz⟩, -⟩
      exact absurd (hzero z hz hzf) hΩz

end ReadSplit

end SymPlGH.Paper.StepsDiscs
