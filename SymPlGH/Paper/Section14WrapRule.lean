module

public import SymPlGH.Paper.Section14DiscRules
public import SymPlGH.Even.Direct.Lifted.LiftedGateRange
public import SymPlGH.Evaluation.Odd.Record.StripDirections

/-!
# Rule 2: a wrap (Lemma 14.51)

A construction (C2) wraps a disc `Δ'` (port `uX`, front `wX`) by one factor: the term of the new disc is the gate of
the factor (the cup of the letter beside the port, with the crossings of the letter with the colour wires of the
port), followed by the term of `Δ'` between the two ends of the letter,
`T_Δ = (1_{fa} ⊗ T_{Δ'} ⊗ 1_{da}) ∘ gate`, `gate : P → [fa] ++ (uX ++ [da])`. Its front is that of `Δ'` between the
two ends of the letter, the far end `fa` with the number `i` and the dual end `da` with the number `j`.

* `wrapMap`: **the map `Ω`** of Rule 2 at the station `c` and the station `c₂` of `Δ'` (the image of `c` under the
  matching of the dual letter): the tensor step with the identity of the dual letter at `c₂`, the tensor steps with
  the identity of the far letter after the list `g` of `Δ'`, one for each left block (a direct sum over the left
  blocks, so that `Ω` does not depend on the front of `Δ'`), and the composite step with the gate. It is linear and
  determined by the gate, the two letters with their numbers, the port of `Δ'`, its list, the offsets and the
  stations.
* `rule2`: **Rule 2** (Lemma 14.51): `val_Δ(z, c) = Ω(val_{Δ'}(z, c₂))`.
* `wrapMap_injOn`: **`Ω` is injective** on the space spanned by the values at the station `c₂` of the discs with the
  port, front, numbers and list of `Δ'`, when the gate covers the readers of its output at the numbers of the two
  ends (the cup of a numbered letter is a nonzero multiple of an isometry and the crossings are unitary).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ## Tensor steps with rows of one left block -/

section Rows

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b}

/-- A tensor step keeps the left blocks of its first row. -/
theorem tensP_left_block (u₁ u₂ : List (Fin R.letters)) (c c₁ : Fin M.blocks) (X₁ X₂ : M.PRow)
    (h : ∀ p o q, X₁ p o q ≠ 0 → o.1 = c₁) :
    ∀ p o q, M.tensP hsize u₁ u₂ c X₁ X₂ p o q ≠ 0 → o.1 = c₁ := by
  intro p o q hne
  unfold MoritaLines.tensP at hne
  split_ifs at hne with hu
  · obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact h _ _ _ (left_ne_zero_of_mul hm)
  · exact absurd rfl hne

/-- **The direct sum over the left blocks**: a sum of tensor steps over all middle blocks, with a second row of one left
block `c₁`, is the tensor step at `c₁`. -/
theorem sum_tensP_of_left (u₁ u₂ : List (Fin R.letters)) (F : Fin M.blocks → M.PRow) (Y : M.PRow) (c₁ : Fin M.blocks)
    (h : ∀ p o q, Y p o q ≠ 0 → o.1 = c₁) :
    ∑ b, M.tensP hsize u₁ u₂ b (F b) Y = M.tensP hsize u₁ u₂ c₁ (F c₁) Y := by
  refine Finset.sum_eq_single c₁ (fun b _ hb => ?_) (fun hc => absurd (Finset.mem_univ c₁) hc)
  funext p o q
  unfold MoritaLines.tensP
  split_ifs with hu
  · refine Finset.sum_eq_zero fun m _ => ?_
    have hY : Y ⟨u₂, M.pairRight (M.pairOfBasis (hu ▸ p.2)) ⟨0, hsize _⟩⟩ ⟨b, m⟩ q = 0 := by
      by_contra hne
      exact hb (h _ _ _ hne)
    rw [hY, mul_zero]
  · rfl

/-- The tensor step reads the words of its rows: equal words give equal steps. -/
theorem tensP_congr_words {u₁ u₂ u₁' u₂' : List (Fin R.letters)} (h₁ : u₁ = u₁') (h₂ : u₂ = u₂') (c : Fin M.blocks)
    (X₁ X₂ : M.PRow) : M.tensP hsize u₁ u₂ c X₁ X₂ = M.tensP hsize u₁' u₂' c X₁ X₂ := by
  subst h₁ h₂
  rfl

theorem tensP_add_right (u₁ u₂ : List (Fin R.letters)) (c : Fin M.blocks) (X Y Y' : M.PRow) :
    M.tensP hsize u₁ u₂ c X (Y + Y') = M.tensP hsize u₁ u₂ c X Y + M.tensP hsize u₁ u₂ c X Y' :=
  (tensPB hsize u₁ u₂ c X).map_add Y Y'

theorem tensP_smul_right (u₁ u₂ : List (Fin R.letters)) (c : Fin M.blocks) (a : L.K) (X Y : M.PRow) :
    M.tensP hsize u₁ u₂ c X (a • Y) = a • M.tensP hsize u₁ u₂ c X Y :=
  (tensPB hsize u₁ u₂ c X).map_smul a Y

theorem tensP_add_left (u₁ u₂ : List (Fin R.letters)) (c : Fin M.blocks) (X X' Y : M.PRow) :
    M.tensP hsize u₁ u₂ c (X + X') Y = M.tensP hsize u₁ u₂ c X Y + M.tensP hsize u₁ u₂ c X' Y := by
  rw [← tensPB_apply, (tensPB hsize u₁ u₂ c).map_add₂]
  rfl

theorem tensP_smul_left (u₁ u₂ : List (Fin R.letters)) (c : Fin M.blocks) (a : L.K) (X Y : M.PRow) :
    M.tensP hsize u₁ u₂ c (a • X) Y = a • M.tensP hsize u₁ u₂ c X Y := by
  rw [← tensPB_apply, (tensPB hsize u₁ u₂ c).map_smul₂]
  rfl

/-- **A selected word of line letters is defined at every block** when the line letters meet every block on the left
(Step 10: the matching of a pure numbered string is a bijection of the summands). -/
theorem leftOf_lines_total (hrow : ∀ b, M.isLine b → ∀ (i : Fin (R.readerCount b)) c, ∃ c', 0 < M.mult b i c c') :
    ∀ (sw : SelWord R), (∀ x ∈ sw, M.isLine x.1) → ∀ c, ∃ b, M.leftOf sw c = some b
  | [], _, c => ⟨c, rfl⟩
  | ⟨a, i⟩ :: rest, hl, c => by
      obtain ⟨c', hc'⟩ := leftOf_lines_total hrow rest (fun x hx => hl x (List.mem_cons_of_mem _ hx)) c
      obtain ⟨b, hb⟩ := M.leftOf_single_total (hl _ (List.mem_cons_self ..)) i
        (hrow a (hl _ (List.mem_cons_self ..)) i) c'
      refine ⟨b, ?_⟩
      have e : M.leftOf (⟨a, i⟩ :: rest) c = M.leftOf ([⟨a, i⟩] ++ rest) c := rfl
      rw [e, MoritaLines.leftOf_append, hc']
      exact hb

variable (ML : MultLines M hsize)

/-- The basis coefficients are additive. -/
theorem basisCoef_add_vec {u : List (Fin R.letters)} (p : M.BasisIdx u)
    (y y' : R.Reg × WordIdx R.letterDim u → L.K) :
    ML.basisCoef p (y + y') = ML.basisCoef p y + ML.basisCoef p y' := by
  have h := ML.basisCoef_finsetSum p (Finset.univ : Finset (Fin 2)) ![y, y']
  simpa [Fin.sum_univ_two] using h

/-- The probe rows are additive in the matrix. -/
theorem mrow_add {u v : List (Fin R.letters)}
    (V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (c : Fin M.blocks) : ML.mrow (V + V') sv ev c = ML.mrow V sv ev c + ML.mrow V' sv ev c := by
  funext p o q
  simp only [MultLines.mrow, Pi.add_apply]
  split_ifs
  · simp only [MultLines.basisRow, Matrix.add_mulVec, basisCoef_add_vec]
  all_goals simp

/-- The probe rows are homogeneous in the matrix. -/
theorem mrow_smul {u v : List (Fin R.letters)} (a : L.K)
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (c : Fin M.blocks) : ML.mrow (a • V) sv ev c = a • ML.mrow V sv ev c := by
  funext p o q
  simp only [MultLines.mrow, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · simp only [MultLines.basisRow, Matrix.smul_mulVec, ML.basisCoef_smul]
  all_goals simp

/-- **The probe row of the identity of one line lies on its line**: a nonzero entry sits at the basis index of the
selected word of the line. -/
theorem mrow_one_support (sd : Σ a : Fin R.letters, Fin (R.readerCount a)) {wd : List (Fin R.letters)}
    (ed : SelWord.letters [sd] = wd) (c : Fin M.blocks) (p : Σ w : List (Fin R.letters), M.BasisIdx w)
    (o q : M.UnitIdx)
    (hne : ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim wd) (R.Reg × WordIdx R.letterDim wd) L.K) [sd] ed c p o q
      ≠ 0) : p.2.1.1 = [sd] := by
  obtain ⟨hpu, -, -⟩ := ML.mrow_ne_zero _ _ _ c p o q hne
  obtain ⟨w', p⟩ := p
  change w' = wd at hpu
  subst hpu
  rw [ML.mrow_mk] at hne
  split_ifs at hne with hq hb
  · unfold MultLines.basisRow at hne
    rw [Matrix.one_mulVec, ML.basisCoef_basisVec] at hne
    split_ifs at hne with he
    · exact congrArg (fun x : M.BasisIdx w' => x.1.1) he
    · exact absurd rfl hne
  · exact absurd rfl hne
  · exact absurd rfl hne

end Rows

/-! ## The map of a wrap -/

section Wrap

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- The number `i` of the letter `a` at the lift `l`, a slot of its typed letter. -/
abbrev wrapSlot (l : H) (a : Fin n) (i : Fin (readers a)) : Σ b : Fin R.letters, Fin (R.readerCount b) :=
  ⟨T.lo l a, finCongr (hreaders l a).symm i⟩

/-- **The row of the far letter of a wrap** at the left block `b`: the identity of the letter `fa` at the right offset
`lR` (the left offset of the rest of the front), after the list `g` of the wrapped disc and the twist of the rest, read
at its number `i`. -/
def wrapFar (ρ lR : H) (g : R.Perms) (fa da : Fin n) (uX : List (Fin n)) (i : Fin (readers fa)) (b : Fin M.blocks) :
    M.PRow :=
  ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) lR (Expr.id (S := S) [fa])
      (1 : R.Perms) g (lR⁻¹ * leftLift T.σ (uX ++ [da]) ρ))
    [wrapSlot T readers hreaders (leftLift T.σ [fa] lR) fa i] rfl b

/-- **The row of the dual letter of a wrap** at the station `c`: the identity of the letter `da` at the right offset
`ρ`, read at its number `j`. -/
def wrapDual (ρ : H) (da : Fin n) (j : Fin (readers da)) (c : Fin M.blocks) : M.PRow :=
  ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim (T.word [da] (leftLift T.σ [da] ρ)))
      (R.Reg × WordIdx R.letterDim (T.word [da] (leftLift T.σ [da] ρ))) L.K)
    [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j] rfl c

/-- **The tensor steps of a wrap**: the tensor step with the dual letter at the station `c₂` of the wrapped disc, and
the tensor steps with the far letter after the list `g`, one for each left block. -/
def wrapOuter (ρ lR : H) (g : R.Perms) (fa da : Fin n) (uX : List (Fin n)) (i : Fin (readers fa))
    (j : Fin (readers da)) (c c₂ : Fin M.blocks) : M.PRow →ₗ[L.K] M.PRow :=
  (∑ b : Fin M.blocks, tensPB hsize (T.word [fa] (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))
      (T.word (uX ++ [da]) (leftLift T.σ (uX ++ [da]) ρ)) b
      (wrapFar ML T mat A readers hreaders ρ lR g fa da uX i b)) ∘ₗ
    (tensPB hsize (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ))) (T.word [da] (leftLift T.σ [da] ρ)) c₂).flip
      (wrapDual ML T readers hreaders ρ da j c)

theorem wrapOuter_apply (ρ lR : H) (g : R.Perms) (fa da : Fin n) (uX : List (Fin n))
    (i : Fin (readers fa)) (j : Fin (readers da)) (c c₂ : Fin M.blocks) (G : M.PRow) :
    wrapOuter ML T mat A readers hreaders ρ lR g fa da uX i j c c₂ G =
      ∑ b : Fin M.blocks, M.tensP hsize (T.word [fa] (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))
        (T.word (uX ++ [da]) (leftLift T.σ (uX ++ [da]) ρ)) b
        (wrapFar ML T mat A readers hreaders ρ lR g fa da uX i b)
        (M.tensP hsize (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ))) (T.word [da] (leftLift T.σ [da] ρ)) c₂
          G (wrapDual ML T readers hreaders ρ da j c)) := by
  simp only [wrapOuter, LinearMap.comp_apply, LinearMap.flip_apply, tensPB_apply, LinearMap.sum_apply]

/-- **The map `Ω` of a wrap** (Lemma 14.51) at the right offset `ρ`, the station `c` and the station `c₂` of the
wrapped disc: the tensor steps of the wrap (`wrapOuter`) and the composite step with the local matrix `Γ` of the gate.
It is determined by `Γ`, the two letters and their numbers, the port `uX` of the wrapped disc, its list `g`, the
offsets `ρ` and `lR` (the left offset of the rest of the front) and the stations. -/
def wrapMap (Γ : M.LMat) (ρ lR : H) (g : R.Perms) (fa da : Fin n) (uX : List (Fin n)) (i : Fin (readers fa))
    (j : Fin (readers da)) (c c₂ : Fin M.blocks) : M.PRow →ₗ[L.K] M.PRow :=
  compPL (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)) Γ ∘ₗ
    wrapOuter ML T mat A readers hreaders ρ lR g fa da uX i j c c₂

theorem wrapMap_apply (Γ : M.LMat) (ρ lR : H) (g : R.Perms) (fa da : Fin n) (uX : List (Fin n))
    (i : Fin (readers fa)) (j : Fin (readers da)) (c c₂ : Fin M.blocks) (G : M.PRow) :
    wrapMap ML T mat A readers hreaders Γ ρ lR g fa da uX i j c c₂ G =
      M.compP (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)) Γ
        (wrapOuter ML T mat A readers hreaders ρ lR g fa da uX i j c c₂ G) := rfl

/-- The letters of the front of a wrap: the far letter, the front of the wrapped disc and the dual letter. -/
theorem wrapFront_letters (fa da : Fin n) (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers)
    {wX : List (Fin n)} (htX : tX.letters = wX) :
    TSel.letters ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) = [fa] ++ (wX ++ [da]) := by
  subst htX
  simp [TSel.letters]

variable {ML T mat A readers hreaders} {act : H → R.Perms → R.Perms}

/-- **The value of the wrapped disc beside the dual letter** at the station `c`: the tensor step with the dual letter
at the value of the wrapped disc at the station `c₂`. -/
theorem mrow_wrapInner (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {uX wX : List (Fin n)}
    (da : Fin n) (X : Expr S uX wX) (ℓ : Expr.Labels R.Perms readers (Expr.tensor X (Expr.id (S := S) [da])))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor X (Expr.id [da])) ℓ)
    (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX)
    (hl : ∀ x ∈ T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
      [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j], M.isLine x.1)
    (ev : SelWord.letters (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
      [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j]) = T.word (wX ++ [da]) (leftLift T.σ (wX ++ [da]) ρ))
    (c c₂ : Fin M.blocks) (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j] c = some c₂) :
    ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (uX ++ [da]) ρ) ρ (Expr.tensor X (Expr.id [da])) ℓ
        1 1) (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
          [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j]) ev c =
      M.tensP hsize (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ))) (T.word [da] (leftLift T.σ [da] ρ)) c₂
        (stationRow ML T mat A readers hreaders (leftLift T.σ [da] ρ) X ℓ.2.1 tX htX c₂)
        (wrapDual ML T readers hreaders ρ da j c) := by
  have evX : (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ))).letters =
      T.word wX (leftLift T.σ wX (leftLift T.σ [da] ρ)) := T.letters_selWord readers hreaders tX _ htX
  rw [T.mrow_typedVal_lin_congr ML (mul_one (leftLift T.σ (uX ++ [da]) ρ)).symm,
    T.mrow_typedVal_tensor ML hA hT ρ X (Expr.id [da]) ℓ hc 1 1 _ _ evX rfl
      (fun x hx => hl x (List.mem_append_left _ hx)) (fun x hx => hl x (List.mem_append_right _ hx)) ev c c₂ hc₂]
  have hlinX : leftLift T.σ (uX ++ [da]) ρ * 1 = leftLift T.σ uX (leftLift T.σ [da] ρ) := by
    rw [mul_one, leftLift_append]
  have hlinD : leftLift T.σ [da] ρ * 1 = leftLift T.σ [da] ρ := mul_one _
  have hhX : Expr.top (Expr.id (S := S) [da]) ℓ.2.2 * act (nodeTwist T.σ [da] [da] ρ) 1 = 1 := by
    rw [RecordDatum.act_one_right laws hA, mul_one]
    exact hc.2.1
  rw [hlinX, hlinD, hhX, nodeTwist_self, mul_one, T.typedVal_id_one hA ρ [da] ℓ.2.2 hc.2.1]
  unfold stationRow wrapDual
  rw [T.mrow_typedVal_lin_congr ML (mul_one (leftLift T.σ uX (leftLift T.σ [da] ρ)))]

/-- **The value of the identities around the wrapped disc** at the station `c`: the tensor steps of `Ω` (without the
gate) at the value of the wrapped disc at the station `c₂`. -/
theorem mrow_wrapOuter (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {uX wX : List (Fin n)}
    (fa da : Fin n) (X : Expr S uX wX)
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) [fa]) (Expr.tensor X (Expr.id [da]))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da]))) ℓ)
    (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX)
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ),
      M.isLine x.1)
    (ev : (T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩]))
      (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ)).letters =
        T.word ([fa] ++ (wX ++ [da])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ))
    (c c₂ : Fin M.blocks) (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j] c = some c₂) :
    ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ρ
        (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da]))) ℓ 1 1)
        (T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ)) ev c =
      ∑ b : Fin M.blocks, M.tensP hsize (T.word [fa] (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))
        (T.word (uX ++ [da]) (leftLift T.σ (uX ++ [da]) ρ)) b
        (wrapFar ML T mat A readers hreaders ρ (leftLift T.σ (wX ++ [da]) ρ) (Expr.top X ℓ.2.2.2.1) fa da uX i b)
        (M.tensP hsize (T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ))) (T.word [da] (leftLift T.σ [da] ρ)) c₂
          (stationRow ML T mat A readers hreaders (leftLift T.σ [da] ρ) X ℓ.2.2.2.1 tX htX c₂)
          (wrapDual ML T readers hreaders ρ da j c)) := by
  have hsplit := T.selWord_outer_split readers hreaders ρ fa da i j tX htX
  have ev' := hsplit ▸ ev
  have hlines := fun x hx => hl x (hsplit ▸ hx)
  rw [ML.mrow_congr_sel _ hsplit ev ev']
  have ev₁ : SelWord.letters [⟨T.lo (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa,
      finCongr (hreaders (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa).symm i⟩] =
      T.word [fa] (leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ)) := by
    rw [← leftLift_append]
    rfl
  have evX : (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ))).letters =
      T.word wX (leftLift T.σ wX (leftLift T.σ [da] ρ)) := T.letters_selWord readers hreaders tX _ htX
  have ev₂ : SelWord.letters (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
      [⟨T.lo (leftLift T.σ [da] ρ) da, finCongr (hreaders (leftLift T.σ [da] ρ) da).symm j⟩]) =
      T.word (wX ++ [da]) (leftLift T.σ (wX ++ [da]) ρ) := by
    rw [SelWord.letters_append, evX, T.word_append' wX [da] _ (leftLift T.σ [da] ρ)
      (wordPerm_mul_leftLift_append T.σ wX [da] ρ).symm, leftLift_append]
    rfl
  -- the value of the wrapped disc at `c₂` has the left blocks of its front
  have hXsupp : ∀ c₁, M.leftOf (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ))) c₂ = some c₁ →
      ∀ p o q, stationRow ML T mat A readers hreaders (leftLift T.σ [da] ρ) X ℓ.2.2.2.1 tX htX c₂ p o q ≠ 0 →
        o.1 = c₁ := by
    intro c₁ h₁ p o q hne
    obtain ⟨-, hq, hb⟩ := ML.mrow_ne_zero _ _ _ c₂ p o q hne
    rw [hq, h₁] at hb
    exact (Option.some.inj hb).symm
  rw [T.mrow_typedVal_lin_congr ML (mul_one (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)).symm]
  rcases hc₁ : M.leftOf (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
      [⟨T.lo (leftLift T.σ [da] ρ) da, finCongr (hreaders (leftLift T.σ [da] ρ) da).symm j⟩]) c with _ | c₁
  · -- no left block at the station: both sides vanish
    rw [ML.mrow_eq_zero_of_leftOf _ _ ev' c (by rw [MoritaLines.leftOf_append, hc₁]; rfl)]
    have hX0 : stationRow ML T mat A readers hreaders (leftLift T.σ [da] ρ) X ℓ.2.2.2.1 tX htX c₂ = 0 := by
      refine ML.mrow_eq_zero_of_leftOf _ _ _ c₂ ?_
      rw [MoritaLines.leftOf_append, hc₂] at hc₁
      exact hc₁
    rw [hX0, M.tensP_zero_left]
    simp only [M.tensP_zero_right, Finset.sum_const_zero]
  · have hc₁' : M.leftOf (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ))) c₂ = some c₁ := by
      rw [MoritaLines.leftOf_append, hc₂] at hc₁
      exact hc₁
    rw [T.mrow_typedVal_tensor ML hA hT ρ (Expr.id [fa]) (Expr.tensor X (Expr.id [da])) ℓ hc _ _ _ _ ev₁ ev₂
        (fun x hx => hlines x (List.mem_append_left _ hx)) (fun x hx => hlines x (List.mem_append_right _ hx)) ev' c c₁
        hc₁]
    rw [sum_tensP_of_left _ _ _ _ c₁ (tensP_left_block _ _ _ c₁ _ _ (hXsupp c₁ hc₁'))]
    refine (tensP_congr_words (by rw [mul_one]) (by rw [mul_one]) _ _ _).trans
      (congrArg₂ (M.tensP hsize _ _ c₁) ?_ ?_)
    · -- the far letter
      unfold wrapFar
      have hid : ℓ.2.1 = 1 := hc.1
      rw [T.top_tensor_id_right laws hA ρ X [da] ℓ.2.2 hc.2.1, RecordDatum.act_one_right laws hA, mul_one, mul_one,
        mul_one, hid]
      refine ML.mrow_congr_sel _ ?_ _ _ c₁
      rw [leftLift_append]
    · -- the wrapped disc and the dual letter
      rw [T.mrow_typedVal_lin_congr ML (mul_one (leftLift T.σ (uX ++ [da]) ρ))]
      exact mrow_wrapInner hA hT ρ da X ℓ.2.2 hc.2.1 j tX htX
        (fun x hx => hlines x (List.mem_append_right _ hx)) ev₂ c c₂ hc₂

/-- **Rule 2: a wrap** (Lemma 14.51). Let the disc `Δ` be obtained by (C2) from the disc `Δ'` (term `X : uX → wX`,
front numbers `tX`) and one factor, its letter entering at the left end of the front of `Δ` as `fa` with the number `i`
and leaving at the right end as `da` with the number `j`: the term of `Δ` is the gate of the factor followed by
`1_{fa} ⊗ T_{Δ'} ⊗ 1_{da}`, and the front of `Δ` is that of `Δ'` between the two ends of the letter. At consistent
labels, the letters of the front being lines, for every station `c` of `Δ` at the right offset `ρ`,
`val_Δ(z, c) = Ω(val_{Δ'}(z, c₂))`, where `c₂` is the image of `c` under the matching of the letter at its right end
and `Ω = wrapMap …` is the linear map of the wrap, determined by the gate, the two letters with their numbers, the
port of `Δ'` with its list, the offsets and `c`; it is injective (`wrapMap_injOn`). -/
theorem rule2 (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {P uX wX : List (Fin n)}
    (fa da : Fin n) (gate : Expr S P ([fa] ++ (uX ++ [da]))) (X : Expr S uX wX)
    (ℓ : Expr.Labels R.Perms readers
      (Expr.comp gate (Expr.tensor (Expr.id (S := S) [fa]) (Expr.tensor X (Expr.id [da])))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp gate (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da])))) ℓ)
    (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX)
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ),
      M.isLine x.1)
    (c c₂ : Fin M.blocks) (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j] c = some c₂) :
    stationRow ML T mat A readers hreaders ρ
        (Expr.comp gate (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da])))) ℓ
        ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (wrapFront_letters readers fa da i j tX htX) c =
      wrapMap ML T mat A readers hreaders
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ P ρ * 1) ρ gate ℓ.2.1 1 1))
        ρ (leftLift T.σ (wX ++ [da]) ρ) (Expr.top X ℓ.2.2.2.2.2.1) fa da uX i j c c₂
        (stationRow ML T mat A readers hreaders (leftLift T.σ [da] ρ) X ℓ.2.2.2.2.2.1 tX htX c₂) := by
  rw [wrapMap_apply, wrapOuter_apply, ← mrow_wrapOuter hA hT ρ fa da X ℓ.2.2 hc.2.1 i j tX htX hl
    (T.letters_selWord readers hreaders _ _ (wrapFront_letters readers fa da i j tX htX)) c c₂ hc₂]
  exact T.mrow_typedVal_comp ML hA _ ρ gate _ ℓ hc 1 1 _ _ c

/-- **The support of the tensor steps of a wrap**: a nonzero entry sits at a selected word of the input that reads the
far letter at its number moved back by the list `g`, then anything, then the dual letter at its number. -/
theorem wrapOuter_support (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ lR : H) (g : R.Perms) (fa da : Fin n) (uX : List (Fin n))
    (i : Fin (readers fa)) (j : Fin (readers da)) (c c₂ : Fin M.blocks) (G : M.PRow)
    (p : Σ w : List (Fin R.letters), M.BasisIdx w) (o q : M.UnitIdx)
    (hne : wrapOuter ML T mat A readers hreaders ρ lR g fa da uX i j c c₂ G p o q ≠ 0) :
    ∃ σ : SelWord R, p.2.1.1 = T.selWord readers hreaders
        (T.moveSel readers hreaders g⁻¹ (leftLift T.σ [fa] lR) [⟨fa, i⟩]) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ++
      (σ ++ [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j]) := by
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
  -- the far letter
  have ht : (leftLift T.σ [fa] lR)⁻¹ * leftLift T.σ ([fa] ++ (uX ++ [da])) ρ = lR⁻¹ * leftLift T.σ (uX ++ [da]) ρ := by
    rw [leftLift_append]
    simp only [leftLift, _root_.mul_inv_rev]
    group
  unfold wrapFar at h₁
  have hfar := T.mrow_typedVal_id_support (S := S) (mat := mat) ML hA hT hR
    (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) lR [fa] (leftLift T.σ [fa] lR) rfl (1 : R.Perms) rfl g
    (lR⁻¹ * leftLift T.σ (uX ++ [da]) ρ) ht [⟨fa, i⟩] rfl rfl b _ o ⟨b, m⟩ h₁
  -- the dual letter
  generalize hP₂ : (⟨T.word (uX ++ [da]) (leftLift T.σ (uX ++ [da]) ρ),
    M.pairRight (M.pairOfBasis r) ⟨0, hsize _⟩⟩ : Σ w : List (Fin R.letters), M.BasisIdx w) = P₂ at h₂
  obtain ⟨w₂, r₂⟩ := P₂
  have hw₂ : w₂ = T.word uX (leftLift T.σ uX (leftLift T.σ [da] ρ)) ++ T.word [da] (leftLift T.σ [da] ρ) := by
    by_contra hw₂
    unfold MoritaLines.tensP at h₂
    simp only [hw₂, ↓reduceDIte] at h₂
    exact h₂ rfl
  subst hw₂
  obtain ⟨m', -, h₃⟩ := MultLines.tensP_ne_zero_pair c₂ _ _ r₂ _ q h₂
  unfold wrapDual at h₃
  have hdual := mrow_one_support ML (wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j)
    (wd := T.word [da] (leftLift T.σ [da] ρ)) rfl c _ ⟨c₂, m'⟩ q h₃
  refine ⟨(M.pairOfBasis r₂).1.1, ?_⟩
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

theorem rightLin_add {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    {PY : RefPassage R.Reg Y L.K} {PV : RefPassage R.Reg V L.K} {X X' : Matrix (R.Reg × V) (R.Reg × Y) L.K}
    (h : RightLin (R.regAlgebra laws) PY PV X) (h' : RightLin (R.regAlgebra laws) PY PV X') :
    RightLin (R.regAlgebra laws) PY PV (X + X') := fun z => by
  rw [Matrix.add_mul, h z, h' z, Matrix.mul_add]

theorem rightLin_smul {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    {PY : RefPassage R.Reg Y L.K} {PV : RefPassage R.Reg V L.K} (a : L.K) {X : Matrix (R.Reg × V) (R.Reg × Y) L.K}
    (h : RightLin (R.regAlgebra laws) PY PV X) : RightLin (R.regAlgebra laws) PY PV (a • X) := fun z => by
  rw [Matrix.smul_mul, h z, Matrix.mul_smul]

theorem twistedBy_add {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    {φ : Matrix R.Reg R.Reg L.K} {X X' : Matrix (R.Reg × V) (R.Reg × Y) L.K} (h : R.TwistedBy laws φ X)
    (h' : R.TwistedBy laws φ X') : R.TwistedBy laws φ (X + X') := fun z => by
  rw [Matrix.add_mul, h z, h' z, Matrix.mul_add]

theorem twistedBy_smul {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    {φ : Matrix R.Reg R.Reg L.K} (a : L.K) {X : Matrix (R.Reg × V) (R.Reg × Y) L.K} (h : R.TwistedBy laws φ X) :
    R.TwistedBy laws φ (a • X) := fun z => by
  rw [Matrix.smul_mul, h z, Matrix.mul_smul]

end Wrap

/-! ## Bimodule maps at the lifts -/

section Bimodule

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (A : H → Matrix R.Reg R.Reg L.K) {act : H → R.Perms → R.Perms}

/-- **A map at the lifts in typed coordinates**: a map `U` of the untyped words at the right offset `ρ`, after the
input list `α_h A_s`, read on the typed output word at its left lift and on the typed input word at the lift `lin`. -/
def typedOf (lin ρ : H) {u v : List (Fin n)} (U : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K)
    (h : R.Perms) (s : H) :
    Matrix (R.Reg × WordIdx R.letterDim (T.word v (leftLift T.σ v ρ))) (R.Reg × WordIdx R.letterDim (T.word u lin))
      L.K :=
  (U * ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))).submatrix
    (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv v (leftLift T.σ v ρ)))
    (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv u lin))

variable (laws) in
/-- **The tensor rule for maps at the lifts**: the second map at the right offset `ρ`, the first at the left lift of
the output of the second, the left word carried between its two lifts. -/
def tensU (ρ : H) {u v u' v' : List (Fin n)} (U₁ : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K)
    (U₂ : Matrix (R.Reg × WordIdx T.dim v') (R.Reg × WordIdx T.dim u') L.K) :
    Matrix (R.Reg × WordIdx T.dim (v ++ v')) (R.Reg × WordIdx T.dim (u ++ u')) L.K :=
  (tensorConjAt (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
      (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
      (leftExtend (R.regAlgebra laws) U₁) (leftExtend (R.regAlgebra laws) U₂)).submatrix
    (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim v v'))
    (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim u u'))

/-- **The tensor rule on relative tensor products** for maps at the lifts: the first map right linear, the second
twisted by its list `α_g A_t`, `t` the twist of the second arm. -/
theorem tensU_relTensorP (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u v u' v' : List (Fin n)}
    (U₁ : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K)
    (U₂ : Matrix (R.Reg × WordIdx T.dim v') (R.Reg × WordIdx T.dim u') L.K) (g : R.Perms)
    (right : RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
      (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ))) U₁)
    (twist : R.TwistedBy laws (R.slotAction g * A (nodeTwist T.σ u' v' ρ)) U₂)
    (h : R.Perms) (s : H) (x₁ : R.Reg × WordIdx T.dim u → L.K) (x₂ : R.Reg × WordIdx T.dim u' → L.K) :
    (tensU laws T ρ U₁ U₂ *
        ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim (u ++ u')) (WordIdx T.dim (u ++ u')) L.K))) *ᵥ
        (fun q => relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ * s))
          x₁ x₂ (q.1, appendEquiv T.dim u u' q.2)) =
      fun q => relTensorP (R.regAlgebra laws)
        (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ)))
        ((U₁ * ((R.slotAction (g * act (nodeTwist T.σ u' v' ρ) h) * A (nodeTwist T.σ u' v' ρ * s)) ⊗ₖ
            (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) *ᵥ x₁)
        ((U₂ * ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u') (WordIdx T.dim u') L.K))) *ᵥ x₂)
        (q.1, appendEquiv T.dim v v' q.2) := by
  have hP : (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ)).c *
      ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) =
      ((1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) ⊗ₖ (R.slotAction h * A s)) *
        (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ * s)).c := by
    have hp := passesAt_wordPassageAt T.σ (T.passage laws) (storedList R A h s) s
      (fun a b' d' hbd => by rw [← hbd]; exact passesAt_twistLetter hT hA a b' d' h) u
      (leftLift T.σ (u ++ u') ρ * s) (leftLift T.σ (u ++ u') ρ) (by rw [inv_mul_cancel_left])
    exact (passesAt_iff _ _ _).mp hp
  have hrel := wordPassageAt_twist hT hA u (leftLift T.σ (u ++ u') ρ) (leftLift T.σ u (leftLift T.σ v' ρ)) g
  rw [arm_twist] at hrel
  have hφ : (R.slotAction h * A s) * R.mul = R.mul * ((R.slotAction h * A s) ⊗ₖ (R.slotAction h * A s)) :=
    R.mulHom_mul (R.slotAction_mul_eq laws h) (hA.mul_hom s)
  rw [← Matrix.mulVec_mulVec]
  unfold tensU
  rw [WordLines.kron_one_mulVec_comp, Matrix.submatrix_mulVec_equiv]
  have back : ((fun q : R.Reg × WordIdx T.dim (u ++ u') =>
      (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u × WordIdx T.dim u')
        (WordIdx T.dim u × WordIdx T.dim u') L.K)) *ᵥ
        relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ * s)) x₁ x₂)
        (q.1, appendEquiv T.dim u u' q.2)) ∘
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim u u')).symm) =
      ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u × WordIdx T.dim u')
        (WordIdx T.dim u × WordIdx T.dim u') L.K)) *ᵥ
        relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ * s)) x₁ x₂ := by
    funext q
    simp
  rw [back, tensorConjAt_twist _ hP hφ hrel _ _ (by rw [atUnit_leftExtend]; exact twist)
    (by rw [atUnit_leftExtend]; exact right), atUnit_leftExtend, atUnit_leftExtend]
  have hst : storedList R A g (nodeTwist T.σ u' v' ρ) * (R.slotAction h * A s) =
      R.slotAction (g * act (nodeTwist T.σ u' v' ρ) h) * A (nodeTwist T.σ u' v' ρ * s) :=
    storedList_mul laws hA g h (nodeTwist T.σ u' v' ρ) s
  funext q
  simp only [Function.comp_apply, Equiv.prodCongr_apply, Equiv.coe_refl]
  rw [Matrix.mulVec_mulVec (M := storedList R A g (nodeTwist T.σ u' v' ρ) ⊗ₖ _),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hst, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rfl

theorem liftVec_typedOf_mulVec (lin ρ : H) {u v : List (Fin n)}
    (U : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K) (h : R.Perms) (s : H)
    (z : R.Reg × WordIdx R.letterDim (T.word u lin) → L.K) :
    T.liftVec v (leftLift T.σ v ρ) (typedOf T A lin ρ U h s *ᵥ z) =
      (U * ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) *ᵥ T.liftVec u lin z := by
  funext q
  unfold LiftedLetters.liftVec typedOf
  rw [Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.apply_symm_apply, Equiv.prodCongr_symm, Equiv.refl_symm]
  rfl

/-- **A tensor of maps at the lifts acts on the basis vectors of pairs as the tensor of the maps** (as
`LiftedLetters.typedVal_tensor_image`). -/
theorem typedOf_tensor_image (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {u v u' v' : List (Fin n)} (U₁ : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K)
    (U₂ : Matrix (R.Reg × WordIdx T.dim v') (R.Reg × WordIdx T.dim u') L.K) (g : R.Perms)
    (right : RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
      (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ))) U₁)
    (twist : R.TwistedBy laws (R.slotAction g * A (nodeTwist T.σ u' v' ρ)) U₂) (h : R.Perms) (s : H) :
    ML.TensorImage
      (MultLines.castWords (T.word_tensorIn u u' ρ s) (T.word_tensorOut v v' ρ)
        (typedOf T A (leftLift T.σ (u ++ u') ρ * s) ρ (tensU laws T ρ U₁ U₂) h s))
      (typedOf T A (leftLift T.σ (u ++ u') ρ * s) (leftLift T.σ v' ρ) U₁
        (g * act (nodeTwist T.σ u' v' ρ) h) (nodeTwist T.σ u' v' ρ * s))
      (typedOf T A (leftLift T.σ u' ρ * s) ρ U₂ h s) := by
  intro x
  have hl' : leftLift T.σ u' ρ * s = wordPerm T.σ u * (leftLift T.σ (u ++ u') ρ * s) := by
    rw [← mul_assoc, wordPerm_mul_leftLift_append]
  have hlv0 : leftLift T.σ (v ++ v') ρ = leftLift T.σ v (leftLift T.σ v' ρ) := leftLift_append T.σ v v' ρ
  have hlv : leftLift T.σ v' ρ = wordPerm T.σ v * leftLift T.σ v (leftLift T.σ v' ρ) := by
    rw [← hlv0, wordPerm_mul_leftLift_append]
  have hback : ∀ (z : R.Reg × WordIdx R.letterDim (T.word (v ++ v') (leftLift T.σ (v ++ v') ρ)) → L.K) i,
      z i = T.liftVec (v ++ v') (leftLift T.σ (v ++ v') ρ) z
        (i.1, T.wordEquiv (v ++ v') (leftLift T.σ (v ++ v') ρ) i.2) := by
    intro z i
    simp only [LiftedLetters.liftVec, Equiv.symm_apply_apply]
  funext q'
  unfold MultLines.castWords
  rw [Matrix.submatrix_mulVec_equiv, Function.comp_apply]
  refine (hback _ _).trans ?_
  rw [liftVec_typedOf_mulVec]
  have hin : T.liftVec (u ++ u') (leftLift T.σ (u ++ u') ρ * s)
      (M.basisVec hsize (M.basisOfPair x) ∘ (Equiv.prodCongr (Equiv.refl R.Reg)
        (Equiv.cast (congrArg (WordIdx R.letterDim) (T.word_tensorIn u u' ρ s).symm))).symm) =
      fun q => relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ * s))
        (T.liftVec u (leftLift T.σ (u ++ u') ρ * s) (M.basisVec hsize (M.pairLeft x ⟨0, hsize _⟩)))
        (T.liftVec u' (leftLift T.σ u' ρ * s) (M.basisVec hsize (M.pairRight x ⟨0, hsize _⟩)))
        (q.1, appendEquiv T.dim u u' q.2) := by
    funext q
    exact T.basisVec_pair_lift ML u u' rfl hl' (T.word_tensorIn u u' ρ s) x q.1 q.2
  rw [hin, tensU_relTensorP T A hA hT ρ U₁ U₂ g right twist h s, ← liftVec_typedOf_mulVec,
    ← liftVec_typedOf_mulVec, ML.image_basisVec, ML.image_basisVec]
  dsimp only
  rw [T.relTensorP_expansions_lift ML v v' hlv0 hlv (T.word_tensorOut v v' ρ)]
  simp only [Equiv.symm_apply_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.cast_apply]
  obtain ⟨r, i⟩ := q'
  simp only [Prod.map_apply, id_eq, Equiv.cast_apply, cast_cast, cast_eq]

/-- **The probe row of a tensor of maps at the lifts** (as `LiftedLetters.mrow_typedVal_tensor`). -/
theorem mrow_typedOf_tensor (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {u v u' v' : List (Fin n)} (U₁ : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K)
    (U₂ : Matrix (R.Reg × WordIdx T.dim v') (R.Reg × WordIdx T.dim u') L.K) (g : R.Perms)
    (right : RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
      (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ))) U₁)
    (twist : R.TwistedBy laws (R.slotAction g * A (nodeTwist T.σ u' v' ρ)) U₂) (h : R.Perms) (s : H)
    (sv₁ sv₂ : SelWord R) (ev₁ : sv₁.letters = T.word v (leftLift T.σ v (leftLift T.σ v' ρ)))
    (ev₂ : sv₂.letters = T.word v' (leftLift T.σ v' ρ)) (hl₁ : ∀ x ∈ sv₁, M.isLine x.1)
    (hl₂ : ∀ x ∈ sv₂, M.isLine x.1) (ev : (sv₁ ++ sv₂).letters = T.word (v ++ v') (leftLift T.σ (v ++ v') ρ))
    (c c₁ : Fin M.blocks) (hc₁ : M.leftOf sv₂ c = some c₁) :
    ML.mrow (typedOf T A (leftLift T.σ (u ++ u') ρ * s) ρ (tensU laws T ρ U₁ U₂) h s) (sv₁ ++ sv₂) ev c =
      M.tensP hsize (T.word u (leftLift T.σ (u ++ u') ρ * s)) (T.word u' (leftLift T.σ u' ρ * s)) c₁
        (ML.mrow (typedOf T A (leftLift T.σ (u ++ u') ρ * s) (leftLift T.σ v' ρ) U₁
          (g * act (nodeTwist T.σ u' v' ρ) h) (nodeTwist T.σ u' v' ρ * s)) sv₁ ev₁ c₁)
        (ML.mrow (typedOf T A (leftLift T.σ u' ρ * s) ρ U₂ h s) sv₂ ev₂ c) := by
  rw [← ML.mrow_castWords (T.word_tensorIn u u' ρ s) (T.word_tensorOut v v' ρ) _ (sv₁ ++ sv₂) ev
    (by rw [SelWord.letters_append, ev₁, ev₂]) c]
  exact ML.mrow_tensor _ _ _ (typedOf_tensor_image ML T A hA hT ρ U₁ U₂ g right twist h s) sv₁ sv₂ ev₁ ev₂ hl₁ hl₂
    _ c c₁ hc₁

include laws in
/-- A stored list is unitary on both sides. -/
theorem storedList_unitary (hA : TwistLaws R A act) (g : R.Perms) (t : H) :
    storedList R A g t * R.adj (storedList R A g t) = 1 ∧ R.adj (storedList R A g t) * storedList R A g t = 1 := by
  unfold storedList
  constructor
  · rw [R.adj_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A t), hA.mul_adj, Matrix.one_mul,
      laws.slotAction_unitary g]
  · rw [R.adj_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R.adj (R.slotAction _)), R.adj_slotAction laws,
      ← laws.slotAction_mul, inv_mul_cancel, laws.slotAction_one, Matrix.one_mul, hA.adj_mul]

/-- **The tensor rule for maps at the lifts keeps the twists**: the first map twisted by `λ`, the second by its list
`α_g A_t`, the tensor is twisted by `λ α_g A_t`. -/
theorem tensU_twistedBy (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u v u' v' : List (Fin n)}
    (U₁ : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K)
    (U₂ : Matrix (R.Reg × WordIdx T.dim v') (R.Reg × WordIdx T.dim u') L.K) (lam : Matrix R.Reg R.Reg L.K)
    (g : R.Perms) (h₁ : R.TwistedBy laws lam U₁)
    (h₂ : R.TwistedBy laws (R.slotAction g * A (nodeTwist T.σ u' v' ρ)) U₂) :
    R.TwistedBy laws (lam * (R.slotAction g * A (nodeTwist T.σ u' v' ρ))) (tensU laws T ρ U₁ U₂) := by
  have hrel := wordPassageAt_twist hT hA u (leftLift T.σ (u ++ u') ρ) (leftLift T.σ u (leftLift T.σ v' ρ)) g
  rw [arm_twist] at hrel
  obtain ⟨hu₁, hu₂⟩ := storedList_unitary (laws := laws) A hA g (nodeTwist T.σ u' v' ρ)
  have hφ : (R.slotAction g * A (nodeTwist T.σ u' v' ρ)) * R.mul =
      R.mul * ((R.slotAction g * A (nodeTwist T.σ u' v' ρ)) ⊗ₖ (R.slotAction g * A (nodeTwist T.σ u' v' ρ))) :=
    R.mulHom_mul (R.slotAction_mul_eq laws g) (hA.mul_hom _)
  unfold tensU
  refine TwistedBy.submatrix ?_ _ _
  exact tensorConjAt_twistedBy laws _ _ (SymPlGH.Paper.LoopsBridge.passLeft_lifted (laws := laws) T u _) hφ hu₁ hu₂
    hrel (by rw [atUnit_leftExtend]; exact h₁) (by rw [atUnit_leftExtend]; exact h₂)

include laws in
/-- At the list `1` a map at the lifts in typed coordinates is the map renumbered. -/
theorem typedOf_one (hA : TwistLaws R A act) (lin ρ : H) {u v : List (Fin n)}
    (U : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K) :
    typedOf T A lin ρ U 1 1 = U.submatrix (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv v (leftLift T.σ v ρ)))
      (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv u lin)) := by
  unfold typedOf
  rw [laws.slotAction_one, hA.one, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.mul_one]

include laws in
/-- **A map at the input list is the map at the list `1` after the input list.** -/
theorem typedOf_eq_mul_twistMat (hA : TwistLaws R A act) (lin ρ : H) {u v : List (Fin n)}
    (U : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K) (h : R.Perms) (s : H) :
    typedOf T A lin ρ U h s = typedOf T A (leftLift T.σ u ρ) ρ U 1 1 * T.twistMat A u (leftLift T.σ u ρ) lin h s := by
  rw [typedOf_one (laws := laws) T A hA]
  unfold typedOf LiftedLetters.twistMat
  rw [Matrix.submatrix_mul_equiv]

/-- The identity map at the lifts is its input list. -/
theorem typedOf_id (lin ρ : H) (w : List (Fin n)) (h : R.Perms) (s : H) :
    typedOf T A lin ρ (1 : Matrix (R.Reg × WordIdx T.dim w) (R.Reg × WordIdx T.dim w) L.K) h s =
      T.twistMat A w (leftLift T.σ w ρ) lin h s := by
  unfold typedOf LiftedLetters.twistMat
  rw [Matrix.one_mul]

include laws in
/-- The identity map at the list `1`, read from the left lift of its word, is the identity matrix. -/
theorem typedOf_id_one (hA : TwistLaws R A act) (ρ : H) (w : List (Fin n)) :
    typedOf T A (leftLift T.σ w ρ) ρ (1 : Matrix (R.Reg × WordIdx T.dim w) (R.Reg × WordIdx T.dim w) L.K) 1 1 = 1 := by
  rw [typedOf_one (laws := laws) T A hA, Matrix.submatrix_one_equiv]

/-- **After the list inverse to its twist a map at the lifts is left linear** (as
`LiftedLetters.typedVal_twistedBy_one`). -/
theorem typedOf_twistedBy_one (hA : TwistLaws R A act) (lin ρ : H) {u v : List (Fin n)}
    (U : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K) (φ : Matrix R.Reg R.Reg L.K)
    (hU : R.TwistedBy laws φ U) (h : R.Perms) (s : H) (hinv : φ * (R.slotAction h * A s) = 1) :
    R.TwistedBy laws 1 (typedOf T A lin ρ U h s) := by
  have hψ : (R.slotAction h * A s) * R.mul = R.mul * ((R.slotAction h * A s) ⊗ₖ (R.slotAction h * A s)) :=
    R.mulHom_mul (R.slotAction_mul_eq laws h) (hA.mul_hom s)
  have key : R.TwistedBy laws 1 (U * ((R.slotAction h * A s) ⊗ₖ
      (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) := by
    intro x
    have h1 := hU ((R.slotAction h * A s) *ᵥ x)
    have h2 : φ *ᵥ ((R.slotAction h * A s) *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec]
      exact (congrArg (· *ᵥ x) hinv).trans (Matrix.one_mulVec x)
    have h3 : ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) =
        (leftMulR (R.regAlgebra laws) ((R.slotAction h * A s) *ᵥ x) ⊗ₖ
          (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
          ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, R.leftMul_of_mul_eq laws hψ]
    rw [Matrix.one_mulVec, Matrix.mul_assoc, h3, ← Matrix.mul_assoc, h1, h2, Matrix.mul_assoc]
  unfold typedOf
  exact key.submatrix _ _

/-- A right linear map at the lifts is right linear in typed coordinates at the list `1`. -/
theorem typedOf_rightLin (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)}
    (U : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K)
    (hU : RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ))
      (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v ρ)) U) :
    RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u (leftLift T.σ u ρ)))
      (wordPassage (R.refPassage laws) (T.word v (leftLift T.σ v ρ))) (typedOf T A (leftLift T.σ u ρ) ρ U 1 1) := by
  rw [typedOf_one (laws := laws) T A hA]
  exact RightLin.reindex (T.wordEquiv u (leftLift T.σ u ρ)) (T.wordEquiv v (leftLift T.σ v ρ))
    (WordLines.passRightAct_wordPassage_view (laws := laws) T u (leftLift T.σ u ρ))
    (WordLines.passRightAct_wordPassage_view (laws := laws) T v (leftLift T.σ v ρ)) hU

theorem typedOf_add (lin ρ : H) {u v : List (Fin n)}
    (U U' : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K) (h : R.Perms) (s : H) :
    typedOf T A lin ρ (U + U') h s = typedOf T A lin ρ U h s + typedOf T A lin ρ U' h s := by
  unfold typedOf
  rw [Matrix.add_mul, Matrix.submatrix_add]
  rfl

theorem typedOf_smul (lin ρ : H) {u v : List (Fin n)} (a : L.K)
    (U : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K) (h : R.Perms) (s : H) :
    typedOf T A lin ρ (a • U) h s = a • typedOf T A lin ρ U h s := by
  unfold typedOf
  rw [Matrix.smul_mul, Matrix.submatrix_smul]
  rfl

theorem typedOf_zero (lin ρ : H) {u v : List (Fin n)} (h : R.Perms) (s : H) :
    typedOf T A lin ρ (0 : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K) h s = 0 := by
  unfold typedOf
  rw [Matrix.zero_mul, Matrix.submatrix_zero]
  rfl

theorem mrow_typedOf_lin_congr {lin lin' : H} (e : lin = lin') (ρ : H) {u v : List (Fin n)}
    (U : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K) (h : R.Perms) (s : H) (sv : SelWord R)
    (ev : sv.letters = T.word v (leftLift T.σ v ρ)) (c : Fin M.blocks) :
    ML.mrow (typedOf T A lin ρ U h s) sv ev c = ML.mrow (typedOf T A lin' ρ U h s) sv ev c := by
  subst e
  rfl

end Bimodule

/-! ## The space `𝓜` of a station and the injectivity of `Ω` -/

section Kernel

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The space `𝓜(π, ω', ω)` of a station** (Section 14.10, 'The value at a station'): the values at the station
`c₂`, into the numbered string `tX` of the front `wX`, of the maps of bimodules from the port `uX` to the front at the
right offset `ρ₂` with the list `g`: right linear, and twisted by the stored list `α_g A_t` on the left. -/
def stationSpace (ρ₂ : H) (uX wX : List (Fin n)) (tX : TSel readers) (htX : tX.letters = wX) (g : R.Perms)
    (c₂ : Fin M.blocks) : Submodule L.K M.PRow where
  carrier := {G | ∃ U : Matrix (R.Reg × WordIdx T.dim wX) (R.Reg × WordIdx T.dim uX) L.K,
    RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) uX (leftLift T.σ uX ρ₂))
      (wordPassageAt T.σ (T.passage laws) wX (leftLift T.σ wX ρ₂)) U ∧
    R.TwistedBy laws (R.slotAction g * A (nodeTwist T.σ uX wX ρ₂)) U ∧
    G = ML.mrow (typedOf T A (leftLift T.σ uX ρ₂) ρ₂ U 1 1) (T.selWord readers hreaders tX (leftLift T.σ wX ρ₂))
      (T.letters_selWord readers hreaders tX _ htX) c₂}
  add_mem' := by
    rintro _ _ ⟨U, h₁, h₂, rfl⟩ ⟨U', h₁', h₂', rfl⟩
    exact ⟨U + U', rightLin_add h₁ h₁', twistedBy_add h₂ h₂', by rw [typedOf_add, mrow_add]⟩
  zero_mem' := ⟨0, fun z => by simp, fun z => by simp, by rw [typedOf_zero, mrow_zero (ML := ML)]⟩
  smul_mem' := by
    rintro a _ ⟨U, h₁, h₂, rfl⟩
    exact ⟨a • U, rightLin_smul a h₁, twistedBy_smul a h₂, by rw [typedOf_smul, mrow_smul]⟩

variable {ML T mat A readers hreaders} {act : H → R.Perms → R.Perms}

/-- **The value of a disc at a station lies in the space `𝓜` of the station**: the value of a disc with the list `g`
is a map of bimodules twisted by its stored list. -/
theorem stationRow_mem_stationSpace (hA : TwistLaws R A act) (ρ₂ : H) {uX wX : List (Fin n)} (X : Expr S uX wX)
    (ℓ : Expr.Labels R.Perms readers X) (tX : TSel readers) (htX : tX.letters = wX) (c₂ : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ₂ X ℓ tX htX c₂ ∈
      stationSpace ML T A readers hreaders ρ₂ uX wX tX htX (Expr.top X ℓ) c₂ :=
  ⟨T.unitL laws mat A readers hreaders ρ₂ X ℓ, T.unitL_rightLin hA ρ₂ X ℓ, T.unitL_twistedBy hA ρ₂ X ℓ,
    T.mrow_typedVal_lin_congr ML (mul_one _) _ _ _ _ _ _ _ _⟩

/-- **The map `Ω` of a wrap is injective on the space `𝓜` of the station** (Lemma 14.51), at a station `c` of the
wrap, when the gate `Γ` kills no nonzero row that reads the far letter at its
number moved back by the list `g` and the dual letter at its number (the cup of a numbered letter, between a summand
and its image under the matching, is a nonzero multiple of an isometry, and the crossings are unitary on the numbered
parts). The tensor step with the dual letter, a line, relabels the right blocks of a right linear map; after the input
list inverse to the list of the map beside the dual letter, the far identity is the identity and the rest is left
linear, so the tensor step with the far letter relabels the left blocks. -/
theorem wrapMap_injOn (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {uX wX : List (Fin n)}
    (fa da : Fin n) (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX)
    (g : R.Perms) (Γ : M.LMat)
    (hinj : ∀ G : M.PRow, (∀ r o q, G ⟨T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++
        (uX ++ [da])) ρ), r⟩ o q ≠ 0 →
        ∃ σ : SelWord R, r.1.1 = T.selWord readers hreaders (T.moveSel readers hreaders g⁻¹
          (leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ)) [⟨fa, i⟩]) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ++
          (σ ++ [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j])) →
      M.compP (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)) Γ G = 0 →
      ∀ r o q, G ⟨T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ), r⟩ o q = 0)
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ),
      M.isLine x.1)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin (R.readerCount b)) c, ∃ c', 0 < M.mult b i c c') (c c₂ : Fin M.blocks)
    (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j] c = some c₂) :
    Set.InjOn (wrapMap ML T mat A readers hreaders Γ ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂)
      (stationSpace ML T A readers hreaders (leftLift T.σ [da] ρ) uX wX tX htX g c₂) := by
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
      wrapMap ML T mat A readers hreaders Γ ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂ G = 0 → G = 0 := by
    rintro G ⟨U, hUr, hUt, rfl⟩ h0
    -- the gate kills no row of the wrap
    have hO : wrapOuter ML T mat A readers hreaders ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂
        (ML.mrow (typedOf T A (leftLift T.σ uX (leftLift T.σ [da] ρ)) (leftLift T.σ [da] ρ) U 1 1)
          (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)))
          (T.letters_selWord readers hreaders tX _ htX) c₂) = 0 := by
      have hr := hinj _ (fun r o q hne => wrapOuter_support hA hT hR ρ _ g fa da uX i j c c₂ _ ⟨_, r⟩ o q hne) h0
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
  refine hker _ (Submodule.sub_mem _ hG hG') ?_
  rw [map_sub, he, sub_self]

/-- **`Ω` is injective on the space `𝓜` of the station** when the gate covers the readers of its output that read the
far letter at its number moved back by `g` and the dual letter at its number (`E (Γ Z) = E`). -/
theorem wrapMap_injOn_of_range (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {Pw : List (Fin R.letters)} {uX wX : List (Fin n)}
    (fa da : Fin n) (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX)
    (g : R.Perms) (Γ : Matrix (R.Reg × WordIdx R.letterDim (T.word ([fa] ++ (uX ++ [da]))
      (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))) (R.Reg × WordIdx R.letterDim Pw) L.K)
    (hgate : ∃ Z : Matrix (R.Reg × WordIdx R.letterDim Pw) (R.Reg × WordIdx R.letterDim (T.word ([fa] ++ (uX ++ [da]))
        (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))) L.K,
      R.selOn laws (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))
          (fun s => ∃ σ : SelWord R, s.1 = T.selWord readers hreaders (T.moveSel readers hreaders g⁻¹
            (leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ)) [⟨fa, i⟩]) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ++
            (σ ++ [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j])) * (Γ * Z) =
        R.selOn laws (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))
          (fun s => ∃ σ : SelWord R, s.1 = T.selWord readers hreaders (T.moveSel readers hreaders g⁻¹
            (leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ)) [⟨fa, i⟩]) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ++
            (σ ++ [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j])))
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ),
      M.isLine x.1)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin (R.readerCount b)) c, ∃ c', 0 < M.mult b i c c') (c c₂ : Fin M.blocks)
    (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j] c = some c₂) :
    Set.InjOn (wrapMap ML T mat A readers hreaders (ML.lmatM Γ) ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂)
      (stationSpace ML T A readers hreaders (leftLift T.σ [da] ρ) uX wX tX htX g c₂) := by
  obtain ⟨Z, hZ⟩ := hgate
  exact wrapMap_injOn hA hT hR ρ fa da i j tX htX g _
    (fun G hG h0 => ML.compProgram_lmatM_eq_zero_of_range Γ _ Z hZ G hG h0) hl hrow c c₂ hc₂

end Kernel

end SymPlGH.Paper.StepsDiscs
