module

public import SymPlGH.Decision.Even.Exist.EntranceInput
public import SymPlGH.Decision.Even.Exist.BankFill
public import SymPlGH.Decision.Even.CertEntMore

/-!
# The laws of the entrance of an even certificate from the entrance coupons of the replay table

Theorem 42.1, test 1, and Theorem 42.2 (the construction at FRT), with Lemma 14.20,
Section 14 and Lemma 14.13. The strings of the entrance are whole letters (`WholeLetters`): the string of the
shore `s` and grade `j` is one whole letter of the word `str s j` of the entrance coupons of the replay table
(`EntranceCoupons`). Theorem 42.2 absorbs the gauges into the rows: the class vectors of the string of grade `j`
hold `γ(i)^j` times the costate entries `vec s j i` (`EntFill.vec`), the gauge slots and the edge constant hold one,
and the edge slot holds the edge coupon divided by its constant. Then:

* the costate law of the own passage on every string is the matched identity of the entrance coupons read on the
  whole letter (`EntranceCoupons.matched`);
* the edge law `γ_L(x) γ_R(y) Σ V_R V_L E = e · H_(xy)²` is the square source of the entrance coupons
  (`EntranceCoupons.edgeValue`) divided by its constant, with the Hadamard slot the block of the datum
  (`EntranceCoupons.hadamard`);
* the gauges are one, so their order divides `N`;

and with the laws of `ζ` (a statement on the datum) the certificate has the laws of the entrance
(`entLaws_of_fill`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.NativeOwner
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  {I : EvenTableInputs E St Cat} {FD : I.FieldDecoderSquares} {typing : RouteTyping}
  {block : ℕ → ℕ → D.presentation.field.K} {field : Bool → ℕ → ℕ → D.presentation.field.K}

/-! ### The replay table against the table letters -/

/-- The replay table gives every old letter its dimension. -/
theorem replay_dim (x : ℕ) (hx : x ∈ E.oldLetters) : (I.replayTable FD typing).alphabet.dim x = E.dim x := by
  have hlt : x < E.letterCount := by
    simpa [EvenTableLetters.oldLetters, EvenTableLetters.letterCount] using hx
  have h1 : x ≠ E.letterCount := by omega
  have h2 : x ≠ E.letterCount + 1 := by omega
  have h3 : x ≠ E.letterCount + 2 := by omega
  simp [ReplayTable.alphabet, physicalAlphabet, EvenTableInputs.replayTable, tablePhysicalLabels, h1, h2, h3]

/-- The replay table gives every letter of a word of old letters its dimension. -/
theorem replay_dim_word (W : Word) (hW : ∀ a ∈ W, a.1 ∈ E.oldLetters) :
    ∀ a ∈ W, (I.replayTable FD typing).alphabet.dim a.1 = E.dim a.1 := fun a ha => replay_dim a.1 (hW a ha)

/-! ### The fill of the entrance -/

variable (I FD typing) in
/-- **The fill of the entrance of an even certificate from the entrance coupons** (Theorem 42.1): the colours
`N` of the grades are those of the coupons; the string of a shore and a grade is one whole letter `xs s j` of
the word `str s j`; its class vectors hold `γ(i)^j` times the costate entries; the gauge slots, the edge
constant and its inverse hold one; the edge slot holds the edge coupon divided by its constant; the Hadamard
slot holds the block of the datum. -/
structure EntFill (ent : EntranceCoupons (I.replayTable FD typing) E.ι block field) (wl : ℕ → Word)
    (xs : Bool → ℕ → ℕ) (s : Shape) (lay : EvenLayout) (R : EvenRoles) (Ent : EntRoles) (A : ℕ → FM) : Prop where
  N : lay.N = ent.N
  len : ∀ sh, (Ent.strings sh).length = lay.N
  word : ∀ sh j, 1 ≤ j → j ≤ lay.N → (Ent.str sh j).1 = [(xs sh j, false)] ∧ xs sh j < R.letters.length ∧
    wl (xs sh j) = ent.str sh j
  vec : ∀ sh j, 1 ≤ j → j ≤ lay.N → ∀ y < R.dim (xs sh j), ∀ i < lay.P,
    (evenAug s lay).mat A (Ent.str sh j).2.1 y i = E.K.complexEmbedding (ent.gauge sh i) ^ j *
      E.K.complexEmbedding (ent.vec sh j i (unflat (dimsOf E.dim (ent.str sh j)) y))
  gauge : ∀ sh, ∀ x < lay.P, (evenAug s lay).mat A (Ent.gauge sh) x 0 = 1
  edge : ∀ a < R.dim (xs true 1), ∀ b < R.dim (xs false 1),
    (evenAug s lay).mat A Ent.edge (a * R.dim (xs false 1) + b) 0 =
      E.K.complexEmbedding (ent.edge.eval (I.replayTable FD typing).alphabet ent.fixedWords
        (unflat (dimsOf E.dim (ent.str true 1)) a ++ unflat (dimsOf E.dim (ent.str false 1)) b) []) /
      E.K.complexEmbedding (E.ι ent.econst)
  econst : (evenAug s lay).mat A Ent.econst 0 0 = 1
  einv : (evenAug s lay).mat A Ent.einv 0 0 = 1
  hslot : ∀ x < lay.P, ∀ y < lay.P, (evenAug s lay).mat A R.hslot x y = E.K.complexEmbedding (natEntry E.H x y)

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles} {Ent : EntRoles}
  {ent : EntranceCoupons (I.replayTable FD typing) E.ι block field} {wl : ℕ → Word} {xs : Bool → ℕ → ℕ}

/-- A string of the list of a shore is the string of a grade. -/
theorem mem_strings {sh : Bool} {S : EntString} (hlen : (Ent.strings sh).length = lay.N) (hS : S ∈ Ent.strings sh) :
    ∃ j, 1 ≤ j ∧ j ≤ lay.N ∧ Ent.str sh j = S := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hS
  refine ⟨i + 1, by omega, by omega, ?_⟩
  simp only [EntRoles.str, Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ hi]

/-- A sum over the indices of a whole letter of a word is the sum over the assignments of the word. -/
theorem sum_whole_cert (W : WholeFill E wl s lay R A) {x : ℕ} (hx : x < R.letters.length) {M : Type}
    [AddCommMonoid M] (f : List ℕ → M) :
    ∑ c : Fin (R.dim x), f (unflat (dimsOf E.dim (wl x)) c.val) = sumOver E.dim (wl x) f := by
  rw [sum_fin_congr_dim (W.dim x hx) (fun c => f (unflat (dimsOf E.dim (wl x)) c))]
  exact sum_whole_eq_sumOver x f

/-- **The costate law of the own passage on a string** (Section 14 and Lemmas 14.13 and 14.20). -/
theorem entFill_matched (W : WholeFill E wl s lay R A) (F : EntFill I FD typing ent wl xs s lay R Ent A)
    (sh : Bool) (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ lay.N) (i k : ℕ) (hi : i < lay.P) (hk : k < lay.P) (y' : List ℕ)
    (vy' : Valid R.dim (Ent.str sh j).1 y') :
    sumOver R.dim (Ent.str sh j).1 (fun y => (evenAug s lay).mat A (Ent.str sh j).2.1
        (flatOf (dimsOf R.dim (Ent.str sh j).1) y) i * wordBlock lay.P (passR s lay A R sh) (Ent.str sh j).1 k i y y') =
      if k = i then (evenAug s lay).mat A (Ent.str sh j).2.1 (flatOf (dimsOf R.dim (Ent.str sh j).1) y') i else 0 := by
  obtain ⟨hw, hx, hwl⟩ := F.word sh j h1 hj
  rw [hw] at vy' ⊢
  obtain ⟨c', rfl, hc'⟩ := valid_one_letter (M := (xs sh j, false)) vy'
  have hP := W.P
  have hold : ∀ a ∈ ent.str sh j, a.1 ∈ E.oldLetters := ent.strOld sh j
  have hd : R.dim (xs sh j) = wholeDim E.dim wl (xs sh j) := W.dim _ hx
  -- the passage of the whole letter is the passage of the word
  have hb : ∀ c : Fin (R.dim (xs sh j)), wordBlock lay.P (passR s lay A R sh) [(xs sh j, false)] k i [c.val] [c'] =
      E.K.complexEmbedding (wordBlock q (E.pass sh) (ent.str sh j) k i (unflat (dimsOf E.dim (ent.str sh j)) c.val)
        (unflat (dimsOf E.dim (ent.str sh j)) c')) := by
    intro c
    rw [wordBlock_single, ite_eq_left hk, passR_whole E wl W sh (xs sh j, false) hx k i c.val c' hk hi c.isLt hc',
      map_wordBlock]
    simp only [wholeBlocks, Bool.false_eq_true, ite_false, hwl]
    rfl
  simp only [sumOver, flatOf_dims_single]
  rw [Finset.sum_congr rfl fun c _ => by rw [hb c, F.vec sh j h1 hj c.val c.isLt i hi]]
  -- the costate law of the coupons, read in `ℂ`
  have hlt : c' < (dimsOf E.dim (ent.str sh j)).prod := by rw [← hwl]; exact lt_of_lt_of_eq hc' hd
  have hv := valid_unflat (dim := E.dim) (W := ent.str sh j) (r := c') hlt
  have e := ent.matched sh j h1 (F.N ▸ hj) i k (show _ < q from hP ▸ hi) (show _ < q from hP ▸ hk) _
    (valid_dim_congr (fun a ha => (replay_dim a.1 (hold a ha)).symm) hv)
  rw [sumOver_dim_congr (ent.str sh j) (replay_dim_word _ hold)] at e
  have e' := congrArg E.K.complexEmbedding e
  rw [map_sumOver] at e'
  simp only [map_mul] at e'
  have hsum := sum_whole_cert W hx (fun y => E.K.complexEmbedding (ent.gauge sh i) ^ j *
    (E.K.complexEmbedding (ent.vec sh j i y) *
      E.K.complexEmbedding (wordBlock q (E.pass sh) (ent.str sh j) k i y (unflat (dimsOf E.dim (ent.str sh j)) c'))))
  rw [hwl] at hsum
  rw [show (∑ c : Fin (R.dim (xs sh j)), E.K.complexEmbedding (ent.gauge sh i) ^ j *
        E.K.complexEmbedding (ent.vec sh j i (unflat (dimsOf E.dim (ent.str sh j)) c.val)) *
        E.K.complexEmbedding (wordBlock q (E.pass sh) (ent.str sh j) k i (unflat (dimsOf E.dim (ent.str sh j)) c.val)
          (unflat (dimsOf E.dim (ent.str sh j)) c'))) =
      ∑ c : Fin (R.dim (xs sh j)), E.K.complexEmbedding (ent.gauge sh i) ^ j *
        (E.K.complexEmbedding (ent.vec sh j i (unflat (dimsOf E.dim (ent.str sh j)) c.val)) *
        E.K.complexEmbedding (wordBlock q (E.pass sh) (ent.str sh j) k i (unflat (dimsOf E.dim (ent.str sh j)) c.val)
          (unflat (dimsOf E.dim (ent.str sh j)) c'))) from Finset.sum_congr rfl fun c _ => by ring]
  rw [hsum, sumOver_mul_left]
  change E.K.complexEmbedding (ent.gauge sh i) ^ j * sumOver E.dim (ent.str sh j) (fun y =>
      E.K.complexEmbedding (ent.vec sh j i y) *
        E.K.complexEmbedding (wordBlock q (E.pass sh) (ent.str sh j) k i y (unflat (dimsOf E.dim (ent.str sh j)) c'))) = _
  have e'' : sumOver E.dim (ent.str sh j) (fun y => E.K.complexEmbedding (ent.vec sh j i y) *
      E.K.complexEmbedding (wordBlock q (E.pass sh) (ent.str sh j) k i y (unflat (dimsOf E.dim (ent.str sh j)) c'))) =
      E.K.complexEmbedding (if k = i then ent.vec sh j i (unflat (dimsOf E.dim (ent.str sh j)) c') else 0) := e'
  rw [e'']
  rw [F.vec sh j h1 hj c' hc' i hi]
  split_ifs <;> simp

/-- **The edge law** (Lemma 14.13): `γ_L(x) γ_R(y) Σ V_R V_L E = e · H_(xy)²` with the gauges absorbed into the
class vectors and the edge coupon divided by its constant. -/
theorem entFill_edge (W : WholeFill E wl s lay R A) (F : EntFill I FD typing ent wl xs s lay R Ent A) (x : ℕ)
    (hx : x < lay.P) (y : ℕ) (hy : y < lay.P) :
    (evenAug s lay).mat A (Ent.gauge false) x 0 * (evenAug s lay).mat A (Ent.gauge true) y 0 *
      ∑ a ∈ Finset.range (strDim R (Ent.str true 1)), ∑ b ∈ Finset.range (strDim R (Ent.str false 1)),
        (evenAug s lay).mat A (Ent.str true 1).2.1 a y * (evenAug s lay).mat A (Ent.str false 1).2.1 b x *
          (evenAug s lay).mat A Ent.edge (a * strDim R (Ent.str false 1) + b) 0 =
      (evenAug s lay).mat A Ent.econst 0 0 * (evenAug s lay).mat A R.hslot x y ^ 2 := by
  have hN : 1 ≤ lay.N := F.N ▸ ent.N_pos
  have hP := W.P
  obtain ⟨hwR, hxR, hwlR⟩ := F.word true 1 le_rfl hN
  obtain ⟨hwL, hxL, hwlL⟩ := F.word false 1 le_rfl hN
  have sR : strDim R (Ent.str true 1) = R.dim (xs true 1) := by simp [strDim, hwR, dimsOf]
  have sL : strDim R (Ent.str false 1) = R.dim (xs false 1) := by simp [strDim, hwL, dimsOf]
  set φ := E.K.complexEmbedding with hφ
  set uR : ℕ → List ℕ := unflat (dimsOf E.dim (ent.str true 1)) with huR
  set uL : ℕ → List ℕ := unflat (dimsOf E.dim (ent.str false 1)) with huL
  set S := ∑ a : Fin (R.dim (xs true 1)), ∑ b : Fin (R.dim (xs false 1)),
    φ (ent.vec true 1 y (uR a.val)) *
      φ (ent.edge.eval (I.replayTable FD typing).alphabet ent.fixedWords (uR a.val ++ uL b.val) []) *
      φ (ent.vec false 1 x (uL b.val)) with hS
  have hne : φ (E.ι ent.econst) ≠ 0 := by
    rw [map_ne_zero_iff _ E.K.complexEmbedding_injective, map_ne_zero_iff _ E.ι.injective]
    exact ent.econst_ne
  -- the sum of the certificate is the sum of the coupons over the scale
  have lhs : (evenAug s lay).mat A (Ent.gauge false) x 0 * (evenAug s lay).mat A (Ent.gauge true) y 0 *
      ∑ a ∈ Finset.range (strDim R (Ent.str true 1)), ∑ b ∈ Finset.range (strDim R (Ent.str false 1)),
        (evenAug s lay).mat A (Ent.str true 1).2.1 a y * (evenAug s lay).mat A (Ent.str false 1).2.1 b x *
          (evenAug s lay).mat A Ent.edge (a * strDim R (Ent.str false 1) + b) 0 =
      φ (ent.gauge true y) * φ (ent.gauge false x) / φ (E.ι ent.econst) * S := by
    rw [sR, sL, F.gauge false x hx, F.gauge true y hy, one_mul, one_mul, Finset.sum_range]
    simp only [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [F.vec true 1 le_rfl hN a.val a.isLt y hy, F.vec false 1 le_rfl hN b.val b.isLt x hx,
      F.edge a.val a.isLt b.val b.isLt, pow_one, pow_one, div_eq_mul_inv, div_eq_mul_inv]
    ring
  -- the square source of the coupons
  have holdR : ∀ a ∈ ent.str true 1, a.1 ∈ E.oldLetters := ent.strOld true 1
  have holdL : ∀ a ∈ ent.str false 1, a.1 ∈ E.oldLetters := ent.strOld false 1
  have ev := ent.edgeValue x y (show _ < q from hP ▸ hx) (show _ < q from hP ▸ hy)
  rw [sumOver_dim_congr (ent.str true 1) (replay_dim_word _ holdR)] at ev
  simp only [sumOver_dim_congr (ent.str false 1) (replay_dim_word _ holdL)] at ev
  have ev' := congrArg φ ev
  simp only [map_mul, map_sumOver, map_pow] at ev'
  have hS' : S = sumOver E.dim (ent.str true 1) (fun w => sumOver E.dim (ent.str false 1) (fun w' =>
      φ (ent.vec true 1 y w) * φ (ent.edge.eval (I.replayTable FD typing).alphabet ent.fixedWords (w ++ w') []) *
        φ (ent.vec false 1 x w'))) := by
    simp only [hS, huR, huL]
    rw [← hwlR]
    rw [sum_whole_cert W hxR (fun w => ∑ b : Fin (R.dim (xs false 1)), φ (ent.vec true 1 y w) *
      φ (ent.edge.eval (I.replayTable FD typing).alphabet ent.fixedWords (w ++
        unflat (dimsOf E.dim (ent.str false 1)) b.val) []) * φ (ent.vec false 1 x (unflat (dimsOf E.dim
          (ent.str false 1)) b.val)))]
    refine sumOver_congr E.dim _ fun w _ => ?_
    rw [← hwlL]
    exact sum_whole_cert W hxL (fun w' => φ (ent.vec true 1 y w) *
      φ (ent.edge.eval (I.replayTable FD typing).alphabet ent.fixedWords (w ++ w') []) * φ (ent.vec false 1 x w'))
  have hb : natEntry E.H x y = E.ι (block x y) := ent.hadamard x y (show _ < q from hP ▸ hx) (show _ < q from hP ▸ hy)
  rw [lhs, F.econst, F.hslot x hx y hy, one_mul, hb, hS', div_mul_eq_mul_div, div_eq_iff hne]
  linear_combination ev'

/-- **The laws of the entrance from the fill** (Theorem 42.1). -/
theorem entLaws_of_fill (W : WholeFill E wl s lay R A) (F : EntFill I FD typing ent wl xs s lay R Ent A) {t n : ℕ}
    {cExp : List (List ℕ)}
    (hz : ZetaLaws t n lay.P cExp ((evenAug s lay).mat A Ent.zslot 0 0) ((evenAug s lay).mat A R.hslot)) :
    EntLaws s lay R Ent A t n cExp where
  zeta := hz
  npos := F.N ▸ ent.N_pos
  len := F.len
  gauge := fun sh x hx => by rw [F.gauge sh x hx, one_pow]
  matched := fun sh S hS i hi k hk y' vy' => by
    obtain ⟨j, h1, hj, rfl⟩ := mem_strings (F.len sh) hS
    exact entFill_matched W F sh j h1 hj i k hi hk y' vy'
  einv := by rw [F.econst, F.einv, one_mul]
  edge := fun x hx y hy => entFill_edge W F x hx y hy

end SymPlGH.Decision.Even.Exist
