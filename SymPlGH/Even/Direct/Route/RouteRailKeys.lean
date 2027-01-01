module

public import SymPlGH.Even.Direct.Route.RouteCouponMem
public import SymPlGH.Even.Direct.CornerLaws
public import SymPlGH.Even.Direct.AssignmentLaws

/-!
# The rail passages of the even datum are bank members

Theorem 14.1 (the blocks of the passage of a physical strand through an
old letter are a nonzero multiple of the compression of an actual placed crossing), Lemma 14.37 (the rail passages).

The coupon of the rail passage of the strand `A_s` through an old letter `x` (words `[A_s, x] → [x, A_s]`, entry the
block `h^x_(j i)(a', a)`) is a bank member at the charts of its words (`EvenDatumCore.couponMem_rail`), when the old
letters are placed as their physical words and the strand is placed on one port of its shore. The crossing of
`ActualLetter.crossing` is a gadget from the word `s :: x` to the word `x ++ [s]`; it is recast to the physical words
of the coupon, and the compression by the strand coordinates (the indicator of the colour `j` of the shore) picks the
entries of the crossing at the strand colours.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix Kronecker

/-- A cons of a list read at a cast index is the entry of the cons list. -/
theorem cons_get_cast {α : Type} (l : List α) (b d : α) {m : ℕ} (h : m = l.length + 1) (j : Fin m) :
    (Fin.cons b l.get : Fin (l.length + 1) → α) (Fin.cast h j) = (b :: l).getD j.val d := by
  obtain ⟨v, hv⟩ := j
  cases v with
  | zero => rfl
  | succ v =>
    have hv' : v < l.length := by omega
    change l.get ⟨v, hv'⟩ = (b :: l).getD (v + 1) d
    rw [List.getD_cons_succ, List.getD_eq_getElem _ _ hv', List.get_eq_getElem]

/-- A snoc of a list read at a cast index is the entry of the appended list. -/
theorem snoc_get_cast {α : Type} (l : List α) (b d : α) {m : ℕ} (h : m = l.length + 1) (j : Fin m) :
    (Fin.snoc l.get b : Fin (l.length + 1) → α) (Fin.cast h j) = (l ++ [b]).getD j.val d := by
  obtain ⟨v, hv⟩ := j
  simp only [Fin.snoc, Fin.cast_mk]
  by_cases hl : v < l.length
  · simp only [hl, ↓reduceDIte]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hl]
    rfl
  · have hv' : v = l.length := by omega
    subst hv'
    simp only [hl, ↓reduceDIte]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
    simp

/-- The rail embedding at one colour is the indicator of the strand colour. -/
theorem railEmbed_single {q : ℕ} (s : Bool) (j : Fin q) (c : Fin q ⊕ Fin q) :
    railEmbed s j.val [c] = if c = strandColour s j then 1 else 0 := by
  have := railEmbed_apply s (fun _ => c) j
  simpa using this.symm

/-- The rail embedding below `q` at one colour is the indicator of the strand colour. -/
theorem railEmbed_lt {q : ℕ} (s : Bool) {j : ℕ} (h : j < q) (c : Fin q ⊕ Fin q) :
    railEmbed s j [c] = if c = strandColour s ⟨j, h⟩ then 1 else 0 :=
  railEmbed_single s ⟨j, h⟩ c

/-- The list of a snoc is the list followed by the new entry. -/
theorem ofFn_snoc_eq {α : Type} {n : ℕ} (y : Fin n → α) (y0 : α) :
    List.ofFn (Fin.snoc y y0 : Fin (n + 1) → α) = List.ofFn y ++ [y0] := by
  rw [List.ofFn_succ']
  simp

/-- Summing the two-letter rail sum against the Kronecker deltas at `c1` and `c2` sets the summed
    letters `x` and `y0` to `c1` and `c2`. -/
theorem collapse_two {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ] (c1 c2 : α)
    (f : β → ℂ) (h : γ → ℂ) (g : α → β → α → γ → ℂ) :
    ∑ x, ∑ z, (∑ y0, ∑ y, star (f y * if y0 = c2 then 1 else 0) * g y0 y x z) * ((if x = c1 then 1 else 0) * h z) =
      ∑ z, (∑ y, star (f y) * g c2 y c1 z) * h z := by
  rw [Finset.sum_eq_single c1 (fun x _ hx => by simp [hx]) (by simp)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single c2 (fun y0 _ hy => by simp [hy]) (by simp)]
  simp

section Sums

variable {q : ℕ}

/-- A sum over colourings is unchanged by recasting the colouring. -/
theorem sum_colouringCast {m k : ℕ} (h : m = k) (F : (Fin m → Fin q ⊕ Fin q) → ℂ) :
    ∑ X, F X = ∑ X' : Fin k → Fin q ⊕ Fin q, F ((colouringCast h).symm X') :=
  (Equiv.sum_comp (colouringCast h).symm F).symm

/-- The list of a recast colouring is the list of the colouring. -/
theorem ofFn_colouringCast_symm {m k : ℕ} (h : m = k) (X : Fin k → Fin q ⊕ Fin q) :
    List.ofFn ((colouringCast h).symm X) = List.ofFn X := by
  subst h
  rfl

/-- A sum over colourings splits off the first colour. -/
theorem sum_fin_cons {n : ℕ} (F : (Fin (n + 1) → Fin q ⊕ Fin q) → ℂ) :
    ∑ X, F X = ∑ x0 : Fin q ⊕ Fin q, ∑ z : Fin n → Fin q ⊕ Fin q, F (Fin.cons x0 z) := by
  rw [← (Fin.consEquiv fun _ => Fin q ⊕ Fin q).sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over colourings splits off the last colour. -/
theorem sum_fin_snoc {n : ℕ} (F : (Fin (n + 1) → Fin q ⊕ Fin q) → ℂ) :
    ∑ X, F X = ∑ x0 : Fin q ⊕ Fin q, ∑ z : Fin n → Fin q ⊕ Fin q, F (Fin.snoc z x0) := by
  rw [← (Fin.snocEquiv fun _ => Fin q ⊕ Fin q).sum_comp, Fintype.sum_prod_type]
  rfl

end Sums

section Rail

variable {q : ℕ} {P : Presentation q q} (R₀ : ResiduePalette P) {L : ExactFieldPresentation} [StarRing L.K]
  (ι : P.field.K →+* L.K) (period : ℕ)

/-- The physical words of the letters with a strand `A` on one port of the shore `s`. -/
def railFine (A : ℕ) (s : Bool) (fine : ℕ → List Bool) : ℕ → List Bool := fun m => if m = A then [s] else fine m

/-- The coordinates of the letters read in `ℂ`, with the strand `A` read by the colours of the shore `s`. -/
def railEmb (A : ℕ) (s : Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K) : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ :=
  fun m a w => if m = A then railEmbed s a w else L.complexEmbedding (embed m a w)

/-- The current words of the letters, loosened, with the strand `A` at the current `0`. -/
def railCur (A : ℕ) (current : ℕ → List R₀.PortCurrent) : ℕ → List (localExt R₀ period ι).PortCurrent :=
  fun m => if m = A then [0] else (current m).map (R₀.loosenCurrent period)

variable (ι_emb : ∀ z, L.complexEmbedding (ι z) = P.field.complexEmbedding z)
  (star_emb : ∀ z : L.K, L.complexEmbedding (star z) = star (L.complexEmbedding z))

include ι_emb star_emb in
/-- **The rail passage of a strand through an old letter is a bank member at the charts of its words** (Theorem 14.1
and Lemma 14.37): the coupon on `[A_s, x] → [x, A_s]` with the blocks of the passage of `A_s` through `x`. -/
theorem EvenDatumCore.couponMem_rail {names : List ℕ} (T : ReplayTable L.K)
    (C : EvenDatumCore L.K L.complexEmbedding names T.alphabet.dim) (f : ℂ → L.K) (conj : L.K →+* L.K)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K} {current : ℕ → List R₀.PortCurrent}
    {couponType : ℕ → Word × Word} {codeWord : ℕ → List Bool} {codeCurrent : ℕ → List R₀.PortCurrent}
    {codeEmbed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K}
    (actual : ReplayTable.ActualFor R₀ ι T fine embed current couponType codeWord codeCurrent codeEmbed)
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (T.alphabet.dim names[i])))
    (placed : ∀ x ∈ T.oldLetters, (pl (C.nameIdx x)).PlacedAs (fine x) ((current x).map (R₀.loosenCurrent period))
      (fun a c => L.complexEmbedding (embed x a c)))
    (old : ∀ x ∈ T.oldLetters, x ∈ names) (s : Bool) (hA : T.L.strand s ∈ names)
    (placedA : (pl (C.nameIdx (T.L.strand s))).PlacedAs [s] [0] (railEmbed s)) (hq : T.q = q)
    (x : Letter) (hx : x.1 ∈ T.oldLetters) (k : Fin C.coupons)
    (hw : C.couponWords k = ([(T.L.strand s, false), x], [x, (T.L.strand s, false)]))
    (ht : ∀ o i, C.couponTable k o i = T.pass s x (o.getD 1 0) (i.headD 0) (o.headD 0) (i.getD 1 0)) :
    C.CouponMem R₀ ι period f conj codePl pl k := by
  obtain ⟨x1, xo⟩ := x
  have hxA : x1 ≠ T.L.strand s := by
    intro h
    rw [h] at hx
    cases s
    · exact T.physicalLetters.1 hx
    · exact T.physicalLetters.2.1 hx
  obtain ⟨c, hc, G, hG⟩ := (actual.letter x1 hx).crossing s xo
  set A := T.L.strand s with hAdef
  have eF : orFine (railFine A s fine) (A, false) = [s] := by simp [orFine, railFine]
  have eFx : orFine (railFine A s fine) (x1, xo) = orFine fine (x1, xo) := by simp [orFine, railFine, hxA]
  have hfU : wordFine (railFine A s fine) [(A, false), (x1, xo)] = s :: orFine fine (x1, xo) := by
    simp [wordFine, eF, eFx]
  have hfV : wordFine (railFine A s fine) [(x1, xo), (A, false)] = orFine fine (x1, xo) ++ [s] := by
    simp [wordFine, eF, eFx]
  have eC : orCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) (A, false) = [0] := by
    simp [orCurrent, railCur]
  have eCx : orCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) (x1, xo) =
      (orCurrent R₀ current (x1, xo)).map (R₀.loosenCurrent period) := by
    cases xo <;> simp [orCurrent, railCur, hxA, List.map_reverse, List.map_map, Function.comp_def,
      loosenCurrent_neg]
  have hcU : wordCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) [(A, false), (x1, xo)] =
      0 :: (orCurrent R₀ current (x1, xo)).map (R₀.loosenCurrent period) := by
    simp [wordCurrent, eC, eCx]
  have hcV : wordCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) [(x1, xo), (A, false)] =
      (orCurrent R₀ current (x1, xo)).map (R₀.loosenCurrent period) ++ [0] := by
    simp [wordCurrent, eC, eCx]
  have hX : (wordFine (railFine A s fine) [(A, false), (x1, xo)]).length = (orFine fine (x1, xo)).length + 1 := by
    rw [hfU]; rfl
  have hY : (wordFine (railFine A s fine) [(x1, xo), (A, false)]).length = (orFine fine (x1, xo)).length + 1 := by
    rw [hfV, List.length_append]; rfl
  have uEq : (Fin.cons s (orFine fine (x1, xo)).get : Fin ((orFine fine (x1, xo)).length + 1) → Bool) ∘ Fin.cast hX =
      fun j => (wordFine (railFine A s fine) [(A, false), (x1, xo)]).getD j.val false :=
    funext fun j => by
      rw [Function.comp_apply, cons_get_cast _ _ false hX j]
      exact (congrArg (fun l : List Bool => l.getD j.val false) hfU).symm
  have vEq : (Fin.snoc (orFine fine (x1, xo)).get s : Fin ((orFine fine (x1, xo)).length + 1) → Bool) ∘ Fin.cast hY =
      fun j => (wordFine (railFine A s fine) [(x1, xo), (A, false)]).getD j.val false :=
    funext fun j => by
      rw [Function.comp_apply, snoc_get_cast _ _ false hY j]
      exact (congrArg (fun l : List Bool => l.getD j.val false) hfV).symm
  have pEq : (R₀.loosenCurrent period ∘ Fin.cons 0 (currentAt R₀ (orCurrent R₀ current (x1, xo)))) ∘ Fin.cast hX =
      fun j => currentAt (localExt R₀ period ι)
        (wordCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) [(A, false), (x1, xo)]) j := by
    funext j
    obtain ⟨v, hv⟩ := j
    rw [hcU]
    cases v with
    | zero =>
      change R₀.loosenCurrent period 0 = _
      rw [R₀.loosenCurrent_zero]
      rfl
    | succ v =>
      change R₀.loosenCurrent period ((orCurrent R₀ current (x1, xo)).getD v 0) = _
      unfold currentAt
      rw [List.getD_cons_succ]
      exact currentAt_map R₀ _ (R₀.loosenCurrent_zero period) _ (⟨v, by omega⟩ : Fin (v + 1))
  have qEq : (R₀.loosenCurrent period ∘ Fin.snoc (currentAt R₀ (orCurrent R₀ current (x1, xo))) 0) ∘ Fin.cast hY =
      fun j => currentAt (localExt R₀ period ι)
        (wordCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) [(x1, xo), (A, false)]) j := by
    funext j
    obtain ⟨v, hv⟩ := j
    rw [hcV]
    simp only [Function.comp_apply, Fin.snoc, Fin.cast_mk]
    unfold currentAt
    have hlen : (orCurrent R₀ current (x1, xo)).length = (orFine fine (x1, xo)).length := by
      cases xo <;> simp [orCurrent, orFine, (actual.letter x1 hx).currentLength]
    by_cases hl : v < (orFine fine (x1, xo)).length
    · simp only [hl, ↓reduceDIte]
      rw [List.getD_append _ _ _ _ (by simp; omega)]
      exact currentAt_map R₀ _ (R₀.loosenCurrent_zero period) _ (⟨v, hl⟩ : Fin _)
    · have hv' : v = (orFine fine (x1, xo)).length := by omega
      subst hv'
      simp only [hl, ↓reduceDIte]
      rw [cast_eq, R₀.loosenCurrent_zero, List.getD_append_right _ _ _ _ (by simp; omega)]
      simp [hlen]
  have hG1 := ResiduePalette.currentCodeMapBank_coefficientExtend ι ι_emb
    (ResiduePalette.currentCodeMapBank_phaseLoosened period (R₀.table_mem G))
  have hN := (localExt R₀ period ι).currentCodeMapBank_recastCuts hG1 hX hY uEq vEq pEq qEq
    (colouringCast hX) (colouringCast hY) (Matrix.submatrix_one_equiv (colouringCast hX))
    (Matrix.submatrix_one_equiv (colouringCast hY))
  have pA : (pl (C.nameIdx A)).PlacedAs (railFine A s fine A) (railCur R₀ ι period A current A) (railEmb A s embed A) := by
    rw [show railFine A s fine A = [s] from ite_eq_left rfl, show railCur R₀ ι period A current A = [0] from ite_eq_left rfl,
      show railEmb A s embed A = railEmbed s from funext fun _ => funext fun _ => ite_eq_left rfl]
    exact placedA
  have px : (pl (C.nameIdx x1)).PlacedAs (railFine A s fine x1) (railCur R₀ ι period A current x1)
      (railEmb A s embed x1) := by
    rw [show railFine A s fine x1 = fine x1 from ite_eq_right hxA,
      show railCur R₀ ι period A current x1 = (current x1).map (R₀.loosenCurrent period) from ite_eq_right hxA,
      show railEmb A s embed x1 = fun a c => L.complexEmbedding (embed x1 a c) from
        funext fun _ => funext fun _ => ite_eq_right hxA]
    exact placed x1 hx
  have hpl : ∀ a ∈ [(A, false), (x1, xo)], a.1 ∈ names ∧ (pl (C.nameIdx a.1)).PlacedAs (railFine A s fine a.1)
      (railCur R₀ ι period A current a.1) (railEmb A s embed a.1) := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨hA, pA⟩
    · exact ⟨old x1 hx, px⟩
  refine C.couponMem_of_physical R₀ ι period f conj hf codePl pl (railFine A s fine) (railEmb A s embed)
    (railCur R₀ ι period A current) k [(A, false), (x1, xo)] [(x1, xo), (A, false)] (by rw [hw]) (by rw [hw])
    hpl (fun a ha => hpl a (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto)) hN c hc ?_
  have dimx : T.alphabet.dim x1 = T.old.dim x1 := by
    have h1 : x1 ≠ T.L.strandL := fun e => T.physicalLetters.1 (e ▸ hx)
    have h2 : x1 ≠ T.L.strandR := fun e => T.physicalLetters.2.1 (e ▸ hx)
    have h3 : x1 ≠ T.L.host := fun e => T.physicalLetters.2.2 (e ▸ hx)
    simp [ReplayTable.alphabet, physicalAlphabet, h1, h2, h3]
  have dimA : T.alphabet.dim A = q := (T.dim_strand s).trans hq
  have eE : orEmbed (railEmb A s embed) (A, false) = railEmbed s := by
    funext a w
    simp [orEmbed, railEmb]
  have eEx : orEmbed (railEmb A s embed) (x1, xo) = orEmbed (fun m a w => L.complexEmbedding (embed m a w)) (x1, xo) := by
    funext a w
    simp [orEmbed, railEmb, hxA]
  intro o i ho hi
  obtain ⟨a', j, rfl, ha', hj⟩ := valid_pair ho
  obtain ⟨i0, b, rfl, hi0, hb⟩ := valid_pair hi
  have hz : ∀ z : Fin (orFine fine (x1, xo)).length → Fin q ⊕ Fin q,
      (List.ofFn z).length = (orFine fine (x1, xo)).length := fun z => List.length_ofFn
  have wU : ∀ (x0 : Fin q ⊕ Fin q) (z : Fin (orFine fine (x1, xo)).length → Fin q ⊕ Fin q),
      wordEmbed (railFine A s fine) (railEmb A s embed) [(A, false), (x1, xo)] [i0, b] (x0 :: List.ofFn z) =
        railEmbed s i0 [x0] * orEmbed (fun m a w => L.complexEmbedding (embed m a w)) (x1, xo) b (List.ofFn z) := by
    intro x0 z
    simp only [wordEmbed, eF, eFx, eE, eEx, List.length_singleton, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero]
    rw [List.take_of_length_le (hz z).le, List.drop_of_length_le (hz z).le]
    simp [wordEmbed]
  have wV : ∀ (y0 : Fin q ⊕ Fin q) (y : Fin (orFine fine (x1, xo)).length → Fin q ⊕ Fin q),
      wordEmbed (railFine A s fine) (railEmb A s embed) [(x1, xo), (A, false)] [a', j] (List.ofFn y ++ [y0]) =
        orEmbed (fun m a w => L.complexEmbedding (embed m a w)) (x1, xo) a' (List.ofFn y) * railEmbed s j [y0] := by
    intro y0 y
    simp only [wordEmbed, eF, eFx, eE, eEx]
    rw [List.take_left' (hz y), List.drop_left' (hz y)]
    simp [wordEmbed]
  have hjq : j < q := dimA ▸ hj
  have hi0q : i0 < q := dimA ▸ hi0
  rw [ht]
  change L.complexEmbedding (T.pass s (x1, xo) (⟨j, hjq⟩ : Fin q) (⟨i0, hi0q⟩ : Fin q) a' b) = _
  rw [hG _ _ a' b (dimx ▸ ha') (dimx ▸ hb), sum_colouringCast hX, sum_fin_cons]
  simp only [sum_colouringCast hY, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.map_apply,
    ofFn_colouringCast_symm, sum_fin_snoc, List.ofFn_cons, ofFn_snoc_eq, wU, wV, railEmbed_lt s hjq,
    railEmbed_lt s hi0q, map_mul, map_sum, star_emb, ι_emb, orEmbed_map L.complexEmbedding star_emb]
  simp only [collapse_two]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

end Rail

end SymPlGH.Record.Direct
