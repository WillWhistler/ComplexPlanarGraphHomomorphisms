module

public import SymPlGH.Even.Direct.Route.RouteRotKeys

/-!
# The crossings of the forward colours from the right are bank members

The crossing of the forward colour `A_s` of a side from the right with a letter `z` (words `[z, A_s] → [A_s, z]`,
Section 14.10, 'The expansion of the closed diagram') has the entries of the passage of `A_s` through the dual letter of
`z`, as the passage of the dual rail from the right. At an old letter it is a nonzero multiple of the compression of the
turn of the crossing of `z`, the forward strand placed as the dual one on one port of its shore: a bank member at the
charts of its words (`couponMem_rotForward`, Lemma 14.37).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix Kronecker

section Rot

variable {q : ℕ} {P : Presentation q q} (R₀ : ResiduePalette P) {L : ExactFieldPresentation} [StarRing L.K]
  (ι : P.field.K →+* L.K) (period : ℕ)
  (ι_emb : ∀ z, L.complexEmbedding (ι z) = P.field.complexEmbedding z)
  (star_emb : ∀ z : L.K, L.complexEmbedding (star z) = star (L.complexEmbedding z))

set_option linter.deprecated false in
include ι_emb star_emb in
/-- **The crossing of the forward colour of a side from the right with an old letter is a bank member at the charts
of its words** (Lemma 14.37): the coupon on `[z, A_s] → [A_s, z]` with the blocks of the passage of
`A_s` through the dual letter of `z`, a nonzero multiple of the compression of the turn of the crossing of `z`; the
strand `A_s` is placed on one port of its shore. -/
theorem couponMem_rotForward {names : List ℕ} (T : ReplayTable L.K)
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
    (z : Letter) (hz : z.1 ∈ T.oldLetters) (k : Fin C.coupons)
    (hw : C.couponWords k = ([z, (T.L.strand s, false)], [(T.L.strand s, false), z]))
    (ht : ∀ o i, C.couponTable k o i = rotRailEntry T s z o i) :
    C.CouponMem R₀ ι period f conj codePl pl k := by
  obtain ⟨z1, zo⟩ := z
  have hzA : z1 ≠ T.L.strand s := by
    intro h
    rw [h] at hz
    cases s
    · exact T.physicalLetters.1 hz
    · exact T.physicalLetters.2.1 hz
  obtain ⟨c, hc, G, hG⟩ := (actual.letter z1 hz).crossing s zo
  set A := T.L.strand s with hAdef
  have eF : orFine (railFine A s fine) (A, false) = [s] := by simp [orFine, railFine]
  have eFz : orFine (railFine A s fine) (z1, zo) = orFine fine (z1, zo) := by simp [orFine, railFine, hzA]
  have hfU : wordFine (railFine A s fine) [(z1, zo), (A, false)] = orFine fine (z1, zo) ++ [s] := by
    simp [wordFine, eF, eFz]
  have hfV : wordFine (railFine A s fine) [(A, false), (z1, zo)] = s :: orFine fine (z1, zo) := by
    simp [wordFine, eF, eFz]
  have eC : orCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) (A, false) = [0] := by
    simp [orCurrent, railCur]
  have eCz : orCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) (z1, zo) =
      (orCurrent R₀ current (z1, zo)).map (R₀.loosenCurrent period) := by
    cases zo <;> simp [orCurrent, railCur, hzA, List.map_reverse, List.map_map, Function.comp_def,
      loosenCurrent_neg]
  have hcU : wordCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) [(z1, zo), (A, false)] =
      (orCurrent R₀ current (z1, zo)).map (R₀.loosenCurrent period) ++ [0] := by
    simp [wordCurrent, eC, eCz]
  have hcV : wordCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) [(A, false), (z1, zo)] =
      0 :: (orCurrent R₀ current (z1, zo)).map (R₀.loosenCurrent period) := by
    simp [wordCurrent, eC, eCz]
  have hX : (wordFine (railFine A s fine) [(z1, zo), (A, false)]).length = (orFine fine (z1, zo)).length + 1 := by
    rw [hfU, List.length_append]; rfl
  have hY : (wordFine (railFine A s fine) [(A, false), (z1, zo)]).length = (orFine fine (z1, zo)).length + 1 := by
    rw [hfV]; rfl
  have hlen : (orCurrent R₀ current (z1, zo)).length = (orFine fine (z1, zo)).length := by
    cases zo <;> simp [orCurrent, orFine, (actual.letter z1 hz).currentLength]
  have uEq : (Fin.snoc (orFine fine (z1, zo)).get s : Fin ((orFine fine (z1, zo)).length + 1) → Bool) ∘ Fin.cast hX =
      fun j => (wordFine (railFine A s fine) [(z1, zo), (A, false)]).getD j.val false :=
    funext fun j => by
      rw [Function.comp_apply, snoc_get_cast _ _ false hX j]
      exact (congrArg (fun l : List Bool => l.getD j.val false) hfU).symm
  have vEq : (Fin.cons s (orFine fine (z1, zo)).get : Fin ((orFine fine (z1, zo)).length + 1) → Bool) ∘ Fin.cast hY =
      fun j => (wordFine (railFine A s fine) [(A, false), (z1, zo)]).getD j.val false :=
    funext fun j => by
      rw [Function.comp_apply, cons_get_cast _ _ false hY j]
      exact (congrArg (fun l : List Bool => l.getD j.val false) hfV).symm
  have pEq : (R₀.loosenCurrent period ∘ Fin.snoc (currentAt R₀ (orCurrent R₀ current (z1, zo))) 0) ∘ Fin.cast hX =
      fun j => currentAt (localExt R₀ period ι)
        (wordCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) [(z1, zo), (A, false)]) j := by
    funext j
    obtain ⟨v, hv⟩ := j
    rw [hcU]
    simp only [Function.comp_apply, Fin.snoc, Fin.cast_mk]
    unfold currentAt
    by_cases hl : v < (orFine fine (z1, zo)).length
    · simp only [hl, ↓reduceDIte]
      rw [List.getD_append _ _ _ _ (by simp; omega)]
      exact currentAt_map R₀ _ (R₀.loosenCurrent_zero period) _ (⟨v, hl⟩ : Fin _)
    · have hv' : v = (orFine fine (z1, zo)).length := by omega
      subst hv'
      simp only [hl, ↓reduceDIte]
      rw [cast_eq, R₀.loosenCurrent_zero, List.getD_append_right _ _ _ _ (by simp; omega)]
      simp [hlen]
  have qEq : (R₀.loosenCurrent period ∘ Fin.cons 0 (currentAt R₀ (orCurrent R₀ current (z1, zo)))) ∘ Fin.cast hY =
      fun j => currentAt (localExt R₀ period ι)
        (wordCurrent (localExt R₀ period ι) (railCur R₀ ι period A current) [(A, false), (z1, zo)]) j := by
    funext j
    obtain ⟨v, hv⟩ := j
    rw [hcV]
    cases v with
    | zero =>
      change R₀.loosenCurrent period 0 = _
      rw [R₀.loosenCurrent_zero]
      rfl
    | succ v =>
      change R₀.loosenCurrent period ((orCurrent R₀ current (z1, zo)).getD v 0) = _
      unfold currentAt
      rw [List.getD_cons_succ]
      exact currentAt_map R₀ _ (R₀.loosenCurrent_zero period) _ (⟨v, by omega⟩ : Fin (v + 1))
  have hG1 := ResiduePalette.currentCodeMapBank_coefficientExtend ι ι_emb
    (ResiduePalette.currentCodeMapBank_phaseLoosened period (R₀.table_mem (strandTurn G)))
  have hN := (localExt R₀ period ι).currentCodeMapBank_recastCuts hG1 hX hY uEq vEq pEq qEq
    (colouringCast hX) (colouringCast hY) (Matrix.submatrix_one_equiv (colouringCast hX))
    (Matrix.submatrix_one_equiv (colouringCast hY))
  have pA : (pl (C.nameIdx A)).PlacedAs (railFine A s fine A) (railCur R₀ ι period A current A)
      (railEmb A s embed A) := by
    rw [show railFine A s fine A = [s] from ite_eq_left rfl,
      show railCur R₀ ι period A current A = [0] from ite_eq_left rfl,
      show railEmb A s embed A = railEmbed s from funext fun _ => funext fun _ => ite_eq_left rfl]
    exact placedA
  have pz : (pl (C.nameIdx z1)).PlacedAs (railFine A s fine z1) (railCur R₀ ι period A current z1)
      (railEmb A s embed z1) := by
    rw [show railFine A s fine z1 = fine z1 from ite_eq_right hzA,
      show railCur R₀ ι period A current z1 = (current z1).map (R₀.loosenCurrent period) from ite_eq_right hzA,
      show railEmb A s embed z1 = fun a c => L.complexEmbedding (embed z1 a c) from
        funext fun _ => funext fun _ => ite_eq_right hzA]
    exact placed z1 hz
  have hpl : ∀ a ∈ [(z1, zo), (A, false)], a.1 ∈ names ∧ (pl (C.nameIdx a.1)).PlacedAs (railFine A s fine a.1)
      (railCur R₀ ι period A current a.1) (railEmb A s embed a.1) := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨old z1 hz, pz⟩
    · exact ⟨hA, pA⟩
  refine C.couponMem_of_physical R₀ ι period f conj hf codePl pl (railFine A s fine) (railEmb A s embed)
    (railCur R₀ ι period A current) k [(z1, zo), (A, false)] [(A, false), (z1, zo)] (by rw [hw]) (by rw [hw])
    hpl (fun a ha => hpl a (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto)) hN c hc ?_
  have dimz : T.alphabet.dim z1 = T.old.dim z1 := by
    have h1 : z1 ≠ T.L.strandL := fun e => T.physicalLetters.1 (e ▸ hz)
    have h2 : z1 ≠ T.L.strandR := fun e => T.physicalLetters.2.1 (e ▸ hz)
    have h3 : z1 ≠ T.L.host := fun e => T.physicalLetters.2.2 (e ▸ hz)
    simp [ReplayTable.alphabet, physicalAlphabet, h1, h2, h3]
  have dimA : T.alphabet.dim A = q := (T.dim_strand s).trans hq
  have eE : orEmbed (railEmb A s embed) (A, false) = orEmbed (fun _ => railEmbed s) (A, false) := by
    funext a w
    simp [orEmbed, railEmb]
  have eEz : orEmbed (railEmb A s embed) (z1, zo) =
      orEmbed (fun m a w => L.complexEmbedding (embed m a w)) (z1, zo) := by
    funext a w
    simp [orEmbed, railEmb, hzA]
  intro o i ho hi
  obtain ⟨m, a', rfl, hm, ha'⟩ := valid_pair ho
  obtain ⟨a, i', rfl, ha, hi'⟩ := valid_pair hi
  have hmq : m < q := dimA ▸ hm
  have hi'q : i' < q := dimA ▸ hi'
  have hlz : ∀ y : Fin (orFine fine (z1, zo)).length → Fin q ⊕ Fin q,
      (List.ofFn y).length = (orFine fine (z1, zo)).length := fun y => List.length_ofFn
  have wU : ∀ (w : Fin (orFine fine (z1, zo)).length → Fin q ⊕ Fin q) (x0 : Fin q ⊕ Fin q),
      wordEmbed (railFine A s fine) (railEmb A s embed) [(z1, zo), (A, false)] [a, i'] (List.ofFn w ++ [x0]) =
        orEmbed (fun m a w => L.complexEmbedding (embed m a w)) (z1, zo) a (List.ofFn w) *
          (if x0 = strandColour s ⟨i', hi'q⟩ then 1 else 0) := by
    intro w x0
    simp only [wordEmbed, eF, eFz, eE, eEz]
    rw [List.take_left' (hlz w), List.drop_left' (hlz w)]
    simp [wordEmbed, orEmbed_rail s A false hi'q x0]
  have wV : ∀ (y0 : Fin q ⊕ Fin q) (y : Fin (orFine fine (z1, zo)).length → Fin q ⊕ Fin q),
      wordEmbed (railFine A s fine) (railEmb A s embed) [(A, false), (z1, zo)] [m, a'] (y0 :: List.ofFn y) =
        (if y0 = strandColour s ⟨m, hmq⟩ then 1 else 0) *
          orEmbed (fun m a w => L.complexEmbedding (embed m a w)) (z1, zo) a' (List.ofFn y) := by
    intro y0 y
    simp only [wordEmbed, eF, eFz, eE, eEz, List.length_singleton, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero]
    rw [List.take_of_length_le (hlz y).le, List.drop_of_length_le (hlz y).le]
    simp [wordEmbed, orEmbed_rail s A false hmq y0]
  rw [ht]
  change L.complexEmbedding (T.pass s (z1, !zo) m i' a a') = _
  rw [rotRailEntry_mate (actual.letter z1 hz) s zo m a' a i']
  change L.complexEmbedding (T.pass s (z1, zo) (⟨i', hi'q⟩ : Fin q) (⟨m, hmq⟩ : Fin q) a' a) = _
  rw [hG _ _ a' a (dimz ▸ ha') (dimz ▸ ha), sum_colouringCast hX, sum_fin_snoc]
  simp only [sum_colouringCast hY, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.map_apply,
    ofFn_colouringCast_symm, sum_fin_cons, List.ofFn_cons, ofFn_snoc_eq, wU, wV, table_strandTurn, map_mul, map_sum,
    star_emb, ι_emb, orEmbed_map L.complexEmbedding star_emb]
  simp only [collapse_turn]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]


end Rot

end SymPlGH.Paper.Section14Record
