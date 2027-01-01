module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueHead
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueRefs

/-!
# A down step of the scan on product vectors

See Section 17. At a down step from
`u` into the child `c` the edge coupon sends the class of `u` to `Σ_E U(E, σ u) E`, and the class `E`
becomes the class `σ c` of the newly entered vertex (`vscan_down`): a leaf takes its weight with
the odd leaf, any other child splits the strand into a leg and its centre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open PlanarCounting.Statement
open scoped Matrix

variable {N : ℕ} {W : Type}
  {L : ExactFieldPresentation} {T : TypedRecordTables L} {ρ : CompiledRoles T N W}
  {𝕜 : Type} [CommRing 𝕜] {dim : Fin T.letters → ℕ} {n : ℕ} (cc : ClassCoords ρ (𝕜 := 𝕜) dim n)
  (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) 𝕜)

omit mat in
/-- The vector of a family is the combination of class product vectors. -/
theorem vecOf_eq_sum_smul (w : List (CompiledLetter N)) {ι : Type} [Fintype ι]
    (F : ι → 𝕜 × List (Fin n)) (x : List (Fin T.letters)) :
    vecOf cc w F x = ∑ j, (F j).1 • wordVec cc w x (F j).2 := by
  funext i
  simp [vecOf, Finset.sum_apply]

/-- The edge coefficient of a singleton class list. -/
def edgeG (U : Fin n → Fin n → 𝕜) (cs : List (Fin n)) (E : Fin n) : 𝕜 × List (Fin n) :=
  (single1 (fun C => U E C) cs, [E])

variable {U : Fin n → Fin n → 𝕜} {wt : LineLetter N → Fin n → 𝕜} (hlaws : RoleLaws cc mat U wt)

include hlaws in
/-- The edge role sends the product vector of a class to the product vector of the same class. -/
theorem edge_law (o : Bool) (C : Fin n) :
    roleValue mat (.edge o) *ᵥ wv cc (CompiledRole.edge (W := W) o).input [C] =
      vecOf cc ((CompiledRole.edge (W := W) o).output ρ.words) (edgeG U [C])
        (((CompiledRole.edge (W := W) o).output ρ.words).map ρ.letter) := by
  rw [vecOf_eq_sum_smul]
  exact hlaws.edge o C

variable (hN : 0 < N) {steps : List WalkStep} (hv : ValidWalk steps) (c₀ : Fin n)

include hv in
/-- The weights of the key `2k` are those of the vertex of the step `k` when its key is `2k`. -/
theorem prodKey_even {k : ℕ} (hk : k < steps.length) (x : Cfg steps n) :
    (∏ v : Fin (vertexCountN steps),
      if vertexKey steps v = 2 * k then wt (vertexLine hN steps v) (x.1 v) else 1) =
      if vertexKey steps (vertexAt steps k) = 2 * k then
        wt (vertexLine hN steps (vertexAt steps k)) (colAt c₀ x (vertexAt steps k)) else 1 := by
  have hm : 0 < steps.length := by omega
  have hu := vertexAt_lt hv hk
  split_ifs with h
  · rw [prod_key_single hu h (fun v hv' => vertexKey_even hv hm v.isLt hv')]
    simp [colAt, hu]
  · exact prod_key_none (fun v hv' => h (vertexKey_even hv hm v.isLt hv' ▸ hv')) _

include hv in
/-- The weights of the key `2k + 1` are that of the child of degree one of a down step. -/
theorem prodKey_odd {k : ℕ} (hk : k < steps.length) (x : Cfg steps n) :
    (∏ v : Fin (vertexCountN steps),
      if vertexKey steps v = 2 * k + 1 then wt (vertexLine hN steps v) (x.1 v) else 1) =
      if tagAt steps k = 0 ∧ legCount steps (childAt steps k) = 0 then
        wt (vertexLine hN steps (childAt steps k)) (colAt c₀ x (childAt steps k)) else 1 := by
  have hm : 0 < steps.length := by omega
  split_ifs with h
  · have hc := childAt_lt hk h.1
    rw [prod_key_single hc (vertexKey_child hv hk h.1 h.2)
      (fun v hv' => (vertexKey_odd hv hm v.isLt hv').2.1.symm)]
    simp [colAt, hc]
  · refine prod_key_none (fun v hv' => h ?_) _
    obtain ⟨a, b, c⟩ := vertexKey_odd hv hm v.isLt hv'
    exact ⟨a, b ▸ c⟩

include hlaws hv in
/-- **A down step** of the scan on product vectors. -/
theorem vscan_down (hl : LegsPaired steps) {k : ℕ} (hk : k < steps.length)
    (h0 : tagAt steps k = 0) (st : ScanState N W) (hI : ScanInv hN steps k st) :
    VStep cc mat st (scanStep hN steps st k) (scanFam (steps := steps) c₀ hN U wt k st.items)
      (scanFam (steps := steps) c₀ hN U wt (k + 1) (scanStep hN steps st k).items) := by
  have hm : 0 < steps.length := by omega
  have hleg : isLegAt steps k = true := by simp [isLegAt, h0]
  have hitems := hI.items.trans (renderItems_at hv hk)
  obtain ⟨-, hl1, hd1, hi1⟩ := leg_head ρ.words hN hv hl hk hleg rfl rfl st _ hitems hI.lines
  have hD : ∀ x : Cfg steps n, (doneCls c₀ k x).length = st.done.length := fun x => by
    rw [length_doneCls, hI.done]
  have V1 := vleg_head cc mat hlaws hN hv hl c₀ hk hleg rfl rfl st _ hitems hI.lines
    (coefAt c₀ hN U wt k) (doneCls c₀ k) (fun x => colAt c₀ x) hD
  have hodd := linesFrom_odd hv hN hk
  simp only [h0, true_and] at hodd
  unfold scanStep
  simp only [h0, Nat.zero_ne_one, ↓reduceIte, OfNat.zero_ne_ofNat]
  generalize (if st.items.head? = some (Item.centre (vertexAt steps k)) then
    centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st else st) = X at hl1 hd1 hi1 V1 ⊢
  obtain ⟨Xl, Xd, Xi, Xg⟩ := X
  simp only at hl1 hd1 hi1
  subst hi1 hd1
  set u := vertexAt steps k with hu
  set j := legIndex steps k with hj
  set Rk := (stackState steps k).1.tail.flatMap
    (fun w => frameItems steps w (legsBefore steps w k - 1)) with hRk
  set c := childAt steps k with hc
  set o := outN steps k with ho
  -- the facts the state reads
  have hcn : (stackState steps k).2 = c := next_eq_childAt hv k hk.le
  have hcV : (stackState steps k).2 < vertexCountN steps := hcn ▸ childAt_lt hk h0
  obtain ⟨c', hc'⟩ : ∃ c' : Fin (vertexCountN steps), c' = ⟨(stackState steps k).2, hcV⟩ := ⟨_, rfl⟩
  have hc'v : c'.val = (stackState steps k).2 := by rw [hc']
  have hun : u < (stackState steps k).2 :=
    stack_lt_next hv hk.le (vertexAt_mem hv hk)
  have hnext1 : (stackState steps (k + 1)).2 = (stackState steps k).2 + 1 := by
    rw [stackState_succ_down hk h0]
  have hRk_cen : ∀ w, Item.centre w ∈ frameItems steps u j ++ Rk → w < (stackState steps k).2 := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rw [centre_mem_frameItems hw]; exact hun
    · exact stack_lt_next hv hk.le (List.mem_of_mem_tail (centre_mem_frames hw))
  set hf : Cfg steps n → 𝕜 := fun x =>
    if vertexKey steps u = 2 * k then wt (vertexLine hN steps u) (colAt c₀ x u) else 1 with hhf
  have V1' := vstep_congr_fam cc mat V1 (st₂ := ⟨Xl, st.done, Item.leg o :: frameItems steps u j ++ Rk, Xg⟩)
    rfl rfl (G₁ := fun x => (coefAt c₀ hN U wt k x * hf x, doneCls c₀ k x ++ [colAt c₀ x u] ++
      itemCls c₀ (colAt c₀ x) (frameItems steps u j ++ Rk))) (fun x => by simp [hhf])
  have V2 := vstep_guarded cc mat ⟨Xl, st.done, Item.leg o :: frameItems steps u j ++ Rk, Xg⟩
    (.edge o) [Item.leg o] [Item.leg o] (frameItems steps u j ++ Rk) rfl rfl rfl
    (fun x => coefAt c₀ hN U wt k x * hf x) (doneCls c₀ k) (fun x => [colAt c₀ x u])
    (fun x => itemCls c₀ (colAt c₀ x) (frameItems steps u j ++ Rk)) hD (fun _ => rfl) (edgeG U)
    (fun _ _ => rfl) (fun x => edge_law cc mat hlaws o (colAt c₀ x u))
  have hc0 : c ≠ 0 := childAt_ne_zero k
  have hdegc := degreeAt_eq hv (visited hv (childAt_lt hk h0))
  simp only [← hc, hc0, ↓reduceIte] at hdegc
  -- the state reads only entered vertices
  have hwts : ∀ v : Fin (vertexCountN steps), vertexKey steps v < 2 * k → v ≠ c' := by
    intro v hv' e
    have := key_lt_next hv hm v.isLt hk.le hv'
    rw [e, hc'v] at this; exact lt_irrefl _ this
  have htree : ∀ i < k, tagAt steps i = 0 → childAt steps i ≠ c'.val ∧ vertexAt steps i ≠ c'.val :=
    fun i hi ht => ⟨hc'v ▸ Nat.ne_of_lt (childAt_lt_next hv hi hk.le ht),
      hc'v ▸ Nat.ne_of_lt (vertexAt_lt_next hv hi hk.le)⟩
  have hvert : ∀ i < k, vertexAt steps i ≠ c'.val := fun i hi =>
    hc'v ▸ Nat.ne_of_lt (vertexAt_lt_next hv hi hk.le)
  have hent : c'.val < (stackState steps (k + 1)).2 := by rw [hnext1, hc'v]; exact Nat.lt_succ_self _
  have hcls : ∀ (x : Cfg steps n) (z : Fin n), itemCls c₀ (colAt c₀ (updV x c' z)) (frameItems steps u j ++ Rk) =
      itemCls c₀ (colAt c₀ x) (frameItems steps u j ++ Rk) := fun x z =>
    itemCls_congr c₀ _ _ _ fun w hw => colAt_updV c₀ x c' z w (hc'v ▸ Nat.ne_of_lt (hRk_cen w hw))
  have hcu : ∀ (x : Cfg steps n) (z : Fin n), colAt c₀ (updV x c' z) u = colAt c₀ x u :=
    fun x z => colAt_updV c₀ x c' z u (hc'v ▸ Nat.ne_of_lt hun)
  have hhfu : ∀ (x : Cfg steps n) (z : Fin n), hf (updV x c' z) = hf x := fun x z => by
    simp only [hhf, hcu]
  have hcc : ∀ x : Cfg steps n, colAt c₀ x c = x.1 c' := fun x => by
    rw [← hcn, ← hc'v]; exact colAt_self c₀ x c'
  have hwts2 : ∀ x : Cfg steps n, wtsBelow hN wt (2 * (k + 1)) x = wtsBelow hN wt (2 * k) x * hf x *
      (if legCount steps c = 0 then wt (vertexLine hN steps c) (x.1 c') else 1) := fun x => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, wtsBelow_succ, wtsBelow_succ,
      prodKey_even hN hv c₀ hk, prodKey_odd hN hv c₀ hk, ← hu, ← hc]
    simp only [h0, true_and, hcc, hhf]
  have hnotout : ¬ OutLeg steps k := fun h => by have := h.1; omega
  by_cases hK : legCount steps c = 0
  · simp only [hK, ↓reduceIte]
    have hline : vertexLine hN steps c = (residue hN (degreeAt steps c), o) := by
      have hfl : fieldLegOf steps c = upOf steps c := by simp [fieldLegOf, hc0, hK]
      have hup := outN_up hv hl hk h0
      rw [← hc, ← ho] at hup
      simp [vertexLine, hdegc, hK, hfl, hup]
    have hl2 : Xl = linesFrom hN steps (2 * (k + 1)) ++ [vertexLine hN steps c] := by
      rw [hl1, hodd]; simp [hK]
    obtain ⟨S2, hS2⟩ : ∃ S2 : ScanState N W, S2 = ⟨Xl, st.done, Item.leg o :: frameItems steps u j ++ Rk,
        Xg ++ [Group.guarded (⟨Xl, st.done, Item.leg o :: frameItems steps u j ++ Rk, Xg⟩ :
          ScanState N W).focus (.edge o)]⟩ := ⟨_, rfl⟩
    rw [show (⟨Xl, st.done, Item.leg o :: frameItems steps u j ++ Rk, Xg⟩ : ScanState N W).emit
      [Group.guarded (⟨Xl, st.done, Item.leg o :: frameItems steps u j ++ Rk, Xg⟩ :
          ScanState N W).focus (.edge o)] = S2 from hS2.symm]
    rw [show Xl = S2.lines by rw [hS2]] at hl2
    have V2' := vstep_congr_fam cc mat V2 (st₂ := S2) (by subst hS2; rfl) (by subst hS2; rfl)
      (G₁ := fun p : Cfg steps n × Fin n => (coefAt c₀ hN U wt k p.1 * hf p.1 * U p.2 (colAt c₀ p.1 u),
        doneCls c₀ k p.1 ++ [p.2] ++ itemCls c₀ (colAt c₀ p.1) (frameItems steps u j ++ Rk)))
      (fun p => rfl)
    have V3 := vstep_field cc mat hlaws S2 (.oddLeaf (residue hN (degreeAt steps c)) o)
      (linesFrom hN steps (2 * (k + 1))) (vertexLine hN steps c) (Item.leg o) []
      (frameItems steps u j ++ Rk) hl2 (by subst hS2; rfl) (by rw [hline]; rfl) rfl
      (fun p : Cfg steps n × Fin n => coefAt c₀ hN U wt k p.1 * hf p.1 * U p.2 (colAt c₀ p.1 u))
      (fun p => doneCls c₀ k p.1) (fun p => [p.2])
      (fun p => itemCls c₀ (colAt c₀ p.1) (frameItems steps u j ++ Rk))
      (fun p => by rw [hS2]; exact hD p.1)
      (fun _ => rfl) (fun p => length_itemCls c₀ _ _) (single1 (wt (residue hN (degreeAt steps c), o)))
      (fun _ => []) (fun _ => rfl)
      (fun p => (hlaws.oddLeaf _ o p.2).trans (funext fun i => (mul_one _).symm))
    obtain ⟨b1, b2, b3⟩ := bringLine_of (st := S2) hl2
    refine vstep_congr cc mat (vstep_trans cc mat V1' (vstep_trans cc mat V2' V3)) rfl
      (by simp only [ScanState.word, b1, b2, b3]; subst hS2; simp) (fun φ => rfl) (fun φ => ?_)
    have hitems' : (S2.bringLine).items.tail = frameItems steps u j ++ Rk := by
      rw [b3, hS2]; rfl
    simp only [hitems']
    have hsplit : ∀ p : Cfg steps n × Fin n,
        (coefAt c₀ hN U wt k p.1 * hf p.1 * U p.2 (colAt c₀ p.1 u) *
          single1 (wt (residue hN (degreeAt steps c), o)) [p.2]) *
          φ (doneCls c₀ k p.1 ++ [] ++ itemCls c₀ (colAt c₀ p.1) (frameItems steps u j ++ Rk)) =
        (if p.1.1 c' = c₀ then 1 else 0) *
          (entInd c₀ (k + 1) p.1 * freeInd c₀ k p.1 * wtsBelow hN wt (2 * k) p.1 * treeW c₀ U k p.1 *
            outW c₀ U k p.1 * hf p.1 * U p.2 (colAt c₀ p.1 u) * wt (vertexLine hN steps c) p.2 *
            φ (doneCls c₀ k p.1 ++ itemCls c₀ (colAt c₀ p.1) (frameItems steps u j ++ Rk))) := by
      intro p
      have he := entInd_succ_down (𝕜 := 𝕜) c₀ hk h0 hcV p.1
      rw [← hc'] at he
      simp only [coefAt, he, single1, hline, List.append_nil]
      ring
    rw [Finset.sum_congr rfl (fun p _ => hsplit p)]
    rw [cfg_release_vertex c₀ c' (fun x E => entInd c₀ (k + 1) x * freeInd c₀ k x *
        wtsBelow hN wt (2 * k) x * treeW c₀ U k x * outW c₀ U k x * hf x * U E (colAt c₀ x u) *
        wt (vertexLine hN steps c) E *
        φ (doneCls c₀ k x ++ itemCls c₀ (colAt c₀ x) (frameItems steps u j ++ Rk)))
      (fun x E z => by
        simp only [entInd_updV c₀ x c' z hent, wtsBelow_updV hN wt x c' z hwts,
          treeW_updV c₀ U x c' z htree, outW_updV c₀ U x c' z hvert, doneCls_updV c₀ x c' z hvert,
          hcls, hcu, hhfu]
        rfl)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have ht := treeW_succ c₀ U k x
    have ho' := outW_succ c₀ U k x
    have hdn := doneCls_succ c₀ k x
    rw [← hu, ← hc] at ht
    simp only [scanFam, coefAt, hwts2, ht, ho', hdn, freeInd_succ_not c₀ hnotout, h0, hnotout, hK,
      hcc, ↓reduceIte, mul_one, OfNat.zero_ne_ofNat, List.append_nil]
    ring
  · simp only [hK, ↓reduceIte]
    obtain ⟨S2, hS2⟩ : ∃ S2 : ScanState N W, S2 = ⟨Xl, st.done, Item.leg o :: frameItems steps u j ++ Rk,
        Xg ++ [Group.guarded (⟨Xl, st.done, Item.leg o :: frameItems steps u j ++ Rk, Xg⟩ :
          ScanState N W).focus (.edge o)]⟩ := ⟨_, rfl⟩
    rw [show (⟨Xl, st.done, Item.leg o :: frameItems steps u j ++ Rk, Xg⟩ : ScanState N W).emit
      [Group.guarded (⟨Xl, st.done, Item.leg o :: frameItems steps u j ++ Rk, Xg⟩ :
          ScanState N W).focus (.edge o)] = S2 from hS2.symm]
    have V2' := vstep_congr_fam cc mat V2 (st₂ := S2) (by subst hS2; rfl) (by subst hS2; rfl)
      (G₁ := fun p : Cfg steps n × Fin n => (coefAt c₀ hN U wt k p.1 * hf p.1 * U p.2 (colAt c₀ p.1 u),
        doneCls c₀ k p.1 ++ [p.2] ++ itemCls c₀ (colAt c₀ p.1) (frameItems steps u j ++ Rk)))
      (fun p => rfl)
    have V3 := vstep_diag cc mat S2 (.split o) [Item.leg o] [Item.leg o, Item.centre c]
      (frameItems steps u j ++ Rk) (by subst hS2; rfl) rfl rfl
      (fun p : Cfg steps n × Fin n => coefAt c₀ hN U wt k p.1 * hf p.1 * U p.2 (colAt c₀ p.1 u))
      (fun p => doneCls c₀ k p.1) (fun p => [p.2])
      (fun p => itemCls c₀ (colAt c₀ p.1) (frameItems steps u j ++ Rk))
      (fun p => by rw [hS2]; exact hD p.1) (fun _ => rfl) (single1 fun _ => 1) double1 (fun _ => rfl)
      (fun p => (hlaws.split o p.2).trans (by simp [single1, double1]; rfl))
    have hitems' : S2.items.tail = frameItems steps u j ++ Rk := by rw [hS2]; rfl
    refine vstep_congr cc mat (vstep_trans cc mat V1' (vstep_trans cc mat V2' V3)) rfl
      (by simp [ScanState.word, ScanState.emit, hitems']) (fun φ => rfl) (fun φ => ?_)
    simp only [hitems']
    have hsplit : ∀ p : Cfg steps n × Fin n,
        (coefAt c₀ hN U wt k p.1 * hf p.1 * U p.2 (colAt c₀ p.1 u) * single1 (fun _ => 1) [p.2]) *
          φ (doneCls c₀ k p.1 ++ double1 [p.2] ++ itemCls c₀ (colAt c₀ p.1) (frameItems steps u j ++ Rk)) =
        (if p.1.1 c' = c₀ then 1 else 0) *
          (entInd c₀ (k + 1) p.1 * freeInd c₀ k p.1 * wtsBelow hN wt (2 * k) p.1 * treeW c₀ U k p.1 *
            outW c₀ U k p.1 * hf p.1 * U p.2 (colAt c₀ p.1 u) *
            φ (doneCls c₀ k p.1 ++ [p.2, p.2] ++ itemCls c₀ (colAt c₀ p.1) (frameItems steps u j ++ Rk))) := by
      intro p
      have he := entInd_succ_down (𝕜 := 𝕜) c₀ hk h0 hcV p.1
      rw [← hc'] at he
      simp only [coefAt, he, single1, double1]
      ring
    rw [Finset.sum_congr rfl (fun p _ => hsplit p)]
    rw [cfg_release_vertex c₀ c' (fun x E => entInd c₀ (k + 1) x * freeInd c₀ k x *
        wtsBelow hN wt (2 * k) x * treeW c₀ U k x * outW c₀ U k x * hf x * U E (colAt c₀ x u) *
        φ (doneCls c₀ k x ++ [E, E] ++ itemCls c₀ (colAt c₀ x) (frameItems steps u j ++ Rk)))
      (fun x E z => by
        simp only [entInd_updV c₀ x c' z hent, wtsBelow_updV hN wt x c' z hwts,
          treeW_updV c₀ U x c' z htree, outW_updV c₀ U x c' z hvert, doneCls_updV c₀ x c' z hvert,
          hcls, hcu, hhfu]
        rfl)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have ht := treeW_succ c₀ U k x
    have ho' := outW_succ c₀ U k x
    have hdn := doneCls_succ c₀ k x
    rw [← hu, ← hc] at ht
    simp only [scanFam, coefAt, hwts2, ht, ho', hdn, freeInd_succ_not c₀ hnotout, h0, hnotout, hK,
      hcc, ↓reduceIte, mul_one, OfNat.zero_ne_ofNat, List.append_nil, itemCls, List.headD_cons]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    ring

end SymPlGH.Evaluation.Ordinary.TypedRecord
