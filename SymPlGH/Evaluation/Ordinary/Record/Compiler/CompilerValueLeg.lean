module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueDown

/-!
# Leg and up steps of the scan on product vectors

See Section 17. At an off-tree leg
the edge coupon acts on an outgoing leg (its class becomes the free class `c k` of the position)
and the leg joins the done legs (`vscan_leg`); at an up step the centre of the vertex is closed if
it is still present (`vscan_up`). With the down step this is one step of the scan
(`vscan_step`), and the state of the scan is reached by the groups of the walk (`vscan_fold`).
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
  {U : Fin n → Fin n → 𝕜} {wt : LineLetter N → Fin n → 𝕜} (hlaws : RoleLaws cc mat U wt)
  (hN : 0 < N) {steps : List WalkStep} (hv : ValidWalk steps) (c₀ : Fin n)

include hlaws hv

/-- **An off-tree leg** of the scan on product vectors. -/
theorem vscan_leg (hl : LegsPaired steps) {k : ℕ} (hk : k < steps.length)
    (h2 : tagAt steps k = 2) (st : ScanState N W) (hI : ScanInv hN steps k st) :
    VStep cc mat st (scanStep hN steps st k) (scanFam (steps := steps) c₀ hN U wt k st.items)
      (scanFam (steps := steps) c₀ hN U wt (k + 1) (scanStep hN steps st k).items) := by
  have hm : 0 < steps.length := by omega
  have hleg : isLegAt steps k = true := by simp [isLegAt, h2]
  have hitems := hI.items.trans (renderItems_at hv hk)
  obtain ⟨-, hl1, hd1, hi1⟩ := leg_head ρ.words hN hv hl hk hleg rfl rfl st _ hitems hI.lines
  have hD : ∀ x : Cfg steps n, (doneCls c₀ k x).length = st.done.length := fun x => by
    rw [length_doneCls, hI.done]
  have V1 := vleg_head cc mat hlaws hN hv hl c₀ hk hleg rfl rfl st _ hitems hI.lines
    (coefAt c₀ hN U wt k) (doneCls c₀ k) (fun x => colAt c₀ x) hD
  unfold scanStep
  simp only [h2, OfNat.ofNat_ne_one, ↓reduceIte]
  generalize (if st.items.head? = some (Item.centre (vertexAt steps k)) then
    centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st else st) = X at hl1 hd1 hi1 V1 ⊢
  obtain ⟨Xl, Xd, Xi, Xg⟩ := X
  simp only at hl1 hd1 hi1
  subst hi1 hd1
  set u := vertexAt steps k with hu
  set j := legIndex steps k with hj
  set Rk := (stackState steps k).1.tail.flatMap
    (fun w => frameItems steps w (legsBefore steps w k - 1)) with hRk
  set hf : Cfg steps n → 𝕜 := fun x =>
    if vertexKey steps u = 2 * k then wt (vertexLine hN steps u) (colAt c₀ x u) else 1 with hhf
  have hwts2 : ∀ x : Cfg steps n, wtsBelow hN wt (2 * (k + 1)) x = wtsBelow hN wt (2 * k) x * hf x := by
    intro x
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, wtsBelow_succ, wtsBelow_succ,
      prodKey_even hN hv c₀ hk, prodKey_odd hN hv c₀ hk, ← hu]
    simp [h2, hhf]
  have hent := entInd_succ_leg (𝕜 := 𝕜) c₀ hk h2
  have ht : ∀ x : Cfg steps n, treeW c₀ U (k + 1) x = treeW c₀ U k x := fun x => by
    rw [treeW_succ]; simp [h2]
  by_cases hout : outN steps k = true
  · simp only [hout, ↓reduceIte]
    have V1' := vstep_congr_fam cc mat V1
      (st₂ := ⟨Xl, st.done, Item.leg true :: frameItems steps u j ++ Rk, Xg⟩) (by rw [hout]) (by rw [hout])
      (G₁ := fun x => (coefAt c₀ hN U wt k x * hf x, doneCls c₀ k x ++ [colAt c₀ x u] ++
        itemCls c₀ (colAt c₀ x) (frameItems steps u j ++ Rk))) (fun x => by simp [hhf])
    have V2 := vstep_guarded cc mat ⟨Xl, st.done, Item.leg true :: frameItems steps u j ++ Rk, Xg⟩
      (.edge true) [Item.leg true] [Item.leg true] (frameItems steps u j ++ Rk) rfl rfl rfl
      (fun x => coefAt c₀ hN U wt k x * hf x) (doneCls c₀ k) (fun x => [colAt c₀ x u])
      (fun x => itemCls c₀ (colAt c₀ x) (frameItems steps u j ++ Rk)) hD (fun _ => rfl) (edgeG U)
      (fun _ _ => rfl) (fun x => edge_law cc mat hlaws true (colAt c₀ x u))
    have hO : OutLeg steps k := ⟨h2, hout⟩
    refine vstep_congr cc mat (vstep_trans cc mat V1' V2) rfl
      (by simp [ScanState.word, ScanState.emit, itemLetter]) (fun φ => rfl) (fun φ => ?_)
    simp only [ScanState.emit]
    have hsplit : ∀ p : Cfg steps n × Fin n,
        (coefAt c₀ hN U wt k p.1 * hf p.1 * (edgeG U [colAt c₀ p.1 u] p.2).1) *
          φ (doneCls c₀ k p.1 ++ (edgeG U [colAt c₀ p.1 u] p.2).2 ++
            itemCls c₀ (colAt c₀ p.1) (frameItems steps u j ++ Rk)) =
        (if p.1.2 ⟨k, hk⟩ = c₀ then 1 else 0) *
          (entInd c₀ k p.1 * freeInd c₀ (k + 1) p.1 * wtsBelow hN wt (2 * k) p.1 * treeW c₀ U k p.1 *
            outW c₀ U k p.1 * hf p.1 * U p.2 (colAt c₀ p.1 u) *
            φ (doneCls c₀ k p.1 ++ [p.2] ++ itemCls c₀ (colAt c₀ p.1) (frameItems steps u j ++ Rk))) := by
      intro p
      simp only [coefAt, freeInd_succ_out c₀ hk p.1, edgeG, single1]
      ring
    rw [Finset.sum_congr rfl (fun p _ => hsplit p)]
    rw [cfg_release_pos c₀ ⟨k, hk⟩ (fun x E => entInd c₀ k x * freeInd c₀ (k + 1) x *
        wtsBelow hN wt (2 * k) x * treeW c₀ U k x * outW c₀ U k x * hf x * U E (colAt c₀ x u) *
        φ (doneCls c₀ k x ++ [E] ++ itemCls c₀ (colAt c₀ x) (frameItems steps u j ++ Rk)))
      (fun x E z => by
        simp only [freeInd_updP c₀ hk hO, outW_updP c₀ U x ⟨k, hk⟩ z le_rfl,
          doneCls_updP c₀ x ⟨k, hk⟩ z le_rfl]
        rfl)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have ho' := outW_succ c₀ U k x
    have hdn := doneCls_succ c₀ k x
    rw [← hu] at ho' hdn
    have hfk : freeAt c₀ x k = x.2 ⟨k, hk⟩ := freeAt_self c₀ x ⟨k, hk⟩
    simp only [scanFam, coefAt, hwts2, ht, ho', hdn, hent, hO, hout, h2, ↓reduceIte,
      hfk, List.append_assoc, List.cons_append, List.tail_cons]
    ring
  · simp only [hout, Bool.false_eq_true, ↓reduceIte]
    have hout' : outN steps k = false := by simpa using hout
    have hO : ¬ OutLeg steps k := fun h => hout h.2
    refine vstep_congr cc mat V1 rfl (by simp [ScanState.word, hout', itemLetter])
      (fun φ => rfl) (fun φ => ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    have ho' := outW_succ c₀ U k x
    have hdn := doneCls_succ c₀ k x
    rw [← hu] at ho' hdn
    simp only [scanFam, coefAt, hwts2, ht, ho', hdn, hent, hO, hout', h2, ↓reduceIte,
      freeInd_succ_not c₀ hO, List.append_assoc, mul_one, Bool.false_eq_true,
      List.cons_append, List.tail_cons, hhf, List.nil_append]
    ring

/-- **An up step** of the scan on product vectors. -/
theorem vscan_up {k : ℕ} (hk : k < steps.length) (h1 : tagAt steps k = 1) (st : ScanState N W)
    (hI : ScanInv hN steps k st) :
    VStep cc mat st (scanStep hN steps st k) (scanFam (steps := steps) c₀ hN U wt k st.items)
      (scanFam (steps := steps) c₀ hN U wt (k + 1) (scanStep hN steps st k).items) := by
  have hu0 : vertexAt steps k ≠ 0 := vertexAt_up_ne_zero hv hk h1
  have hdeg := degreeAt_eq hv (visited hv (vertexAt_lt hv hk))
  simp only [hu0, ↓reduceIte] at hdeg
  have hr := renderItems_up hv hk h1
  have heven := linesFrom_even hv hN hk
  have hodd := linesFrom_odd hv hN hk
  simp only [show ¬ tagAt steps k = 0 by omega, false_and, ↓reduceIte, List.append_nil] at hodd
  have hkey := vertexKey_up hv hk h1 rfl
  have hD : ∀ x : Cfg steps n, (doneCls c₀ k x).length = st.done.length := fun x => by
    rw [length_doneCls, hI.done]
  have hnotout : ¬ OutLeg steps k := fun h => by have := h.1; omega
  have hcoef : ∀ x : Cfg steps n, coefAt c₀ hN U wt (k + 1) x = coefAt c₀ hN U wt k x *
      (if vertexKey steps (vertexAt steps k) = 2 * k then
        wt (vertexLine hN steps (vertexAt steps k)) (colAt c₀ x (vertexAt steps k)) else 1) := by
    intro x
    have ht := treeW_succ c₀ U k x
    have ho' := outW_succ c₀ U k x
    simp only [coefAt, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, wtsBelow_succ,
      prodKey_even hN hv c₀ hk, prodKey_odd hN hv c₀ hk, ht, ho', entInd_succ_up c₀ hk h1,
      freeInd_succ_not c₀ hnotout, hnotout, h1, ↓reduceIte, mul_one, Nat.one_ne_zero, false_and]
    ring
  have hdn : ∀ x : Cfg steps n, doneCls c₀ (k + 1) x = doneCls c₀ k x := fun x => by
    rw [doneCls_succ]; simp [h1]
  unfold scanStep
  simp only [h1, ↓reduceIte]
  by_cases hev : degreeAt steps (vertexAt steps k) % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hhead : headItems steps (vertexAt steps k) (legCount steps (vertexAt steps k)) =
        [Item.centre (vertexAt steps k)] := by
      have hfp : ¬ FirstOfPair steps (vertexAt steps k) (legCount steps (vertexAt steps k) - 1) :=
        fun h => by have := h.2; omega
      have hcp : CentrePresent steps (vertexAt steps k) (legCount steps (vertexAt steps k) - 1) :=
        ⟨by omega, Or.inl hev⟩
      simp [headItems, show legCount steps (vertexAt steps k) ≠ 0 by omega, frameItems, hfp, hcp]
    have hitems : st.items = Item.centre (vertexAt steps k) :: renderItems steps (k + 1) := by
      rw [hI.items, hr, hhead]; rfl
    have hlines : st.lines = linesFrom hN steps (2 * (k + 1)) ++
        (if EvenDue steps (vertexAt steps k) 0 true then [vertexLine hN steps (vertexAt steps k)]
         else []) := by
      rw [hI.lines, heven, hodd]
      congr 1
      exact if_congr (by rw [hkey]; simp [EvenDue]) rfl rfl
    obtain ⟨-, -, -, hi1⟩ := centreEvent_close ρ.words hN steps st _ _ _ hitems hlines
    have V := vcentre_close cc mat hlaws hN steps st (vertexAt steps k) (renderItems steps (k + 1))
      (linesFrom hN steps (2 * (k + 1))) hitems hlines (coefAt c₀ hN U wt k) (doneCls c₀ k)
      (fun x => colAt c₀ x (vertexAt steps k))
      (fun x => itemCls c₀ (colAt c₀ x) (renderItems steps (k + 1))) hD (fun x => length_itemCls c₀ _ _)
    refine vstep_congr cc mat V rfl rfl (fun φ => by simp [scanFam, hitems, itemCls]) (fun φ => ?_)
    rw [hi1]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hdue : EvenDue steps (vertexAt steps k) 0 true ↔ vertexKey steps (vertexAt steps k) = 2 * k := by
      rw [hkey]; simp [EvenDue]
    simp only [scanFam, hcoef, hdn, if_congr hdue rfl rfl]
  · simp only [hev, ↓reduceIte]
    have hhead : headItems steps (vertexAt steps k) (legCount steps (vertexAt steps k)) = [] := by
      by_cases hK : legCount steps (vertexAt steps k) = 0
      · simp [headItems, hK, hu0]
      · have hfp : ¬ FirstOfPair steps (vertexAt steps k) (legCount steps (vertexAt steps k) - 1) :=
          fun h => by have := h.2; omega
        have hcp : ¬ CentrePresent steps (vertexAt steps k) (legCount steps (vertexAt steps k) - 1) :=
          fun h => by rcases h.2 with h | h <;> omega
        simp [headItems, hK, frameItems, hfp, hcp]
    have hnk : ¬ vertexKey steps (vertexAt steps k) = 2 * k := fun h => hev (hkey.mp h).1
    refine vstep_congr cc mat (vstep_refl cc mat st _) rfl rfl (fun φ => rfl) (fun φ => ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [scanFam, hcoef, hdn, hnk, ↓reduceIte, mul_one]

/-- **One step of the scan** on product vectors. -/
theorem vscan_step (hl : LegsPaired steps) {k : ℕ} (hk : k < steps.length) (st : ScanState N W)
    (hI : ScanInv hN steps k st) :
    VStep cc mat st (scanStep hN steps st k) (scanFam (steps := steps) c₀ hN U wt k st.items)
      (scanFam (steps := steps) c₀ hN U wt (k + 1) (scanStep hN steps st k).items) := by
  rcases tag_cases hv hk with h | h | h
  · exact vscan_down cc mat hlaws hN hv c₀ hl hk h st hI
  · exact vscan_up cc mat hlaws hN hv c₀ hk h st hI
  · exact vscan_leg cc mat hlaws hN hv c₀ hl hk h st hI

/-- **The scan of a prefix** on product vectors: from the state before the walk to the state
before the step `m'`. -/
theorem vscan_fold (hl : LegsPaired steps) (st : ScanState N W) (hI : ScanInv hN steps 0 st) :
    ∀ m', m' ≤ steps.length →
      VStep cc mat st ((List.range m').foldl (scanStep hN steps) st)
        (scanFam (steps := steps) c₀ hN U wt 0 st.items)
        (scanFam (steps := steps) c₀ hN U wt m' ((List.range m').foldl (scanStep hN steps) st).items)
  | 0, _ => vstep_refl cc mat st _
  | m' + 1, hm' => by
    have ih := vscan_fold hl st hI m' (by omega)
    obtain ⟨-, hI'⟩ := scan_fold ρ.words hN hv hl st hI m' (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact vstep_trans cc mat ih (vscan_step cc mat hlaws hN hv c₀ hl (by omega) _ hI')

end SymPlGH.Evaluation.Ordinary.TypedRecord
