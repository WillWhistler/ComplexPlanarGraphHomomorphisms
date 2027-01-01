module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCaps
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerSwaps

/-!
# The run of the compiled groups on product vectors

See Section 17. The root creates `Σ_C e_C` on `A`; the collected blocks and the
swaps only move lines; the scan of the walk reaches the state before its end (`vscan_fold`); the
root centre is closed; the caps evaluate the done legs. The groups of the compiled expression send
`Σ_C e_C` to the scalar `Σ_x coefAt m x · capFactor (doneAt m) caps (doneCls m x)`
(`runVec_compiledGroups`).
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
  {U : Fin n → Fin n → 𝕜} {wt : LineLetter N → Fin n → 𝕜}
  (hN : 0 < N) {steps : List WalkStep} (c₀ : Fin n)

/-- Every walk has a vertex. -/
theorem vertexCountN_pos : 0 < vertexCountN steps := by unfold vertexCountN; omega

/-- **The state before the walk**: the root class summed over all classes. -/
theorem start_famEq :
    FamEq (fun C : Fin n => ((1 : 𝕜), [C]))
      (scanFam (steps := steps) c₀ hN U wt 0 [Item.centre 0]) := by
  intro φ
  have h0 : 0 < vertexCountN steps := vertexCountN_pos
  set z : Fin (vertexCountN steps) := ⟨0, h0⟩ with hz
  have hs0 : (stackState steps 0).2 = 1 := rfl
  have hfree : ∑ c : Fin steps.length → Fin n,
      (if ∀ j : Fin steps.length, ¬ (j.val < 0 ∧ OutLeg steps j) → c j = c₀ then (1 : 𝕜) else 0) = 1 := by
    rw [Fintype.sum_eq_single (fun _ => c₀)]
    · simp
    · intro c hc
      have : ¬ ∀ j : Fin steps.length, ¬ (j.val < 0 ∧ OutLeg steps j) → c j = c₀ :=
        fun h => hc (funext fun j => h j (by omega))
      simp only [this, ↓reduceIte]
  have hrhs : ∀ x : Cfg steps n, (scanFam (steps := steps) c₀ hN U wt 0 [Item.centre 0] x).1 *
      φ (scanFam (steps := steps) c₀ hN U wt 0 [Item.centre 0] x).2 =
      ((if ∀ v : Fin (vertexCountN steps), (stackState steps 0).2 ≤ v.val → x.1 v = c₀ then (1 : 𝕜)
        else 0) * φ [x.1 z]) *
        (if ∀ j : Fin steps.length, ¬ (j.val < 0 ∧ OutLeg steps j) → x.2 j = c₀ then 1 else 0) := by
    intro x
    have hw0 : wtsBelow hN wt 0 x = 1 := Finset.prod_eq_one fun v _ => by simp
    have ht0 : treeW c₀ U 0 x = 1 := Finset.prod_range_zero _
    have ho0 : outW c₀ U 0 x = 1 := Finset.prod_range_zero _
    have hd0 : doneCls c₀ 0 x = [] := rfl
    have hi0 : itemCls c₀ (colAt c₀ x) [Item.centre 0] = [x.1 z] := by simp [itemCls, colAt, h0, hz]
    simp only [scanFam, coefAt, Nat.mul_zero, hw0, ht0, ho0, hd0, hi0, List.nil_append, mul_one, entInd,
      freeInd]
    ring
  have hfree' : ∀ a : 𝕜, ∑ c : Fin steps.length → Fin n,
      a * (if ∀ j : Fin steps.length, ¬ (j.val < 0 ∧ OutLeg steps j) → c j = c₀ then (1 : 𝕜) else 0) = a :=
    fun a => by rw [← Finset.mul_sum, hfree, mul_one]
  refine Eq.symm ?_
  rw [Finset.sum_congr rfl (fun x _ => hrhs x), Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (g := fun σ : Fin (vertexCountN steps) → Fin n =>
    (if ∀ v : Fin (vertexCountN steps), (stackState steps 0).2 ≤ v.val → σ v = c₀ then (1 : 𝕜) else 0) *
      φ [σ z]) (fun σ _ => by dsimp only; convert hfree' _ using 3; rfl)]
  have hfib : ∀ σ : Fin (vertexCountN steps) → Fin n,
      (if ∀ v : Fin (vertexCountN steps), (stackState steps 0).2 ≤ v.val → σ v = c₀ then (1 : 𝕜) else 0) *
        φ [σ z] =
        ∑ C : Fin n, (if σ z = C ∧ ∀ v : Fin (vertexCountN steps), (stackState steps 0).2 ≤ v.val →
          σ v = c₀ then 1 else 0) * φ [C] := by
    intro σ
    rw [Finset.sum_eq_single (σ z)]
    · by_cases h : ∀ v : Fin (vertexCountN steps), (stackState steps 0).2 ≤ v.val → σ v = c₀ <;>
        simp only [h, true_and, ↓reduceIte, zero_mul]
    · intro C _ hC
      have : ¬ (σ z = C ∧ ∀ v : Fin (vertexCountN steps), (stackState steps 0).2 ≤ v.val → σ v = c₀) :=
        fun h => hC h.1.symm
      simp only [this, ↓reduceIte, zero_mul]
    · simp
  rw [Finset.sum_congr rfl (fun σ _ => hfib σ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← Finset.sum_mul]
  have hone : ∑ σ : Fin (vertexCountN steps) → Fin n,
      (if σ z = C ∧ ∀ v : Fin (vertexCountN steps), (stackState steps 0).2 ≤ v.val → σ v = c₀ then (1 : 𝕜)
        else 0) = 1 := by
    rw [Fintype.sum_eq_single (fun v => if v.val = 0 then C else c₀)]
    · have : (fun v : Fin (vertexCountN steps) => if v.val = 0 then C else c₀) z = C ∧
          ∀ v : Fin (vertexCountN steps), (stackState steps 0).2 ≤ v.val →
            (fun v : Fin (vertexCountN steps) => if v.val = 0 then C else c₀) v = c₀ :=
        ⟨by simp [hz], fun v hv => by rw [hs0] at hv; simp [show v.val ≠ 0 by omega]⟩
      exact ite_eq_left_of_eq_true _ _ (eq_true this)
    · intro σ hσ
      have : ¬ (σ z = C ∧ ∀ v : Fin (vertexCountN steps), (stackState steps 0).2 ≤ v.val → σ v = c₀) := by
        rintro ⟨h1, h2⟩
        apply hσ
        funext v
        by_cases hv : v.val = 0
        · have : v = z := Fin.ext hv
          rw [this, h1]; simp [hz]
        · rw [h2 v (by rw [hs0]; omega)]; simp [hv]
      simp only [this, ↓reduceIte]
  rw [hone]

variable (hlaws : RoleLaws cc mat U wt) (hv : ValidWalk steps) (hl : LegsPaired steps)
include hlaws hv hl

/-- **The run of the compiled groups on `Σ_C e_C`**: the scalar `Σ_x coefAt m x · capFactor`. -/
theorem runVec_compiledGroups (hm : 0 < steps.length) (caps : List ℕ) (blocks : List W)
    (hperm : (blocks.flatMap ρ.words).Perm (consumedLines hN steps))
    (hcaps : CapsClose (doneAt steps steps.length) caps) :
    runVec mat [CompiledLetter.even]
        (vecOf cc [CompiledLetter.even] (fun C : Fin n => ((1 : 𝕜), [C]))
          ([CompiledLetter.even].map ρ.letter))
        ((compiledGroups hN steps ρ.words caps blocks).flatMap (Group.layers ρ.words)) =
      some ⟨[], vecOf cc [] (fun x : Cfg steps n => (coefAt c₀ hN U wt steps.length x *
        capFactor c₀ (doneAt steps steps.length) caps (doneCls c₀ steps.length x), [])) []⟩ := by
  unfold compiledGroups
  dsimp only
  have hsort := sortSwaps_spec (consumedLines hN steps).reverse 0 (blocks.flatMap ρ.words)
    (Nat.zero_le _) (by simpa using hperm.trans (List.reverse_perm _).symm)
  rw [List.take_zero, List.nil_append] at hsort
  let st0 : ScanState N W :=
    { lines := (consumedLines hN steps).reverse, done := [], items := [Item.centre 0], groups := [] }
  have hI0 : ScanInv hN steps 0 st0 := by
    refine ⟨(linesFrom_zero hN).symm, rfl, ?_⟩
    simp [st0, renderItems, stackState_zero, headItems, legsBefore]
  obtain ⟨-, hI⟩ := scan_fold ρ.words hN hv hl st0 hI0 steps.length le_rfl
  have V := vscan_fold cc mat hlaws hN hv c₀ hl st0 hI0 steps.length le_rfl
  generalize (List.range steps.length).foldl (scanStep hN steps) st0 = st1 at hI V ⊢
  have h0leg : isLegAt steps 0 = true := by
    have := vertexAt_up_ne_zero hv hm
    rcases tag_cases hv hm with h | h | h
    · simp [isLegAt, h]
    · exact absurd (vertexAt_zero hm) (this h)
    · simp [isLegAt, h]
  have hK : 1 ≤ legCount steps 0 := by
    have := legIndex_lt_legCount hm h0leg
    rw [vertexAt_zero hm] at this; omega
  have hdeg : degreeAt steps 0 = legCount steps 0 := by
    simpa using degreeAt_eq hv (u := 0) (Or.inl rfl)
  have hrend : renderItems steps steps.length =
      if degreeAt steps 0 % 2 = 0 then [Item.centre 0] else [] := by
    unfold renderItems
    rw [hv.returns]
    simp only [List.flatMap_nil, List.append_nil, ← legCount_eq]
    have hfp : ¬ FirstOfPair steps 0 (legCount steps 0 - 1) := fun h => by have := h.2; omega
    by_cases hev : degreeAt steps 0 % 2 = 0
    · have hcp : CentrePresent steps 0 (legCount steps 0 - 1) := ⟨hK, Or.inl hev⟩
      simp [headItems, show legCount steps 0 ≠ 0 by omega, frameItems, hfp, hcp, hev]
    · have hcp : ¬ CentrePresent steps 0 (legCount steps 0 - 1) :=
        fun h => by rcases h.2 with h | h <;> omega
      simp [headItems, show legCount steps 0 ≠ 0 by omega, frameItems, hfp, hcp, hev]
  have hlines1 : st1.lines = [] := by rw [hI.lines]; exact linesFrom_end hv hN hm
  have hD : ∀ x : Cfg steps n, (doneCls c₀ steps.length x).length = st1.done.length := fun x => by
    rw [length_doneCls, hI.done]
  obtain ⟨V2, hl2, hd2, hi2⟩ : VStep cc mat st1
        (if degreeAt steps 0 % 2 = 0 then centreEvent hN steps 0 0 true st1 else st1)
        (scanFam (steps := steps) c₀ hN U wt steps.length st1.items)
        (fun x : Cfg steps n => (coefAt c₀ hN U wt steps.length x, doneCls c₀ steps.length x)) ∧
      (if degreeAt steps 0 % 2 = 0 then centreEvent hN steps 0 0 true st1 else st1).lines = [] ∧
      (if degreeAt steps 0 % 2 = 0 then centreEvent hN steps 0 0 true st1 else st1).done =
        doneAt steps steps.length ∧
      (if degreeAt steps 0 % 2 = 0 then centreEvent hN steps 0 0 true st1 else st1).items = [] := by
    by_cases hev : degreeAt steps 0 % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hitems : st1.items = Item.centre 0 :: [] := by rw [hI.items, hrend]; simp [hev]
      have hnd : ¬ EvenDue steps 0 0 true := by
        rintro ⟨-, h⟩; simp only [↓reduceIte] at h; omega
      have hlns : st1.lines = [] ++ (if EvenDue steps 0 0 true then [vertexLine hN steps 0] else []) := by
        simp [hlines1, hnd]
      obtain ⟨-, b, c, d⟩ := centreEvent_close ρ.words hN steps st1 0 [] [] hitems hlns
      have VC := vcentre_close cc mat hlaws hN steps st1 0 [] [] hitems hlns
        (coefAt c₀ hN U wt steps.length) (doneCls c₀ steps.length) (fun x => colAt c₀ x 0)
        (fun _ => []) hD (fun _ => rfl)
      refine ⟨vstep_congr cc mat VC rfl rfl (fun φ => by simp [scanFam, hitems, itemCls])
        (fun φ => by simp [hnd]), b, c.trans hI.done, d⟩
    · simp only [hev, ↓reduceIte]
      have hit : st1.items = [] := by rw [hI.items, hrend]; simp [hev]
      exact ⟨vstep_congr cc mat (vstep_refl cc mat st1 _) rfl rfl (fun φ => rfl)
        (fun φ => by simp [scanFam, hit, itemCls]), hlines1, hI.done, hit⟩
  generalize (if degreeAt steps 0 % 2 = 0 then centreEvent hN steps 0 0 true st1 else st1) = st2
    at V2 hl2 hd2 hi2 ⊢
  have Vt := vstep_congr cc mat (vstep_trans cc mat V V2) rfl rfl
    (fun φ => ((start_famEq (U := U) (wt := wt) hN c₀) φ).symm) (fun φ => rfl)
  obtain ⟨gs, hgs, hrun⟩ := Vt
  rw [hgs, hd2]
  simp only [st0, List.nil_append]
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, runVec_append,
    runVec_append, runVec_append]
  rw [runVec_preserving_groups cc mat _ _ _ (by
      intro g hg
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
      exact ⟨_, _, rfl, preserving_block cc mat hlaws p.1⟩) (run_blocks ρ.words blocks) _
      (fun C => rfl), Option.bind_some]
  dsimp only
  rw [runVec_preserving_groups cc mat _ _ _ (by
      intro g hg
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
      exact ⟨_, _, rfl, preserving_swap cc mat hlaws _ _⟩)
      (run_swaps ρ.words _ _ _ _ hsort.1) _
      (fun C => by simp [sortCount_append, sortCount_lines, sortCount]), Option.bind_some]
  dsimp only
  rw [hsort.2]
  have hw0 : (consumedLines hN steps).reverse.map CompiledLetter.ofLine ++ [CompiledLetter.even] =
      st0.word := by simp [st0, ScanState.word, itemLetter]
  rw [hw0, hrun, Option.bind_some]
  dsimp only
  have hw2' : st2.word = (doneAt steps steps.length).map fun d => CompiledLetter.odd d.2 := by
    simp [ScanState.word, hl2, hd2, hi2]
  rw [hw2']
  exact runVec_caps cc mat c₀ hlaws caps _ hcaps _ (fun x => length_doneCls c₀ _ x)

end SymPlGH.Evaluation.Ordinary.TypedRecord
