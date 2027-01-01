module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueInv

/-!
# The head of a leg step on product vectors

See Section 17. Before a leg of `u` the centre event of `u` happens if the
centre is at the focus (`vleg_head`): afterwards the leg is at the focus with the class of `u`, the
coefficient multiplied by the weight of `u` exactly when its key is the current one.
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
  (hN : 0 < N) {steps : List WalkStep} (hv : ValidWalk steps) (hl : LegsPaired steps) (c₀ : Fin n)

include hlaws hv hl

/-- **The head of a leg step** on product vectors: the centre event of the vertex if its centre is
at the focus; afterwards the leg is at the focus with the class of its vertex. -/
theorem vleg_head {k u j : ℕ} (hk : k < steps.length) (hleg : isLegAt steps k = true)
    (hu : vertexAt steps k = u) (hj : legIndex steps k = j)
    (st : ScanState N W) (R : List Item)
    (hitems : st.items = headItems steps u j ++ R)
    (hlines : st.lines = linesFrom hN steps (2 * k))
    {ι : Type} [Fintype ι] (a : ι → 𝕜) (D : ι → List (Fin n)) (f : ι → ℕ → Fin n)
    (hD : ∀ i, (D i).length = st.done.length) :
    VStep cc mat st (if st.items.head? = some (Item.centre u) then
        centreEvent hN steps u j false st else st)
      (fun i => (a i, D i ++ itemCls c₀ (f i) st.items))
      (fun i => (a i * (if vertexKey steps u = 2 * k then wt (vertexLine hN steps u) (f i u) else 1),
        D i ++ f i u :: itemCls c₀ (f i) (frameItems steps u j ++ R))) := by
  have hjK : j < legCount steps u := hu ▸ hj ▸ legIndex_lt_legCount hk hleg
  have hpos : legPos steps u j = k := hu ▸ hj ▸ legPos_legIndex hk hleg
  -- the parity data of `u`: `c = 0` at the root, `c = 1` elsewhere
  obtain ⟨c, hc, hdeg, hfop, hdue, hc0⟩ : ∃ c : ℕ, c ≤ 1 ∧
      degreeAt steps u = legCount steps u + c ∧
      (∀ i, FirstOfPair steps u i ↔ (i + c) % 2 = 0 ∧ i + 1 < legCount steps u) ∧
      (EvenDue steps u j false ↔ degreeAt steps u % 2 = 0 ∧ j = c) ∧ (c = 0 ↔ u = 0) := by
    have hd := degreeAt_eq hv (visited hv (hu ▸ vertexAt_lt hv hk))
    by_cases h0 : u = 0
    · refine ⟨0, by omega, by simpa [h0] using hd, fun i => ?_, ?_, by simp [h0]⟩
      · simp [FirstOfPair, h0]
      · simp [EvenDue, h0]
    · refine ⟨1, le_rfl, by simpa [h0] using hd, fun i => ?_, ?_, by simp [h0]⟩
      · simp only [FirstOfPair, h0, ↓reduceIte]; omega
      · simp [EvenDue, h0]
  have hkey : vertexKey steps u = 2 * k ↔
      (degreeAt steps u % 2 = 0 ∧ j = c) ∨ (degreeAt steps u % 2 = 1 ∧ j + 1 = legCount steps u) := by
    rw [vertexKey_leg hv hk hleg hu, hj]
    by_cases h0 : u = 0
    · simp only [h0, ↓reduceIte, show c = 0 from hc0.mpr h0]
    · simp only [h0, ↓reduceIte, show c = 1 by have := hc0.not.mpr h0; omega]
  have hcp : ∀ i, CentrePresent steps u i ↔
      1 ≤ legCount steps u ∧ (degreeAt steps u % 2 = 0 ∨ i + 1 < legCount steps u) := fun i => Iff.rfl
  have heven := linesFrom_even hv hN hk
  rw [hu] at heven
  rw [heven] at hlines
  by_cases hcase : (j = 0 ∧ c = 0) ∨ (1 ≤ j ∧ ¬ FirstOfPair steps u (j - 1))
  · -- the centre is at the focus
    have hhead : headItems steps u j = [Item.centre u] := by
      rcases hcase with ⟨h0, h1⟩ | ⟨h1, hfp⟩
      · simp [headItems, h0, hc0.mp h1]
      · have hcp1 : CentrePresent steps u (j - 1) := (hcp _).mpr ⟨by omega, Or.inr (by omega)⟩
        simp [headItems, show j ≠ 0 by omega, frameItems, hcp1, hfp]
    rw [hhead] at hitems
    have hitems' : st.items = Item.centre u :: R := hitems
    simp only [hitems', List.head?_cons, ↓reduceIte]
    have hpar' : ¬ (j = 0 ∧ c = 0) → 1 ≤ j ∧ ¬ ((j - 1 + c) % 2 = 0) := by
      intro h
      rcases hcase with h' | ⟨h1, hfp⟩
      · exact absurd h' h
      · rw [hfop] at hfp; exact ⟨h1, fun e => hfp ⟨e, by omega⟩⟩
    have hpar : EvenDue steps u j false ∨ ¬ 2 ≤ legCount steps u - j ↔ vertexKey steps u = 2 * k := by
      rw [hkey, hdue]
      by_cases h : j = 0 ∧ c = 0
      · omega
      · have := hpar' h; omega
    have hboth : EvenDue steps u j false → 2 ≤ legCount steps u - j := by
      rw [hdue]
      by_cases h : j = 0 ∧ c = 0
      · omega
      · have := hpar' h; omega
    have hoddDeg : ¬ 2 ≤ legCount steps u - j → degreeAt steps u % 2 = 1 := by
      by_cases h : j = 0 ∧ c = 0
      · omega
      · have := hpar' h; omega
    have hlines' : st.lines = linesFrom hN steps (2 * k + 1) ++
        (if EvenDue steps u j false ∨ ¬ 2 ≤ legCount steps u - j then [vertexLine hN steps u]
         else []) := by
      rw [hlines]
      congr 1
      exact if_congr hpar.symm rfl rfl
    have hodd : ¬ 2 ≤ legCount steps u - j →
        vertexLine hN steps u = (residue hN (degreeAt steps u), !outN steps (legPos steps u j)) := by
      intro h2
      rw [vertexLine_odd hN (hoddDeg h2) (by omega), show legCount steps u - 1 = j by omega]
    have hodd : ¬ 2 ≤ legCount steps u - j →
        vertexLine hN steps u = (residue hN (degreeAt steps u), !outN steps (legPos steps u j)) := by
      intro h2
      rw [vertexLine_odd hN (hoddDeg h2) (by omega), show legCount steps u - 1 = j by omega]
    have hV := vcentre_open cc mat hlaws hN steps st u j R (linesFrom hN steps (2 * k + 1)) hitems'
      hboth hlines' hodd a D (fun i => f i u) (fun i => itemCls c₀ (f i) R) hD
      (fun i => length_itemCls c₀ _ _)
    refine vstep_congr cc mat hV rfl rfl (fun φ => by simp [itemCls]) (fun φ => ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfac : (if EvenDue steps u j false ∨ ¬ 2 ≤ legCount steps u - j then
        wt (vertexLine hN steps u) (f i u) else 1) =
        (if vertexKey steps u = 2 * k then wt (vertexLine hN steps u) (f i u) else 1) :=
      if_congr hpar rfl rfl
    rw [hfac]
    congr 2
    by_cases h2 : 2 ≤ legCount steps u - j
    · have hfp : FirstOfPair steps u j := by
        rw [hfop]
        by_cases h : j = 0 ∧ c = 0
        · omega
        · have := hpar' h; omega
      have hcp' : CentrePresent steps u j := (hcp _).mpr ⟨by omega, Or.inr (by omega)⟩
      simp [h2, frameItems, hfp, hcp', itemCls]
    · have hfp : ¬ FirstOfPair steps u j := fun h => by have := ((hfop _).mp h).2; omega
      have hcp' : ¬ CentrePresent steps u j := by
        rw [hcp]
        have := hoddDeg h2
        omega
      simp [h2, frameItems, hfp, hcp']
  · -- a leg is at the focus
    have hcase' : (j = 0 ∧ c = 1) ∨ (1 ≤ j ∧ (j - 1 + c) % 2 = 0 ∧ j < legCount steps u) := by
      by_cases hj0 : j = 0
      · left; refine ⟨hj0, ?_⟩; by_contra h; exact hcase (Or.inl ⟨hj0, by omega⟩)
      · right
        have hfp : FirstOfPair steps u (j - 1) := by
          by_contra h; exact hcase (Or.inr ⟨by omega, h⟩)
        rw [hfop] at hfp
        exact ⟨by omega, hfp.1, by omega⟩
    have hcp' : CentrePresent steps u j := by rw [hcp]; omega
    have hfp' : ¬ FirstOfPair steps u j := by rw [hfop]; omega
    have hnokey : ¬ vertexKey steps u = 2 * k := by rw [hkey]; omega
    have hhead : headItems steps u j = [Item.leg (outN steps k), Item.centre u] := by
      rcases hcase' with ⟨hj0, h1⟩ | ⟨h1, hpar, -⟩
      · have h0 : u ≠ 0 := fun e => by have := hc0.mpr e; omega
        rw [← hpos, hj0]
        simp [headItems, h0, show legCount steps u ≠ 0 by omega]
      · have hfp : FirstOfPair steps u (j - 1) := (hfop _).mpr ⟨hpar, by omega⟩
        have hcp1 : CentrePresent steps u (j - 1) := (hcp _).mpr ⟨by omega, Or.inr (by omega)⟩
        have hpair := outN_pair hv hl hfp
        rw [show j - 1 + 1 = j by omega, hpos] at hpair
        simp [headItems, show j ≠ 0 by omega, frameItems, hfp, hcp1, hpair]
    rw [hhead] at hitems
    have hne : ¬ (st.items.head? = some (Item.centre u)) := by simp [hitems]
    simp only [hne, ↓reduceIte]
    refine vstep_congr cc mat (vstep_refl cc mat st _) rfl rfl (fun φ => rfl) (fun φ => ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hitems, frameItems, hfp', hcp', hnokey, itemCls]

end SymPlGH.Evaluation.Ordinary.TypedRecord
