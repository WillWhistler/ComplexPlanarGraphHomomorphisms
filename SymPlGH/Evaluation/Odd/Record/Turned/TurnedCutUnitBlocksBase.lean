module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedWholeBase
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedLetterLaws
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedBlockGlue
public import SymPlGH.Evaluation.Odd.Record.Cut.CutUnitBlocks
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyAtProd
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutAt
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbit
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyAtSum
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyEndCut
public import SymPlGH.Evaluation.Odd.Structure.BlockUnitsCentre
public import SymPlGH.Evaluation.Odd.Record.Wire.Notation

/-!
# The turned actions of the cut units compose as the blocks, from laws of base data (Lemma 15.17)

Lemma 15.17 (the crossed product; one module law of the whole host serves every block), Lemma 13.27.

At a vacuum whose projection, product, passages and block data are the slot twists of base data, the base host
product being `ξ` times a crossed product of the blocks for which the base turned actions are modules, the whole
turned actions on `d` and on `dᵛ` are modules of the braided-opposite product `rX ≫ rM`
(`RecordVacua.wholeTurnedInputs_of_base`, `RecordVacua.wholeTurnedR_law`, `RecordVacua.wholeTurnedL_law`). So the
actions of the cut units through `ξ` times the turned actions compose as the blocks on both sides
(`RecordDatum.RecordVacua.turnedCutUnit_blocks_of_base`). At the positions of a slot orbit, with the copies of the
centre multiplying as the blocks at the base: `RecordDatum.WireCell.ofOrbit_turnedCutUnit_blocks_of_base`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A product rule `f k i = [k = i] c k` read with the indices swapped**, for any two decidabilities of the
equality: `f k i = [i = k] c i`. -/
theorem ite_swap_of_eq {α ι : Type*} [Zero α] (d₁ d₂ : DecidableEq ι) (f : ι → ι → α) (c : ι → α)
    (h : ∀ k i, f k i = @ite α (k = i) (d₁ k i) (c k) 0) (i k : ι) :
    f k i = @ite α (i = k) (d₂ i k) (c i) 0 := by
  rw [h k i]
  by_cases e : i = k
  · subst e
    simp
  · simp only [e, Ne.symm e, ite_false]

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters}

/-- **The turned actions of the cut units compose as the blocks, from laws of base data** (Lemmas 13.27 and 15.17): at a
vacuum whose data are the slot twists of base data, with the base host product `ξ` times
a crossed product of the blocks for which the base turned actions are modules, and with the cut units read from
opened states multiplying as the blocks, the actions of the cut units through `ξ` times the turned left action on `d`
and through `ξ` times the turned right action on `dᵛ` compose as the blocks. -/
theorem turnedCutUnit_blocks_of_base (hX : X.RecordLaws) {B : X.BlockLetterActs d} (hB : B.Obimod) (ξ : L.K)
    (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (g : R.Perms)
    {e₀ : R.OMap (X.host v) (X.host v)} {mul₀ : R.OMap (X.host v ++ X.host v) (X.host v)}
    {pass₀ : ∀ c, R.OMap (X.host v ++ [c]) ([c] ++ X.host v)}
    {p₀ : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) ([d] ++ [d, R.dual d, d, R.dual d])}
    {q₀ : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [R.dual d]) ([R.dual d] ++ [d, R.dual d, d, R.dual d])}
    {F₀ : Bool → R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]}
    {κ₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])
      ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])}
    {m₁₀ m₂₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) [d, R.dual d, d, R.dual d]}
    (he : X.e v = otwist laws g e₀) (hm : X.mul v = otwist laws g mul₀)
    (hp : ∀ c, X.pass v c = otwist laws g (pass₀ c)) (hpD : ∀ b, B.passD v b = otwist laws g (p₀ b))
    (hpDv : ∀ b, B.passDv v b = otwist laws g (q₀ b)) (hc : ∀ b, B.chart v b = otwist laws g (F₀ b))
    (he₀ : R.LeftLinear e₀) (hm₀ : R.LeftLinear mul₀) (hp₀ : ∀ b, R.OBimod laws (p₀ b))
    (hq₀ : ∀ b, R.OBimod laws (q₀ b)) (hF₀ : ∀ b, R.OBimod laws (F₀ b)) (hκ₀ : R.OBimod laws κ₀)
    (h₁₀ : R.OBimod laws m₁₀) (h₂₀ : R.OBimod laws m₂₀)
    (hN₀ : OCrossedHostLaw laws (a := [d, R.dual d, d, R.dual d]) (b := [d, R.dual d, d, R.dual d]) hH ξ e₀ mul₀
      pass₀ κ₀ m₁₀ m₂₀)
    (hT₀ : OLeftModLaw laws (ocrossedMul laws κ₀ m₁₀ m₂₀)
      (otensorAct laws (baseTurnD laws d B.hdd (p₀ true) (F₀ true)) (baseTurnD laws d B.hdd (p₀ false) (F₀ false))))
    (hT₀' : ORightModLaw laws (ocrossedMul laws κ₀ m₁₀ m₂₀)
      (otensorActR laws (baseTurnDv laws d B.hdd (q₀ true) (F₀ true))
        (baseTurnDv laws d B.hdd (q₀ false) (F₀ false))))
    [DecidableEq (X.ι v)] (c : X.ι v → R.OMap [] (X.host v)) (hcb : ∀ i, R.OBimod laws (c i))
    (hcu : ∀ i, X.rU v ≫ X.rQ v i = wordRd laws (c i))
    (hprod : ∀ i k, ocomp laws (X.mul v) (otensor laws (c k) (c i)) = if i = k then c i else 0) :
    (∀ i k, copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v i) ≫
        copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v k) =
      if i = k then copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v i) else 0) ∧
    (∀ i k, ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH)) ≫
      ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH)) =
      if i = k then (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫
          ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v i)) ≫ wordRd laws (ξ • X.turnedSideLU B v hH)
        else 0) := by
  obtain ⟨κ, m₁, m₂, hN, hNe, hEE, hT, hT'⟩ := wholeTurnedInputs_of_base hX hB ξ v hH g he hm hp hpD hpDv hc
    he₀ hm₀ hp₀ hq₀ hF₀ hκ₀ h₁₀ h₂₀ hN₀ hT₀ hT₀'
  exact ⟨turnedR_cutUnit_blocks hX hB ξ v hH (wholeTurnedR_law hB v hH hN hNe hEE hT) c hcb hcu hprod,
    turnedL_cutUnit_blocks hX hB ξ v hH (wholeTurnedL_law hB v hH hN hNe hEE hT') c hcb hcu hprod⟩

end RecordVacua

variable (laws) (O : SlotOrbit R) {ι : Type} (A : LabelAction R ι) {h : List (Fin R.letters)}
  {e₀ : R.OMap h h} {mul₀ : R.OMap (h ++ h) h} {unit₀ : R.OMap [] h}
  {pass₀ : ∀ c : Fin R.letters, R.OMap (h ++ [c]) ([c] ++ h)} {X₀ : R.OMap (h ++ h) (h ++ h)}
  {c₀ : ι → R.OMap [] h} {s₀ : ι → R.Reg → L.K} {Inc : Type} {z : Inc → R.Reg → L.K} {dB : ℕ} {root : L.K}
  {slotInc : R.Perms → Inc → Inc} {slotGroup : Subgroup R.Perms}
  (he : R.OBimod laws e₀) (hm : R.OBimod laws mul₀) (hu : R.OBimod laws unit₀)
  (hp : ∀ c, R.OBimod laws (pass₀ c)) (hX : R.OBimod laws X₀)
  (hcd : ∀ i, CopyCutData laws e₀ mul₀ unit₀ X₀ dB (c₀ i) (s₀ i))
  (hQs : ∀ i, ocut R (s₀ i) (copyCutO laws mul₀ (c₀ i)) = copyCutO laws mul₀ (c₀ i))
  (z_central : ∀ d, R.IsCentral (z d)) (z_star : ∀ d, R.star (z d) = z d)
  (z_idem : ∀ d, R.prod (z d) (z d) = z d)
  (z_letter : ∀ d c, ocut R (z d) (oid laws [c]) = rcut laws (z d) (oid laws [c]))
  (root_spec : L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ))
  (hstabm : ∀ k, O.act k O.base = O.base → otwist laws k mul₀ = mul₀)
  (hstabc : ∀ k, O.act k O.base = O.base → ∀ j, otwist laws k (c₀ j) = c₀ (A.act k j))
  (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, R.slotAction k *ᵥ s₀ j = s₀ (A.act k j))
  (slot_z : ∀ g ∈ slotGroup, ∀ d, R.slotAction g *ᵥ z d = z (slotInc g d))
  (inc_surj : ∀ g ∈ slotGroup, ∀ d' : Inc, ∃ d, slotInc g d = d')

open scoped Notation.Cw

/-- **The turned actions of the cut units of the host at the positions of a slot orbit compose as the blocks, from
laws of base data** (Lemmas 13.27 and 15.17): when the passages and charts of the blocks at `v`
are the slot twists of base data, the base host product is `ξ` times a crossed product of the blocks for which the
base turned actions are modules, and the copies of the centre at the base satisfy `mul ∘ (c_k ⊗ c_i) = [i = k] c_i`,
the actions of the cut units through `ξ` times the turned actions on `d` and on `dᵛ` compose as the blocks. -/
theorem WireCell.ofOrbit_turnedCutUnit_blocks_of_base (hL : OpenedHostLaws laws e₀ mul₀ unit₀)
    (hXl : (Cw).vacua.RecordLaws) {d : Fin R.letters} {B : (Cw).vacua.BlockLetterActs d} (hB : B.Obimod) (ξ : L.K)
    (v : O.V) (hH : (Cw).vacua.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    [dv : DecidableEq ((Cw).vacua.ι v)]
    {p₀ : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) ([d] ++ [d, R.dual d, d, R.dual d])}
    {q₀ : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [R.dual d]) ([R.dual d] ++ [d, R.dual d, d, R.dual d])}
    {F₀ : Bool → R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]}
    {κ₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])
      ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])}
    {m₁₀ m₂₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) [d, R.dual d, d, R.dual d]}
    (hpD : ∀ b, B.passD v b = otwist laws (O.shift v) (p₀ b))
    (hpDv : ∀ b, B.passDv v b = otwist laws (O.shift v) (q₀ b))
    (hc : ∀ b, B.chart v b = otwist laws (O.shift v) (F₀ b))
    (hp₀ : ∀ b, R.OBimod laws (p₀ b)) (hq₀ : ∀ b, R.OBimod laws (q₀ b)) (hF₀ : ∀ b, R.OBimod laws (F₀ b))
    (hκ₀ : R.OBimod laws κ₀) (h₁₀ : R.OBimod laws m₁₀) (h₂₀ : R.OBimod laws m₂₀)
    (hN₀ : OCrossedHostLaw laws (a := [d, R.dual d, d, R.dual d]) (b := [d, R.dual d, d, R.dual d]) hH ξ e₀ mul₀
      pass₀ κ₀ m₁₀ m₂₀)
    (hT₀ : OLeftModLaw laws (ocrossedMul laws κ₀ m₁₀ m₂₀)
      (otensorAct laws (baseTurnD laws d B.hdd (p₀ true) (F₀ true)) (baseTurnD laws d B.hdd (p₀ false) (F₀ false))))
    (hT₀' : ORightModLaw laws (ocrossedMul laws κ₀ m₁₀ m₂₀)
      (otensorActR laws (baseTurnDv laws d B.hdd (q₀ true) (F₀ true))
        (baseTurnDv laws d B.hdd (q₀ false) (F₀ false))))
    (hprod₀ : ∀ i k : ι, ocomp laws mul₀ (otensor laws (c₀ k) (c₀ i)) = @ite _ (i = k) (dv i k) (c₀ i) 0) :
    (∀ i k : (Cw).vacua.ι v, copyStateAct (wordRd laws (ξ • (Cw).vacua.turnedSideRU B v hH)) ((Cw).vacua.rU v ≫ (Cw).vacua.rQ v i) ≫
        copyStateAct (wordRd laws (ξ • (Cw).vacua.turnedSideRU B v hH)) ((Cw).vacua.rU v ≫ (Cw).vacua.rQ v k) =
      if i = k then
        copyStateAct (wordRd laws (ξ • (Cw).vacua.turnedSideRU B v hH)) ((Cw).vacua.rU v ≫ (Cw).vacua.rQ v i)
      else 0) ∧
    (∀ i k : (Cw).vacua.ι v, ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫
          ((⟨[R.dual d]⟩ : WordCat laws) ◁ ((Cw).vacua.rU v ≫ (Cw).vacua.rQ v i)) ≫
          wordRd laws (ξ • (Cw).vacua.turnedSideLU B v hH)) ≫
        ((ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫
          ((⟨[R.dual d]⟩ : WordCat laws) ◁ ((Cw).vacua.rU v ≫ (Cw).vacua.rQ v k)) ≫
          wordRd laws (ξ • (Cw).vacua.turnedSideLU B v hH)) =
      if i = k then (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫
          ((⟨[R.dual d]⟩ : WordCat laws) ◁ ((Cw).vacua.rU v ≫ (Cw).vacua.rQ v i)) ≫
          wordRd laws (ξ • (Cw).vacua.turnedSideLU B v hH)
        else 0) := by
  let _ : DecidableEq ι := dv
  exact RecordVacua.turnedCutUnit_blocks_of_base hXl hB ξ v hH (O.shift v) (e₀ := e₀) (mul₀ := mul₀)
    (pass₀ := pass₀) rfl rfl (fun _ => rfl) hpD hpDv hc he.1 hm.1 hp₀ hq₀ hF₀ hκ₀ h₁₀ h₂₀ hN₀ hT₀ hT₀'
    (fun i => O.copyAt laws A c₀ v i) (fun i => (O.copyCutData_at A hcd he hm hu hX v i).obimod_c)
    (fun i => O.rU_rQ_eq_copy A hL hcd hX v i) (fun i k => O.copyAt_prod A hm.1 c₀ hprod₀ v i k)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
