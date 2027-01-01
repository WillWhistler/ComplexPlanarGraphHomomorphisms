module

public import SymPlGH.Paper.Section14PlusStringVisible

/-!
# The set of Rule 2 where the dual of the wrapping string carries the station into a class (proof of Lemma 14.36)

In Rule 2 of the list of the fold, the station `ω` of a wrap is carried to the disc inside by the matching of the dual
of the string `Y` at its right end, the inverse of the matching of `Y` at the offset `ς` of the disc inside. So the
station reached lies in the visible class `𝓗` exactly when the node `Y`, from the chosen summand of `𝓗`, reaches
the class of `ω`: the set `S_{Y, a, ς, ω', 𝓗''}` with `ω'` the chosen summand of `𝓗` and `𝓗''` the class of `ω` (the
clause for a dual of the proof of Lemma 14.36). `stringSet_dual_iff` states it at the matchings of the nodes
(`StringMatch`), for a class occurring at the offset. At the visible classes the matching of a line letter at a slot
is the station map of Rule 2: the pair of the lift and the block goes to the left lift past the letter and the block
reached by the letter read at the slot (`letterPerm_of_leftOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations

namespace StringReach

variable {D : RibbonDiagram} {Z Ω K G Nm Off : Type*} [Group G] [SMul G Nm] {F : StringReach D Z Ω K G Nm Off}

/-- **The set of Rule 2 where the dual of the string carries the station into a class** (Lemma 14.51 and the clause
for a dual of the proof of Lemma 14.36): at the matchings `S.m` of the nodes, let the station `ω` be carried back by
the matching of `Y` at the offset `ς` to a station `ω₀` of `ς`, and let the class `𝓗` occur at `ς` with its chosen
summand. Then `z` lies in `S_{Y, a, ς, rep 𝓗, cls ω}` exactly when it lies in `Inv` and `ω₀` lies in `𝓗`. -/
theorem stringSet_dual_iff (S : F.StringMatch) (Inv : Z → Prop) (Y : ℕ) (a : G) (ς : Off) (ω : Ω) (H : K)
    (z : Z) (hω₀ : F.station ς ((S.m Y a z ς).symm ω))
    (hH : F.station ς (F.rep ς H) ∧ F.cls (F.rep ς H) = H) :
    F.stringSet Inv Y a ς (F.rep ς H) (F.cls ω) z ↔ Inv z ∧ F.cls ((S.m Y a z ς).symm ω) = H := by
  unfold stringSet
  rw [reach_spec S Y a z ς _ hH.1]
  have hc := S.carries Y a z ς (F.rep ς H) ((S.m Y a z ς).symm ω) hH.1 hω₀
  rw [Equiv.apply_symm_apply] at hc
  rw [hc, hH.2]
  exact and_congr_right fun _ => eq_comm

/-- **A class not occurring at the offset is reached by no station of it**: the class of a station of `ς` has a
chosen summand at `ς`. -/
theorem cls_station_occurs (S : F.StringMatch) {ς : Off} {ω : Ω} (hω : F.station ς ω) :
    F.station ς (F.rep ς (F.cls ω)) ∧ F.cls (F.rep ς (F.cls ω)) = F.cls ω :=
  S.rep ς ω hω

/-- **The set of Rule 2 at a class occurring at the offset** (Lemma 14.51 and the clause for a dual of the proof of
Lemma 14.36): as `stringSet_dual_iff`, for a class `𝓗` that is the class of a station of `ς`. -/
theorem stringSet_dual_iff_of_occurs (S : F.StringMatch) (Inv : Z → Prop) (Y : ℕ) (a : G) (ς : Off) (ω : Ω) (H : K)
    (z : Z) (hω₀ : F.station ς ((S.m Y a z ς).symm ω)) (hocc : ∃ ω', F.station ς ω' ∧ F.cls ω' = H) :
    F.stringSet Inv Y a ς (F.rep ς H) (F.cls ω) z ↔ Inv z ∧ F.cls ((S.m Y a z ς).symm ω) = H := by
  obtain ⟨ω', hω', rfl⟩ := hocc
  exact stringSet_dual_iff S Inv Y a ς ω _ z hω₀ (S.rep ς ω' hω')

end StringReach


section Visible

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H] [Finite H]
  {T : LiftedLetters R n H} (M : MoritaLines R laws) {dual : Fin n → Fin n} (hL : T.TotalLines M dual)

/-- **The matching of a line letter at a slot is the station map of Rule 2** (Lemma 14.51, with Lemma 14.22): when the
letter `a` read at the slot of the lift `leftLift σ [a] ρ` takes the block `c` to `c₂`, its matching takes the pair
`(ρ, c)` to `(leftLift σ [a] ρ, c₂)`. -/
theorem letterPerm_of_leftOf (a : Fin n) (hx : ∀ l, M.isLine (T.lo l a))
    (slot : ∀ l, Fin (R.readerCount (T.lo l a))) (ρ : H) (c c₂ : Fin M.blocks)
    (h : M.leftOf [⟨T.lo (leftLift T.σ [a] ρ) a, slot (leftLift T.σ [a] ρ)⟩] c = some c₂) :
    letterPerm M hL a hx slot (ρ, c) = (leftLift T.σ [a] ρ, c₂) := by
  have hl : leftLift T.σ [a] ρ = (T.σ a)⁻¹ * ρ := by
    simp [leftLift, wordPerm]
  have hs := letterEquiv_spec M hL a ((T.σ a)⁻¹ * ρ) (hx _) (slot _) c
  rw [← hl, h] at hs
  change ((T.σ a)⁻¹ * ρ, letterEquiv M hL a ((T.σ a)⁻¹ * ρ) (hx _) (slot _) c) = _
  have hs' := Option.some_injective _ hs
  revert hs'
  rw [← hl]
  intro hs'
  exact Prod.ext rfl hs'.symm

end Visible

end SymPlGH.Paper.Section14Record
