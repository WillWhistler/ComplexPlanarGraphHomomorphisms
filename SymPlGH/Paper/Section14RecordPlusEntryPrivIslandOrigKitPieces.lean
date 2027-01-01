module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigNodes
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLKitPieces

/-!
# The origins of the pieces of a detached tree (Section 14.10; proof of Lemma 14.23)

* The legs of a local tensor whose legs are identities have input letters as origins, so such a local tensor has only
  outputs of its occurrence as origins (`outFlowL_wrapOcc_idLegs`).
* The crossing of a colour letter from the left of one port, `A Y → Y A` (the inverse crossing, the colour never bent),
  has at the letters of `Y` the slots of its cup as origins, unframed (`outFlowL_crossRight_single`): every arm moved
  there is moved by an arm without occurrence.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr P.R.signature → H}
  {X : CompressedExpansion P.R.signature} {ws₁ : WordProgram}
  {letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}

/-- **The legs of a local tensor whose legs are identities have input letters as origins.** -/
theorem outFlowL_readsAt_idLegs (ρ : H) (y : List (Fin d)) :
    ∀ (o : ℕ) (w : Word) (vb tb : ℕ), ∀ x ∈ outFlowL T code act inProgram outP X ws₁ letterCup tabOrig ρ
      (Cat.readsAt ws (Cat.idLegs ws) o w) vb tb y, ∃ j, x.1 = .inp j
  | _, [], _, _, x, hx => by
      simp only [PlusCatalogue.readsAt, outFlowL, List.mem_map, List.mem_range] at hx
      obtain ⟨j, -, rfl⟩ := hx
      exact ⟨j, rfl⟩
  | o, a :: rest, vb, tb, x, hx => by
      simp only [PlusCatalogue.readsAt, PlusCatalogue.idLegs, outFlowL, List.mem_append, List.mem_map,
        List.mem_range] at hx
      rcases hx with ⟨x₀, ⟨j, -, rfl⟩, rfl⟩ | ⟨x₀, hx₀, rfl⟩
      · exact ⟨j, rfl⟩
      · obtain ⟨j, hj⟩ := outFlowL_readsAt_idLegs ρ y (o + 1) rest _ _ x₀ hx₀
        obtain ⟨x₀, π⟩ := x₀
        simp only at hj
        subst hj
        exact ⟨_, rfl⟩

/-- **A local tensor whose legs are identities has only outputs of its occurrence as origins.** -/
theorem outFlowL_wrapOcc_idLegs (k : Fin P.R.signature.coupons) (u v : Word) (ρ : H) (vb tb : ℕ)
    (y : List (Fin d)) :
    ∀ x ∈ outFlowL T code act inProgram outP X ws₁ letterCup tabOrig ρ (Cat.wrapOcc ws (Cat.idLegs ws) k u v) vb tb y,
      x.1 = .occOut := by
  intro x hx
  simp only [PlusCatalogue.wrapOcc, outFlowL, List.mem_map] at hx
  obtain ⟨x₁, ⟨x₂, hx₂, rfl⟩, rfl⟩ := hx
  obtain ⟨j, hj⟩ := outFlowL_readsAt_idLegs Cat ws ρ y u.length v _ _ x₂ hx₂
  obtain ⟨x₂, π⟩ := x₂
  simp only at hj
  subst hj
  have h0 := fst_through_inp_occ (List.replicate (P.R.signature.output k).length FOrig.dflt)
    (fun o ho => by rw [(List.mem_replicate.mp ho).2]; rfl) j π
  rw [FOrig.through_notInpO (fun j' hj' => by rw [h0] at hj'; cases hj')]
  exact h0

/-- **The inverse crossing of a colour letter with one port has the slots of its cup as origins at the letters of the
port**, unframed. -/
theorem outFlowL_crossPinv (hactOne : ∀ t, act t 1 = 1) (s c : Bool) (p : ℕ × Bool) (ρ : H) (vb tb : ℕ)
    (y : List (Fin d)) (k : ℕ) (hk : k < (portWordAt ws₁ p).length) :
    (outFlowL T code act inProgram outP X ws₁ letterCup tabOrig ρ (Cat.crossPinv ws s c p) vb tb y).getD k
      FOrig.dflt = (.turn (tb + k), 1) := by
  simp only [PlusCatalogue.crossPinv, outFlowL, FOrig.getD_map_throughF]
  rw [FOrig.getD_appendO_left _ _ (by simpa using hk), FOrig.getD_map_move, FOrig.getD_map_plain_inp _ _ hk]
  simp only [FOrig.move]
  rw [FOrig.through_inpF _ _ _ (.inp k, 1 * armMove T code act inProgram outP X ws₁ (.identity p)
      (.tensor (Cat.crossProgram ws s c (p.1, !p.2)) (.identity p)) ρ y (vb + nVars (CExpr.tensor (.cup p)
        (.tensor (.identity (Cat.colourPort ws s c)) (.identity p)))) k) (by
      rw [FOrig.getD_appendO_left _ _ (by simpa using hk), FOrig.getD_map_move, FOrig.getD_map_plain_inp _ _ hk]
      rfl)]
  rw [FOrig.through_inpF _ _ _ (.turn (tb + k), 1) (by
      rw [FOrig.getD_appendO_left _ _ (by simp; omega), FOrig.getD_map_move,
        FOrig.getD_map_plain_turn _ _ _ (by omega)]
      rfl)]
  rw [armMove_occFree T code act inProgram outP X ws₁ hactOne _ _ rfl,
    armMove_occFree T code act inProgram outP X ws₁ hactOne _ (.tensor (Cat.crossProgram ws s c (p.1, !p.2)) (.identity p)) rfl]
  simp

/-- **The crossing of a colour letter from the left of one port has the slots of its cup as origins at the letters of
the port**, unframed. -/
theorem outFlowL_crossRight_single (hactOne : ∀ t, act t 1 = 1) (s c : Bool) (p : ℕ × Bool) (ρ : H) (vb tb : ℕ)
    (y : List (Fin d)) (k : ℕ) (hk : k < (portWordAt ws₁ p).length) :
    ∃ i, (outFlowL T code act inProgram outP X ws₁ letterCup tabOrig ρ (Cat.crossRight ws s c [p]) vb tb y).getD k
      FOrig.dflt = (.turn i, 1) := by
  simp only [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.idPorts]
  simp only [outFlowL, FOrig.getD_map_throughF]
  rw [FOrig.getD_appendO_left _ _ (by simpa using hk), FOrig.getD_map_move, FOrig.getD_map_plain_inp _ _ hk]
  simp only [FOrig.move]
  refine ⟨tb + k, ?_⟩
  have lc : k < (outFlowL T code act inProgram outP X ws₁ letterCup tabOrig
      (permLift (outP (.identity (Cat.emptyAddr ws, false))) ρ) (Cat.crossPinv ws s c p) vb tb y).length := by
    by_contra hc
    have := outFlowL_crossPinv Cat ws (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP)
      (letterCup := letterCup) (tabOrig := tabOrig) hactOne s c p
      (permLift (outP (.identity (Cat.emptyAddr ws, false))) ρ) vb tb y k hk
    rw [List.getD_eq_default _ _ (by omega)] at this
    cases this
  rw [FOrig.through_inpF _ _ _ (.turn (tb + k), 1) (by
      rw [FOrig.getD_appendO_left _ _ (by rw [List.length_map]; exact lc), FOrig.getD_map_move,
        outFlowL_crossPinv Cat ws hactOne s c p _ vb tb y k hk]
      rfl)]
  rw [armMove_occFree T code act inProgram outP X ws₁ hactOne _ _ rfl]
  simp

end SymPlGH.Paper.Section14Record
