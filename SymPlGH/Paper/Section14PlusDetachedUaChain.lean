module

public import SymPlGH.Paper.Section14PlusDetachedNodeFinal
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripRootPorts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripFrontier

/-!
# The letters of `1_Y` of a detached tree come from the target of the tree map (Section 14.10, Lemma 14.47)

The letter `k` of `1_Y` at the end of the expansion of a detached tree is joined by a band to the letter `k + 1` of the
target of `χ_Y`, by a chain of steps through `χ_Y` to the letter `k` of its source (`crossLeftRev_chain_all`), and by a
band to the letter `k` of the target of the tree map. Where `U` is closed under the steps, a letter of `U` on `1_Y`
gives a letter of `U` at its place in the target of the tree map (`Record.detached_hUa`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {U : ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)

/-- **A chain of steps keeps `U`** where `U` is closed under the steps. -/
theorem letterChain_U (hUstep : ∀ st x z, StepJoins 𝐖 (plusPasses 𝐖) (Record.plusD Cat K r) st x z → (U x ↔ U z)) :
    ∀ (x : ℕ × ℕ) (sC : List (FlowStep × Bool)) (x' : ℕ × ℕ),
      LetterChainOK 𝐖 (plusPasses 𝐖) (Record.plusD Cat K r) x sC x' → (U x ↔ U x')
  | x, [], x', h => by simp only [LetterChainOK] at h; rw [h]
  | x, (st, true) :: rest, x', ⟨z, hs, hr⟩ => (hUstep st x z hs).trans (letterChain_U hUstep z rest x' hr)
  | x, (st, false) :: rest, x', ⟨z, hs, hr⟩ => (hUstep st z x hs).symm.trans (letterChain_U hUstep z rest x' hr)

variable {s : Bool} {Y : List (ℕ × Bool)} {incl one tm two : CExpr P.R.signature}

set_option maxHeartbeats 8000000 in
/-- **The letters of `U` on `1_Y` come from the target of the tree map.** -/
theorem Record.detached_hUa (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (yT : List (Fin d))
    (hact : ∀ t, act t 1 = 1)
    (hUstep : ∀ st x z, StepJoins 𝐖 (plusPasses 𝐖) (Record.plusD Cat K r) st x z → (U x ↔ U z))
    (hps : ∀ q ∈ Y.reverse, q.1 < Cat.n1 r.program) {o iT vbT : ℕ} {lT : H}
    (hT : PosAtL 𝐎 1 (Record.plusD Cat K r) (detachedE Cat r.program s Y incl one tm two) o iT vbT lT)
    (hout : outLettersC P.X 𝐖 tm = (Cat.pws r.program Y).map P.X.letterOf)
    (htwoS : ∀ o', (runSrc 𝐖 two o').length = 2) :
    ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt 𝐖 (Cat.idPorts r.program Y)
        (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
          leafCount (Cat.crossLeft r.program s false Y) + leafCount two))[k]? = some x → U x.1 →
      ∃ a : (ℕ × ℕ) × Bool, (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[k]? = some a ∧ U a.1 := by
  intro k x hx hu
  have hAl := colourPort_length (ws := r.program) (Cat.colourLetter_mem s true)
  have hin2 : inLen 𝐖 two = 2 := by rw [← length_runSrc 𝐖 two 0, htwoS]
  -- the length of the string
  have hlenY : (runTgt 𝐖 (Cat.idPorts r.program Y) 0).length = (Cat.pws r.program Y).length := by
    rw [length_runTgt_outLettersC (ws := 𝐖) (X := P.X), (rot_idPorts_letters (Cat := Cat) (ws := r.program) Y).2,
      List.length_map]
  have hk : k < (Cat.pws r.program Y).length := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    rw [runTgt_offset, List.length_map] at this
    omega
  have hrail : railPortsLen Cat r.program Y.reverse = (Cat.pws r.program Y).length := by
    rw [railPortsLen_reverse]; simp [railPortsLen, PlusCatalogue.pws, List.length_flatMap]
  have hlenT : (runTgt 𝐖 tm 0).length = (Cat.pws r.program Y).length := by
    rw [length_runTgt_outLettersC (ws := 𝐖) (X := P.X), hout, List.length_map]
  -- the places
  unfold detachedE at hT
  have pR := hT.compR
  have pM23 := pR.compR
  have pCL := pM23.compL.tens_r
  obtain ⟨x1, x1', sC, hx1, hx1', hch, -⟩ := crossLeftRev_chain_all Cat r.program T code act 𝐈 𝐎 P.X hact s yT
    Y.reverse hps (j := k) (by rw [hrail]; exact hk) pCL
  -- the band into `two ⊗ 1_Y`
  have hb1 : ∃ ib, StepJoins 𝐖 (plusPasses 𝐖) (Record.plusD Cat K r) (.band ib (k + 2)) x1 x.1 := by
    refine ⟨_, _, _, compPairs_posAt pM23.posAt 0 _ (by simp only [compPairs, List.getElem?_cons_zero]; rfl), ?_, ?_⟩
    · simp only [runTgt, List.map_append, lettersAt, hAl, List.range_one, List.map_cons, List.map_nil,
        List.singleton_append, List.getElem?_cons_succ]
      rw [List.getElem?_map]; simp only [PlusCatalogue.crossLeft]; rw [hx1]; rfl
    · simp only [runSrc, List.map_append]
      rw [List.getElem?_append_right (by rw [List.length_map, length_runSrc, hin2]; omega), List.length_map,
        length_runSrc, hin2, show k + 2 - 2 = k by omega, runSrc_idPortsR, List.getElem?_map]
      rw [detRunTgt_congr (o' := o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
          leafCount (Cat.crossLeft r.program s false Y) + leafCount two) (by simp only [leafCount]; try omega), hx]
      rfl
  obtain ⟨ib, hb1⟩ := hb1
  have hu1 : U x1 := ((hUstep _ _ _ hb1).mpr hu)
  have hu1' : U x1' := (letterChain_U hUstep x1 sC x1' hch).mp hu1
  -- the band out of the tree map
  have hkT : k < (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one)).length := by
    rw [runTgt_offset, List.length_map, hlenT]; exact hk
  obtain ⟨a, ha⟩ : ∃ a, (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[k]? = some a :=
    ⟨_, List.getElem?_eq_getElem hkT⟩
  have hb2 : ∃ ib, StepJoins 𝐖 (plusPasses 𝐖) (Record.plusD Cat K r) (.band ib (k + 1)) a.1 x1' := by
    refine ⟨_, _, _, compPairs_posAt pR.posAt 0 _ (by simp only [compPairs, List.getElem?_cons_zero]; rfl), ?_, ?_⟩
    · simp only [runTgt, List.map_append, lettersAt, hAl, List.range_one, List.map_cons, List.map_nil,
        List.singleton_append, List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by rw [List.length_map]; simpa [leafCount] using hkT), List.getElem?_map,
        detRunTgt_congr (o' := o + leafCount incl + 1 + leafCount one) (by simp only [leafCount]; try omega), ha]
      rfl
    · simp only [runSrc, List.map_append, lettersAt, hAl, List.range_one, List.map_cons, List.map_nil,
        List.singleton_append, List.getElem?_cons_succ]
      rw [List.getElem?_map]; simp only [PlusCatalogue.crossLeft]; rw [hx1']; rfl
  obtain ⟨ib2, hb2⟩ := hb2
  exact ⟨a, ha, (hUstep _ _ _ hb2).mpr hu1'⟩

end SymPlGH.Paper.Section14Record
