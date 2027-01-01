module

public import SymPlGH.Paper.Section14PlusDiscFamilyBandCup

/-! Exposed letters of the original word cup reach the nested cup boundary by identity moves. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws W : WordProgram} {p : ℕ × Bool}
  {ps : List (ℕ × Bool)} {oT oD vbD : ℕ}

/-- The two places of a cup labelled by its letter number. -/
theorem wireCupIndex {n : ℕ} {S : CouponSignature n} {k m : ℕ} {x : (ℕ × ℕ) × Bool}
    (hn : (portWordAt W p).length = m)
    (hx : (runTgt W (.cup p : CExpr S) oT)[k]? = some x) :
    ∃ i < m, x.1 = (oT,i) ∧ (k = i ∨ k = m + (m - 1 - i)) := by
  rw [runTgt, hn] at hx
  have hk : k < m + m := by
    simpa [lettersAt] using (List.getElem?_eq_some_iff.mp hx).1
  by_cases h : k < m
  · rw [List.getElem?_append_left (by simpa [lettersAt] using h)] at hx
    simp only [lettersAt, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.some.injEq] at hx
    exact ⟨k, h, by rw [← hx], Or.inl rfl⟩
  · rw [List.getElem?_append_right (by simpa [lettersAt] using Nat.le_of_not_lt h)] at hx
    simp only [show (lettersAt oT m false).length = m by simp [lettersAt]] at hx
    rw [List.getElem?_reverse (by simp [lettersAt]; omega)] at hx
    have hi : m - 1 - (k - m) < m := by omega
    simp only [lettersAt, List.length_map, List.length_range, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.some.injEq] at hx
    exact ⟨_, hi, by rw [← hx], Or.inr (by omega)⟩

variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}
  {l : H}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐰" => WireMove T code act inProgram outP X W passes ρ c y
local notation "𝐛" => WireBands T code act inProgram outP X W passes ρ c y


/-- A map defined on selected letters sends each of them to the leaf of its nested cup.
Both boundary places are connected to that leaf by identity moves. -/
theorem WireBands.bandCupTgtOn (h : 𝐛 l (Cat.cupPorts ws ps) oD vbD)
    (hact : ∀ t, act t 1 = 1) (hp : ∀ q ∈ ps, (portWordAt W q).length = 1)
    (hn : (portWordAt W p).length = ps.length)
    (lm : ℕ × ℕ → ℕ × ℕ) (U : ℕ × ℕ → Prop)
    (hlm : ∀ i < ps.length, U (oT,i) → lm (oT,i) = (oD + 2*i,0)) :
    ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt W (.cup p : CExpr P.R.signature) oT)[k]? = some x →
      U x.1 → ∃ z, ((runTgt W (Cat.cupPorts ws ps) oD)[k]?).map Prod.fst = some z ∧ 𝐰 (lm x.1) z 1 := by
  intro k x hx hu
  obtain ⟨i, hi, he, hk⟩ := wireCupIndex hn hx
  obtain ⟨a, b, ha, hb, hma, hmb⟩ := h.bandCup hact hp i hi
  rw [List.getElem?_map] at ha hb
  rw [he] at hu ⊢
  rw [hlm i hi hu]
  rcases hk with rfl | rfl
  · exact ⟨a, ha, hma⟩
  · exact ⟨b, hb, hmb⟩

/-- Unrestricted boundary simulation for a split word cup. -/
theorem WireBands.bandCupTgt (h : 𝐛 l (Cat.cupPorts ws ps) oD vbD)
    (hact : ∀ t, act t 1 = 1) (hp : ∀ q ∈ ps, (portWordAt W q).length = 1)
    (hn : (portWordAt W p).length = ps.length)
    (lm : ℕ × ℕ → ℕ × ℕ) (hlm : ∀ i < ps.length, lm (oT,i) = (oD + 2*i,0)) :
    ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt W (.cup p : CExpr P.R.signature) oT)[k]? = some x →
      ∃ z, ((runTgt W (Cat.cupPorts ws ps) oD)[k]?).map Prod.fst = some z ∧ 𝐰 (lm x.1) z 1 :=
  fun k x hx => h.bandCupTgtOn hact hp hn lm (fun _ => True) (fun i hi _ => hlm i hi) k x hx trivial

/-- Already at two letters, the two exposed ends of the outer wire have different leaves.
No single letter map can give literal agreement on a set containing the outer letter. -/
theorem wireCupTwo_not_tgt (Cat : PlusCatalogue P) (ws W : WordProgram) (oD : ℕ)
    {s t : ℕ × Bool} (hn : (portWordAt W p).length = 2)
    (hs : (portWordAt W s).length = 1) (ht : (portWordAt W t).length = 1)
    (lm : ℕ × ℕ → ℕ × ℕ) {U : ℕ × ℕ → Prop} (hu : U (oT,0)) :
    ¬ ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt W (.cup p : CExpr P.R.signature) oT)[k]? = some x →
      U x.1 → ((runTgt W (Cat.cupPorts ws [s,t]) oD)[k]?).map Prod.fst = some (lm x.1) := by
  intro h
  have hL := h 0 ((oT,0),false) (by rw [runTgt, hn]; rfl) hu
  have hR := h 3 ((oT,0),true) (by rw [runTgt, hn]; rfl) hu
  have hv : (portWordAt W (s.1, !s.2)).length = 1 := by
    rcases s with ⟨a, b⟩
    cases b <;> simp [portWordAt, WordNode.dualWord] at hs ⊢ <;> exact hs
  have he := hL.trans hR.symm
  simp [PlusCatalogue.cupPorts, runTgt, leafCount, hs, ht, hv, lettersAt] at he


end SymPlGH.Paper.Section14Record
