module

public import SymPlGH.Paper.Section14PlusDiscFamilyBandCap
public import SymPlGH.Paper.Section14PlusDiscFamilyWireSim

/-!
# Matching the source slots of an expanded cap (Lemma 14.36)

A single cap reads the same letter at two mirror slots. At the corresponding
slots of the expanded cap both paths to that letter carry the identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

variable {Cat ws} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}
  {l : H} {oT oD vbD : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐰" => WireMove T code act inProgram outP X (𝐖) passes ρ c y
local notation "𝐛" => WireBands T code act inProgram outP X (𝐖) passes ρ c y


variable {p : ℕ × Bool} {ps : List (ℕ × Bool)}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}

theorem WireBands.wireCap (h : 𝐛 l (Cat.capPorts ws ps) oD vbD)
    (hact : ∀ t, act t 1 = 1) (hp : ∀ q ∈ ps, (portWordAt (𝐖) q).length = 1)
    (hlen : (portWordAt (𝐖) p).length = ps.length)
    (hlm : ∀ i < ps.length, U (oT,i) → lm (oT,i) = (oD + capSlotBase Cat ws ps i,0))
    (k : ℕ) (x : (ℕ × ℕ) × Bool)
    (hx : (runSrc (𝐖) (CExpr.cap (S := P.R.signature) p) oT)[k]? = some x) (hu : U x.1) :
    ∃ z, ((runSrc (𝐖) (Cat.capPorts ws ps) oD)[k]?).map Prod.fst = some z ∧ 𝐰 (lm x.1) z 1 := by
  have hk : k < 2 * ps.length := by
    have ht := (List.getElem?_eq_some_iff.mp hx).choose
    simp only [runSrc, lettersAt, List.length_append, List.length_reverse, List.length_map, List.length_range,
      hlen] at ht
    omega
  simp only [runSrc, hlen, lettersAt] at hx
  rcases Nat.lt_or_ge k ps.length with h₁|h₂
  · let i := ps.length - 1 - k
    have hi : i < ps.length := by unfold i; omega
    have he : ps.length - 1 - i = k := by unfold i; omega
    rw [List.getElem?_append_left (by simpa), List.getElem?_reverse (by simpa), List.length_map,
      List.length_range, List.getElem?_map, List.getElem?_range (by omega)] at hx
    obtain rfl := Option.some.inj hx
    obtain ⟨a, _, ha, _, hm, _⟩ := h.bandCap hact hp i hi
    rw [he, List.getElem?_map] at ha
    refine ⟨a,ha,?_⟩
    change 𝐰 (lm (oT,i)) a 1
    rw [hlm i hi hu]
    exact hm.symm_one
  · let i := k - ps.length
    have hi : i < ps.length := by unfold i; omega
    have he : ps.length + i = k := by unfold i; omega
    rw [List.getElem?_append_right (by simpa), List.length_reverse, List.length_map,
      List.length_range, List.getElem?_map, List.getElem?_range (by omega)] at hx
    obtain rfl := Option.some.inj hx
    obtain ⟨_, b, _, hb, _, hm⟩ := h.bandCap hact hp i hi
    rw [he, List.getElem?_map] at hb
    refine ⟨b,hb,?_⟩
    change 𝐰 (lm (oT,i)) b 1
    rw [hlm i hi hu]
    exact hm.symm_one

variable (Cat ws T code act inProgram outP X) in
theorem wireCap_srcMoves (hact : ∀ t, act t 1 = 1) (p : ℕ × Bool) (ps : List (ℕ × Bool))
    (vbT vbD : ℕ) (yT yD : List (Fin d)) (ρ : H) (j : ℕ) :
    movesPerm (srcMoves T code act inProgram outP X (𝐖) ρ (.cap p) vbT yT j) =
      movesPerm (srcMoves T code act inProgram outP X (𝐖) ρ (Cat.capPorts ws ps) vbD yD j) := by
  rw [movesPerm_srcMoves_occFree T code act inProgram outP X (𝐖) hact (.cap p) rfl,
      movesPerm_srcMoves_occFree T code act inProgram outP X (𝐖) hact _ (rotPos_capFree Cat ws ps)]


end SymPlGH.Paper.Section14Record
