module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveRot
public import SymPlGH.Even.Direct.Replay.ReplayLiveCap

/-!
# The cap of a live state at the lifts: the split of a compatible tuple and the induction on the rank

Lemmas 14.23 and 14.34, read in the labelled frame. At the cap of the two ends of a ribbon read at a
right lift, a compatible turn tuple reads the state
compatibly at the same lift, the two capped ports diagonally, and leaves the rest of the row (`capNode_live_splitL`).
The two letters of a pair carry opposite flags and one rank, so the entering letters of every rank agree by induction
on the rank, for words of two datums (`enterLt_of_capD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.LiftedLetters (topCL_idRow flowCL_idRow compatCL_idRow)

variable {L : ExactFieldPresentation}

/-- **The induction on the rank at a cap**, for words of two datums (as `enterLt_of_cap`): the first `2L` letters are
read diagonally by the carried word, and by the decorated word at the entering letters that do not start their strand
at a read (`rd`); the two letters of a pair carry opposite flags and one rank; the letters entering at a read agree; the
leaving letters follow from the entering letters of lower rank, and the entering letters after the first `2L` agree
below `N`: then all entering letters below every rank `m ≤ N` agree. -/
theorem enterLt_of_capD {R R' : RecordDatum L} {F : SelWord R} {G : SelWord R'} {T : List (Bool × ℕ)}
    {rd : ℕ → Bool} {Lw N : ℕ}
    (hT : Lw + Lw ≤ T.length)
    (hmir : ∀ k (hk : k < Lw + Lw), T[Lw + Lw - 1 - k]'(by omega) = (!(T[k]'(by omega)).1, (T[k]'(by omega)).2))
    (hF : ∀ k < Lw + Lw, R.posOf F k = R.posOf F (Lw + Lw - 1 - k))
    (hG : ∀ k (hk : k < Lw + Lw), (T[k]'(by omega)).1 = true → rd k = false →
      R'.posOf G k = R'.posOf G (Lw + Lw - 1 - k))
    (hread : ∀ k < Lw + Lw, rd k = true → R.posOf F k = R'.posOf G k)
    (hA : ∀ m, AgreeOnD F G T (EnterLt m) → AgreeOnD F G T (LeaveLe m))
    (hrest : ∀ k (hk : k < T.length), Lw + Lw ≤ k → EnterLt N T[k] → R.posOf F k = R'.posOf G k) :
    ∀ m ≤ N, AgreeOnD F G T (EnterLt m)
  | 0, _ => fun k hk h => absurd h.2 (Nat.not_lt_zero _)
  | m + 1, hm => by
      have IH := enterLt_of_capD hT hmir hF hG hread hA hrest m (by omega)
      have hL := hA m IH
      intro k hk h
      by_cases hk2 : k < Lw + Lw
      · by_cases hr : rd k = true
        · exact hread k hk2 hr
        · have e := hmir k hk2
          have hl : LeaveLe m (T[Lw + Lw - 1 - k]'(by omega)) := by
            rw [e]
            exact ⟨by simp [h.1], by have := h.2; omega⟩
          have := hL (Lw + Lw - 1 - k) (by omega) hl
          rw [hF k hk2, hG k hk2 h.1 (by simpa using hr), this]
      · exact hrest k hk (by omega) ⟨h.1, by have := h.2; omega⟩

section Split

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (e0 : ℕ) (addr : ℕ → ℕ)

/-- **A compatible turn tuple of a cap at a right lift** reads the state compatibly at that lift, the two capped ports
diagonally, and leaves the rest of the row (as `capNode_live_split`). -/
theorem capNode_live_splitL (hact1 : ∀ t, act t 1 = 1) (p' : ℕ × Bool) (row : List (ℕ × Bool))
    (c : CExpr R₀.signature) (ρ : H) (y t : List (Fin d))
    (hcap : nTurns X ws letterCup (.cap (portAt addr p')) =
      (portWordAt ws (portAt addr p')).length + (portWordAt ws (portAt addr p')).length)
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ
      (capNode e0 addr p' row c) y t []) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c (y.take (nVars c))
        (t.take (nTurns X ws letterCup c)) [] ∧
      (∀ k < (portWordAt ws (portAt addr p')).length + (portWordAt ws (portAt addr p')).length,
        R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c (y.take (nVars c))
            (t.take (nTurns X ws letterCup c)) []) k =
          R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c (y.take (nVars c))
            (t.take (nTurns X ws letterCup c)) [])
            ((portWordAt ws (portAt addr p')).length + (portWordAt ws (portAt addr p')).length - 1 - k)) ∧
      T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (capNode e0 addr p' row c) y t [] =
        (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c (y.take (nVars c))
          (t.take (nTurns X ws letterCup c)) []).drop
          ((portWordAt ws (portAt addr p')).length + (portWordAt ws (portAt addr p')).length) := by
  change T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ
    (.comp c (.tensor (.cap (portAt addr p')) (idRow e0 addr row))) y t [] at hc
  simp only [LiftedLetters.StrandCompatibleCL, occReadNode_tensor, occReadLeg_tensor_cap, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, topCL_idRow code act inProgram outP e0 addr hact1, T.moveSel_one,
    compatCL_idRow T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF e0 addr, and_true,
    nVars_cap, add_zero, inLen, hcap, List.drop_drop, List.map_append] at hc
  obtain ⟨hcc, hcapC⟩ := hc
  set Lw := (portWordAt ws (portAt addr p')).length with hLw
  set F := T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c (y.take (nVars c))
    (t.take (nTurns X ws letterCup c)) [] with hF
  have hflow : T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (capNode e0 addr p' row c) y t [] =
      F.drop (Lw + Lw) := by
    simp only [capNode, LiftedLetters.flowCL, flowCL_idRow T hreaders code act inProgram outP X ws letterCup couponOutL tabF
      e0 addr hact1, nVars_cap, inLen, List.nil_append]
    rfl
  by_cases h0 : turnCoords X letterCup ws (.cap (portAt addr p')) = []
  · have hl0 : Lw = 0 := by
      have h1 : nTurns X ws letterCup (.cap (portAt addr p')) = 0 := by
        simp only [nTurns, wordCoords, h0, List.length_nil]
      omega
    exact ⟨hcc, fun k hk => absurd hk (by omega), hflow⟩
  simp only [h0, ↓reduceIte] at hcapC
  split at hcapC
  rotate_left
  · exact hcapC.elim
  rename_i tw hK
  obtain ⟨hag, hkd⟩ := hcapC
  have hKp : ∀ k < Lw + Lw, tw.pos k = slotVal t (nTurns X ws letterCup c + k) := fun k hk => by
    rw [pos_of_readsSel _ _ _ hK k (by simp [length_dualWord]; omega), slotPos_eq_slotVal, slotVal_take _ (by omega),
      slotVal_drop]
  have hAg : ∀ k < Lw + Lw, slotVal t (nTurns X ws letterCup c + k) = R₀.posOf F k := fun k hk => by
    have := hag k (by simp [length_dualWord]; omega)
    rw [TSel.pos_take' _ (by omega), hKp k hk] at this
    exact this.symm
  refine ⟨hcc, fun k hk => ?_, hflow⟩
  by_cases hk1 : k < Lw
  · have := hkd k hk1
    rw [hKp k (by omega), hKp (Lw + Lw - 1 - k) (by omega)] at this
    rw [← hAg k (by omega), ← hAg _ (by omega), this]
  · have := hkd (Lw + Lw - 1 - k) (by omega)
    rw [hKp _ (by omega), hKp (Lw + Lw - 1 - (Lw + Lw - 1 - k)) (by omega),
      show Lw + Lw - 1 - (Lw + Lw - 1 - k) = k by omega] at this
    rw [← hAg k (by omega), ← hAg _ (by omega), this]

end Split

end SymPlGH.Record.Direct
