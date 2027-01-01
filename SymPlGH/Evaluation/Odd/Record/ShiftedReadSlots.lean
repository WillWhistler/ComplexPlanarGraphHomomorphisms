module

public import SymPlGH.Evaluation.Odd.Record.ShiftedProbe
public import SymPlGH.Evaluation.Odd.Record.ReaderSlotTest

/-!
# The slots of the sort of a probe read at shifted lifts

Lemmas 14.35 and 14.36 (the slots of the sorts are supports of native tests), Lemma 13.27 (the probe of a
local code), Lemma 14.24 (a carry read on the left at type `λ` has sort `λ⁻¹ v_a`), Lemma 14.36.

The test of the reader slots (`LoopCaps.readSlots_preserved`) of the probe letter `0` of the lifted letters with a
probe pair (`LiftedLetters.withProbe`), in no further loops, reads the slots of the typed letter `c` at the lift
`σ_c⁻¹ h`. Since `h` is arbitrary, the slots of the sort of `c` at every lift are preserved.

* `LoopCaps.readSlots_preserved_withProbe`: **the slots of the sort of a shifted probe are preserved**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]

namespace LoopCaps

variable {T : LiftedLetters R n H} {S : CouponSignature n} {laws : R.Laws} {A : H → Matrix R.Reg R.Reg L.K}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (K : LoopCaps R laws T S mat A) {act : H → R.Perms → R.Perms}

/-- The lift of the probe letter `0` in the test of its reader slots, moved by `h`, is `σ_c⁻¹ h`. -/
theorem probe_readLift (h : H) (c c' : Fin n) :
    h * leftLift (T.withProbe h c c').σ [0] (leftLift (T.withProbe h c c').σ [] 1) = (T.σ c)⁻¹ * h := by
  simp only [leftLift, wordPerm_cons, wordPerm_nil, LiftedLetters.withProbe_σ_zero, one_mul, mul_one, inv_one]
  group

open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen in
/-- **The slots of the sort of a shifted probe are preserved** (Lemmas 14.35, 14.36 and 13.27): the test of
the reader slots of the probe letter `0` of the lifted letters with a probe pair, the typed letter `c` at the lifts
moved by `h`, is a lifted record of the coupons and the retypings with a probe pair, so in the family of the labelled
frame when the old ones are planar maps; it reads the slots of the sort of `c` at the lift `σ_c⁻¹ h`, whose reader
slots have lines ending at every block. -/
theorem readSlots_preserved_withProbe (h : H) {c c' : Fin n} (hc : K.dual c = c') (hc' : K.dual c' = c) {d : ℕ}
    (code : R.Perms ↪ Fin d) (M : MoritaLines R laws) {q : ℕ} (hq : R.slotWidth ≤ q)
    (hrd : ∀ b, R.readerCount b ≤ d) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
    (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (hdim : ∀ a, 0 < T.dim a)
    {op : Fin q → Fin q → Fin q → Fin q}
    (hop : ∀ m (F : (Fin m → Fin q) → L.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots R hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hmat : ∀ (k : Fin S.coupons) (ρ : H),
      (legCalculus R laws (RecordCodeLegs.ofSlots R hq laws) (TwGens (RecordCodeLegs.ofSlots R hq laws) A act)).Holds
        (σ := .unit) (s := .word (T.word (S.input k) (leftLift T.σ (S.input k) ρ)))
        (t := .word (T.word (S.output k) (leftLift T.σ (S.output k) ρ)))
        fun _ => (mat k).submatrix (T.wordEquiv (S.output k) (leftLift T.σ (S.output k) ρ))
          (T.wordEquiv (S.input k) (leftLift T.σ (S.input k) ρ)))
    (hret : ∀ (a : Fin n) (l l' : H),
      (legCalculus R laws (RecordCodeLegs.ofSlots R hq laws) (TwGens (RecordCodeLegs.ofSlots R hq laws) A act)).Holds
        (σ := .unit) (s := .word [T.lo l a]) (t := .word [T.lo l' a]) fun _ => T.retype [a] l l')
    (hTot : ∀ (i : Fin (R.readerCount (T.lo ((T.σ c)⁻¹ * h) c))) (b : Fin M.blocks),
      ∃ b', 0 < M.mult (T.lo ((T.σ c)⁻¹ * h) c) i b' b) [R.PrincipalReaders] :
    PreservesRelation op (SortSlotsRel R hq (R.letterSort (T.lo ((T.σ c)⁻¹ * h) c))) := by
  have hr : ∀ x, probeReaders c c' readers x ≤ d := fun x => by
    rw [← T.hreaders_withProbe h c c' hreaders 1 x]
    exact hrd _
  have hlift := probe_readLift (T := T) h c c'
  have hTot' : ∀ (i : Fin (R.readerCount (T.lo (h * leftLift (T.withProbe h c c').σ [0]
      (leftLift (T.withProbe h c c').σ [] 1)) c))) (b : Fin M.blocks),
      ∃ b', 0 < M.mult (T.lo (h * leftLift (T.withProbe h c c').σ [0]
        (leftLift (T.withProbe h c c').σ [] 1)) c) i b' b := by
    rw [hlift]
    exact hTot
  have key := (K.withProbe h hc hc').readSlots_preserved code M hq hA (T.twistsLetters_withProbe h c c' hT)
    (T.dim_pos_withProbe h c c' hdim) hop hr 0 [] hTot'
    (liftRecord_mem_twPlanarFamily R laws (RecordCodeLegs.ofSlots R hq laws) code (T.withProbe h c c') hrd hA
      (T.probeMat h c c' mat) (probeReaders c c' readers) (T.hreaders_withProbe h c c' hreaders)
      (K.holds_probeMat h _ hc hc' hmat) (T.holds_retype_withProbe h c c' _ hret)
      ((K.withProbe h hc hc').readTestE 0 []) fun _ => false)
  change PreservesRelation op (SortSlotsRel R hq (R.letterSort (T.lo (h * leftLift (T.withProbe h c c').σ [0]
    (leftLift (T.withProbe h c c').σ [] 1)) c))) at key
  rwa [hlift] at key

end LoopCaps

end SymPlGH.Evaluation.Odd.Record
