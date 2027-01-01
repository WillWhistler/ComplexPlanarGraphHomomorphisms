module

public import SymPlGH.Paper.Witnesses.PathWeights
public import SymPlGH.Paper.ListFacts

/-!
# Mixed radix in polynomial time

The residues of a native path witness and its rank below the absolute weight
correspond by mixed radix in the absolute factors (Section 48). Both
directions are folds over the bases with states of polynomial size.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

abbrev MixedRadixProgram.N := natBitEncoding
open MixedRadixProgram
abbrev MixedRadixProgram.NL := listBitEncoding natBitEncoding

/-! ### Digits -/

/-- One digit: divide the rank by the base and record the remainder. -/
def digitStep (s : ℕ × List ℕ) (B : ℕ) : ℕ × List ℕ := (s.1 / B, s.2 ++ [s.1 % B])

theorem mixedDigits_length : ∀ (Bs : List ℕ) (r : ℕ), (mixedDigits Bs r).length = Bs.length
  | [], _ => rfl
  | B :: Bs, r => by simp [mixedDigits, mixedDigits_length Bs]

theorem foldl_digitStep : ∀ (Bs : List ℕ) (r : ℕ) (acc : List ℕ),
    (Bs.foldl digitStep (r, acc)).2 = acc ++ mixedDigits Bs r ∧ (Bs.foldl digitStep (r, acc)).1 ≤
        r ∧
      ∀ x ∈ (Bs.foldl digitStep (r, acc)).2, x ∈ acc ∨ x ≤ r
  | [], r, acc => ⟨by simp [mixedDigits], le_refl _, fun x hx => Or.inl hx⟩
  | B :: Bs, r, acc => by
      have ih := foldl_digitStep Bs (r / B) (acc ++ [r % B])
      simp only [List.foldl_cons, digitStep] at ih ⊢
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by rw [h1, mixedDigits]; simp, h2.trans (Nat.div_le_self _ _), fun x hx => ?_⟩
      rcases h3 x hx with h | h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · simp at h; exact Or.inr (h ▸ Nat.mod_le _ _)
      · exact Or.inr (h.trans (Nat.div_le_self _ _))

/-- One digit as a program. -/
noncomputable def digitStepProgram :
    Program ((ℕ × List ℕ) × ℕ) (ℕ × List ℕ) (prodBitEncoding (prodBitEncoding N NL) N)
        (prodBitEncoding N NL) := by
  let S := prodBitEncoding N NL
  let r := (projectFirst N NL).comp (projectFirst S N)
  let acc := (projectSecond N NL).comp (projectFirst S N)
  let dm := naturalDivMod.comp (r.fanout (projectSecond S N))
  exact ((projectFirst N N).comp dm).fanout ((appendFramedList N).comp
    (acc.fanout ((singletonFramedList N).comp ((projectSecond N N).comp dm))))

theorem digitStepProgram_run (s : ℕ × List ℕ) (B : ℕ) : digitStepProgram.run (s, B) =
    digitStep s B := rfl

theorem digit_state_size (Bs : List ℕ) (r : ℕ) (consumed : List ℕ)
    (hc : consumed.length ≤ Bs.length) :
    (prodBitEncoding N NL).size (consumed.foldl digitStep (r, [])) ≤
      8 * ((prodBitEncoding NL N).size (Bs, r) + 1) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := foldl_digitStep consumed r []
  set T := (prodBitEncoding NL N).size (Bs, r)
  have hT : T = 2 * NL.size Bs + 1 + N.size r := prodBitEncoding_size _ _ _
  have hBs : Bs.length ≤ NL.size Bs := SymPlGH.length_le_listBitEncodingSize _ _
  have hsr : ∀ x ≤ r, N.size x ≤ N.size r := fun x hx => by
    simp only [natBitEncoding_size_eq_natSize]; exact Nat.size_le_size hx
  have hlen : (consumed.foldl digitStep (r, [])).2.length = consumed.length := by
    rw [h1]; simp [mixedDigits_length]
  have hel : ∀ x ∈ (consumed.foldl digitStep (r, [])).2, N.size x ≤ N.size r := by
    intro x hx
    rcases h3 x hx with h | h
    · simp at h
    · exact hsr x h
  have hl := listBitEncoding_size_le N _ _ hel
  rw [hlen] at hl
  rw [prodBitEncoding_size]
  have := hsr _ h2
  have hm : consumed.length * (N.size r + 1) ≤ T * T + T := by
    have : consumed.length ≤ T := by omega
    have : N.size r ≤ T := by omega
    nlinarith
  nlinarith

/-- **The mixed-radix digits of a rank** in polynomial time. -/
noncomputable def mixedDigitsProgram : Program (List ℕ × ℕ) (List ℕ) (prodBitEncoding NL N) NL := by
  let I := prodBitEncoding NL N
  let cap := physicalMonomialBudget I 8 2
  let init := (projectSecond NL N).fanout (constant I NL [])
  let folded := (cappedThreadFold (prodBitEncoding N NL) N digitStepProgram (0, [])).comp
    ((cap.fanout init).fanout (projectFirst NL N))
  exact (projectSecond N NL).comp ((projectSecond unaryNatBitEncoding (prodBitEncoding N NL)).comp
      folded)

set_option backward.isDefEq.respectTransparency false in
theorem mixedDigitsProgram_run (Bs : List ℕ) (r : ℕ) : mixedDigitsProgram.run (Bs, r) =
    mixedDigits Bs r := by
  have fit (consumed remaining : List ℕ) (hs : Bs = consumed ++ remaining) :
      (prodBitEncoding N NL).size (stateAfter digitStepProgram.run (r, []) consumed) ≤
        8 * ((prodBitEncoding NL N).size (Bs, r) + 1) ^ 2 := by
    have hc : consumed.length ≤ Bs.length := by rw [hs]; simp
    exact digit_state_size Bs r consumed hc
  simp only [mixedDigitsProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    physicalMonomialBudget_run, constant_run]
  refine (congrArg (fun p => p.2.2)
    (cappedThreadFold_run_of_prefixBound (prodBitEncoding N NL) N digitStepProgram _ _ _ _
        fit)).trans ?_
  change (foldWords digitStepProgram.run ((r, []), Bs)).2 = _
  rw [foldWords_eq_stateAfter]
  have := (foldl_digitStep Bs r []).1
  simpa [stateAfter, digitStepProgram_run] using this

/-! ### Values -/

/-- One step of Horner's rule from the most significant digit: `d + B * acc`. -/
def hornerStep (acc : ℕ) (Bd : ℕ × ℕ) : ℕ := Bd.2 + Bd.1 * acc

theorem foldl_hornerStep (Bs ds : List ℕ) (h : ds.length = Bs.length) :
    ((Bs.zip ds).reverse.foldl hornerStep 0) = mixedValue Bs ds := by
  rw [List.foldl_reverse]
  induction Bs generalizing ds with
  | nil => simp [mixedValue]
  | cons B Bs ih =>
      cases ds with
      | nil => simp at h
      | cons d ds =>
          simp only [List.zip_cons_cons, List.foldr_cons, mixedValue]
          rw [ih ds (by simpa using h)]
          rfl

theorem hornerStep_lt (acc : ℕ) (Bd : ℕ × ℕ) (x : ℕ) (hx : acc < 2 ^ x) :
    hornerStep acc Bd < 2 ^ (x + Nat.size Bd.1 + Nat.size Bd.2 + 1) := by
  unfold hornerStep
  have h1 : Bd.2 < 2 ^ Nat.size Bd.2 := Nat.lt_size_self _
  have h2 : Bd.1 < 2 ^ Nat.size Bd.1 := Nat.lt_size_self _
  have h3 : Bd.1 * acc < 2 ^ Nat.size Bd.1 * 2 ^ x := by
    rcases Nat.eq_zero_or_pos Bd.1 with h | h
    · rw [h]; simp
    · exact Nat.mul_lt_mul_of_lt_of_le h2 hx.le (by omega)
  have e : 2 ^ (x + Nat.size Bd.1 + Nat.size Bd.2 + 1) =
      2 * (2 ^ Nat.size Bd.1 * 2 ^ x * 2 ^ Nat.size Bd.2) := by
    rw [pow_succ, pow_add, pow_add]; ring
  rw [e]
  have h4 : 1 ≤ 2 ^ Nat.size Bd.2 := Nat.one_le_two_pow
  have h5 : 1 ≤ 2 ^ Nat.size Bd.1 * 2 ^ x := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

/-- **The mixed-radix value of digits** in polynomial time. -/
noncomputable def mixedValueProgram : Program (List ℕ × List ℕ) ℕ (prodBitEncoding NL NL) N := by
  let I := prodBitEncoding NL NL
  let E := prodBitEncoding N N
  let client : Program (ℕ × (ℕ × ℕ)) ℕ (prodBitEncoding N E) N :=
    add.comp (((projectSecond N N).comp (projectSecond N E)).fanout
      (multiplication.comp (((projectFirst N N).comp (projectSecond N E)).fanout
          (projectFirst N E))))
  let cap := physicalMonomialBudget I 2 1
  let entries := (reverseFramedList E).comp (zipFramedListsWithDefault N N 0)
  let folded := (cappedThreadFold N E client 0).comp ((cap.fanout (constant I N 0)).fanout entries)
  exact (projectSecond unaryNatBitEncoding N).comp folded

/-- The bits of a list of pairs of naturals. -/
def pairBits (L : List (ℕ × ℕ)) : ℕ := (L.map fun e => Nat.size e.1 + Nat.size e.2 + 1).sum

theorem foldl_hornerStep_lt : ∀ (L : List (ℕ × ℕ)), L.foldl hornerStep 0 < 2 ^ pairBits L := by
  intro L
  induction L using List.reverseRecOn with
  | nil => simp [pairBits]
  | append_singleton L e ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have := hornerStep_lt _ e _ ih
      simpa [pairBits, Nat.add_assoc] using this

theorem listSize_cons_nat (x : ℕ) (xs : List ℕ) :
    (listBitEncoding natBitEncoding).size (x :: xs) =
      2 * (natBitEncoding.size x + 1) + (listBitEncoding natBitEncoding).size xs := by
  rw [listBitEncoding_size, listBitEncoding_size, listEncodingTokenCount]
  ring

theorem pairBits_zip : ∀ (Bs ds : List ℕ),
    pairBits (Bs.zip ds) ≤ (listBitEncoding natBitEncoding).size Bs +
        (listBitEncoding natBitEncoding).size ds
  | [], ds => by simp [pairBits]
  | B :: Bs, [] => by simp [pairBits]
  | B :: Bs, d :: ds => by
      have ih := pairBits_zip Bs ds
      have hB := listSize_cons_nat B Bs
      have hd := listSize_cons_nat d ds
      have e : pairBits ((B :: Bs).zip (d :: ds)) = Nat.size B + Nat.size d + 1 + pairBits
          (Bs.zip ds) := by
        simp [pairBits, List.zip_cons_cons]
      rw [e, hB, hd]
      simp only [natBitEncoding_size_eq_natSize]
      omega

theorem pairBits_prefix {c L : List (ℕ × ℕ)} (h : c <+: L) : pairBits c ≤ pairBits L := by
  obtain ⟨t, rfl⟩ := h
  simp [pairBits]

set_option backward.isDefEq.respectTransparency false in
theorem mixedValueProgram_run (Bs ds : List ℕ) (h : ds.length = Bs.length) :
    mixedValueProgram.run (Bs, ds) = mixedValue Bs ds := by
  let E := prodBitEncoding N N
  let client : Program (ℕ × (ℕ × ℕ)) ℕ (prodBitEncoding N E) N :=
    add.comp (((projectSecond N N).comp (projectSecond N E)).fanout
      (multiplication.comp (((projectFirst N N).comp (projectSecond N E)).fanout
          (projectFirst N E))))
  have hc : ∀ acc Bd, client.run (acc, Bd) = hornerStep acc Bd := fun _ _ => rfl
  have hst : ∀ c : List (ℕ × ℕ), stateAfter client.run 0 c = c.foldl hornerStep 0 := by
    intro c; unfold stateAfter; congr 1
  have fit (consumed remaining : List (ℕ × ℕ)) (hs : (Bs.zip ds).reverse = consumed ++ remaining) :
      N.size (stateAfter client.run 0 consumed) ≤
        2 * ((prodBitEncoding NL NL).size (Bs, ds) + 1) ^ 1 := by
    rw [hst]
    have hlt := foldl_hornerStep_lt consumed
    have h1 : N.size (consumed.foldl hornerStep 0) ≤ pairBits consumed := by
      rw [natBitEncoding_size_eq_natSize]; exact Nat.size_le.mpr hlt
    have h2 : pairBits consumed ≤ pairBits (Bs.zip ds) := by
      have : pairBits consumed ≤ pairBits (Bs.zip ds).reverse := pairBits_prefix
          ⟨remaining, hs.symm⟩
      simpa [pairBits, List.map_reverse, List.sum_reverse] using this
    have h3 : pairBits (Bs.zip ds) ≤ NL.size Bs + NL.size ds := pairBits_zip Bs ds
    rw [prodBitEncoding_size, pow_one]
    dsimp only
    omega
  simp only [mixedValueProgram, Program.comp_run, Program.fanout_run, projectSecond_run,
    physicalMonomialBudget_run, constant_run, reverseFramedList_run, zipFramedListsWithDefault_run]
  rw [mapIdx_getD_eq_zip Bs ds h]
  refine (congrArg (fun p => p.2)
    (cappedThreadFold_run_of_prefixBound N E client _ _ _ _ fit)).trans ?_
  change foldWords client.run (0, (Bs.zip ds).reverse) = _
  rw [foldWords_eq_stateAfter, hst, foldl_hornerStep Bs ds h]

end SymPlGH.Paper.Witnesses
