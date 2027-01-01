module

public import SymPlGH.Algorithm.Pfaffian.PrincipalMinorGrassmannPlucker

/-!
# Uniqueness from a matchgate pivot and its two-bit neighbours

The matchgate identities use the physical increasing order of the
differing ports. A nonzero coefficient fixes the table once the
coefficients at its two-bit toggles are fixed. The induction uses the
size of the symmetric difference and applies to either parity.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Algorithm.Pfaffian
open scoped symmDiff

variable {V K : Type} [LinearOrder V] [Field K]

/-- The ordered Matchgate Identities on subsets of physical ports.
Each sign counts the earlier differences in the two input port sets. -/
def CaiFuMatchgateIdentities (table : Finset V → K) : Prop :=
  ∀ first second : Finset V,
    (∑ port ∈ first ∆ second,
      (-1 : K) ^ ((first ∆ second).filter (· < port)).card *
        table (first ∆ {port}) * table (second ∆ {port})) = 0

/-- The principal Pfaffian minors of a skew-symmetric matrix satisfy the matchgate identities. -/
theorem caiFuMatchgateIdentities_pfaffianSet [CharZero K]
    (matrix : V → V → K) (skew : ∀ i j, matrix j i = -matrix i j) :
    CaiFuMatchgateIdentities (pfaffianSet matrix) :=
  pfaffianSet_grassmannPlucker_all matrix skew

private theorem symmetricDifference_translateBoth (first second mask : Finset V) :
    (first ∆ mask) ∆ (second ∆ mask) = first ∆ second := by
  ext point
  simp only [Finset.mem_symmDiff]
  tauto

private theorem symmetricDifference_flipTwice (support pivot : Finset V) (first second : V)
    (hfirst : first ∈ support ∆ pivot) (hsecond : second ∈ support ∆ pivot)
    (distinct : second ≠ first) :
    (((support ∆ {first}) ∆ {second}) ∆ pivot).card < (support ∆ pivot).card := by
  have heq : ((support ∆ {first}) ∆ {second}) ∆ pivot =
      ((support ∆ pivot) ∆ {first}) ∆ {second} := by
    ext point
    simp only [Finset.mem_symmDiff, Finset.mem_singleton]
    tauto
  rw [heq, symmDiff_singleton_eq_erase _ _ hfirst,
    symmDiff_singleton_eq_erase _ _ (Finset.mem_erase.mpr ⟨distinct, hsecond⟩)]
  exact (Finset.card_erase_lt_of_mem (Finset.mem_erase.mpr ⟨distinct, hsecond⟩)).trans
    (Finset.card_erase_lt_of_mem hfirst)

/-- A nonzero pivot and all its two-port toggles determine the entire
ordered signature. The singleton-distance case follows from a
one-term identity, so a separate parity hypothesis is unnecessary. -/
theorem caiFuMatchgateIdentities_eq_of_pivot
    (first second : Finset V → K)
    (hfirst : CaiFuMatchgateIdentities first) (hsecond : CaiFuMatchgateIdentities second)
    (pivot : Finset V) (nonzero : first pivot ≠ 0)
    (atPivot : first pivot = second pivot)
    (atPairs : ∀ i j : V, i ≠ j →
      first ((pivot ∆ {i}) ∆ {j}) = second ((pivot ∆ {i}) ∆ {j})) :
    first = second := by
  funext support
  generalize hdist : (support ∆ pivot).card = distance
  induction distance using Nat.strong_induction_on generalizing support with
  | ind distance ih =>
      by_cases same : support = pivot
      · simpa only [same] using atPivot
      let different := support ∆ pivot
      obtain ⟨port, hport⟩ : different.Nonempty := Finset.symmDiff_nonempty.mpr same
      let term (table : Finset V → K) (q : V) : K :=
        (-1 : K) ^ (different.filter (· < q)).card *
          table ((support ∆ {port}) ∆ {q}) * table ((pivot ∆ {port}) ∆ {q})
      have hsum (table : Finset V → K) (identity : CaiFuMatchgateIdentities table) :
          (∑ q ∈ different, term table q) = 0 := by
        have h := identity (support ∆ {port}) (pivot ∆ {port})
        rw [symmetricDifference_translateBoth] at h
        exact h
      have htail : (∑ q ∈ different.erase port, term first q) =
          ∑ q ∈ different.erase port, term second q := by
        apply Finset.sum_congr rfl
        intro q hq
        obtain ⟨distinct, hdiffer⟩ := Finset.mem_erase.mp hq
        have hsmaller := symmetricDifference_flipTwice support pivot port q hport hdiffer distinct
        rw [hdist] at hsmaller
        unfold term
        rw [ih _ hsmaller _ rfl, atPairs port q distinct.symm]
      have hterm : term first port = term second port := by
        have h := (hsum first hfirst).trans (hsum second hsecond).symm
        rw [← Finset.sum_erase_add _ _ hport, ← Finset.sum_erase_add _ _ hport, htail] at h
        exact add_left_cancel h
      have hflip (s : Finset V) : (s ∆ {port}) ∆ {port} = s := by
        rw [symmDiff_assoc, symmDiff_self]
        simp
      have hvalue : (-1 : K) ^ (different.filter (· < port)).card *
          first support * first pivot =
          (-1 : K) ^ (different.filter (· < port)).card *
            second support * first pivot := by
        simpa only [term, hflip, ← atPivot] using hterm
      exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (mul_right_cancel₀ nonzero hvalue)

/-- The matchgate identities are preserved by scalar multiples. -/
theorem CaiFuMatchgateIdentities.scale {table : Finset V → K}
    (identity : CaiFuMatchgateIdentities table) (scalar : K) :
    CaiFuMatchgateIdentities (fun support => scalar * table support) := by
  intro first second
  calc
    _ = scalar ^ 2 * (∑ port ∈ first ∆ second,
        (-1 : K) ^ ((first ∆ second).filter (· < port)).card *
          table (first ∆ {port}) * table (second ∆ {port})) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro port _
      ring
    _ = 0 := by rw [identity first second, mul_zero]

/-- The matchgate identities are preserved by translating supports by a fixed mask. -/
theorem CaiFuMatchgateIdentities.translate {table : Finset V → K}
    (identity : CaiFuMatchgateIdentities table) (mask : Finset V) :
    CaiFuMatchgateIdentities (fun support => table (support ∆ mask)) := by
  intro first second
  have h := identity (first ∆ mask) (second ∆ mask)
  rw [symmetricDifference_translateBoth] at h
  have commute (s : Finset V) (port : V) :
      (s ∆ mask) ∆ {port} = (s ∆ {port}) ∆ mask := by
    rw [symmDiff_assoc, symmDiff_comm mask {port}, ← symmDiff_assoc]
  simpa only [commute] using h

/-- Restrict a matchgate table to an increasing list of ports, fixing
the same extra occupied ports in every coefficient. -/
theorem CaiFuMatchgateIdentities.restrict {W : Type} [LinearOrder W]
    {table : Finset W → K} (identity : CaiFuMatchgateIdentities table)
    (port : V ↪o W) (fixed : Finset W) (disjoint : ∀ i, port i ∉ fixed) :
    CaiFuMatchgateIdentities (fun support => table (support.map port.toEmbedding ∪ fixed)) := by
  let lift (support : Finset V) := support.map port.toEmbedding ∪ fixed
  have mapped (s : Finset V) (i : V) : port i ∈ s.map port.toEmbedding ↔ i ∈ s :=
    Finset.mem_map' port.toEmbedding
  have difference (a b : Finset V) : lift a ∆ lift b = (a ∆ b).map port.toEmbedding := by
    ext x
    by_cases h : ∃ i, port i = x
    · obtain ⟨i, rfl⟩ := h
      simp only [lift, Finset.mem_symmDiff, Finset.mem_union, mapped,
        disjoint, or_false]
    · have absent (s : Finset V) : x ∉ s.map port.toEmbedding := fun mem => by
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp mem
        exact h ⟨i, hi⟩
      simp [lift, Finset.mem_symmDiff, absent]
  have toggle (s : Finset V) (i : V) : lift (s ∆ {i}) = lift s ∆ {port i} := by
    ext x
    by_cases h : ∃ j, port j = x
    · obtain ⟨j, rfl⟩ := h
      simp only [lift, Finset.mem_union, Finset.mem_symmDiff, mapped,
        Finset.mem_singleton, disjoint, or_false, port.injective.eq_iff]
    · have absent (s : Finset V) : x ∉ s.map port.toEmbedding := fun mem => by
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp mem
        exact h ⟨j, hj⟩
      have ne : x ≠ port i := fun eq => h ⟨i, eq.symm⟩
      simp [lift, Finset.mem_symmDiff, absent, ne]
  have rank (s : Finset V) (i : V) :
      ((s.map port.toEmbedding).filter (· < port i)).card = (s.filter (· < i)).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext j
    simp [port.lt_iff_lt]
  intro a b
  have h := identity (lift a) (lift b)
  first | rw [difference, Finset.sum_map] at h | (rw [difference] at h; dsimp only at h; rw [Finset.sum_map] at h)
  have samePort (i : V) : port.toEmbedding i = port i := rfl
  simpa only [samePort, rank, ← toggle] using h

end SymPlGH.Bridge
