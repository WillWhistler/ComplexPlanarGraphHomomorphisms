module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineSupportTripleXor
public import SymPlGH.Problem.Binary.BinaryAffineXorShift

/-!
# Affine coset supports of the two Boolean fibres

Disjoint affine fibres with an affine union form an affine support
after the leading bit is restored. Equal affine fibres also form
an affine support. Both results use three-word XOR closure and do
not require the vacuum to be supported.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.GHStatement (IsBinaryAffineSupport binaryXor)

private def leadingFibre {K : Type} {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K) (bit : Fin 2) : SymPlGH.Statement.Signature K 2 :=
  ⟨n, fun word => table (Fin.cons bit word)⟩

private theorem leadingFibre_full_read {K : Type} {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K) (word : Fin (n + 1) → Fin 2) :
    (leadingFibre table (word 0)).table (Fin.tail word) = table word := by
  change table (Fin.cons (word 0) (Fin.tail word)) = table word
  rw [Fin.cons_self_tail]

/-- A nonzero table whose two fibres along the first bit have affine supports, are never both
    nonzero at the same word, and add up to a table of affine support, has affine support. -/
theorem caiFuCosetSupport_of_disjointAffineFibres
    {K : Type} [Field K] {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K) (present : ∃ word, table word ≠ 0)
    (affine : ∀ bit : Fin 2,
      IsBinaryAffineSupport (⟨n, fun word => table (Fin.cons bit word)⟩ : SymPlGH.Statement.Signature K 2))
    (disjoint : ∀ word, table (Fin.cons 0 word) = 0 ∨ table (Fin.cons 1 word) = 0)
    (unionAffine : IsBinaryAffineSupport
      (⟨n, fun word => table (Fin.cons 0 word) + table (Fin.cons 1 word)⟩ : SymPlGH.Statement.Signature K 2)) :
    IsBinaryAffineSupport (⟨n + 1, table⟩ : SymPlGH.Statement.Signature K 2) := by
  let fibre := leadingFibre table
  let union : SymPlGH.Statement.Signature K 2 :=
    ⟨n, fun word => (fibre 0).table word + (fibre 1).table word⟩
  have binary : ∀ bit : Fin 2, bit = 0 ∨ bit = 1 := by decide
  have unionRead (word : Fin n → Fin 2) :
      union.table word ≠ 0 ↔ ∃ bit, (fibre bit).table word ≠ 0 := by
    have selection : (∃ bit, (fibre bit).table word ≠ 0) ↔
        (fibre 0).table word ≠ 0 ∨ (fibre 1).table word ≠ 0 := by
      constructor
      · rintro ⟨bit, live⟩
        rcases binary bit with rfl | rfl
        · exact Or.inl live
        · exact Or.inr live
      · rintro (live | live)
        · exact ⟨0, live⟩
        · exact ⟨1, live⟩
    rw [selection]
    change (fibre 0).table word + (fibre 1).table word ≠ 0 ↔ _
    rcases disjoint word with low | high
    · change (fibre 0).table word = 0 at low
      simp [low]
    · change (fibre 1).table word = 0 at high
      simp [high]
  have notBoth (word : Fin n → Fin 2) (a b : Fin 2) (different : a ≠ b)
      (liveA : (fibre a).table word ≠ 0) (liveB : (fibre b).table word ≠ 0) : False := by
    rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl
    · exact different rfl
    · exact liveB ((disjoint word).resolve_left liveA)
    · exact liveA ((disjoint word).resolve_left liveB)
    · exact different rfl
  have keep (a b : Fin 2) (x y z : Fin n → Fin 2)
      (hx : (fibre a).table x ≠ 0) (hy : (fibre a).table y ≠ 0) (hz : (fibre b).table z ≠ 0) :
      (fibre b).table (binaryXor (binaryXor x y) z) ≠ 0 := by
    let tail := binaryXor (binaryXor x y) z
    have liveUnion := unionAffine.triple_xor union x y z
      ((unionRead x).mpr ⟨a, hx⟩) ((unionRead y).mpr ⟨a, hy⟩) ((unionRead z).mpr ⟨b, hz⟩)
    obtain ⟨bit, live⟩ := (unionRead tail).mp liveUnion
    by_cases correct : bit = b
    · exact correct ▸ live
    have other : a = bit ∨ a = b := by
      rcases binary a with rfl | rfl <;> rcases binary bit with rfl | rfl <;>
        rcases binary b with rfl | rfl <;> simp_all
    rcases other with same | same
    · have atA : (fibre a).table tail ≠ 0 := same.symm ▸ live
      have recovered := (affine a).triple_xor (fibre a) x y tail hx hy atA
      have recoverWord : binaryXor (binaryXor x y) tail = z := by
        dsimp only [tail]
        rw [← SymPlGH.GHStatement.binaryXor_assoc, SymPlGH.GHStatement.binaryXor_self_zero,
          SymPlGH.GHStatement.binaryXor_zero_left]
      have liveAtA : (fibre a).table z ≠ 0 := by
        change table (Fin.cons a (binaryXor (binaryXor x y) tail)) ≠ 0 at recovered
        change table (Fin.cons a z) ≠ 0
        rwa [recoverWord] at recovered
      exact False.elim (notBoth z a b (same ▸ correct) liveAtA hz)
    · exact same ▸ (affine a).triple_xor (fibre a) x y z hx hy (same.symm ▸ hz)
  apply IsBinaryAffineSupport.of_tripleXor
    (⟨n + 1, table⟩ : SymPlGH.Statement.Signature K 2) present
  have pair (x y z : Fin (n + 1) → Fin 2) (same : x 0 = y 0)
      (hx : table x ≠ 0) (hy : table y ≠ 0) (hz : table z ≠ 0) :
      table (binaryXor (binaryXor x y) z) ≠ 0 := by
    let word := binaryXor (binaryXor x y) z
    have head : word 0 = z 0 := by
      change x 0 + y 0 + z 0 = z 0
      rw [same, (by decide : ∀ bit : Fin 2, bit + bit = 0), zero_add]
    have first : (fibre (x 0)).table (Fin.tail x) ≠ 0 := (leadingFibre_full_read _ x).symm ▸ hx
    have second : (fibre (x 0)).table (Fin.tail y) ≠ 0 := by
      rw [same, leadingFibre_full_read]
      exact hy
    have third : (fibre (z 0)).table (Fin.tail z) ≠ 0 := (leadingFibre_full_read _ z).symm ▸ hz
    change table word ≠ 0
    rw [← leadingFibre_full_read table word, head]
    exact keep (x 0) (z 0) (Fin.tail x) (Fin.tail y) (Fin.tail z) first second third
  intro x y z hx hy hz
  change table (binaryXor (binaryXor x y) z) ≠ 0
  by_cases xy : x 0 = y 0
  · exact pair x y z xy hx hy hz
  by_cases xz : x 0 = z 0
  · have reorder : binaryXor (binaryXor x y) z = binaryXor (binaryXor x z) y := by
      funext i
      simp only [binaryXor]
      ac_rfl
    rw [reorder]
    exact pair x z y xz hx hz hy
  · have yz : y 0 = z 0 :=
      (by decide : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b = c) _ _ _ xy xz
    have reorder : binaryXor (binaryXor x y) z = binaryXor (binaryXor y z) x := by
      funext i
      simp only [binaryXor]
      ac_rfl
    rw [reorder]
    exact pair y z x yz hy hz hx

/-- A nonzero table with a common affine fibre support has coset support. -/
theorem caiFuCosetSupport_of_equalAffineFibres
    {K : Type} [Field K] {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K) (present : ∃ word, table word ≠ 0)
    (affine : IsBinaryAffineSupport
      (⟨n, fun word => table (Fin.cons 0 word)⟩ : SymPlGH.Statement.Signature K 2))
    (same : ∀ word, table (Fin.cons 0 word) ≠ 0 ↔ table (Fin.cons 1 word) ≠ 0) :
    IsBinaryAffineSupport (⟨n + 1, table⟩ : SymPlGH.Statement.Signature K 2) := by
  let fibre := leadingFibre table 0
  have read (word : Fin (n + 1) → Fin 2) : table word ≠ 0 ↔ fibre.table (Fin.tail word) ≠ 0 := by
    rw [← leadingFibre_full_read table word]
    rcases show word 0 = 0 ∨ word 0 = 1 by omega with zero | one
    · rw [zero]
    · rw [one]
      exact (same _).symm
  apply IsBinaryAffineSupport.of_tripleXor
    (⟨n + 1, table⟩ : SymPlGH.Statement.Signature K 2) present
  intro x y z hx hy hz
  apply (read _).mpr
  exact affine.triple_xor fibre (Fin.tail x) (Fin.tail y) (Fin.tail z)
    ((read x).mp hx) ((read y).mp hy) ((read z).mp hz)

end SymPlGH.Bridge
