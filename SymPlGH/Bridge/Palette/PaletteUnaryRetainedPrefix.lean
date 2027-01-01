module

public import SymPlGH.Bridge.Palette.PaletteUnaryHeadTwo

/-!
# Planar unary collars retaining an arbitrary prefix

Closing a suffix of actual opposite-colour unary probes preserves
every initial boundary port in its original order. This generalizes
the two-port suffix theorem to a survivor lying anywhere in a cyclic
boundary word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- An initial port in a boundary with `count` further ports. -/
def retainedPrefixPort (keep count : ℕ)
    (j : Fin keep) : Fin (keep + count) :=
  ⟨j.val, by omega⟩

/-- A suffix port after the retained prefix. -/
def retainedSuffixPort (keep count : ℕ)
    (j : Fin count) : Fin (keep + count) :=
  ⟨keep + j.val, by omega⟩

/-- Close the suffix in reverse physical order, leaving `keep`
initial boundary ports. -/
def contractAfterPrefix (keep : ℕ) : (count : ℕ) →
    ((Fin (keep + count) → Domain d) → F) →
    (Fin count → Domain d → F) →
    ((Fin keep → Domain d) → F)
  | 0, tensor, _ => tensor
  | count + 1, tensor, probes =>
      contractAfterPrefix keep count
        (fun assignment => ∑ x : Domain d,
          tensor (Fin.snoc assignment x) *
            probes (Fin.last count) x)
        (fun j => probes j.castSucc)

/-- Every stage is an actual outer-plane palette gadget, and the
remaining word is exactly the initial `keep` port colours. -/
theorem actualBoundaryValues_contractAfterPrefix
    (palette : Palette F d) (keep : ℕ) :
    ∀ (count : ℕ)
      (word : Fin (keep + count) → Bool)
      (tensor : (Fin (keep + count) → Domain d) → F)
      (probes : Fin count → Domain d → F),
      tensor ∈ actualBoundaryValues palette
        (keep + count) word →
      (∀ j : Fin count,
        unaryBoundaryValue (probes j) ∈
          actualBoundaryValues palette 1
            ![!word (retainedSuffixPort keep count j)]) →
      contractAfterPrefix keep count tensor probes ∈
        actualBoundaryValues palette keep
          (fun j => word
            (retainedPrefixPort keep count j)) := by
  intro count
  induction count with
  | zero =>
      intro word tensor probes htensor _
      have hword :
          (fun j : Fin keep =>
            word (retainedPrefixPort keep 0 j)) =
              word := by
        funext j
        congr 1
      simpa only [Nat.add_zero, contractAfterPrefix,
        hword] using htensor
  | succ count ih =>
      intro word tensor probes htensor hprobes
      let frontWord : Fin (keep + count) → Bool :=
        fun j => word j.castSucc
      let side := word (Fin.last (keep + count))
      have hword : Fin.snoc frontWord side = word := by
        funext j
        cases j using Fin.lastCases <;> simp [frontWord, side]
      have htensor' : tensor ∈
          actualBoundaryValues palette
            (keep + count + 1)
            (Fin.snoc frontWord side) := by
        simpa only [Nat.add_succ, hword] using htensor
      have hlast : unaryBoundaryValue
          (probes (Fin.last count)) ∈
          actualBoundaryValues palette 1 ![!side] := by
        have hindex :
            retainedSuffixPort keep (count + 1)
              (Fin.last count) =
                Fin.last (keep + count) := by
          apply Fin.ext
          dsimp [retainedSuffixPort]
        simpa only [side, hindex] using
          hprobes (Fin.last count)
      have hclosed :
          (fun assignment => ∑ x : Domain d,
            tensor (Fin.snoc assignment x) *
              probes (Fin.last count) x) ∈
          actualBoundaryValues palette
            (keep + count) frontWord :=
        actualBoundaryValues_unaryCollarLast palette
          frontWord side tensor
          (unaryBoundaryValue (probes (Fin.last count)))
          htensor' hlast
      have hremaining (j : Fin count) :
          unaryBoundaryValue (probes j.castSucc) ∈
            actualBoundaryValues palette 1
              ![!frontWord
                (retainedSuffixPort keep count j)] := by
        have hindex :
            (retainedSuffixPort keep count j).castSucc =
              retainedSuffixPort keep (count + 1)
                j.castSucc := Fin.ext rfl
        simpa only [frontWord, hindex] using
          hprobes j.castSucc
      have h := ih frontWord _
        (fun j => probes j.castSucc) hclosed hremaining
      have hprefix (j : Fin keep) :
          (retainedPrefixPort keep count j).castSucc =
            retainedPrefixPort keep (count + 1) j :=
        Fin.ext rfl
      exact h

end SymPlGH.Bridge
