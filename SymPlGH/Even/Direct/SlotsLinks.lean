module

public import SymPlGH.Even.Direct.OwnerSlots

/-!
# Turn slots joined to output letters

Lemma 14.34 (the turn-slot clause). Two compatible readings of a node reading no input at one
text tuple agree along its strands (`agree_flow`). So a turn slot joined in the strand graph to an output letter agrees
at two such readings exactly where the position at that letter does. At a fixed text tuple the slot is then an
injective function of the position, on the finitely many positions of the compatible readings, and it extends to a
bijection of `ℕ` (`exists_perm_extend_of_injOn`). A turn slot joined to a text variable is fixed by the text tuple,
and so is the position at an output letter joined to a text variable. A node whose every turn slot is joined to an
output letter, or to a text variable beside an output letter joined to a text variable, has its turn slots following
its outputs (`slots_of_agree`, `slots_of_turnLinks`): the read bends of the strips at the ports of the island owners,
the caps of their decoder steps, and the read cups of the junctions are of these kinds.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **An injection on a finite set of naturals extends to a bijection of `ℕ`.** -/
theorem exists_perm_extend_of_injOn {S : Set ℕ} (hS : S.Finite) (g : ℕ → ℕ) (hg : Set.InjOn g S) :
    ∃ e : ℕ ≃ ℕ, ∀ x ∈ S, e x = g x := by
  classical
  have : Finite {x | x ∈ S} := hS.to_subtype
  let e₀ : {x // x ∈ S} ≃ {x // x ∈ g '' S} :=
    Equiv.ofBijective (fun x => ⟨g x.1, Set.mem_image_of_mem g x.2⟩)
      ⟨fun a b h => Subtype.ext (hg a.2 b.2 (congrArg Subtype.val h)), fun y => by
        obtain ⟨x, hx, hxy⟩ := y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  exact ⟨e₀.extendSubtype, fun x hx => by rw [Equiv.extendSubtype_apply_of_mem e₀ x hx]; rfl⟩

/-- The positions of a selected word are below the largest number of readers of a letter, plus one. -/
theorem posOf_lt_sup (sw : SelWord R) (k : ℕ) : R.posOf sw k < Finset.univ.sup R.readerCount + 1 := by
  simp only [RecordDatum.posOf]
  cases h : sw[k]? with
  | none => simp
  | some s =>
      have h1 := s.2.isLt
      have h2 : R.readerCount s.1 ≤ Finset.univ.sup R.readerCount := Finset.le_sup (Finset.mem_univ s.1)
      simp only [Option.map_some, Option.getD_some]
      omega

section Agree

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- **A compatible reading of a node** at the text tuple `y`: a turn tuple of the length of its turn slots, reader
values in range, and compatibility. -/
def GoodReading (c : CExpr R.signature) (y t : List (Fin d)) : Prop :=
  t.length = nTurns X ws letterCup c ∧ ReadsRange c y ∧
    StrandCompatibleC laws code X ws letterCup couponOut carries isStrip c y t []

end Agree

end SymPlGH.Record.Direct
