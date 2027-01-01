module

public import SymPlGH.Paper.Section31SeveralArgumentsIdentity
public import SymPlGH.Hardness.Ordinary.BlockRestriction
public import SymPlGH.Hardness.Ordinary.PaletteSub

/-!
# Lemma 31.6 (component test: restriction), as printed

An insertable list of binaries on the colours (a list with access to the host for all its
plane graphs), each member vanishing between different parts of a partition of the colours:
for every part, the plane graphs over the list summed over the colourings by the colours of
the part are evaluated with the oracle. No member of the list is asked to be the identity, and
the part is any part.

* `paletteAccess_block_full`: **Lemma 31.6**.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ComponentRestriction

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Hardness.Ordinary SymPlGH.Paper.SeveralArguments SymPlGH.MixedRootedClass
open SymPlGH.Hardness.Sorted.ShoreRewrite
open scoped Classical

/-- **Lemma 31.6 (component test: restriction)**, as printed. Let `M` be a list of binaries on
the colours `C` forming an insertable list (the plane graphs over `M` are evaluated with an
oracle for the host), each vanishing between different parts of the partition of the colours
into the fibres of `block`. Then for each part `β` the plane graphs over `M`, summed over the
colourings by the colours of `β` (the list `M` read on the colours of `β`), are evaluated with
an oracle for the host. -/
theorem paletteAccess_block_full {h b : ℕ} {C ι : Type} [Fintype C] (host : Presentation h)
    (F : ExactFieldPresentation) (M : Fin b → Matrix C C F.K)
    (insertable : BinaryPaletteAccessOn (AllPlane b) host F M)
    (block : C → ι) (vanish : ∀ l x y, block x ≠ block y → M l x y = 0) (β : ι) :
    BinaryPaletteAccessOn (AllPlane b) host F (supportComponentTables M block β) := by
  -- the identity appended (Lemma 18.1)
  have a1 := binaryPaletteAccessOn_extTables host F M insertable
  have a2 : BinaryPaletteAccessU host F (extTables M) (fun _ => 0) :=
    binaryPaletteAccessOn_mono _ _ (fun g hg => hg.1) host F _ a1
  have vanish' : ∀ l x y, block x ≠ block y → extTables M l x y = 0 := by
    intro l x y hxy
    unfold extTables
    split_ifs
    · exact vanish _ x y hxy
    · exact Matrix.one_apply_ne fun h => hxy (congrArg block h)
  -- the restriction to the part, with the identity as the bridge
  have a3 := binaryPaletteAccessU_block host F (extTables M) (fun _ => 0) a2 block vanish'
    (Fin.last b) (fun x y => by simp [extTables, Matrix.one_apply]) rfl β
  have a4 : BinaryPaletteAccessOn (AllPlane (b + 1)) host F
      (supportComponentTables (extTables M) block β) := by
    refine binaryPaletteAccessOn_mono _ _ (fun g hg => ⟨hg, fun v => ?_⟩) host F _ a3
    simp [undirectedTally, PlanarHom.Complexity.MixedCode.encodedEdgeCharge]
  -- the list without the identity is a sub-list
  have a5 := binaryPaletteAccessOn_sub (AllPlane b) (AllPlane (b + 1)) (fun _ hg => hg) host F
    (supportComponentTables (extTables M) block β) Fin.castSucc
    (fun g hg => relabelBinary_planar _ hg (PlanarHom.FiniteLabelLookupMachines.lookup_finTable_lt _)) a4
  have e : (supportComponentTables (extTables M) block β ∘ Fin.castSucc) =
      supportComponentTables M block β := by
    funext l x y
    simp [supportComponentTables, extTables]
  rw [e] at a5
  exact a5

/-- **Lemma 31.6 (component test: restriction).** The printed statement: `SymPlGH.Paper.ComponentRestriction.paletteAccess_block_full`. -/
alias _root_.SymPlGH.Hardness.Ordinary.paletteAccess_block := SymPlGH.Paper.ComponentRestriction.paletteAccess_block_full

end SymPlGH.Paper.ComponentRestriction
