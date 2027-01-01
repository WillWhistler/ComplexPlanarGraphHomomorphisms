module

public import SymPlGH.Problem.Paid.PaidWholeFringeReplay
public import SymPlGH.Problem.Native.NativeDetachedRootWord

/-!
# Preserve the decoder square when replaying a crossed fringe

The source cube is used on the same two physical carriers.
The bent replay consumes the genuine cap of the traversing old
word and keeps the original decoder once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open CategoryTheory MonoidalCategory PhysicalPassage ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The exact whole-word cap bends the same square onto the
ordered input consisting of the dual, the decoder and the word. -/
theorem replayFringe_natural {host : Bool → C} {U W Wd A : C} [ExactPairing W Wd]
    (old : Passages host U) (word : Passages host W) (dual : Passages host Wd)
    (root : Passages host A) {F : U ⟶ A} {move : A ⊗ W ⟶ W ⊗ A}
    (decoder : Natural old root F)
    (cube : Natural (pair root word) (pair word root) move)
    (cap : Natural (pair dual word) (unit host) (ε_ W Wd)) :
    Natural (pair dual (pair old word)) root (replayFringe (Wd := Wd) F move) := by
  have feed : Natural (pair old word) (pair word root) ((F ▷ W) ≫ move) := by
    exact natural_comp (by simpa only [tensorHom_id] using natural_tensor decoder (natural_id word)) cube
  have live : Natural (pair dual (pair old word)) (pair dual (pair word root))
      (Wd ◁ ((F ▷ W) ≫ move)) := by
    simpa only [id_tensorHom] using natural_tensor (natural_id dual) feed
  have close : Natural (pair (pair dual word) root) (pair (unit host) root) ((ε_ W Wd) ▷ A) := by
    simpa only [tensorHom_id] using natural_tensor cap (natural_id root)
  change Natural _ _ (Wd ◁ ((F ▷ W) ≫ move) ≫ (α_ Wd W A).inv ≫ (ε_ W Wd) ▷ A ≫ (λ_ A).hom)
  exact natural_comp live (natural_comp (natural_inverse _ (natural_associator dual word root))
    (natural_comp close (natural_leftUnitor root)))

end SymPlGH.NativeOwner

namespace SymPlGH.TwoSorted.MarkedOwnerCut.PaidRootDecoder

open SymPlGH NativeOwner PhysicalPassage CategoryTheory MonoidalCategory ExactPairing

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

variable {A H W Wd : MarkedOwnerCut.Category R embed} [ExactPairing W Wd]
  {root : Passages (fun _ => H) A} {out : PaidObject A}

set_option backward.isDefEq.respectTransparency.types false in
/-- A fringe replay keeps the prescribed chart and field
payment while restoring the opposite square on the bent word. -/
def replayOnStem (D : PaidRootDecoder root out) (Wcut : PaidObject W) (Dcut : PaidObject Wd)
    (word : Passages (fun _ => H) W) (dual : Passages (fun _ => H) Wd)
    {move : A ⊗ W ⟶ W ⊗ A} (movePay : (out.tensor Wcut).Pay (Wcut.tensor out) move)
    (cube : Natural (PhysicalPassage.pair root word) (PhysicalPassage.pair word root) move)
    (capPay : (Dcut.tensor Wcut).Pay PaidObject.empty (ε_ W Wd))
    (cap : Natural (PhysicalPassage.pair dual word) (PhysicalPassage.unit (fun _ => H)) (ε_ W Wd)) :
    PaidRootDecoder root out := by
  refine ⟨Wd ⊗ (D.word ⊗ W),Dcut.tensor (D.wordCut.tensor Wcut),
    PhysicalPassage.pair dual (PhysicalPassage.pair D.opposite word),
    replayFringe (Wd := Wd) D.decoder move,?_,?_⟩
  · exact D.wordCut.replayFringeCap Wcut Dcut out (F := D.decoder) (passage := move)
      D.paid movePay capPay
  · exact @replayFringe_natural (MarkedOwnerCut.Category R embed) _ _ (fun _ => H) D.word W Wd A _
      D.opposite word dual root D.decoder move D.square cube cap

end SymPlGH.TwoSorted.MarkedOwnerCut.PaidRootDecoder
