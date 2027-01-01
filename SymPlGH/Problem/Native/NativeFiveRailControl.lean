module

public import SymPlGH.Core.FiveRailControlPlacement
public import SymPlGH.Problem.Native.NativeFiveRailSwitch
public import SymPlGH.Problem.NeutralCodeMapBankAssociator

/-!
# Actual controlled projections on the original five strands

The left COPY, the passage, and the right COPY product are
serially composed on their supported neutral cuts. The first
and last spectator strands are represented by their own
native identities. All three logical operations use one
native palette and its exact adjoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
  [DecidableEq A] [DecidableEq B] [DecidableEq X]
  {p : Fin a → Bool} {q : Fin b → Bool} {x : Fin n → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
  {H : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}

local notation "read" => D.presentation.field.complexEmbedding
local notation "Id[" T "]" => (1 : Matrix T T ℂ)
local notation "Pair" => Fin.append q p
local notation "Tail" => Fin.append x Pair
local notation "JP" => orderedProductChart K J
local notation "JT" => orderedProductChart H JP
local notation "Qtail" => Fin.append q Tail
local notation "JQ" => orderedProductChart K JT
local notation "Cut₁" => Fin.append q Qtail
local notation "J₁" => orderedProductChart K JQ
local notation "Cut₂" => Fin.append q (Fin.append x (Fin.append q Pair))
local notation "J₂" => orderedProductChart K (orderedProductChart H (orderedProductChart K JP))

/-- Actual COPY and a single actual passage give the controlled
projection on the exact ordered contour of the five-rail braid. -/
theorem native_five_rail_control
    (ji : Jᴴ*J=1) (ki : Kᴴ*K=1) (hi : Hᴴ*H=1)
    (S : Matrix (X×B) (B×X) ℂ)
    (actual : S ∈ D.neutralCodeMapBank (Fin.append q x) (Fin.append x q)
      (orderedProductChart K H) (orderedProductChart H K))
    (copy : coordinateCopy (C := B) ∈ D.neutralCodeMapBank q (Fin.append q q) K (orderedProductChart K K))
    (wireP : Id[A] ∈ D.neutralCodeMapBank p p J J)
    (wireQ : Id[B] ∈ D.neutralCodeMapBank q q K K)
    (wireX : Id[X] ∈ D.neutralCodeMapBank x x H H)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ i j, read (D.presentation.block i j ^ (mirror.period-1)) = star (read (D.presentation.block i j)))
    (left : ∀ i a, read (D.presentation.leftFields.get (mirror.leftLabel i) a) =
      star (read (D.presentation.leftFields.get i a)))
    (right : ∀ i b, read (D.presentation.rightFields.get (mirror.rightLabel i) b) =
      star (read (D.presentation.rightFields.get i b))) :
    fiveRailControl (P := A) S ∈ D.neutralCodeMapBank (fiveRailWord p q x) (fiveRailWord p q x)
      (fiveRailChart J K H) (fiveRailChart J K H) := by
  have pair_wire : Id[B×A] ∈ D.neutralCodeMapBank Pair Pair JP JP := by
    simpa only [Matrix.one_kronecker_one] using D.neutralCodeMapBank_parallel wireQ wireP
  have tailWire : Id[X×(B×A)] ∈ D.neutralCodeMapBank Tail Tail JT JT := by
    simpa only [Matrix.one_kronecker_one] using D.neutralCodeMapBank_parallel wireX pair_wire
  have copies : controlDuplicate (P := A) (Q := B) (X := X) ∈
      D.neutralCodeMapBank Qtail Cut₁ JQ J₁ :=
    D.neutralCodeMapBank_assocOutputRight (D.neutralCodeMapBank_parallel copy tailWire)
  have pass : controlPass (P := A) S ∈ D.neutralCodeMapBank Cut₁ Cut₂ J₁ J₂ := by
    have crossed := D.neutralCodeMapBank_parallel actual pair_wire
    have source := D.neutralCodeMapBank_assocInputRight crossed
    have target := D.neutralCodeMapBank_assocOutputRight source
    have withWire := D.neutralCodeMapBank_parallel wireQ target
    simpa only [controlPass,Matrix.submatrix_submatrix,Function.id_comp,Function.comp_id] using withWire
  have multiply := D.neutralCodeMapBank_adjoint mirror edges left right copy
  have fold : controlFold (P := A) (Q := B) (X := X) ∈
      D.neutralCodeMapBank Cut₂ Qtail J₂ JQ :=
    D.neutralCodeMapBank_parallel wireQ
      (D.neutralCodeMapBank_parallel wireX
        (D.neutralCodeMapBank_assocInputRight (D.neutralCodeMapBank_parallel multiply wireP)))
  have iP : JPᴴ*JP=1 := orderedProductChart_isometry K J ki ji
  have iT : JTᴴ*JT=1 := orderedProductChart_isometry H JP hi iP
  have iQ : JQᴴ*JQ=1 := orderedProductChart_isometry K JT ki iT
  have i₁ : J₁ᴴ*J₁=1 := orderedProductChart_isometry K JQ ki iQ
  have i₂ : J₂ᴴ*J₂=1 := orderedProductChart_isometry K _
    ki (orderedProductChart_isometry H _ hi (orderedProductChart_isometry K JP ki iP))
  have cabled := D.neutralCodeMapBank_series (by convert i₁) copies pass
  have controlled := D.neutralCodeMapBank_series (by convert i₂) cabled fold
  rw [fiveRailControl_eq_copy_pass_fold]
  exact D.neutralCodeMapBank_assocBothLeft (D.neutralCodeMapBank_parallel wireP controlled)

end SymPlGH.TwoSorted.FramedProductData
