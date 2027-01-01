module

public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Problem.Native.NativeFiveRailControl

/-!
# The controlled five-rail placements with marked host sites

The host may be a doubled charged carrier. Its two intervals
keep their respective currents when the outer probes are
copied, transported and closed. The exterior exchange and
its adjoint use the same original probe charts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

/-- The same port order as the five-rail word, with currents
recorded separately at each physical site. -/
def fiveRailCurrents {a b n : ℕ} {G : Type*} (p : Fin a → G) (q : Fin b → G) (x : Fin n → G) :
    Fin ((a+b)+(n+(b+a))) → G :=
  Fin.append (Fin.append p q) (Fin.append x (Fin.append q p))

namespace ResiduePalette

variable {l r a b n : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
  [DecidableEq A] [DecidableEq B] [DecidableEq X]
  {p : Fin a → Bool} {q : Fin b → Bool} {x : Fin n → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
  {H : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}

local notation "read" => P.field.complexEmbedding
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

variable {pCur : Fin a → R.PortCurrent} {qCur : Fin b → R.PortCurrent}
  {xCur : Fin n → R.PortCurrent}

local notation "PairCur" => Fin.append qCur pCur
local notation "TailCur" => Fin.append xCur PairCur
local notation "QtailCur" => Fin.append qCur TailCur
local notation "Cur₁" => Fin.append qCur QtailCur
local notation "Cur₂" => Fin.append qCur (Fin.append xCur (Fin.append qCur PairCur))

/-- Copy the original control, apply its marked host passage,
and fold the same control. The spectators remain at their
original currents, including both sites of a doubled host. -/
theorem currentFiveRailControl
    (ji : Jᴴ*J=1) (ki : Kᴴ*K=1) (hi : Hᴴ*H=1)
    (S : Matrix (X×B) (B×X) ℂ)
    (actual : S ∈ R.currentCodeMapBank (Fin.append q x) (Fin.append x q)
      (Fin.append qCur xCur) (Fin.append xCur qCur) (orderedProductChart K H) (orderedProductChart H K))
    (copy : coordinateCopy (C := B) ∈ R.currentCodeMapBank q (Fin.append q q)
      qCur (Fin.append qCur qCur) K (orderedProductChart K K))
    (wireP : Id[A] ∈ R.currentCodeMapBank p p pCur pCur J J)
    (wireQ : Id[B] ∈ R.currentCodeMapBank q q qCur qCur K K)
    (wireX : Id[X] ∈ R.currentCodeMapBank x x xCur xCur H H)
    (mirror : MarkedMirrorPlacement R)
    (edges : ∀ i j, read (P.block i j ^ (mirror.period-1)) = star (read (P.block i j)))
    (left : ∀ i a, read (P.leftFields.get (mirror.leftLabel i) a) =
      star (read (P.leftFields.get i a)))
    (right : ∀ i b, read (P.rightFields.get (mirror.rightLabel i) b) =
      star (read (P.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, read (conj z) = star (read z)) :
    fiveRailControl (P := A) S ∈ R.currentCodeMapBank (fiveRailWord p q x) (fiveRailWord p q x)
      (fiveRailCurrents pCur qCur xCur) (fiveRailCurrents pCur qCur xCur)
      (fiveRailChart J K H) (fiveRailChart J K H) := by
  have pair_wire : Id[B×A] ∈ R.currentCodeMapBank Pair Pair PairCur PairCur JP JP := by
    simpa only [Matrix.one_kronecker_one] using R.currentCodeMapBank_parallel wireQ wireP
  have tailWire : Id[X×(B×A)] ∈ R.currentCodeMapBank Tail Tail TailCur TailCur JT JT := by
    simpa only [Matrix.one_kronecker_one] using R.currentCodeMapBank_parallel wireX pair_wire
  have copies : controlDuplicate (P := A) (Q := B) (X := X) ∈
      R.currentCodeMapBank Qtail Cut₁ QtailCur Cur₁ JQ J₁ :=
    R.currentCodeMapBank_assocOutputRight (R.currentCodeMapBank_parallel copy tailWire)
  have pass : controlPass (P := A) S ∈ R.currentCodeMapBank Cut₁ Cut₂ Cur₁ Cur₂ J₁ J₂ := by
    have crossed := R.currentCodeMapBank_parallel actual pair_wire
    have source := R.currentCodeMapBank_assocInputRight crossed
    have target := R.currentCodeMapBank_assocOutputRight source
    simpa only [controlPass,Matrix.submatrix_submatrix,Function.id_comp,Function.comp_id] using
      R.currentCodeMapBank_parallel wireQ target
  have multiply := R.currentCodeMapBank_adjoint mirror edges left right conj compatible copy
  have fold : controlFold (P := A) (Q := B) (X := X) ∈
      R.currentCodeMapBank Cut₂ Qtail Cur₂ QtailCur J₂ JQ :=
    R.currentCodeMapBank_parallel wireQ
      (R.currentCodeMapBank_parallel wireX
        (R.currentCodeMapBank_assocInputRight (R.currentCodeMapBank_parallel multiply wireP)))
  have isPair : JPᴴ*JP=1 := orderedProductChart_isometry K J ki ji
  have isTail : JTᴴ*JT=1 := orderedProductChart_isometry H JP hi isPair
  have isDup : J₁ᴴ*J₁=1 := orderedProductChart_isometry K JQ ki (orderedProductChart_isometry K JT ki isTail)
  have isPass : J₂ᴴ*J₂=1 := orderedProductChart_isometry K _ ki
    (orderedProductChart_isometry H _ hi (orderedProductChart_isometry K JP ki isPair))
  have cabled := R.currentCodeMapBank_series (by convert isDup) copies pass
  have controlled := R.currentCodeMapBank_series (by convert isPass) cabled fold
  rw [fiveRailControl_eq_copy_pass_fold]
  exact R.currentCodeMapBank_assocBothLeft (R.currentCodeMapBank_parallel wireP controlled)

omit [DecidableEq A] [DecidableEq B] in
/-- The outer source crossing acts around the unchanged occupied
middle word, and the far copy is its exact field adjoint. -/
theorem currentFiveRailSwitch (C : Matrix (B×A) (A×B) ℂ)
    (actual : C ∈ R.currentCodeMapBank (Fin.append p q) (Fin.append q p)
      (Fin.append pCur qCur) (Fin.append qCur pCur) (orderedProductChart J K) (orderedProductChart K J))
    (wire : Id[X] ∈ R.currentCodeMapBank x x xCur xCur H H)
    (mirror : MarkedMirrorPlacement R)
    (edges : ∀ i j, read (P.block i j ^ (mirror.period-1)) = star (read (P.block i j)))
    (left : ∀ i a, read (P.leftFields.get (mirror.leftLabel i) a) =
      star (read (P.leftFields.get i a)))
    (right : ∀ i b, read (P.rightFields.get (mirror.rightLabel i) b) =
      star (read (P.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, read (conj z) = star (read z)) :
    fiveRailSwitch (X := X) C ∈ R.currentCodeMapBank (fiveRailWord p q x) (fiveRailWord q p x)
      (fiveRailCurrents pCur qCur xCur) (fiveRailCurrents qCur pCur xCur)
      (fiveRailChart J K H) (fiveRailChart K J H) :=
  R.currentCodeMapBank_parallel actual
    (R.currentCodeMapBank_parallel wire (R.currentCodeMapBank_adjoint mirror edges left right conj compatible actual))

end ResiduePalette
end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted.FramedProductData

@[inherit_doc ResiduePalette.currentFiveRailControl]
abbrev currentFiveRailControl {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
    {A B X : Type} [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq X] :=
  @ResiduePalette.currentFiveRailControl l r a b n D.presentation D.residuePalette A B X _ _ _ _ _ _

@[inherit_doc ResiduePalette.currentFiveRailSwitch]
abbrev currentFiveRailSwitch {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
    {A B X : Type} [Fintype A] [Fintype B] [Fintype X] [DecidableEq X] :=
  @ResiduePalette.currentFiveRailSwitch l r a b n D.presentation D.residuePalette A B X _ _ _ _

end SymPlGH.TwoSorted.FramedProductData
