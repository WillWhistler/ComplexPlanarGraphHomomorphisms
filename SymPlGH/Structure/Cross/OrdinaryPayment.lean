module

public import SymPlGH.Structure.Cross.OrdinaryErase
public import SymPlGH.Problem.SymmetricUnaryPayment
public import SymPlGH.Problem.Paid.PaidActualGridFamily
public import SymPlGH.Problem.TorusPointPayment
public import SymPlGH.Problem.EdgeScaledFiniteQuery

/-!
# Every point of the cross family is available in the ordinary problem

See Theorem 24.2: every such point is also jointly
available for ordinary use by the same interpolation (Lemma 21.2) on ordered
ordinary pairs, even at vertices that play both shore roles in one drawing,
since after erasing the sorts an actual cross gadget of `B` is an ordinary
gadget with the same table.

`exists_ordinaryCrossPointQuery`: at a symmetric ordinary edge `P` written as
twin-phase data whose original block is `c⁻¹ P`, every point `C` satisfying
the saturated relations of the actual cross gadgets has an exact ordinary
binary label, read at left colour `x` and right colour `y` of the double as
`C(x, y)`, in a typed language on the original colours with one exact
finite query to the public problem `P`. The construction pays the erased
roster gadgets in the ordinary language of `c⁻¹ P`
(`exists_paidActualGridFamily`), adjoins the point by the fixed-field torus
interpolation (`exists_fixedFieldTorusPointQuery`, Lemma 21.2), and removes
the scalar `c⁻¹` by the edge-scaling query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Cross

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom PlanarHom.TwoTerminal PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open SymPlGH SymPlGH.Structure.Cross.TwinData
open scoped Classical

variable {q k : ℕ}

local notation "Dom" => crossDomains q q

/-- **(for Theorem 24.2), last item.** Every point of the saturated cross family is
available in the ordinary problem, at ordered pairs of original colours. -/
theorem exists_ordinaryCrossPointQuery (P : Presentation q)
    (D : TwinPhaseCompletionData P.field q q k k) (c : P.field.K)
    (hBlock : ∀ x y, D.originalPresentation.block x y = c⁻¹ * P.interaction.table x y)
    (C : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations C) :
    ∃ (E : ExactFieldPresentation) (b : ℕ) (M : Fin b → Matrix (Fin q) (Fin q) E.K)
      (B : Fin b → Fin 1 → Fin 1 → Prop) (probe : Fin b),
      B probe 0 0 ∧
      (∀ x y, E.intoQbar (M probe x y) =
        (C (leftDomainEquiv q q x, rightDomainEquiv q q y) : Qbar)) ∧
      Nonempty (DomainProductQuery E.planarHomBasis M (Fin.elim0 : Fin 0 → Fin q → E.K)
        (fun _ => 1) (symmetricFullDomain q) B NoUnaryPlacement publicInputBits.toFinEncoding
        (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P)) := by
  let K := P.field.K
  let block : Fin q → Fin q → K := D.originalPresentation.block
  have symm : ∀ x y, D.originalPresentation.block x y = D.originalPresentation.block y x := by
    intro x y
    rw [hBlock, hBlock, P.interaction.symmetric]
  let host := P.edgeScale c⁻¹
  let scaled := edgeScaledToOriginalStructuredFiniteQuery P c⁻¹ (value host) (value P)
    (value_edgeScale P c⁻¹)
  let base := scaled.comp (symmetricDomainProductQuery host)
  let Dm := symmetricFullDomain q
  let Y : Fin 1 → Matrix (Fin q) (Fin q) K := fun _ => Matrix.of block
  have fibres (i : Fin q) : Nat.card {x : Dm 0 // x.val = i} = 1 := by
    let : Nonempty {x : Dm 0 // x.val = i} := ⟨⟨⟨i, Set.mem_univ _⟩, rfl⟩⟩
    let : Subsingleton {x : Dm 0 // x.val = i} :=
      ⟨fun x y => Subtype.ext (Subtype.ext (x.property.trans y.property.symm))⟩
    exact Nat.card_unique
  have read : ∀ (l : Fin 1) (x y : Dm 0),
      (fun _ : Fin 1 => host.interaction.table) ((fun _ : Fin 1 => (0 : Fin 1)) l) x.val y.val =
        Y l x.val y.val := by
    intro l x y
    exact (hBlock x.val y.val).symm
  obtain ⟨a, roster, tests⟩ := D.exists_finiteActualCrossRoster 0 1
  let Z (i : Fin a) : Matrix (Fin q) (Fin q) K :=
    coloredSignature (roster i).val.graph (fun _ => Matrix.of block) (fun _ => 1)
  have erase (i : Fin a) (x y : Fin q) :
      Z i x y = D.actualBinaryValue (roster i).val (shoreColour q 0 x) (shoreColour q 1 y) :=
    (actualBinaryValue_shoreColour D symm (roster i).val x y).symm
  have actual (i : Fin a) : SymPlGH.PlanarBinaryGraphValue (Set.range Y) (Z i) := by
    refine ⟨Fin (roster i).val.privateVertices, Fin (roster i).val.edges, inferInstance,
      inferInstance, (roster i).val.graph, (roster i).val.plane, fun _ => Matrix.of block,
      fun _ => ⟨0, rfl⟩, 1, ?_⟩
    rw [Units.val_one, one_smul]
  obtain ⟨b₀, M₀, B₀, keep, added, retained, placedAdded, readAdded, ⟨access⟩⟩ :=
    exists_paidActualGridFamily P.field (fun _ : Fin 1 => host.interaction.table)
      (Fin.elim0 : Fin 0 → Fin q → K) Dm SymmetricPlacement NoUnaryPlacement
      (fun _ : Fin 1 => (0 : Fin 1)) 0 (fun _ => trivial) Subtype.val 1 one_pos fibres Y read
      base Z actual
  have live (i : Fin a) (x y : Fin q) : P.field.intoQbar (Z i x y) ≠ 0 := by
    rw [map_ne_zero, erase]
    have := (roster i).property (leftDomainEquiv q q x) (rightDomainEquiv q q y)
    simpa only [leftDomainEquiv_val, rightDomainEquiv_val, shoreColour_zero, shoreColour_one]
      using this
  let source (i : Fin a) (p : Fin q × Fin q) : Qbarˣ := Units.mk0 _ (live i p.1 p.2)
  let target (p : Fin q × Fin q) : Qbarˣ := C (leftDomainEquiv q q p.1, rightDomainEquiv q q p.2)
  let σ : Fin q × Fin q ≃ Dom 0 × Dom 1 := (leftDomainEquiv q q).prodCongr (rightDomainEquiv q q)
  have sourceTable (i : Fin a) : source i = D.actualCrossUnitTable (roster i) ∘ σ := by
    funext p
    apply Units.ext
    change P.field.intoQbar (Z i p.1 p.2) =
      P.field.intoQbar (D.actualBinaryValue (roster i).val (Fin.castAdd q p.1) (Fin.natAdd q p.2))
    rw [erase, shoreColour_zero, shoreColour_one]
  have exact (e : Fin q × Fin q → ℤ) (equal : ∀ i, torusCharacter e (source i) = 1) :
      torusCharacter e target = 1 := by
    have targetTable : target = C ∘ σ := rfl
    rw [targetTable, torusCharacter_equiv]
    apply relations
    apply (tests _).mp
    intro i
    have eq := equal i
    rw [sourceTable, torusCharacter_equiv] at eq
    rw [eq]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow _⟩
  let allowed (x y : Fin 1) : Prop := x = 0 ∧ y = 0
  have places (l : Fin a) (x y : Fin 1) (_ : allowed x y) : B₀ (added l) x y := by
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
    exact placedAdded l
  have source_read (l : Fin a) (p : Fin q × Fin q) :
      (source l p : Qbar) = P.field.intoQbar (M₀ (added l) p.1 p.2) := by
    change P.field.intoQbar (Z l p.1 p.2) = _
    rw [readAdded l ⟨p.1, Set.mem_univ _⟩ ⟨p.2, Set.mem_univ _⟩]
  obtain ⟨E, embed, result, _, values, ⟨paid⟩⟩ :=
    exists_fixedFieldTorusPointQuery P.field M₀ (Fin.elim0 : Fin 0 → Fin q → K) (fun _ => 1) Dm B₀
      NoUnaryPlacement added allowed places Prod.fst Prod.snd source target source_read exact access
  have empty : (fun (l : Fin 0) (x : Fin q) => embed ((Fin.elim0 : Fin 0 → Fin q → K) l x)) =
      (Fin.elim0 : Fin 0 → Fin q → E.K) := funext fun l => l.elim0
  have weight : (fun _ : Fin q => embed (1 : K)) = fun _ => (1 : E.K) :=
    funext fun _ => map_one embed
  rw [empty, weight] at paid
  refine ⟨E, b₀ + 1, _, appendOne B₀ allowed,
    Fin.last b₀, ?_, fun x y => ?_, ⟨paid⟩⟩
  · rw [appendOne_aux]
    exact ⟨rfl, rfl⟩
  · exact (congrArg (fun A : Matrix (Fin q) (Fin q) E.K => E.intoQbar (A x y))
      (appendOne_aux (fun l x y => embed (M₀ l x y)) result)).trans (values (x, y))

end SymPlGH.Structure.Cross
