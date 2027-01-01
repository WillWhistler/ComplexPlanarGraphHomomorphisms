module

public import SymPlGH.Problem.Qrim.QrimDirectSum
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Sum the private colours of a paid rim cycle

The closed cycle meets an original column. Fixing its tag leaves one
independent colour in that same fibre for each actual private vertex.
Repeated old columns keep their original assignment throughout.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

variable {V W Y Q K : Type*} [Fintype W] [Fintype Y] [CommSemiring K]

private theorem chain_at_named_contact {X : Type*} (t : X → Q) (row : List X)
    (root : X) (atRoot : root ∈ row) :
    row.IsChain (fun x y => t x = t y) ↔ ∀ x ∈ row, t x = t root := by
  constructor
  · intro chain x seen
    exact Option.some.inj ((QrimCoverage.headLabel_of_contact t row x seen chain).symm.trans
      (QrimCoverage.headLabel_of_contact t row root atRoot chain))
  · intro agrees
    rw [List.isChain_iff_getElem]
    intro i step
    exact (agrees _ (List.getElem_mem (by omega))).trans (agrees _ (List.getElem_mem step)).symm

omit [Fintype W] in
private theorem row_leftContacts (row : List (V ⊕ W)) (v : V) :
    v ∈ row.filterMap (Sum.elim some (fun _ => none)) ↔ Sum.inl v ∈ row := by
  constructor
  · intro seen
    obtain ⟨x,present,read⟩ := List.mem_filterMap.mp seen
    rcases x with u | w
    · have same : u = v := Option.some.inj read
      exact same ▸ present
    · cases read
  · intro seen
    exact List.mem_filterMap.mpr ⟨.inl v,seen,rfl⟩

/-- Contract the actual cycle after its paid return crossings
have furnished their two column entries. The exponent is the
cardinality of its named private vertices, with every such vertex
used at least once. -/
theorem qrimWireCycle_contract [DecidableEq W] (tag : Y → Q) (width : ℕ)
    (uniform : ∀ i : Y, Nat.card {j : Y // tag j = tag i} = width)
    (mask : Y → Y → K) (entry : ∀ i j, mask i j = if tag i = tag j then 1 else 0)
    (visits : List (V ⊕ W)) (covers : ∀ w : W, Sum.inr w ∈ visits)
    (root : V) (atRoot : Sum.inl root ∈ visits) (a : V → Y) :
    (∑ fresh : W → Y, ((qRimEdges visits).map (fun e =>
      mask (Sum.elim a fresh e.1) (Sum.elim a fresh e.2))).prod) =
      (width : K)^(Fintype.card W) *
        ((qRimEdges (visits.filterMap (Sum.elim some (fun _ => none)))).map
          (fun e => mask (a e.1) (a e.2))).prod := by
  let old (v : V) := tag (a v)
  let columnVisits := visits.filterMap (Sum.elim some (fun _ => none))
  let agrees := ∀ v ∈ columnVisits, old v = old root
  let fibre (fresh : W → Y) := ∀ w : W, tag (fresh w) = old root
  have read (fresh : W → Y) :
      ((qRimEdges visits).map (fun e => mask (Sum.elim a fresh e.1) (Sum.elim a fresh e.2))).prod =
        if agrees ∧ fibre fresh then 1 else 0 := by
    simp_rw [entry]
    refine (qRimEdges_product_eq_admits (tag ∘ Sum.elim a fresh) visits).trans
      (if_congr ((chain_at_named_contact (tag ∘ Sum.elim a fresh) visits (.inl root) atRoot).trans ?_) rfl rfl)
    constructor
    · intro same
      exact ⟨fun v present => same (.inl v) ((row_leftContacts visits v).mp present),
        fun w => same (.inr w) (covers w)⟩
    · rintro ⟨old_read,freshRead⟩ (v | w) present
      · exact old_read v ((row_leftContacts visits v).mpr present)
      · exact freshRead w
  have old_read :
      ((qRimEdges columnVisits).map (fun e => mask (a e.1) (a e.2))).prod =
        if agrees then 1 else 0 := by
    simp_rw [entry]
    exact (qRimEdges_product_eq_admits old columnVisits).trans
      (if_congr (chain_at_named_contact old columnVisits root ((row_leftContacts visits root).mpr atRoot)) rfl rfl)
  simp_rw [read]
  rw [old_read]
  by_cases compatible : agrees
  · simp only [compatible,true_and,ite_true,mul_one]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,← Fintype.card_subtype]
    let equ : {fresh : W → Y // fibre fresh} ≃ (W → {j : Y // tag j = old root}) :=
      Equiv.subtypePiEquivPi (p := fun (_ : W) (j : Y) => tag j = old root)
    have count : Fintype.card {fresh : W → Y // fibre fresh} = width^(Fintype.card W) := by
      rw [← Nat.card_eq_fintype_card,Nat.card_congr equ,Nat.card_fun,uniform (a root),Nat.card_eq_fintype_card]
    simpa only [Nat.cast_pow] using congrArg (fun x : ℕ => (x : K)) count
  · simp [compatible]

end SymPlGH.TwoSorted
