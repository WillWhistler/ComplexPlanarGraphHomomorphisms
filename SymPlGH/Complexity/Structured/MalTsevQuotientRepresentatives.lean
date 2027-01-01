module

public import SymPlGH.Complexity.Structured.MalTsevQuotientRepresentativeRound
public import SymPlGH.Core.Finite.FiniteTernaryLabelClosure
public import SymPlGH.Core.MalTsevQuotientLabels

/-!
# Recover every realized quotient label and its representative

The alphabet size fixes the number of rounds. Each slot contains
one original or derived witness, and each oracle call uses a full
word in the original support.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

noncomputable section

variable {d r n : ℕ} {Context : Type}

local notation "Word" => List (Fin d)
local notation "Table" => Fin r → Option (List (Fin d))
local notation "Tuple" => Fin n → Fin d
local notation "W" => listBitEncoding (finBitEncoding d)
local notation "R" => listBitEncoding W
local notation "T" => quotientRepresentativeBits d r

def quotientRepresentativeState (bits : BitEncoding Context)
    (label : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) (finBitEncoding r))
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) :
    ℕ → Program (Context × List (List (Fin d))) (Context × Table)
        (prodBitEncoding bits R) (prodBitEncoding bits T)
  | 0 => (projectFirst bits R).fanout (quotientSeedRepresentativesProgram bits label)
  | fuel+1 =>
    ((projectFirst bits T).fanout (quotientRepresentativeRoundProgram bits label fallback operation)).comp
      (quotientRepresentativeState bits label fallback operation fuel)

/-- Saturate the slots using the fixed alphabet size. The result
contains a full witness at each attained label. -/
def quotientRepresentativesProgram (bits : BitEncoding Context)
    (label : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) (finBitEncoding r))
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (Context × List (List (Fin d))) Table (prodBitEncoding bits R) T :=
  (projectSecond bits T).comp (quotientRepresentativeState bits label fallback operation r)

private def representativeLabels (table : Table) : Finset (Fin r) :=
  Finset.univ.filter fun i => (table i).isSome

private theorem mem_representativeLabels_iff (table : Table) (i : Fin r) :
    i ∈ representativeLabels table ↔ ∃ row, table i = some row := by
  cases atSlot : table i <;> simp [representativeLabels,atSlot]

private def ValidQuotientRepresentatives (support : Tuple → Prop) (label : Tuple → Fin r) (table : Table) : Prop :=
  ∀ i row, table i = some row → ∃ a, support a ∧ row = List.ofFn a ∧ label a = i

/-- Pointwise combination of three literal, correctly shaped words. -/
theorem malTsevPointwiseProgram_ofFn (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (a b c : Tuple) :
    (malTsevPointwiseProgram d fallback operation).run ((List.ofFn a,List.ofFn b),List.ofFn c) =
      List.ofFn (tupleTernaryOperation operation a b c) := by
  rw [malTsevPointwiseProgram_eq_ofFn d n fallback operation _ _ _
    List.length_ofFn List.length_ofFn List.length_ofFn]
  simp [Encoding.Table.entry]
  rfl

private theorem representativeRound_correct (bits : BitEncoding Context)
    (query : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) (finBitEncoding r))
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (initial : Table) (context : Context) (support : Tuple → Prop) (label : Tuple → Fin r)
    (valid : ValidQuotientRepresentatives support label initial)
    (read : ∀ a, support a → query.run (context,List.ofFn a) = label a)
    (preserves : PreservesRelation operation support) (quotient : Fin r → Fin r → Fin r → Fin r)
    (hom : ∀ a b c, support a → support b → support c →
      label (tupleTernaryOperation operation a b c) = quotient (label a) (label b) (label c)) :
    let next := (quotientRepresentativeRoundProgram bits query fallback operation).run (context,initial)
    ValidQuotientRepresentatives support label next ∧
      representativeLabels next = ternaryLabelRound quotient (representativeLabels initial) := by
  intro next
  have emitted (i : Fin r) (row : Word) (got : next i = some row) :
      (∃ a, support a ∧ row = List.ofFn a ∧ label a = i) ∧
        i ∈ ternaryLabelRound quotient (representativeLabels initial) := by
    obtain ⟨picked, old | added⟩ :=
      quotientRepresentativeRoundProgram_sound bits query fallback operation context initial i row got
    · obtain ⟨j,old⟩ := old
      obtain ⟨a,ha,rfl,labelA⟩ := valid j row old
      have same : i = j := picked.symm.trans ((read a ha).trans labelA)
      exact ⟨⟨a,ha,rfl,(read a ha).symm.trans picked⟩,
        (mem_ternaryLabelRound_iff _ _ _).mpr (Or.inl
          ((mem_representativeLabels_iff initial i).mpr ⟨_,same ▸ old⟩))⟩
    · obtain ⟨a,b,c,x,y,z,hx,hy,hz,combination⟩ := added
      obtain ⟨u,hu,rfl,readA⟩ := valid a x hx
      obtain ⟨v,hv,rfl,readB⟩ := valid b y hy
      obtain ⟨w,hw,rfl,readC⟩ := valid c z hz
      rw [malTsevPointwiseProgram_ofFn] at combination
      let q := tupleTernaryOperation operation u v w
      have hq : support q := preserves _ _ _ hu hv hw
      have readQ : label q = i := by
        rw [← read q hq, show List.ofFn q = row from combination]
        exact picked
      have combined : quotient a b c = i := by
        rwa [← readA,← readB,← readC,← hom u v w hu hv hw]
      exact ⟨⟨q,hq,combination.symm,readQ⟩,
        (mem_ternaryLabelRound_iff _ _ _).mpr (Or.inr ⟨a,
          (mem_representativeLabels_iff _ _).mpr ⟨_,hx⟩, b,
          (mem_representativeLabels_iff _ _).mpr ⟨_,hy⟩, c,
          (mem_representativeLabels_iff _ _).mpr ⟨_,hz⟩,combined⟩)⟩
  refine ⟨fun i row got => (emitted i row got).1,?_⟩
  ext i
  constructor
  · intro present
    obtain ⟨row,got⟩ := (mem_representativeLabels_iff _ _).mp present
    exact (emitted i row got).2
  · intro wanted
    apply (mem_representativeLabels_iff _ _).mpr
    rcases (mem_ternaryLabelRound_iff _ _ _).mp wanted with old | ⟨a,ha,b,hb,c,hc,rfl⟩
    · obtain ⟨row,got⟩ := (mem_representativeLabels_iff _ _).mp old
      obtain ⟨u,hu,rfl,readU⟩ := valid i row got
      exact quotientRepresentativeRoundProgram_complete bits query fallback operation context initial i _
        ((read u hu).trans readU) (Or.inl ⟨i,got⟩)
    · obtain ⟨x,hx⟩ := (mem_representativeLabels_iff _ _).mp ha
      obtain ⟨y,hy⟩ := (mem_representativeLabels_iff _ _).mp hb
      obtain ⟨z,hz⟩ := (mem_representativeLabels_iff _ _).mp hc
      obtain ⟨u,hu,rfl,labelA⟩ := valid a x hx
      obtain ⟨v,hv,rfl,labelB⟩ := valid b y hy
      obtain ⟨w,hw,rfl,labelC⟩ := valid c z hz
      let q := tupleTernaryOperation operation u v w
      have hq : support q := preserves _ _ _ hu hv hw
      have wanted : query.run (context,List.ofFn q) = quotient a b c := by
        rw [read q hq]
        dsimp only [q]
        rw [hom u v w hu hv hw,labelA,labelB,labelC]
      exact quotientRepresentativeRoundProgram_complete bits query fallback operation context initial _ _
        wanted (Or.inr ⟨a,b,c,_,_,_,hx,hy,hz,malTsevPointwiseProgram_ofFn fallback operation u v w⟩)

/-- The paid quotient closure computes exactly the occupied labels
and a representative for each of them from the original frame. -/
theorem quotientRepresentativesProgram_exact (bits : BitEncoding Context)
    (query : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) (finBitEncoding r))
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (context : Context) (seeds : List Word) (support : Tuple → Prop) (label : Tuple → Fin r)
    (frame : MalTsevFrame support (fun a => List.ofFn a ∈ seeds))
    (wellFormed : ∀ row ∈ seeds, ∃ a : Tuple, List.ofFn a = row)
    (read : ∀ a, support a → query.run (context,List.ofFn a) = label a)
    (preserves : PreservesRelation operation support) (malTsev : IsMalTsev operation)
    (congruent : LabelCongruence operation support label) :
    let output := (quotientRepresentativesProgram bits query fallback operation).run (context,seeds)
    (∀ i row, output i = some row → ∃ a, support a ∧ row = List.ofFn a ∧ label a = i) ∧
      ∀ i, (∃ row, output i = some row) ↔ ∃ a, support a ∧ label a = i := by
  obtain ⟨quotient,_,hom⟩ := congruent.exists_operation malTsev
  let state fuel := (quotientRepresentativeState bits query fallback operation fuel).run (context,seeds)
  let start := (quotientSeedRepresentativesProgram bits query).run (context,seeds)
  have seedsExact (i : Fin r) :
      i ∈ representativeLabels start ↔ ∃ a, List.ofFn a ∈ seeds ∧ label a = i := by
    rw [mem_representativeLabels_iff]
    constructor
    · rintro ⟨row,got⟩
      obtain ⟨member,picked⟩ := quotientSeedRepresentativesProgram_sound bits query context seeds i row got
      obtain ⟨a,rfl⟩ := wellFormed row member
      exact ⟨a,member,(read a (frame.subset a member)).symm.trans picked⟩
    · rintro ⟨a,member,wanted⟩
      exact quotientSeedRepresentativesProgram_complete bits query context seeds i
        ⟨List.ofFn a,member,(read a (frame.subset a member)).trans wanted⟩
  have data (fuel : ℕ) :
      (state fuel).1 = context ∧ ValidQuotientRepresentatives support label (state fuel).2 ∧
        representativeLabels (state fuel).2 = ternaryLabelRounds quotient (representativeLabels start) fuel := by
    induction fuel with
    | zero =>
      refine ⟨rfl, ?_, rfl⟩
      intro i row got
      obtain ⟨member,picked⟩ := quotientSeedRepresentativesProgram_sound bits query context seeds i row got
      obtain ⟨a,rfl⟩ := wellFormed row member
      have live := frame.subset a member
      exact ⟨a,live,rfl,(read a live).symm.trans picked⟩
    | succ fuel ih =>
      change (state fuel).1 = context ∧
        ValidQuotientRepresentatives support label
          ((quotientRepresentativeRoundProgram bits query fallback operation).run (state fuel)) ∧
        representativeLabels ((quotientRepresentativeRoundProgram bits query fallback operation).run (state fuel)) = _
      have stateRead : state fuel = (context,(state fuel).2) := Prod.ext ih.1 rfl
      have after := representativeRound_correct bits query fallback operation _ context support label
        ih.2.1 read preserves quotient hom
      rw [stateRead]
      exact ⟨rfl, after.1, after.2.trans (congrArg (ternaryLabelRound quotient) ih.2.2)⟩
  intro output
  have asState : output = (state r).2 := rfl
  rw [asState]
  refine ⟨(data r).2.1, fun i => ?_⟩
  rw [← mem_representativeLabels_iff, (data r).2.2]
  have saturated := mem_ternaryLabelRounds_card_iff quotient (representativeLabels start) i
  rw [Fintype.card_fin] at saturated
  rw [saturated]
  have sameSeeds : (fun j => j ∈ representativeLabels start) =
      fun j => ∃ a, List.ofFn a ∈ seeds ∧ label a = j :=
    funext (fun j => propext (seedsExact j))
  rw [sameSeeds]
  exact frame.label_closure_iff operation malTsev preserves label quotient hom i

end
end SymPlGH.Complexity.Structured
