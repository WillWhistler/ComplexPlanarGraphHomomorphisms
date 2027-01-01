module

public import SymPlGH.Complexity.Structured.MalTsevQuotientRepresentatives

/-!
# Compute the operation on a record's quotient labels

Each occupied triple uses the pointwise combination of its
representatives and the original label query. The remaining triples
have a fixed Mal'tsev extension to the full alphabet.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core
open scoped Classical

noncomputable section

variable {d r n : ℕ} {Context : Type}

local notation "Tuple" => Fin n → Fin d
local notation "T" => quotientRepresentativeBits d r
local notation "W" => listBitEncoding (finBitEncoding d)
local notation "Q" => finBitEncoding r

/-- The bit encoding of `Fin r → Fin r → Fin r → Fin r`. -/
abbrev quotientOperationTableBits (r : ℕ) : BitEncoding (Fin r → Fin r → Fin r → Fin r) :=
  finitePiBitEncoding fun _ => finitePiBitEncoding fun _ => finitePiBitEncoding fun _ => finBitEncoding r

def quotientOperationCellProgram (bits : BitEncoding Context)
    (query : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) Q)
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) (a b c : Fin r) :
    Program (Context × (Fin r → Option (List (Fin d)))) (Fin r) (prodBitEncoding bits T) Q := by
  let input := prodBitEncoding bits T
  let word := (combineQuotientRepresentativesProgram fallback operation a b c).comp (projectSecond bits T)
  let readWord := (optionGetD W []).comp word
  let read := query.comp ((projectFirst bits T).fanout readWord)
  exact (selectByBool Q).comp (((optionIsSome W).comp word).fanout
    (read.fanout (constant input Q (if a = b then c else a))))

private theorem quotientOperationCellProgram_run (bits : BitEncoding Context)
    (query : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) Q)
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) (a b c : Fin r)
    (context : Context) (table : Fin r → Option (List (Fin d))) :
    (quotientOperationCellProgram bits query fallback operation a b c).run (context,table) =
      ((table a).bind fun x => (table b).bind fun y => (table c).map fun z =>
        query.run (context,(malTsevPointwiseProgram d fallback operation).run ((x,y),z))).getD
          (if a = b then c else a) := by
  simp only [quotientOperationCellProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, selectByBool_run, optionIsSome_run, optionGetD_run, constant_run,
    combineQuotientRepresentativesProgram_run]
  cases table a <;> cases table b <;> cases table c <;> rfl

/-- Write the finite quotient-operation table for the current record. -/
def quotientOperationTableProgram (bits : BitEncoding Context)
    (query : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) Q)
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (Context × (Fin r → Option (List (Fin d)))) (Fin r → Fin r → Fin r → Fin r)
      (prodBitEncoding bits T) (quotientOperationTableBits r) :=
  let input := prodBitEncoding bits T
  tableFixedPrograms input _ fun a => tableFixedPrograms input _ fun b =>
    tableFixedPrograms input Q fun c => quotientOperationCellProgram bits query fallback operation a b c

/-- Given a label oracle that is a congruence for a Mal'tsev operation preserving the support, the
    quotient operation table program returns a Mal'tsev operation on labels, and the label of the
    operation applied to three supported tuples is this operation applied to their labels. -/
theorem quotientOperationTableProgram_correct (bits : BitEncoding Context)
    (query : Program (Context × List (Fin d)) (Fin r) (prodBitEncoding bits W) Q)
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (support : Tuple → Prop) (label : Tuple → Fin r) (context : Context)
    (table : Fin r → Option (List (Fin d)))
    (sound : ∀ i word, table i = some word → ∃ a, support a ∧ word = List.ofFn a ∧ label a = i)
    (cover : ∀ a, support a → ∃ word, table (label a) = some word)
    (read : ∀ a, support a → query.run (context,List.ofFn a) = label a)
    (preserves : PreservesRelation operation support) (malTsev : IsMalTsev operation)
    (congruent : LabelCongruence operation support label) :
    let out := (quotientOperationTableProgram bits query fallback operation).run (context,table)
    IsMalTsev out ∧
      ∀ a b c, support a → support b → support c →
        label (tupleTernaryOperation operation a b c) = out (label a) (label b) (label c) := by
  intro out
  have printed (a b c : Fin r) :
      out a b c =
        ((table a).bind fun x => (table b).bind fun y => (table c).map fun z =>
          query.run (context,(malTsevPointwiseProgram d fallback operation).run ((x,y),z))).getD
            (if a = b then c else a) :=
    quotientOperationCellProgram_run bits query fallback operation a b c context table
  have occupied (a b c : Fin r) (x y z : Tuple)
      (ha : table a = some (List.ofFn x)) (hb : table b = some (List.ofFn y)) (hc : table c = some (List.ofFn z))
      (sx : support x) (sy : support y) (sz : support z) :
      out a b c = label (tupleTernaryOperation operation x y z) := by
    rw [printed,ha,hb,hc]
    change query.run (context,(malTsevPointwiseProgram d fallback operation).run ((List.ofFn x,List.ofFn y),List.ofFn z)) = _
    rw [malTsevPointwiseProgram_ofFn]
    exact read (tupleTernaryOperation operation x y z) (preserves x y z sx sy sz)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a b
    cases ha : table a with
    | none => simp [printed,ha]
    | some wa =>
      cases hb : table b with
      | none => simp [printed,ha,hb]
      | some wb =>
        obtain ⟨x,hx,rfl,_⟩ := sound a wa ha
        obtain ⟨y,hy,rfl,atag⟩ := sound b wb hb
        rw [occupied a a b x x y ha ha hb hx hx hy]
        exact atag ▸ congrArg label (funext fun i => malTsev.1 (x i) (y i))
  · intro a b
    cases ha : table a with
    | none =>
      by_cases same : a = b
      · simp [printed,ha,same.symm]
      · simp [printed,ha,same]
    | some wa =>
      cases hb : table b with
      | none => by_cases same : a = b <;> simp [printed,ha,hb,same] at *
      | some wb =>
        obtain ⟨x,hx,rfl,atag⟩ := sound a wa ha
        obtain ⟨y,hy,rfl,_⟩ := sound b wb hb
        rw [occupied a b b x y y ha hb hb hx hy hy]
        exact atag ▸ congrArg label (funext fun i => malTsev.2 (x i) (y i))
  · intro a b c ha hb hc
    obtain ⟨wa,slotA⟩ := cover a ha
    obtain ⟨wb,slotB⟩ := cover b hb
    obtain ⟨wc,slotC⟩ := cover c hc
    obtain ⟨x,hx,rfl,tagA⟩ := sound (label a) wa slotA
    obtain ⟨y,hy,rfl,tagB⟩ := sound (label b) wb slotB
    obtain ⟨z,hz,rfl,tagC⟩ := sound (label c) wc slotC
    rw [occupied _ _ _ x y z slotA slotB slotC hx hy hz]
    exact congruent a b c x y z ha hb hc hx hy hz tagA.symm tagB.symm tagC.symm

end
end SymPlGH.Complexity.Structured
