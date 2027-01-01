module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityFrameExistence
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeRawValue

/-!
# Product-type descent along a field embedding

Choose a supported assignment and keep the original parity relations.
The ratio obtained by changing one parity component is a ratio of
original table entries. A unary on one representative port of each
component carries that ratio.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.GHStatement (IsBinaryProductType)

noncomputable section

/-- Product type for an arbitrary ordered Boolean table is invariant
under extension of its coefficient field. -/
theorem binaryProductType_map_iff
    {K F : Type} [Field K] [Field F] (map : K →+* F)
    (signature : SymPlGH.Statement.Signature K 2) :
    IsBinaryProductType (signature.map map) ↔ IsBinaryProductType signature := by
  classical
  change IsBinaryProductType
    (⟨signature.arity, fun word => map (signature.table word)⟩ :
      SymPlGH.Statement.Signature F 2) ↔ IsBinaryProductType signature
  constructor
  · rintro ⟨scalar, unary, relations, read⟩
    change ∀ x : Fin signature.arity → Fin 2, map (signature.table x) =
      (scalar * ∏ port, unary port (x port)) *
        (if ∀ relation ∈ relations, relation.Holds x then 1 else 0) at read
    by_cases live : ∃ reference, signature.table reference ≠ 0
    · obtain ⟨reference, nonzero⟩ := live
      have anchorNe : map (signature.table reference) ≠ 0 :=
        fun zero => nonzero (map.injective (zero.trans (map_zero map).symm))
      have accepted : ∀ relation ∈ relations, relation.Holds reference := by
        by_contra rejected
        exact anchorNe ((read reference).trans (by rw [ite_eq_right rejected, mul_zero]))
      let frame := caiFuParityFrameOfWitness relations reference accepted
      let colourWord (choice : frame.Component → Fin 2) (port : Fin signature.arity) :=
        parityFlipColour (frame.potential port) (choice (frame.componentOf port))
      obtain ⟨base, anchorSpec⟩ := (frame.relation_iff reference).mp accepted
      have anchorEq : reference = colourWord base := funext anchorSpec
      let weight (c : frame.Component) (bit : Fin 2) : F :=
        ∏ p : frame.Ports c, unary p.val (parityFlipColour (frame.potential p.val) bit)
      have atChoice (choice : frame.Component → Fin 2) :
          map (signature.table (colourWord choice)) = scalar * ∏ c, weight c (choice c) := by
        have support := (frame.relation_iff (colourWord choice)).mpr ⟨choice, fun _ => rfl⟩
        rw [read, ite_eq_left support, mul_one]
        congr 1
        rw [← Fintype.prod_fiberwise frame.componentOf (fun port => unary port (colourWord choice port))]
        apply Finset.prod_congr rfl
        intro c _
        apply Finset.prod_congr rfl
        intro p _
        simp [colourWord, p.property]
      have anchorRead : map (signature.table reference) = scalar * ∏ c, weight c (base c) :=
        (congrArg (fun word => map (signature.table word)) anchorEq).trans (atChoice base)
      have baseProdNe : (∏ c, weight c (base c)) ≠ 0 := by
        intro zero
        exact anchorNe (by rw [anchorRead, zero, mul_zero])
      have baseNe (c : frame.Component) : weight c (base c) ≠ 0 := by
        intro zero
        exact baseProdNe (Finset.prod_eq_zero (Finset.mem_univ c) zero)
      let setChoice (c : frame.Component) (bit : Fin 2) (d : frame.Component) :=
        if d = c then bit else base d
      let ratio (c : frame.Component) (bit : Fin 2) : K :=
        signature.table (colourWord (setChoice c bit)) / signature.table reference
      have ratioRead (c : frame.Component) (bit : Fin 2) :
          map (ratio c bit) = weight c bit / weight c (base c) := by
        change map (signature.table (colourWord (setChoice c bit)) / signature.table reference) = _
        rw [map_div₀]
        change map (signature.table (colourWord (setChoice c bit))) /
          map (signature.table reference) = _
        apply (div_eq_div_iff anchorNe (baseNe c)).mpr
        rw [atChoice, anchorRead, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
        have remainder :
            (∏ d ∈ Finset.univ.erase c, weight d (setChoice c bit d)) =
              ∏ d ∈ Finset.univ.erase c, weight d (base d) := by
          apply Finset.prod_congr rfl
          intro d member
          simp [setChoice, (Finset.mem_erase.mp member).1]
        rw [remainder]
        simp only [setChoice, ite_eq_left rfl]
        ring
      have ratioProduct (choice : frame.Component → Fin 2) :
          signature.table (colourWord choice) = signature.table reference * ∏ c, ratio c (choice c) := by
        apply map.injective
        rw [map_mul, map_prod]
        change map (signature.table (colourWord choice)) =
          map (signature.table reference) * ∏ c, map (ratio c (choice c))
        simp_rw [ratioRead]
        rw [atChoice, anchorRead, Finset.prod_div_distrib]
        field_simp
      let representative (c : frame.Component) := Classical.choose
        (caiFuParityFrameOfWitness_component_surjective relations reference accepted c)
      have representativeRead (c : frame.Component) : frame.componentOf (representative c) = c :=
        Classical.choose_spec (caiFuParityFrameOfWitness_component_surjective relations reference accepted c)
      let factors (p : Fin signature.arity) (bit : Fin 2) : K :=
        if p = representative (frame.componentOf p) then
          ratio (frame.componentOf p) (parityFlipColour (frame.potential p) bit)
        else 1
      have involutive (p : Fin signature.arity) (b : Fin 2) :
          parityFlipColour (frame.potential p) (parityFlipColour (frame.potential p) b) = b := by
        cases frame.potential p <;> fin_cases b <;> decide
      refine ⟨signature.table reference, factors, relations, fun word => ?_⟩
      by_cases support : ∀ relation ∈ relations, relation.Holds word
      · obtain ⟨choice, wordRead⟩ := (frame.relation_iff word).mp support
        have wordEq : word = colourWord choice := funext wordRead
        rw [ite_eq_left support, mul_one, wordEq, ratioProduct]
        congr 1
        rw [← Fintype.prod_fiberwise frame.componentOf (fun port => factors port (colourWord choice port))]
        apply Finset.prod_congr rfl
        intro c _
        let pivot : frame.Ports c := ⟨representative c, representativeRead c⟩
        rw [Finset.prod_eq_single_of_mem pivot (Finset.mem_univ pivot)]
        · simp [factors, colourWord, pivot, representativeRead, involutive]
        · intro p _ different
          have ne : p.val ≠ representative c := fun eq => different (Subtype.ext eq)
          simp [factors, p.property, ne]
      · rw [ite_eq_right support, mul_zero]
        apply map.injective
        rw [map_zero]
        exact (read word).trans (by simp [support])
    · refine ⟨0, (fun _ _ => 1), [], fun word => ?_⟩
      have zero : signature.table word = 0 := not_ne_iff.mp (fun nonzero => live ⟨word, nonzero⟩)
      simp [zero]
  · rintro ⟨scalar, unary, relations, read⟩
    refine ⟨map scalar, (fun p b => map (unary p b)), relations, fun word => ?_⟩
    change map (signature.table word) = _
    rw [read, map_mul, map_mul, map_prod]
    split_ifs <;> simp

end

end SymPlGH.Bridge
