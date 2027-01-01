module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeContractionPreparation
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCompatibleActualClosure
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuIncompatibleActualShrink
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFirstContractionActual
/-!
# High-arity descent from actual unary probes

The physical high-arity step needs positive one-port probes at four
weights. It does not need those probes to be individual right-palette
symbols. Keeping the exact actual-boundary premise lets equality
corollas produce the powers of one named unary without adding names
to the fixed language.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- The exact positive-port unary resource consumed by the physical
compatible and incompatible branches. -/
def CaiFuActualFourWeightMenu (P : Presentation 2)
    (a b c : P.K) : Prop :=
  ∀ w : P.K, w = 1 ∨ w = a ∨ w = b ∨ w = c →
    ∃ (probe : Fin 2 → P.K) (scalar : P.K),
      unaryBoundaryValue probe ∈
        actualBoundaryValues P.palette 1 ![true] ∧
      scalar ≠ 0 ∧
      ∀ state : Fin 2,
        probe state = scalar * (if state = 0 then 1 else w)

/-- An incompatible pair of product contractions shrinks an actual
right boundary using any supplied actual probe menu. -/
theorem caiFuIncompatibleContractions_actualShrink_of_menu
    (P : Presentation 2) {n : ℕ}
    (original : Fin 2 → (Fin n → Fin 2) → P.K)
    (firstTable secondTable : (Fin n → Fin 2) → P.K)
    (firstWeight secondWeight : P.K)
    (hdistinct : firstWeight ≠ secondWeight)
    (hfirst : ∀ bits, firstTable bits = original 0 bits +
      firstWeight * original 1 bits)
    (hsecond : ∀ bits, secondTable bits = original 0 bits +
      secondWeight * original 1 bits)
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hfailure : ¬ CaiFuCompatibleType firstTable secondTable)
    (hcard : 2 < n)
    (a b c : P.K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmenu : CaiFuActualFourWeightMenu P a b c)
    (hsource : (fun bits : Fin (n + 1) → Fin 2 =>
      original (bits 0) (fun tail => bits tail.succ)) ∈
        actualBoundaryValues P.palette (n + 1) (fun _ => false)) :
    ∃ reduced : (Fin n → Fin 2) → P.K,
      reduced ∈ actualBoundaryValues P.palette n
        (fun _ => false) ∧
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage reduced) := by
  have hcard' : 2 < Fintype.card (Fin n) := by simpa using hcard
  obtain ⟨removed, weight, hchoice, _, _, _, hnotProduct⟩ :=
    caiFuIncompatibleContractions_tailAtLeastThree_allWeightShrink
      P original firstTable secondTable firstWeight secondWeight
      hdistinct hfirst hsecond firstP secondP
      hfirstNonzero hsecondNonzero hfailure hcard'
      a b c hab hac hbc
  obtain ⟨probe, scalar, hprobe, hscalar, htable⟩ :=
    hmenu weight (Or.inr hchoice)
  have hactual := caiFuSelectedDeletion_scaledActual
    P n original removed weight scalar probe
    hsource hprobe htable
  have hnotProduct' : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuSelectedReducedTable P original removed weight)) := by
    exact hnotProduct (caiFuSelectedReducedOrder n removed)
  refine ⟨fun bits => scalar *
    caiFuSelectedReducedTable P original removed weight bits,
    hactual, ?_⟩
  intro hscaled
  exact hnotProduct' ((caiFuOneTableProductType_scale_iff
    P (caiFuSelectedReducedTable P original removed weight)
    scalar hscalar).mp hscaled)

/-- The compatible-primitive case already accepts an actual menu;
the incompatible case above accepts the same interface. -/
theorem caiFuHighArityActual_step_of_menu
    (P : Presentation 2) {n : ℕ}
    (original : Fin 2 → (Fin n → Fin 2) → P.K)
    (first second third : (Fin n → Fin 2) → P.K)
    (a b c : P.K)
    (hfirst : ∀ bits, first bits = original 0 bits + a * original 1 bits)
    (hsecond : ∀ bits, second bits = original 0 bits + b * original 1 bits)
    (hthird : ∀ bits, third bits = original 0 bits + c * original 1 bits)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcard : 2 < n)
    (hmenu : CaiFuActualFourWeightMenu P a b c)
    (hfirstProduct : FixedLanguageProductType P
      (caiFuOneTableLanguage first))
    (hsecondProduct : FixedLanguageProductType P
      (caiFuOneTableLanguage second))
    (hthirdProduct : FixedLanguageProductType P
      (caiFuOneTableLanguage third))
    (hnotProduct : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage (fun bits : Fin (n + 1) → Fin 2 =>
        original (bits 0) (fun port => bits port.succ))))
    (hsource : (fun bits : Fin (n + 1) → Fin 2 =>
      original (bits 0) (fun port => bits port.succ)) ∈
        actualBoundaryValues P.palette (n + 1) (fun _ => false)) :
    (∃ reduced : (Fin n → Fin 2) → P.K,
      reduced ∈ actualBoundaryValues P.palette n (fun _ => false) ∧
      ¬ FixedLanguageProductType P (caiFuOneTableLanguage reduced)) ∨
    (∃ matrix : Fin 2 → Fin 2 → P.K,
      (fun bits : Fin 2 → Fin 2 => matrix (bits 0) (bits 1)) ∈
        actualBoundaryValues P.palette 2 (fun _ => false) ∧
      ¬ FixedLanguageProductType P
        (SymPlGH.Problem.GraphMatrix.matrixLanguage matrix)) := by
  obtain ⟨hfirstNonzero, hsecondNonzero, hthirdNonzero,
    _, _, _, hrelation⟩ :=
    caiFuThreeContractions_prepared P original first second third
      a b c hab hac hbc hfirst hsecond hthird
      hfirstProduct hsecondProduct hthirdProduct hnotProduct
  have shrink
      (left right : (Fin n → Fin 2) → P.K)
      (leftWeight rightWeight : P.K)
      (hweights : leftWeight ≠ rightWeight)
      (hleft : ∀ bits, left bits = original 0 bits +
        leftWeight * original 1 bits)
      (hright : ∀ bits, right bits = original 0 bits +
        rightWeight * original 1 bits)
      (hleftNonzero : ∃ bits, left bits ≠ 0)
      (hrightNonzero : ∃ bits, right bits ≠ 0)
      (hleftProduct : FixedLanguageProductType P
        (caiFuOneTableLanguage left))
      (hrightProduct : FixedLanguageProductType P
        (caiFuOneTableLanguage right))
      (hfailure : ¬ CaiFuCompatibleType left right) :
      ∃ reduced : (Fin n → Fin 2) → P.K,
        reduced ∈ actualBoundaryValues P.palette n
          (fun _ => false) ∧
        ¬ FixedLanguageProductType P
          (caiFuOneTableLanguage reduced) := by
    let leftP : CaiFuPrimitivePresentation left := Classical.choice
      ((caiFuNonzeroProductType_iff_primitivePresentation
        P left hleftNonzero).mp hleftProduct)
    let rightP : CaiFuPrimitivePresentation right := Classical.choice
      ((caiFuNonzeroProductType_iff_primitivePresentation
        P right hrightNonzero).mp hrightProduct)
    exact caiFuIncompatibleContractions_actualShrink_of_menu
      P original left right leftWeight rightWeight
      hweights hleft hright leftP rightP
      hleftNonzero hrightNonzero hfailure hcard
      a b c hab hac hbc hmenu hsource
  by_cases hfirstSecond : CaiFuCompatibleType first second
  · by_cases hfirstThird : CaiFuCompatibleType first third
    · by_cases hsecondThird : CaiFuCompatibleType second third
      · obtain ⟨presentation, retained, anchor, initial, final,
          scale, _, _, hactual, hnotBinary⟩ :=
          caiFuCompatibleTypes_actualNonproductBinary_of_mem
            P original first second third a b c
            hfirst hsecond hfirstNonzero hsecondNonzero
            hthirdNonzero hfirstSecond hfirstThird hsecondThird
            hab hac hbc hrelation hnotProduct hmenu hsource
        let matrix : Fin 2 → Fin 2 → P.K := fun x y =>
          scale * caiFuPhysicalBinaryCore
            presentation.partition original retained
            anchor initial final x y
        exact Or.inr ⟨matrix, hactual, hnotBinary⟩
      · exact Or.inl (shrink second third b c hbc
          hsecond hthird hsecondNonzero hthirdNonzero
          hsecondProduct hthirdProduct hsecondThird)
    · exact Or.inl (shrink first third a c hac
        hfirst hthird hfirstNonzero hthirdNonzero
        hfirstProduct hthirdProduct hfirstThird)
  · exact Or.inl (shrink first second a b hab
      hfirst hsecond hfirstNonzero hsecondNonzero
      hfirstProduct hsecondProduct hfirstSecond)

/-- Every non-product actual right row of arity at least four
shrinks or yields a non-product binary using only actual probes. -/
theorem caiFuHighArityActual_step_unconditional_of_menu
    (P : Presentation 2) {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → P.K)
    (a b c : P.K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcard : 2 < n)
    (hmenu : CaiFuActualFourWeightMenu P a b c)
    (hsource : table ∈ actualBoundaryValues P.palette
      (n + 1) (fun _ => false))
    (hnotProduct : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    (∃ reduced : (Fin n → Fin 2) → P.K,
      reduced ∈ actualBoundaryValues P.palette n (fun _ => false) ∧
      ¬ FixedLanguageProductType P (caiFuOneTableLanguage reduced)) ∨
    (∃ matrix : Fin 2 → Fin 2 → P.K,
      (fun bits : Fin 2 → Fin 2 => matrix (bits 0) (bits 1)) ∈
        actualBoundaryValues P.palette 2 (fun _ => false) ∧
      ¬ FixedLanguageProductType P
        (SymPlGH.Problem.GraphMatrix.matrixLanguage matrix)) := by
  let original : Fin 2 → (Fin n → Fin 2) → P.K :=
    fun state suffix => table (Fin.cons state suffix)
  let first := caiFuFirstUnaryContraction table a
  let second := caiFuFirstUnaryContraction table b
  let third := caiFuFirstUnaryContraction table c
  have hordered :
      (fun bits : Fin (n + 1) → Fin 2 =>
        original (bits 0) (fun port => bits port.succ)) = table := by
    funext bits
    change table (Fin.cons (bits 0) (Fin.tail bits)) = table bits
    rw [Fin.cons_self_tail]
  have hsource' :
      (fun bits : Fin (n + 1) → Fin 2 =>
        original (bits 0) (fun port => bits port.succ)) ∈
        actualBoundaryValues P.palette (n + 1)
          (fun _ => false) := by
    rw [hordered]
    exact hsource
  have hnotProduct' : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage (fun bits : Fin (n + 1) → Fin 2 =>
        original (bits 0) (fun port => bits port.succ))) := by
    rw [hordered]
    exact hnotProduct
  have hfirst : ∀ bits,
      first bits = original 0 bits + a * original 1 bits :=
    fun _ => rfl
  have hsecond : ∀ bits,
      second bits = original 0 bits + b * original 1 bits :=
    fun _ => rfl
  have hthird : ∀ bits,
      third bits = original 0 bits + c * original 1 bits :=
    fun _ => rfl
  have cap (weight : P.K)
      (hweight : weight = 1 ∨ weight = a ∨
        weight = b ∨ weight = c)
      (hfailure : ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuFirstUnaryContraction table weight))) :
      ∃ reduced : (Fin n → Fin 2) → P.K,
        reduced ∈ actualBoundaryValues P.palette n
          (fun _ => false) ∧
        ¬ FixedLanguageProductType P
          (caiFuOneTableLanguage reduced) := by
    obtain ⟨probe, scalar, hprobe, hscalar, htable⟩ :=
      hmenu weight hweight
    have hactual := caiFuFirstContraction_scaledActual
      P table weight scalar probe hsource hprobe htable
    refine ⟨fun suffix => scalar *
      caiFuFirstUnaryContraction table weight suffix,
      hactual, ?_⟩
    intro hscaled
    exact hfailure ((caiFuOneTableProductType_scale_iff
      P (caiFuFirstUnaryContraction table weight)
      scalar hscalar).mp hscaled)
  by_cases hfirstProduct : FixedLanguageProductType P
      (caiFuOneTableLanguage first)
  · by_cases hsecondProduct : FixedLanguageProductType P
        (caiFuOneTableLanguage second)
    · by_cases hthirdProduct : FixedLanguageProductType P
          (caiFuOneTableLanguage third)
      · exact caiFuHighArityActual_step_of_menu P original
          first second third a b c hfirst hsecond hthird
          hab hac hbc hcard hmenu
          hfirstProduct hsecondProduct hthirdProduct
          hnotProduct' hsource'
      · exact Or.inl (cap c (Or.inr (Or.inr (Or.inr rfl)))
          hthirdProduct)
    · exact Or.inl (cap b (Or.inr (Or.inr (Or.inl rfl)))
        hsecondProduct)
  · exact Or.inl (cap a (Or.inr (Or.inl rfl))
      hfirstProduct)

end SymPlGH.Bridge
