module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma217PhysicalSections
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAntipodalTraceStep

/-!
# Fourth-root ratios from affine sections

A supported word with a zero shares an affine section with the
vacuum. The all-one word shares a section with any other nonvacuum
word. The remaining two-point support retains its two coefficients
when unit equality traces remove pairs of ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

private theorem affine_complex_ratio_fourth
    (f : SymPlGH.Statement.Signature ℂ 2)
    (affine : IsCFGWBinaryAffine Complex.I f)
    (x y : Fin f.arity → Fin 2) (hx : f.table x ≠ 0) (hy : f.table y ≠ 0) :
    (f.table x / f.table y) ^ 4 = 1 := by
  obtain ⟨scale, rows, terms, table⟩ := affine
  have iFourth : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]
    norm_num
  have magnitude (word : Fin f.arity → Fin 2) (hn : f.table word ≠ 0) :
      (f.table word) ^ 4 = scale ^ 4 := by
    have inside : SymPlGH.GHStatement.BinaryAffineSupport rows word := by
      by_contra outside
      exact hn (by rw [table, ite_eq_right outside])
    rw [table, ite_eq_left inside, mul_pow]
    change scale ^ 4 * (Complex.I ^ _) ^ 4 = _
    rw [← pow_mul, Nat.mul_comm, pow_mul, iFourth, one_pow, mul_one]
  rw [div_pow, magnitude x hx, ← magnitude y hy, div_self (pow_ne_zero _ hy)]

/-- In the original field, two nonzero entries of a literal complex
affine table have the same fourth power. -/
theorem caiFuLiteralComplexAffine_nonzeroEntries_equal_fourthPower
    {K : Type} [Field K] {arity : ℕ} (embed : K →+* ℂ)
    (table : (Fin arity → Fin 2) → K)
    (affine : IsCFGWBinaryAffine Complex.I
      ((⟨arity, table⟩ : SymPlGH.Statement.Signature K 2).map embed))
    (x y : Fin arity → Fin 2) (hx : table x ≠ 0) (hy : table y ≠ 0) :
    table x ^ 4 = table y ^ 4 := by
  let sig := (⟨arity, table⟩ : SymPlGH.Statement.Signature K 2).map embed
  have xNonzero : sig.table x ≠ 0 := (map_ne_zero embed).mpr hx
  have yNonzero : sig.table y ≠ 0 := (map_ne_zero embed).mpr hy
  have ratio := affine_complex_ratio_fourth sig affine x y xNonzero yNonzero
  change (embed (table x) / embed (table y)) ^ 4 = 1 at ratio
  have denominator : embed (table y) ^ 4 ≠ 0 := pow_ne_zero _ ((map_ne_zero embed).mpr hy)
  rw [div_pow, div_eq_iff denominator, one_mul, ← map_pow, ← map_pow] at ratio
  exact embed.injective ratio

/-- A scaled right diagonal whose nonzero ratio lies outside the
fourth roots is outside the affine class. -/
theorem caiFuActualNonFourthDiagonal_nonaffine
    (P : Presentation 2)
    (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (scale ratio : P.K) (scaleNZ : scale ≠ 0) (ratioNZ : ratio ≠ 0) (notRoot : ratio ^ 4 ≠ 1)
    (capValue : ∀ x y : Fin 2, cap.sourceValue ![x,y] =
      if x = y then (if x = 0 then scale else scale * ratio) else 0) :
    ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P cap) := by
  intro affine
  let emb := presentationComplexEmbedding P
  have first : cap.sourceValue ![0,0] = scale := by simpa using capValue 0 0
  have last : cap.sourceValue ![1,1] = scale * ratio := by simpa using capValue 1 1
  have root := affine_complex_ratio_fourth (caiFuComplexBoundarySignature P cap) affine
    ![1,1] ![0,0]
    (show emb (cap.sourceValue ![1,1]) ≠ 0 by rw [last]; exact (map_ne_zero emb).mpr (mul_ne_zero scaleNZ ratioNZ))
    (show emb (cap.sourceValue ![0,0]) ≠ 0 by rw [first]; exact (map_ne_zero emb).mpr scaleNZ)
  change (emb (cap.sourceValue ![1,1]) / emb (cap.sourceValue ![0,0])) ^ 4 = 1 at root
  rw [last, first, ← map_div₀, mul_div_cancel_left₀ _ scaleNZ, ← map_pow, ← map_one emb] at root
  exact notRoot (emb.injective root)

private theorem caiFuActualAffineFibre_ratio_fourth
    (P : Presentation 2) (n : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (slot : Fin (n + 2)) (bit : Fin 2)
    (affine : IsCFGWBinaryAffine Complex.I (caiFuSelectedFibreSignature P n source slot bit))
    (x y : Fin (n + 2) → Fin 2) (fixedX : x slot = bit) (fixedY : y slot = bit)
    (hx : source.sourceValue x ≠ 0) (hy : source.sourceValue y ≠ 0) :
    (source.sourceValue x / source.sourceValue y) ^ 4 = 1 := by
  let emb := presentationComplexEmbedding P
  let f := caiFuSelectedFibreSignature P n source slot bit
  let e := caiFuSelectedRightFibreEquiv (n + 1) slot bit
  have read (word : {w : Fin (n + 2) → Fin 2 // w slot = bit}) :
      f.table (e.symm word) = emb (source.sourceValue word.val) :=
    congrArg (fun w => emb (source.sourceValue w)) (congrArg Subtype.val (e.apply_symm_apply word))
  have xNZ : f.table (e.symm ⟨x, fixedX⟩) ≠ 0 := (read _).symm ▸ (map_ne_zero emb).mpr hx
  have yNZ : f.table (e.symm ⟨y, fixedY⟩) ≠ 0 := (read _).symm ▸ (map_ne_zero emb).mpr hy
  have root := affine_complex_ratio_fourth f affine (e.symm ⟨x, fixedX⟩) (e.symm ⟨y, fixedY⟩) xNZ yNZ
  rw [read, read, ← map_div₀, ← map_pow, ← map_one emb] at root
  exact emb.injective root

private theorem some_different_bit {m : ℕ} (word : Fin m → Fin 2) (bit : Fin 2)
    (different : word ≠ fun _ => bit) : ∃ i, word i ≠ bit := by
  by_contra! constant
  exact different (funext constant)

/-- Affine sections force a common fourth power on all live entries
unless the support consists of one antipodal pair. The exceptional
pair may lie at any complementary words. -/
theorem caiFuActualAffineSections_commonFourth_or_antipodalPair
    (P : Presentation 2) (n : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (sections : ∀ slot bit, IsCFGWBinaryAffine Complex.I
      (caiFuSelectedFibreSignature P n source slot bit)) :
    (∃ common : P.K, ∀ word, source.sourceValue word ≠ 0 → source.sourceValue word ^ 4 = common ^ 4) ∨
      ∃ first second : Fin (n + 2) → Fin 2,
        source.sourceValue first ≠ 0 ∧ source.sourceValue second ≠ 0 ∧
        source.sourceValue first ^ 4 ≠ source.sourceValue second ^ 4 ∧
        (∀ i, first i ≠ second i) ∧
        (∀ word, source.sourceValue word ≠ 0 → word = first ∨ word = second) := by
  classical
  have sharedFourth {x y : Fin (n + 2) → Fin 2}
      (xLive : source.sourceValue x ≠ 0) (yLive : source.sourceValue y ≠ 0)
      (slot : Fin (n + 2)) (shared : x slot = y slot) :
      source.sourceValue x ^ 4 = source.sourceValue y ^ 4 := by
    have root := caiFuActualAffineFibre_ratio_fourth P n source slot (y slot)
      (sections slot (y slot)) x y shared rfl xLive yLive
    rw [div_pow, div_eq_iff (pow_ne_zero _ yLive), one_mul] at root
    exact root
  by_cases common : ∃ common : P.K, ∀ word, source.sourceValue word ≠ 0 → source.sourceValue word ^ 4 = common ^ 4
  · exact Or.inl common
  right
  have existsFirst : ∃ word, source.sourceValue word ≠ 0 := by
    by_contra! empty
    exact common ⟨0, fun word live => False.elim (live (empty word))⟩
  obtain ⟨first, firstLive⟩ := existsFirst
  have existsSecond : ∃ word, source.sourceValue word ≠ 0 ∧ source.sourceValue word ^ 4 ≠ source.sourceValue first ^ 4 := by
    by_contra! all
    exact common ⟨source.sourceValue first, all⟩
  obtain ⟨second, secondLive, defect⟩ := existsSecond
  have different (slot : Fin (n + 2)) : first slot ≠ second slot :=
    fun same => defect (sharedFourth firstLive secondLive slot same).symm
  refine ⟨first, second, firstLive, secondLive, Ne.symm defect, different, ?_⟩
  intro word live
  by_contra! third
  have unique : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b = c := by decide
  have firstCommon : ∃ slot, first slot = word slot := by
    by_contra! no
    exact third.2 (funext fun slot => unique (first slot) (word slot) (second slot) (no slot) (different slot))
  have secondCommon : ∃ slot, second slot = word slot := by
    by_contra! no
    exact third.1 (funext fun slot => unique (second slot) (word slot) (first slot) (no slot) (Ne.symm (different slot)))
  obtain ⟨i, sameI⟩ := firstCommon
  obtain ⟨j, sameJ⟩ := secondCommon
  exact defect ((sharedFourth secondLive live j sameJ).trans (sharedFourth firstLive live i sameI).symm)

/-- Every relative phase is a fourth root if the literal sections
are affine, except possibly when the whole support consists of the
vacuum and the all-one word. The exceptional ratio is explicit. -/
theorem caiFuActualAffineSections_fourthRoots_or_antipodal
    (P : Presentation 2) (n : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (vacuum : source.sourceValue (fun _ => 0) ≠ 0)
    (sections : ∀ slot bit, IsCFGWBinaryAffine Complex.I
      (caiFuSelectedFibreSignature P n source slot bit)) :
    (∀ word, source.sourceValue word ≠ 0 →
      (source.sourceValue word / source.sourceValue (fun _ => 0)) ^ 4 = 1) ∨
    ((∀ word, source.sourceValue word ≠ 0 → word = (fun _ => 0) ∨ word = (fun _ => 1)) ∧
      source.sourceValue (fun _ => 1) ≠ 0 ∧
      (source.sourceValue (fun _ => 1) / source.sourceValue (fun _ => 0)) ^ 4 ≠ 1) := by
  let zero : Fin (n + 2) → Fin 2 := fun _ => 0
  let one : Fin (n + 2) → Fin 2 := fun _ => 1
  have bitCases : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  have notTop (word : Fin (n + 2) → Fin 2) (present : source.sourceValue word ≠ 0)
      (different : word ≠ one) : (source.sourceValue word / source.sourceValue zero) ^ 4 = 1 := by
    obtain ⟨slot, notOne⟩ := some_different_bit word 1 different
    have atZero : word slot = 0 := (bitCases _).resolve_right notOne
    exact caiFuActualAffineFibre_ratio_fourth P n source slot 0 (sections slot 0)
      word zero atZero rfl present vacuum
  by_cases all : ∀ word, source.sourceValue word ≠ 0 →
      (source.sourceValue word / source.sourceValue zero) ^ 4 = 1
  · exact Or.inl all
  · push Not at all
    obtain ⟨word, present, notRoot⟩ := all
    have top : word = one := by
      by_contra different
      exact notRoot (notTop word present different)
    subst word
    refine Or.inr ⟨fun word presentWord => ?_, present, notRoot⟩
    by_contra! outside
    obtain ⟨slot, notZero⟩ := some_different_bit word 0 outside.1
    have atOne : word slot = 1 := (bitCases _).resolve_left notZero
    have near := notTop word presentWord outside.2
    have relative := caiFuActualAffineFibre_ratio_fourth P n source slot 1 (sections slot 1)
      one word rfl atOne present presentWord
    have product : source.sourceValue one / source.sourceValue zero =
        (source.sourceValue one / source.sourceValue word) * (source.sourceValue word / source.sourceValue zero) := by
      field_simp [presentWord, vacuum]
    rw [product, mul_pow, relative, near, mul_one] at notRoot
    exact notRoot rfl

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Unit equality caps contract an even two-point antipodal support
to its literal binary diagonal, with both original coefficients. -/
theorem caiFuActualAntipodalEven_exists_diagonal (k : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin (2 * k + 2) => false))
    (gate : CaiFuEvenParityGateResource palette 1)
    (support : ∀ word, source.sourceValue word ≠ 0 →
      word = (fun _ => 0) ∨ word = (fun _ => 1)) :
    ∃ diagonal : PaletteFormalBoundary palette (fun _ : Fin 2 => false),
      ∀ x y : Fin 2, diagonal.sourceValue ![x,y] =
        if x = y then (if x = 0 then source.sourceValue (fun _ => 0) else source.sourceValue (fun _ => 1)) else 0 := by
  induction k with
  | zero =>
    refine ⟨source, fun x y => ?_⟩
    have h01 : source.sourceValue ![0,1] = 0 := by
      by_contra present
      exact (by decide : ¬ ((![0,1] : Fin 2 → Fin 2) = (fun _ => 0) ∨ (![0,1] : Fin 2 → Fin 2) = (fun _ => 1))) (support _ present)
    have h10 : source.sourceValue ![1,0] = 0 := by
      by_contra present
      exact (by decide : ¬ ((![1,0] : Fin 2 → Fin 2) = (fun _ => 0) ∨ (![1,0] : Fin 2 → Fin 2) = (fun _ => 1))) (support _ present)
    have h00 : (![0,0] : Fin 2 → Fin 2) = (fun _ => 0) := by decide
    have h11 : (![1,1] : Fin 2 → Fin 2) = (fun _ => 1) := by decide
    fin_cases x <;> fin_cases y <;> simp [h01, h10, h00, h11]
  | succ k smaller =>
    let rest := caiFuActualHeadTrace (2 * k + 2) source gate.boundary
    have read := caiFuActualAntipodal_headTrace (2 * k + 2) (by omega)
      source gate (fun _ => 0) (fun _ => 1) (fun _ => by decide) support rfl
    obtain ⟨head0, head1, _, restSupport⟩ := read
    have value0 : rest.sourceValue (fun _ => 0) = source.sourceValue (fun _ => 0) := head0
    have value1 : rest.sourceValue (fun _ => 1) = source.sourceValue (fun _ => 1) := head1
    obtain ⟨diagonal, exactValue⟩ := smaller rest (fun word present => restSupport word present)
    exact ⟨diagonal, fun x y => by rw [exactValue, value0, value1]⟩


/-- With every literal section affine, an actual even source either
has fourth-root ratios throughout or has an actual non-fourth-root
diagonal obtained using the named left binary parity gate. -/
theorem caiFuActualEvenAffineSections_roots_or_diagonal
    (P : Presentation 2) (n : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (gate : CaiFuEvenParityGateResource P.palette 1)
    (vacuum : source.sourceValue (fun _ => 0) ≠ 0)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (sections : ∀ slot bit, IsCFGWBinaryAffine Complex.I
      (caiFuSelectedFibreSignature P n source slot bit)) :
    (∀ word, source.sourceValue word ≠ 0 →
      (source.sourceValue word / source.sourceValue (fun _ => 0)) ^ 4 = 1) ∨
    (∃ (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false)) (scale ratio : P.K),
      scale ≠ 0 ∧ ratio ≠ 0 ∧ ratio ^ 4 ≠ 1 ∧
      ∀ x y : Fin 2, cap.sourceValue ![x,y] =
        if x = y then (if x = 0 then scale else scale * ratio) else 0) := by
  rcases caiFuActualAffineSections_fourthRoots_or_antipodal P n source vacuum sections with roots | exceptional
  · exact Or.inl roots
  · obtain ⟨support, lastNZ, notRoot⟩ := exceptional
    have evenArity : (n + 2) % 2 = 0 := by
      by_contra oddArity
      apply lastNZ
      apply even
      simpa [booleanHammingWeight] using oddArity
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    obtain ⟨cap, read⟩ := caiFuActualAntipodalEven_exists_diagonal k source gate support
    let scale := source.sourceValue (fun _ => 0)
    let ratio := source.sourceValue (fun _ => 1) / scale
    refine Or.inr ⟨cap, scale, ratio, vacuum, div_ne_zero lastNZ vacuum, notRoot, fun x y => ?_⟩
    have recovered : scale * ratio = source.sourceValue (fun _ => 1) := by
      change scale * (source.sourceValue (fun _ => 1) / scale) = _
      rw [mul_comm, div_mul_cancel₀ _ vacuum]
    rw [read, recovered]

end SymPlGH.Bridge
