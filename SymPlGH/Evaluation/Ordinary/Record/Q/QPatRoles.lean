module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QPathLoc
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEffPhase

/-!
# The identities of the atoms at bits for the phase tables of the roles

At the blocks of type Q a left attachment contributes only a linear extra sign and a right attachment contributes
$(-1)^{td}$; at an exchange the ratio at $c=1$ to that at $c=0$ is a fixed sign, so its extra sign is
linear in $t$ as well (Lemma 17.27).

At the phase table of a role or a reader, with one bit on the even and odd letters and none on the lines, the marks
one at the bits of type `X` (`xMarks`) and the correction `qXi` one at the letters of type `X` signed on the left, the
local mixed term plus the correction at a homogeneous solution of the parity row is the effective attachment term
(`roleId_of`, `readerId`): the identity `hpat` of `hker_closed_of_pat` at the atoms of the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open SymPlGH.Evaluation.Odd.Record LabelProp

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)] (nb : Fin T.letters → ℕ)

/-- **The marks of the bits of type `X`** of a word. -/
def xMarks (w : List (Fin T.letters)) : List (ZMod 2) := coefZ nb (fun p => qXf (QIsX ρ) w p) w 0

/-- **The correction of a letter**: one at the letters of type `X` signed on the left. -/
def qXi (x : Fin T.letters) : ZMod 2 := if QIsX ρ x ∧ rS x = false then 1 else 0

/-- The effective attachment row of a phase table from its coefficients and the parities `lo` of its linear
coefficients at the output (those at the input being even). -/
def attEffOf (wo wi : List (Fin T.letters)) (att : Fin wo.length ⊕ Fin wi.length → Fin 2) (lo : ℕ → Fin 2) :
    List Bool :=
  List.zipWith xor (coefW nb (posOut att) wo 0 ++ coefW nb (posIn att) wi 0)
    (coefW nb lo wo 0 ++ coefW nb (fun _ => 0) wi 0)

/-- **The identity of an atom at bits**: at every homogeneous solution of the parity row, the local mixed term plus
the correction at the marks of type `X` is the effective attachment term. -/
def BitId (wo wi : List (Fin T.letters)) (att : Fin wo.length ⊕ Fin wi.length → Fin 2) (lo : ℕ → Fin 2) : Prop :=
  ∀ y : List (ZMod 2), y.length = LabelProp.wordBits nb wo + LabelProp.wordBits nb wi →
    listDot (coefW nb (posOut (wo := wo) (wi := wi) fun _ => 1) wo 0 ++
      coefW nb (posIn (wo := wo) (wi := wi) fun _ => 1) wi 0) y = 0 →
    atomCut nb wo wi y (xMarks ρ nb wo ++ xMarks ρ nb wi) +
        atomCorr nb (qXi ρ rS) wo wi y (xMarks ρ nb wo ++ xMarks ρ nb wi) =
      listDot (attEffOf nb wo wi att lo) y

variable (hE : nb (ρ.letter .even) = 1) (hO : ∀ o, nb (ρ.letter (.odd o)) = 1)
  (hLn : ∀ r b, nb (ρ.letter (.line r b)) = 0)

include hE hO hLn in
/-- The root role satisfies the bit identity, with zero bit pattern. -/
theorem bitId_root :
    BitId ρ rS nb [ρ.letter .even] [] (roleAtt ρ rS .root [ρ.letter .even] []) (fun _ => 0) := by
  intro y hy hrow
  simp only [LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hE, hO, hLn] at hy
  obtain ⟨a, rfl⟩ : ∃ a, y = [a] := by
    match y, hy with
    | [a], _ => exact ⟨a, rfl⟩
  simp [atomCut, atomCorr, xMarks, coefZ, coefW, attEffOf, LabelProp.wordBits, wcut, wcorr, prodAtt, capAtt,
    pairAtt, posAtt, posOut, posIn, qCoef, qXf, qXi, hE, hO, hLn, listDot, qIsX_odd, not_qIsX_even,
    not_qIsX_line, SymPlGH.Core.boolToF2,
    roleAtt] at hrow ⊢

include hE hO hLn in
/-- The copy role satisfies the bit identity, with zero bit pattern. -/
theorem bitId_copy :
    BitId ρ rS nb [ρ.letter .even, ρ.letter .even] [ρ.letter .even]
      (roleAtt ρ rS .copy _ _) (fun _ => 0) := by
  intro y hy hrow
  simp only [LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hE, hO, hLn] at hy
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, y = [a, b, c] := by
    match y, hy with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  simp [atomCut, atomCorr, xMarks, coefZ, coefW, attEffOf, LabelProp.wordBits, wcut, wcorr, prodAtt, capAtt,
    pairAtt, posAtt, posOut, posIn, qCoef, qXf, qXi, hE, hO, hLn, listDot, qIsX_odd, not_qIsX_even,
    not_qIsX_line, SymPlGH.Core.boolToF2,
    roleAtt] at hrow ⊢

include hE hO hLn in
/-- The counit role satisfies the bit identity, with zero bit pattern. -/
theorem bitId_counit :
    BitId ρ rS nb [] [ρ.letter .even] (roleAtt ρ rS .counit [] [ρ.letter .even]) (fun _ => 0) := by
  intro y hy hrow
  simp only [LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hE, hO, hLn] at hy
  obtain ⟨a, rfl⟩ : ∃ a, y = [a] := by
    match y, hy with
    | [a], _ => exact ⟨a, rfl⟩
  simp [atomCut, atomCorr, xMarks, coefZ, coefW, attEffOf, LabelProp.wordBits, wcut, wcorr, prodAtt, capAtt,
    pairAtt, posAtt, posOut, posIn, qCoef, qXf, qXi, hE, hO, hLn, listDot, qIsX_odd, not_qIsX_even,
    not_qIsX_line, SymPlGH.Core.boolToF2,
    roleAtt] at hrow ⊢

include hE hO hLn in
/-- The split role satisfies the bit identity, with zero bit pattern. -/
theorem bitId_split (o : Bool) :
    BitId ρ rS nb [ρ.letter (.odd o), ρ.letter .even] [ρ.letter (.odd o)]
      (roleAtt ρ rS (.split o) _ _) (fun _ => 0) := by
  intro y hy hrow
  simp only [LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hE, hO, hLn] at hy
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, y = [a, b, c] := by
    match y, hy with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  rcases hs0 : rS (ρ.letter (.odd o)) with _ | _ <;>
  simp [atomCut, atomCorr, xMarks, coefZ, coefW, attEffOf, LabelProp.wordBits, wcut, wcorr, prodAtt, capAtt,
    pairAtt, posAtt, posOut, posIn, qCoef, qXf, qXi, hE, hO, hLn, listDot, qIsX_odd, not_qIsX_even,
    not_qIsX_line, SymPlGH.Core.boolToF2,
    roleAtt, hs0] at hrow ⊢
  all_goals (revert hrow; revert a b c; decide)

include hE hO hLn in
/-- The cup role satisfies the bit identity, with zero bit pattern. -/
theorem bitId_cup (o : Bool) :
    BitId ρ rS nb [ρ.letter (.odd o), ρ.letter (.odd (!o))] [ρ.letter .even]
      (roleAtt ρ rS (.cup o) _ _) (fun _ => 0) := by
  intro y hy hrow
  simp only [LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hE, hO, hLn] at hy
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, y = [a, b, c] := by
    match y, hy with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  rcases hs0 : rS (ρ.letter (.odd o)) with _ | _ <;>
  rcases hs1 : rS (ρ.letter (.odd (!o))) with _ | _ <;>
  simp [atomCut, atomCorr, xMarks, coefZ, coefW, attEffOf, LabelProp.wordBits, wcut, wcorr, prodAtt, capAtt,
    pairAtt, posAtt, posOut, posIn, qCoef, qXf, qXi, hE, hO, hLn, listDot, qIsX_odd, not_qIsX_even,
    not_qIsX_line, SymPlGH.Core.boolToF2,
    roleAtt, hs0, hs1] at hrow ⊢
  all_goals (revert hrow; revert a b c; decide)

include hE hO hLn in
/-- The edge role satisfies the bit identity, with bit pattern `1` at position `0` and `0`
    elsewhere. -/
theorem bitId_edge (o : Bool) :
    BitId ρ rS nb [ρ.letter (.odd o)] [ρ.letter (.odd o)]
      (roleAtt ρ rS (.edge o) _ _) (fun k => if k = 0 then 1 else 0) := by
  intro y hy hrow
  simp only [LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hE, hO, hLn] at hy
  obtain ⟨a, b, rfl⟩ : ∃ a b, y = [a, b] := by
    match y, hy with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  rcases hs0 : rS (ρ.letter (.odd o)) with _ | _ <;>
  simp [atomCut, atomCorr, xMarks, coefZ, coefW, attEffOf, LabelProp.wordBits, wcut, wcorr, prodAtt, capAtt,
    pairAtt, posAtt, posOut, posIn, qCoef, qXf, qXi, hE, hO, hLn, listDot, qIsX_odd, not_qIsX_even,
    not_qIsX_line, SymPlGH.Core.boolToF2,
    roleAtt, hs0] at hrow ⊢
  all_goals (revert hrow; revert a b; decide)

include hE hO hLn in
/-- The cap role satisfies the bit identity, with zero bit pattern. -/
theorem bitId_cap (o : Bool) :
    BitId ρ rS nb [] [ρ.letter (.odd o), ρ.letter (.odd (!o))]
      (roleAtt ρ rS (.cap o) _ _) (fun _ => 0) := by
  intro y hy hrow
  simp only [LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hE, hO, hLn] at hy
  obtain ⟨a, b, rfl⟩ : ∃ a b, y = [a, b] := by
    match y, hy with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  rcases hs0 : rS (ρ.letter (.odd o)) with _ | _ <;>
  rcases hs1 : rS (ρ.letter (.odd (!o))) with _ | _ <;>
  simp [atomCut, atomCorr, xMarks, coefZ, coefW, attEffOf, LabelProp.wordBits, wcut, wcorr, prodAtt, capAtt,
    pairAtt, posAtt, posOut, posIn, qCoef, qXf, qXi, hE, hO, hLn, listDot, qIsX_odd, not_qIsX_even,
    not_qIsX_line, SymPlGH.Core.boolToF2,
    roleAtt, hs0, hs1] at hrow ⊢
  all_goals (revert hrow; revert a b; decide)

include hE hO hLn in
/-- The even field role satisfies the bit identity, with zero bit pattern. -/
theorem bitId_evenField (r : Fin N) :
    BitId ρ rS nb [ρ.letter .even] [ρ.letter (.line r false), ρ.letter .even]
      (roleAtt ρ rS (.evenField r) _ _) (fun _ => 0) := by
  intro y hy hrow
  simp only [LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hE, hO, hLn] at hy
  obtain ⟨a, b, rfl⟩ : ∃ a b, y = [a, b] := by
    match y, hy with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  simp [atomCut, atomCorr, xMarks, coefZ, coefW, attEffOf, LabelProp.wordBits, wcut, wcorr, prodAtt, capAtt,
    pairAtt, posAtt, posOut, posIn, qCoef, qXf, qXi, hE, hO, hLn, listDot, qIsX_odd, not_qIsX_even,
    not_qIsX_line, SymPlGH.Core.boolToF2,
    roleAtt] at hrow ⊢

include hE hO hLn in
/-- The odd field role satisfies the bit identity, with zero bit pattern. -/
theorem bitId_oddField (r : Fin N) (o : Bool) :
    BitId ρ rS nb [ρ.letter (.odd o)] [ρ.letter (.line r (!o)), ρ.letter .even]
      (roleAtt ρ rS (.oddField r o) _ _) (fun _ => 0) := by
  intro y hy hrow
  simp only [LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hE, hO, hLn] at hy
  obtain ⟨a, b, rfl⟩ : ∃ a b, y = [a, b] := by
    match y, hy with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  rcases hs0 : rS (ρ.letter (.odd o)) with _ | _ <;>
  simp [atomCut, atomCorr, xMarks, coefZ, coefW, attEffOf, LabelProp.wordBits, wcut, wcorr, prodAtt, capAtt,
    pairAtt, posAtt, posOut, posIn, qCoef, qXf, qXi, hE, hO, hLn, listDot, qIsX_odd, not_qIsX_even,
    not_qIsX_line, SymPlGH.Core.boolToF2,
    roleAtt, hs0] at hrow ⊢

include hE hO hLn in
/-- The odd leaf role satisfies the bit identity, with zero bit pattern. -/
theorem bitId_oddLeaf (r : Fin N) (o : Bool) :
    BitId ρ rS nb [] [ρ.letter (.line r o), ρ.letter (.odd o)]
      (roleAtt ρ rS (.oddLeaf r o) _ _) (fun _ => 0) := by
  intro y hy hrow
  simp only [LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hE, hO, hLn] at hy
  obtain ⟨a, rfl⟩ : ∃ a, y = [a] := by
    match y, hy with
    | [a], _ => exact ⟨a, rfl⟩
  rcases hs0 : rS (ρ.letter (.odd o)) with _ | _ <;>
  simp [atomCut, atomCorr, xMarks, coefZ, coefW, attEffOf, LabelProp.wordBits, wcut, wcorr, prodAtt, capAtt,
    pairAtt, posAtt, posOut, posIn, qCoef, qXf, qXi, hE, hO, hLn, listDot, qIsX_odd, not_qIsX_even,
    not_qIsX_line, SymPlGH.Core.boolToF2,
    roleAtt, hs0] at hrow ⊢
  all_goals (revert hrow; revert a; decide)

include hE hO hLn in
/-- The bit identity of the exchange role. -/
theorem bitId_exch (ℓ : LineLetter N) (o : Bool) :
    BitId ρ rS nb [ρ.letter (.odd o), ρ.letter (.line ℓ.1 ℓ.2)] [ρ.letter (.line ℓ.1 ℓ.2), ρ.letter (.odd o)]
      (roleAtt ρ rS (.exch ℓ o) _ _) (fun _ => 0) := by
  intro y hy hrow
  simp only [LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hE, hO, hLn] at hy
  obtain ⟨a, b, rfl⟩ : ∃ a b, y = [a, b] := by
    match y, hy with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  rcases hs0 : rS (ρ.letter (.odd o)) with _ | _ <;>
  simp [atomCut, atomCorr, xMarks, coefZ, coefW, attEffOf, LabelProp.wordBits, wcut, wcorr, prodAtt, capAtt,
    pairAtt, posAtt, posOut, posIn, qCoef, qXf, qXi, hE, hO, hLn, listDot, qIsX_odd, not_qIsX_even,
    not_qIsX_line, SymPlGH.Core.boolToF2,
    roleAtt, hs0] at hrow ⊢
  all_goals (revert hrow; revert a b; decide)

include hE hO hLn in
/-- The bit identity of the swap role. -/
theorem bitId_swap (ℓ ℓ' : LineLetter N) :
    BitId ρ rS nb [ρ.letter (.line ℓ'.1 ℓ'.2), ρ.letter (.line ℓ.1 ℓ.2)]
      [ρ.letter (.line ℓ.1 ℓ.2), ρ.letter (.line ℓ'.1 ℓ'.2)]
      (roleAtt ρ rS (.swap ℓ ℓ') _ _) (fun _ => 0) := by
  intro y hy hrow
  simp only [LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hE, hO, hLn] at hy
  obtain rfl : y = [] := List.eq_nil_of_length_eq_zero hy
  simp [atomCut, atomCorr, xMarks, coefZ, coefW, attEffOf, LabelProp.wordBits, wcut, wcorr, prodAtt, capAtt,
    pairAtt, posAtt, posOut, posIn, qCoef, qXf, qXi, hE, hO, hLn, listDot, qIsX_odd, not_qIsX_even,
    not_qIsX_line, SymPlGH.Core.boolToF2,
    roleAtt] at hrow ⊢

/-- With zero coefficients, every coefficient is `false`. -/
theorem mem_coefW_false (f : ℕ → Fin 2) (hf : ∀ k, f k = 0) :
    ∀ (w : List (Fin T.letters)) (k : ℕ), ∀ b ∈ coefW nb f w k, b = false
  | [], _, b, hb => by simp [coefW] at hb
  | x :: w, k, b, hb => by
    simp only [coefW, List.mem_append, List.mem_replicate] at hb
    rcases hb with ⟨-, rfl⟩ | hb
    · simp [hf k]
    · exact mem_coefW_false f hf w (k + 1) b hb

/-- The dot product with all-false coefficients is zero. -/
theorem listDot_false : ∀ (l : List Bool) (y : List (ZMod 2)), (∀ b ∈ l, b = false) → listDot l y = 0
  | [], _, _ => by simp [listDot]
  | _ :: _, [], _ => by simp [listDot]
  | b :: l, c :: y, h => by
    simp only [listDot, h b (List.mem_cons_self), listDot_false l y fun b hb => h b (List.mem_cons_of_mem _ hb)]
    simp [SymPlGH.Core.boolToF2]

/-- The xor of two all-false lists is all false. -/
theorem zipWith_xor_false : ∀ (l₁ l₂ : List Bool), (∀ b ∈ l₁, b = false) → (∀ b ∈ l₂, b = false) →
    ∀ b ∈ List.zipWith xor l₁ l₂, b = false
  | [], _, _, _, b, hb => by simp at hb
  | _ :: _, [], _, _, b, hb => by simp at hb
  | a :: l₁, c :: l₂, h₁, h₂, b, hb => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at hb
    rcases hb with rfl | hb
    · rw [h₁ a List.mem_cons_self, h₂ c List.mem_cons_self]
      rfl
    · exact zipWith_xor_false l₁ l₂ (fun b hb => h₁ b (List.mem_cons_of_mem _ hb))
        (fun b hb => h₂ b (List.mem_cons_of_mem _ hb)) b hb

/-- The odd flag vanishes on words without odd letters. -/
theorem qXf_zero (w : List (Fin T.letters)) (hw : ∀ x ∈ w, ¬ QIsX ρ x) (p : ℕ) : qXf (QIsX ρ) w p = 0 := by
  unfold qXf
  split_ifs with h h'
  · exact absurd h' (hw _ (List.getElem_mem h))
  · rfl
  · rfl

/-- The coefficient vanishes on words without odd letters. -/
theorem qCoef_zero (w : List (Fin T.letters)) (hw : ∀ x ∈ w, ¬ QIsX ρ x) (P : Bool) (m : ℕ) :
    qCoef rS (QIsX ρ) P w m = 0 := by
  unfold qCoef
  split_ifs with h h'
  · exact absurd h'.2 (hw _ (List.getElem_mem h))
  · rfl
  · rfl

/-- The odd marks vanish on words without odd letters. -/
theorem mem_xMarks_zero (w : List (Fin T.letters)) (hw : ∀ x ∈ w, ¬ QIsX ρ x) : ∀ c ∈ xMarks ρ nb w, c = 0 := by
  intro c hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
  rw [mem_coefW_false nb _ (qXf_zero ρ w hw) w 0 b hb]
  rfl

/-- **The identity without letters of type `X`**: with no marks, no attachments and even linear coefficients both
sides vanish. -/
theorem bitId_of_noX (wo wi : List (Fin T.letters)) (hwo : ∀ x ∈ wo, ¬ QIsX ρ x) (hwi : ∀ x ∈ wi, ¬ QIsX ρ x)
    (att : Fin wo.length ⊕ Fin wi.length → Fin 2) (hao : ∀ k, posOut att k = 0) (hai : ∀ k, posIn att k = 0) :
    BitId ρ rS nb wo wi att (fun _ => 0) := by
  intro y _ _
  have hm : ∀ c ∈ xMarks ρ nb wo ++ xMarks ρ nb wi, c = 0 := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact mem_xMarks_zero ρ nb wo hwo c hc
    · exact mem_xMarks_zero ρ nb wi hwi c hc
  rw [wcut_zero_atom nb _ _ _ _ hm, wcorr_zero_atom nb _ _ _ _ _ hm, add_zero, attEffOf]
  refine (listDot_false _ y (zipWith_xor_false _ _ ?_ ?_)).symm
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact mem_coefW_false nb _ hao wo 0 b hb
    · exact mem_coefW_false nb _ hai wi 0 b hb
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact mem_coefW_false nb _ (fun _ => rfl) wo 0 b hb
    · exact mem_coefW_false nb _ (fun _ => rfl) wi 0 b hb

/-- The output of a block role has no odd letter. -/
theorem block_noX (w : W) : ∀ x ∈ ((CompiledRole.block w).output ρ.words).map ρ.letter, ¬ QIsX ρ x := by
  intro x hx
  simp only [CompiledRole.output, List.map_append, List.map_map, List.mem_append, List.mem_map, List.mem_singleton,
    List.map_cons, List.map_nil, Function.comp] at hx
  rcases hx with ⟨ℓ, -, rfl⟩ | rfl
  · exact not_qIsX_line ρ ℓ.1 ℓ.2
  · exact not_qIsX_even ρ

/-- **The identity of a block.** -/
theorem bitId_block (w : W) :
    BitId ρ rS nb (((CompiledRole.block w).output ρ.words).map ρ.letter) ((CompiledRole.block w).input.map ρ.letter)
      (roleAtt ρ rS (.block w) _ _) (fun _ => 0) := by
  have hi : ∀ x ∈ (CompiledRole.block (N := N) w).input.map ρ.letter, ¬ QIsX ρ x := by
    simp [CompiledRole.input, not_qIsX_even]
  refine bitId_of_noX ρ rS nb _ _ (block_noX ρ w) hi _ (fun k => ?_) (fun k => ?_)
  · simp [roleAtt, pairAtt, posAtt, posOut, qCoef_zero ρ rS _ (block_noX ρ w), qCoef_zero ρ rS _ hi]
  · simp [roleAtt, pairAtt, posAtt, posIn]

/-- **The identity of a reader** of a letter with at most one bit. -/
theorem bitId_reader (x : Fin T.letters) (hx : nb x = 0 ∨ nb x = 1) :
    BitId ρ rS nb [x] [x] (pairAtt rS (QIsX ρ) [x] [x] false false 0 0) (fun _ => 0) := by
  intro y hy hrow
  rcases hx with h0 | h1
  · simp only [LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0] at hy
    obtain rfl : y = [] := List.eq_nil_of_length_eq_zero hy
    simp [atomCut, atomCorr, wcut, wcorr, attEffOf, listDot, LabelProp.wordBits]
  · simp only [LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1] at hy
    obtain ⟨a, b, rfl⟩ : ∃ a b, y = [a, b] := by
      match y, hy with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    by_cases hX : QIsX ρ x <;> rcases hs : rS x with _ | _ <;>
    simp [atomCut, atomCorr, xMarks, coefZ, coefW, attEffOf, LabelProp.wordBits, wcut, wcorr, pairAtt, posAtt,
      posOut, posIn, qCoef, qXf, qXi, h1, listDot, SymPlGH.Core.boolToF2, hX, hs] at hrow ⊢
    all_goals (revert hrow; revert a b; decide)

/-- The parities of the linear coefficients at the output of a role: one at the output of an edge. -/
def roleLo : CompiledRole N W → ℕ → Fin 2
  | .edge _ => fun k => if k = 0 then 1 else 0
  | _ => fun _ => 0

include hE hO hLn in
/-- **The identity of every role at bits** (Lemma 17.27, Clifford summands, the per-pattern check of the substitution
`c = c' + t`). -/
theorem role_bitId (k : CompiledRole N W) (wo wi : List (Fin T.letters)) (hwo : wo = (k.output ρ.words).map ρ.letter)
    (hwi : wi = k.input.map ρ.letter) : BitId ρ rS nb wo wi (roleAtt ρ rS k wo wi) (roleLo k) := by
  subst hwo hwi
  cases k with
  | root => exact bitId_root ρ rS nb hE hO hLn
  | copy => exact bitId_copy ρ rS nb hE hO hLn
  | counit => exact bitId_counit ρ rS nb hE hO hLn
  | split o => exact bitId_split ρ rS nb hE hO hLn o
  | cup o => exact bitId_cup ρ rS nb hE hO hLn o
  | edge o => exact bitId_edge ρ rS nb hE hO hLn o
  | cap o => exact bitId_cap ρ rS nb hE hO hLn o
  | evenField r => exact bitId_evenField ρ rS nb hE hO hLn r
  | oddField r o => exact bitId_oddField ρ rS nb hE hO hLn r o
  | oddLeaf r o => exact bitId_oddLeaf ρ rS nb hE hO hLn r o
  | exch ℓ o => exact bitId_exch ρ rS nb hE hO hLn ℓ o
  | swap ℓ ℓ' => exact bitId_swap ρ rS nb hE hO hLn ℓ ℓ'
  | block w => exact bitId_block ρ rS nb w

/-- Adding two even elements of `Fin 4` does not change the parity. -/
theorem par_add2 (e : Fin 4) (D b : Fin 2) : (e + 2 * f4 D + 2 * f4 b).val % 2 = e.val % 2 := by
  revert e D b
  decide

/-- Adding an even element of `Fin 4` does not change the parity. -/
theorem par_add1 (e : Fin 4) (D : Fin 2) : (e + 2 * f4 D).val % 2 = e.val % 2 := by
  revert e D
  decide

/-- Twice an element of `Fin 2` is even in `Fin 4`. -/
theorem par_two (D : Fin 2) : (2 * f4 D).val % 2 = 0 := by
  revert D
  decide

/-- A sum of two doubles is even in `Fin 4`. -/
theorem par_two2 (a b : Fin 2) : (2 * f4 a + 2 * f4 b).val % 2 = 0 := by
  revert a b
  decide

/-- The edge exponent is odd. -/
theorem par_edge (u : Fin 2) : (1 + 2 * f4 u).val % 2 = 1 := by
  revert u
  decide

/-- **The parities of the linear coefficients of a role** at the output are `roleLo`. -/
theorem roleLin_parOut (u : Fin 2 × Fin 2) (k : CompiledRole N W) (wo wi : List (Fin T.letters))
    (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) (off : Fin 2) (j : ℕ) (hj : j < wo.length) :
    (posOut (roleLin ρ rS u k wo wi δ off) j).val % 2 = (roleLo k j).val := by
  cases k <;> simp only [roleLin, roleLo, pairLin, posLin, posOut, hj, ↓reduceDIte] <;>
    by_cases h0 : j = 0 <;> simp [h0, par_add2, par_add1, par_two, par_edge, qEdgeExp, qLineExp] <;>
    (try split_ifs) <;> first | rfl | exact par_two2 _ _

/-- **The identity of a reader** at its words. -/
theorem bitId_reader' (x : Fin T.letters) (hx : nb x = 0 ∨ nb x = 1) (wo wi : List (Fin T.letters)) (hwo : wo = [x])
    (hwi : wi = [x]) : BitId ρ rS nb wo wi (pairAtt rS (QIsX ρ) wo wi false false 0 0) (fun _ => 0) := by
  subst hwo hwi
  exact bitId_reader ρ rS nb x hx

/-- The parities of a `Fin 4` coefficient list are the matching `Fin 2` coefficient list. -/
theorem coefW4_map_par (f : ℕ → Fin 4) (g : ℕ → Fin 2) :
    ∀ (w : List (Fin T.letters)) (k : ℕ), (∀ j, k ≤ j → j < k + w.length →
      decide ((f j).val % 2 = 1) = decide (g j = 1)) →
      (coefW4 nb f w k).map (fun l : Fin 4 => decide (l.val % 2 = 1)) = coefW nb g w k
  | [], _, _ => rfl
  | x :: w, k, h => by
    simp only [coefW4, coefW, List.map_append, List.map_replicate]
    rw [h k le_rfl (by simp), coefW4_map_par f g w (k + 1) fun j h1 h2 => h j (by omega) (by simp at h2 ⊢; omega)]

variable {A : Type} {inp out : A → List (Fin T.letters)}

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
