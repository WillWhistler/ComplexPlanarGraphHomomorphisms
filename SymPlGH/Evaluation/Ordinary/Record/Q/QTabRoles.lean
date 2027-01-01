module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QTabLaws
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitCellsSplit
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QPinRoles

/-!
# The laws of the phase tables of the roles, the readers and the cups of the letters

Lemma 17.27 (Clifford summands; the conservation of the current of
type `X` along the closed paths).

The phase table of an atom at the marks of type `X` of its words has the laws of `QTabLaw` (`qTabLaw_phaseLocal`) when
its odd linear coefficients sit at ports of type `X`, its identity at bits holds and the numbers of ports of type `X`
at its output and its input have the same parity off the pinned atoms. Every role other than the odd fields and the odd
leaves has as many ports of type `X` at its output as at its input modulo two (`role_xBal`); the cup of a letter has
the identity at bits with zero coefficients when the generators of the typed `X` and its dual carry opposite signs
(`bitId_letterCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

namespace Ribbon

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)] (nb : Fin T.letters → ℕ)

/-- With unit coefficients, the coefficient list is all `true`. -/
theorem coefW_ones (f : ℕ → Fin 2) : ∀ (w : List (Fin T.letters)) (k : ℕ),
    (∀ j, k ≤ j → j < k + w.length → f j = 1) → coefW nb f w k = List.replicate (LabelProp.wordBits nb w) true
  | [], _, _ => rfl
  | x :: w, k, h => by
    simp only [coefW, LabelProp.wordBits, List.map_cons, List.sum_cons, List.replicate_add]
    rw [h k le_rfl (by simp), coefW_ones f w (k + 1) fun j h1 h2 => h j (by omega) (by simp at h2 ⊢; omega)]
    rfl

/-- The phase row of a role. -/
theorem phaseRow_eq (wo wi : List (Fin T.letters)) :
    coefW nb (posOut (wo := wo) (wi := wi) fun _ => (1 : Fin 2)) wo 0 ++
        coefW nb (posIn (wo := wo) (wi := wi) fun _ => (1 : Fin 2)) wi 0 =
      List.replicate (LabelProp.wordBits nb wo + LabelProp.wordBits nb wi) true := by
  rw [coefW_ones nb _ wo 0 fun j _ hj => by simp [posOut, show j < wo.length by omega],
    coefW_ones nb _ wi 0 fun j _ hj => by simp [posIn, show j < wi.length by omega], List.replicate_add]

/-- The dot product with all-true coefficients is the sum. -/
theorem listDot_ones : ∀ y : List (ZMod 2), listDot (List.replicate y.length true) y = y.sum
  | [] => rfl
  | c :: y => by simp [listDot, List.replicate_succ, listDot_ones y, SymPlGH.Core.boolToF2]

/-- The odd marks have one entry per bit. -/
theorem length_xMarks (w : List (Fin T.letters)) : (xMarks ρ nb w).length = LabelProp.wordBits nb w := by
  simp [xMarks, coefZ, length_coefW_sum]

/-- **The laws of the phase table of an atom** at the marks of type `X` of its words: its odd linear coefficients sit at
the ports of type `X` of its output, those at its input are even; off the pinned atoms its identity at bits holds and
its output and its input carry the same number of marks modulo two. -/
theorem qTabLaw_phaseLocal (wo wi : List (Fin T.letters)) (lin : Fin wo.length ⊕ Fin wi.length → Fin 4) (ν : Fin 4)
    (att : Fin wo.length ⊕ Fin wi.length → Fin 2) (κ off : Fin 2) (lo : ℕ → Fin 2) (P : Prop)
    (hlo : ∀ j, j < wo.length → (posOut lin j).val % 2 = (lo j).val) (hli : ∀ j, (posIn lin j).val % 2 = 0)
    (hlx : ∀ j, j < wo.length → lo j = 1 → qXf (QIsX ρ) wo j = 1)
    (hB : ¬ P → BitId ρ rS nb wo wi att lo)
    (hbal : ¬ P → (xMarks ρ nb wo).sum = (xMarks ρ nb wi).sum) :
    QTabLaw nb (qXi ρ rS) wo wi (xMarks ρ nb wo ++ xMarks ρ nb wi) (phaseLocal nb wo wi lin ν att κ off) P where
  odd := by
    refine (oddMarked_coef nb (posOut att) (fun p => qXf (QIsX ρ) wo p) (posOut lin) (fun j hj => ?_) wo 0).append
      (oddMarked_coef nb (posIn att) (fun p => qXf (QIsX ρ) wi p) (posIn lin) (fun j hj => ?_) wi 0)
    · by_cases hjl : j < wo.length
      · refine hlx j hjl ?_
        have h := hlo j hjl
        rw [hj] at h
        exact Fin.ext h.symm
      · simp [posOut, hjl] at hj
    · rw [hli j] at hj
      exact absurd hj (by decide)
  quad := rfl
  cons y hy hr := by
    have h := hr _ (List.mem_singleton_self _)
    simp only [phaseRow_eq, ← hy] at h
    exact conserves_of_ones nb wo y h
  lenM := by rw [List.length_append, length_xMarks, length_xMarks]
  lenA := by simp [phaseLocal, length_coefW_sum]
  lenR r hr := by
    rw [List.mem_singleton.mp hr]
    simp [length_coefW_sum]
  rows hp r hr := by
    rw [List.mem_singleton.mp hr]
    have hl : LabelProp.wordBits nb wo + LabelProp.wordBits nb wi = (xMarks ρ nb wo ++ xMarks ρ nb wi).length := by
      rw [List.length_append, length_xMarks, length_xMarks]
    rw [phaseRow_eq, hl, listDot_ones, List.sum_append, hbal hp]
    exact CharTwo.add_self_eq_zero _
  id hp := tabId_phaseLocal ρ rS nb wo wi lin ν att κ off lo hlo hli (hB hp)
  marks hp := by
    unfold Conserves
    rw [← length_xMarks ρ nb wo, List.take_left', List.drop_left']
    · exact hbal hp
    · rfl
    · rfl

/-- With zero coefficients, the coefficient list is all `false`. -/
theorem coefW_zeros (f : ℕ → Fin 2) (hf : ∀ j, f j = 0) : ∀ (w : List (Fin T.letters)) (k : ℕ),
    coefW nb f w k = List.replicate (LabelProp.wordBits nb w) false
  | [], _ => rfl
  | x :: w, k => by
    simp only [coefW, LabelProp.wordBits, List.map_cons, List.sum_cons, List.replicate_add]
    rw [hf k, coefW_zeros f hf w (k + 1)]
    rfl

/-- **A word without ports of type `X` carries no marks.** -/
theorem xMarks_sum_zero (w : List (Fin T.letters)) (hw : ∀ x ∈ w, ¬ QIsX ρ x) : (xMarks ρ nb w).sum = 0 := by
  have hf : ∀ j, qXf (QIsX ρ) w j = 0 := fun j => by
    unfold qXf
    split_ifs with h1 h2
    · exact absurd h2 (hw _ (List.getElem_mem h1))
    · rfl
    · rfl
  simp [xMarks, coefZ, coefW_zeros nb _ hf, SymPlGH.Core.boolToF2]

variable (hE : nb (ρ.letter .even) = 1) (hO : ∀ o, nb (ρ.letter (.odd o)) = 1)
  (hLn : ∀ r b, nb (ρ.letter (.line r b)) = 0)

include hE hO hLn in
/-- **The ports of type `X` of a role balance modulo two**: every role other than the odd fields and the odd leaves has
as many ports of type `X` at its output as at its input, modulo two. -/
theorem role_xBal (k : CompiledRole N W) (hk : ∀ r o, k ≠ .oddField r o ∧ k ≠ .oddLeaf r o) :
    (xMarks ρ nb ((k.output ρ.words).map ρ.letter)).sum = (xMarks ρ nb (k.input.map ρ.letter)).sum := by
  cases k with
  | oddField r o => exact absurd rfl (hk r o).1
  | oddLeaf r o => exact absurd rfl (hk r o).2
  | block w =>
    rw [xMarks_sum_zero ρ nb _ fun x hx => ?_, xMarks_sum_zero ρ nb _ fun x hx => ?_]
    · simp only [CompiledRole.input, List.map_cons, List.map_nil, List.mem_singleton] at hx
      rw [hx]
      exact not_qIsX_even ρ
    · simp only [CompiledRole.output, List.map_append, List.map_map, List.map_cons, List.map_nil, List.mem_append,
        List.mem_map, List.mem_singleton, Function.comp_apply] at hx
      rcases hx with ⟨ℓ, _, rfl⟩ | rfl
      · exact not_qIsX_line ρ _ _
      · exact not_qIsX_even ρ
  | _ =>
    simp [xMarks, coefZ, coefW, qXf, CompiledRole.output, CompiledRole.input, hE, hO, hLn, qIsX_odd,
      not_qIsX_even, not_qIsX_line, SymPlGH.Core.boolToF2, CharTwo.add_self_eq_zero]

/-- The odd parities of the linear coefficients of a role sit at ports of type `X`. -/
theorem roleLo_X (k : CompiledRole N W) (j : ℕ) (hj : j < ((k.output ρ.words).map ρ.letter).length)
    (h : roleLo k j = 1) : qXf (QIsX ρ) ((k.output ρ.words).map ρ.letter) j = 1 := by
  cases k <;> simp only [roleLo] at h <;> try exact absurd h (by decide)
  rename_i o
  by_cases h0 : j = 0
  · subst h0
    exact qXf_odd ρ _ 0 hj o rfl
  · simp [h0] at h

include hE hO hLn in
/-- **The identity of the cup of a letter at bits** with zero coefficients, when the generators of the typed `X` and its
dual carry opposite signs. -/
theorem bitId_letterCup [NeZero N] (hrS : ∀ b, rS (ρ.letter (.odd b)) = b) (x : CompiledLetter N) :
    BitId ρ rS nb [ρ.letter (CompiledLetter.dualL x), ρ.letter x] [] (fun _ => 0) (fun _ => 0) := by
  intro y hy hrow
  cases x with
  | even =>
    simp only [CompiledLetter.dualL, LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hE] at hy
    obtain ⟨a, b, rfl⟩ : ∃ a b, y = [a, b] := by
      match y, hy with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    simp [CompiledLetter.dualL, atomCut, atomCorr, xMarks, coefZ, coefW, attEffOf, LabelProp.wordBits, wcut, wcorr,
      posOut, posIn, qXf, qXi, hE, listDot, not_qIsX_even, SymPlGH.Core.boolToF2] at hrow ⊢
  | odd o =>
    simp only [CompiledLetter.dualL, LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hO] at hy
    obtain ⟨a, b, rfl⟩ : ∃ a b, y = [a, b] := by
      match y, hy with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    cases o <;>
    simp [CompiledLetter.dualL, atomCut, atomCorr, xMarks, coefZ, coefW, attEffOf, LabelProp.wordBits, wcut, wcorr,
      posOut, posIn, qXf, qXi, hO, listDot, qIsX_odd, hrS, SymPlGH.Core.boolToF2] at hrow ⊢ <;>
    (revert hrow; revert a b; decide)
  | line r d =>
    simp only [CompiledLetter.dualL, LabelProp.wordBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hLn] at hy
    obtain rfl : y = [] := List.eq_nil_of_length_eq_zero hy
    simp [atomCut, atomCorr, attEffOf, LabelProp.wordBits, wcut, wcorr, coefW, hLn, listDot]

/-- The odd marks vanish on words without odd letters. -/
alias xMarks_zero := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.mem_xMarks_zero

/-- The dot product with all-false coefficients is zero. -/
theorem listDot_falses : ∀ (n : ℕ) (y : List (ZMod 2)), listDot (List.replicate n false) y = 0
  | 0, _ => by simp [listDot]
  | n + 1, [] => rfl
  | n + 1, c :: y => by simp [listDot, List.replicate_succ, listDot_falses n y, SymPlGH.Core.boolToF2]

/-- **The identity at bits of an atom without ports of type `X`** with zero coefficients. -/
theorem bitId_noX (wo wi : List (Fin T.letters)) (ho : ∀ x ∈ wo, ¬ QIsX ρ x) (hi : ∀ x ∈ wi, ¬ QIsX ρ x) :
    BitId ρ rS nb wo wi (fun _ => 0) (fun _ => 0) := by
  intro y _ _
  have hm : ∀ c ∈ xMarks ρ nb wo ++ xMarks ρ nb wi, c = 0 := fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact xMarks_zero ρ nb wo ho c hc
    · exact xMarks_zero ρ nb wi hi c hc
  have hz : ∀ (w : List (Fin T.letters)) (k : ℕ), coefW nb (posOut (wo := wo) (wi := wi) fun _ => (0 : Fin 2)) w k =
      List.replicate (LabelProp.wordBits nb w) false := fun w k =>
    coefW_zeros nb _ (fun j => by simp [posOut]) w k
  have hz' : ∀ (w : List (Fin T.letters)) (k : ℕ), coefW nb (posIn (wo := wo) (wi := wi) fun _ => (0 : Fin 2)) w k =
      List.replicate (LabelProp.wordBits nb w) false := fun w k =>
    coefW_zeros nb _ (fun j => by simp [posIn]) w k
  have hz0 : ∀ (w : List (Fin T.letters)) (k : ℕ), coefW nb (fun _ => (0 : Fin 2)) w k =
      List.replicate (LabelProp.wordBits nb w) false := fun w k => coefW_zeros nb _ (fun _ => rfl) w k
  unfold atomCut atomCorr attEffOf
  rw [wcut_zero nb _ _ _ fun c hc => hm c (List.mem_of_mem_take hc),
    wcut_zero nb _ _ _ fun c hc => hm c (List.mem_of_mem_drop hc),
    wcorr_zero nb _ _ _ _ fun c hc => hm c (List.mem_of_mem_take hc),
    wcorr_zero nb _ _ _ _ fun c hc => hm c (List.mem_of_mem_drop hc), hz, hz', hz0, hz0,
    ← List.replicate_add, List.zipWith_replicate]
  simp only [Bool.xor_false, add_zero, min_self]
  exact (listDot_falses _ y).symm

/-- A letter that is not the letter of a compiled letter is its own dual. -/
theorem qDualLetter_of_not (a' : Fin T.letters) [NeZero T.letters] (h : ¬ ∃ x, ρ.letter x = a') :
    qDualLetter ρ a' = a' := by
  unfold qDualLetter
  exact dite_eq_right_of_eq_false (eq_false h)

/-- **The laws of a reflected table** at the reflected words, the marks of the two words exchanged. -/
theorem qTabLaw_reflect {wo wi : List (Fin T.letters)} {t : QLocal} {P : Prop}
    (h : QTabLaw nb (qXi ρ rS) wo wi (xMarks ρ nb wo ++ xMarks ρ nb wi) t P) :
    QTabLaw nb (qXi ρ rS) wi wo (xMarks ρ nb wi ++ xMarks ρ nb wo)
      (reflectLocal (LabelProp.wordBits nb wo) (LabelProp.wordBits nb wi) t) P := by
  have h' := QTabLaw.reflect nb _ h (by rw [← h.odd.1, h.lenA])
  rwa [List.drop_left' (length_xMarks ρ nb wo), List.take_left' (length_xMarks ρ nb wo)] at h'

section Atoms

variable (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)

/-- The attachment of a coupon atom is the attachment of its role. -/
theorem atomAtt_coupon (c : Fin T.signature.coupons) (r : TagRefs) :
    atomAtt ρ rS roleOf (Fin.castAdd T.letters c, r) = roleAtt ρ rS (roleOf c) _ _ := by
  unfold atomAtt
  rw [Fin.addCases_left]

/-- The attachment of a reader atom is the pair attachment of its letter. -/
theorem atomAtt_reader (x : Fin T.letters) (r : TagRefs) :
    atomAtt ρ rS roleOf (Fin.natAdd T.signature.coupons x, r) = pairAtt rS (QIsX ρ) _ _ false false 0 0 := by
  unfold atomAtt
  rw [Fin.addCases_right]

/-- An atom of a coupon without fixed twist has a role other than an odd field and an odd leaf. -/
theorem role_of_atomPin (uE : RefAtom (withReaders T.signature) → Fin 2 × Fin 2) (c : Fin T.signature.coupons)
    (r : TagRefs) (h : atomPin roleOf uE (Fin.castAdd T.letters c, r) = none) :
    ∀ r' o, roleOf c ≠ .oddField r' o ∧ roleOf c ≠ .oddLeaf r' o := by
  intro r' o
  constructor <;> intro hc <;> simp [atomPin, Fin.addCases_left, hc] at h

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (offK : Fin (withReaders T.signature).coupons → J₀ → J₀ → Fin 2)
  {D : ℕ} [NeZero D] (uC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)

end Atoms

section Cells

variable [NeZero T.letters] {G : Type} [CommGroup G] [DecidableEq G] {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (fwd : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → QLocal)
  (acc : ∀ k : Fin (withReaders T.signature).coupons, Config D → Path J₀ ((withReaders T.signature).input k) → Prop)
  (cupT : Fin T.letters → QLocal)

/-- **The laws of the cells of the bit tables** at the marks of type `X` of the words of the codes: from those of the
tables of the coupons and of the cups of the letters, through the added row of a rejected path and the reflection of a
reflected code. -/
theorem qTabLaw_bitCell (Pc : Fin ((withReaders T.signature).coupons + T.letters) → Prop)
    (hfwd : ∀ k τ l d, QTabLaw nb (qXi ρ rS) ((withReaders T.signature).output k) ((withReaders T.signature).input k)
      (xMarks ρ nb ((withReaders T.signature).output k) ++ xMarks ρ nb ((withReaders T.signature).input k))
      (fwd k τ l d) (Pc (Fin.castAdd T.letters k)))
    (hcup : ∀ a', QTabLaw nb (qXi ρ rS) [qDualLetter ρ a', a'] []
      (xMarks ρ nb [qDualLetter ρ a', a'] ++ xMarks ρ nb []) (cupT a') (Pc (Fin.natAdd _ a')))
    (b : Bool) (i : Fin ((withReaders T.signature).coupons + T.letters)) (τ : Config D) (l : J₀)
    (v₀ v₁ : LabVal D (1 + 2 * N)) :
    QTabLaw nb (qXi ρ rS) (qCodeWords ρ (b, i)).2 (qCodeWords ρ (b, i)).1
      (xMarks ρ nb (qCodeWords ρ (b, i)).2 ++ xMarks ρ nb (qCodeWords ρ (b, i)).1)
      (bitCell ρ tagTr lineR nb fwd acc cupT b i τ l v₀ v₁) (Pc i) := by
  have hF : QTabLaw nb (qXi ρ rS) (qCodeWords ρ (false, i)).2 (qCodeWords ρ (false, i)).1
      (xMarks ρ nb (qCodeWords ρ (false, i)).2 ++ xMarks ρ nb (qCodeWords ρ (false, i)).1)
      (bitFwdCell tagTr lineR fwd acc cupT i τ l v₀ v₁) (Pc i) := by
    induction i using Fin.addCases with
    | left k =>
      have hw : qCodeWords ρ (false, Fin.castAdd T.letters k) =
          ((withReaders T.signature).input k, (withReaders T.signature).output k) := by
        unfold qCodeWords
        rw [Fin.addCases_left]
        rfl
      rw [hw]
      unfold bitFwdCell
      rw [Fin.addCases_left]
      split_ifs
      · exact hfwd _ _ _ _
      · exact QTabLaw.contra nb _ (hfwd _ _ _ _)
    | right a' =>
      have hw : qCodeWords ρ (false, Fin.natAdd _ a') = ([], [qDualLetter ρ a', a']) := by
        unfold qCodeWords
        rw [Fin.addCases_right]
        rfl
      rw [hw]
      unfold bitFwdCell
      rw [Fin.addCases_right]
      exact hcup a'
  cases b
  · exact hF
  · have hw : qCodeWords ρ (true, i) = ((qCodeWords ρ (false, i)).2, (qCodeWords ρ (false, i)).1) := rfl
    rw [hw]
    exact qTabLaw_reflect ρ rS nb hF

end Cells

end Ribbon

namespace LabelProp

variable {n : ℕ} (μ : Fin n → ℕ) (nb : Fin n → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2)) (ξ : Fin n → ZMod 2)
  {A : Type} {inp out : A → List (Fin n)} (e : PExpr A inp out [] []) (offL : A → List (Option (Fin 2)))
  {Oc : Type} (tab : Oc → QLocal) (ocOf : A → Oc) (pinned : A → Prop)

open Classical in
/-- **The data of the closed paths from the laws of the local tables** (Lemma 17.27, Clifford summands): when the
table of every atom has the laws of `QTabLaw` at the marks of its slots, off its pinned atoms, and the slots are
consistent with the lengths of the ports, the closed paths are those without a pinned occurrence; the marks `χ` of the
occurrences are those of their slots. -/
def qXPathDataOfLaws (hT : ∀ a, QTabLaw nb ξ (out a) (inp a) (slotMarks offL a) (tab (ocOf a)) (pinned a))
    (hX : ∀ k k' v f, (v, none) ∈ occSlots nb e offL k → (v, some f) ∉ occSlots nb e offL k')
    (hlen : ∀ k, (portLocs nb e k).length = (offL (PExpr.atomOf e k)).length) (χ : POcc e → List (ZMod 2))
    (hχ : ∀ k, χ k = slotMarks offL (PExpr.atomOf e k)) :
    QXPathData nb e offL (qBitTableOf tab ocOf) χ :=
  qXPathDataOf (closed := fun p => ∀ k, xPathOf nb e offL k = p → ¬ pinned (PExpr.atomOf e k))
    (qBitTableOf tab ocOf) χ hχ hX hlen
    (fun k hc r hr => (hT _).rows (hc k rfl) r hr)
    (fun k y _ => by rw [hχ]; exact listDot_attEff _ _ _ y (hT _).odd)
    (fun k => (hT _).quad)
    (hker_closed_of_pat μ nb bx e offL (qBitTableOf tab ocOf) ξ _ hX hlen
      (fun k y hy hr => (hT _).cons y (by rw [hy]; exact length_portLocs nb e k) hr)
      (fun k hc => (hT _).marks (hc k rfl))
      (fun k hc y hy hr => (hT _).id (hc k rfl) y (by rw [hy]; exact length_portLocs nb e k) hr))

/-- A path is closed in the path data built from the table laws iff no atom whose path is `p` is
    pinned. -/
theorem qXPathDataOfLaws_closed (hT : ∀ a, QTabLaw nb ξ (out a) (inp a) (slotMarks offL a) (tab (ocOf a)) (pinned a))
    (hX : ∀ k k' v f, (v, none) ∈ occSlots nb e offL k → (v, some f) ∉ occSlots nb e offL k')
    (hlen : ∀ k, (portLocs nb e k).length = (offL (PExpr.atomOf e k)).length) (χ : POcc e → List (ZMod 2))
    (hχ : ∀ k, χ k = slotMarks offL (PExpr.atomOf e k)) (p : XPath nb e offL) :
    (qXPathDataOfLaws μ nb bx ξ e offL tab ocOf pinned hT hX hlen χ hχ).closed p ↔
      ∀ k, xPathOf nb e offL k = p → ¬ pinned (PExpr.atomOf e k) := Iff.rfl

/-- **A path that is not closed has a pinned occurrence**, the pinned atoms being those with a fixed twist. -/
theorem qXPathDataOfLaws_open (pinL : A → Option (Fin 2))
    (hT : ∀ a, QTabLaw nb ξ (out a) (inp a) (slotMarks offL a) (tab (ocOf a)) (pinL a ≠ none))
    (hX : ∀ k k' v f, (v, none) ∈ occSlots nb e offL k → (v, some f) ∉ occSlots nb e offL k')
    (hlen : ∀ k, (portLocs nb e k).length = (offL (PExpr.atomOf e k)).length) (χ : POcc e → List (ZMod 2))
    (hχ : ∀ k, χ k = slotMarks offL (PExpr.atomOf e k)) (p : XPath nb e offL)
    (hp : ¬ (qXPathDataOfLaws μ nb bx ξ e offL tab ocOf (fun a => pinL a ≠ none) hT hX hlen χ hχ).closed p) :
    ∃ k f, xPathOf nb e offL k = p ∧ pinL (PExpr.atomOf e k) = some f := by
  rw [qXPathDataOfLaws_closed] at hp
  push Not at hp
  obtain ⟨k, hk, hpin⟩ := hp
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hpin
  exact ⟨k, f, hk, hf⟩

end LabelProp

end SymPlGH.Evaluation.Ordinary.TypedRecord
