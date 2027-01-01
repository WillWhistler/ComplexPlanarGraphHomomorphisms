module

public import SymPlGH.Evaluation.Odd.Record.LegRoot
public import SymPlGH.Evaluation.Odd.Record.Cap.CapBlockFamily

/-!
# The masked records of closed expressions in the family of the code legs

Lemma 15.23 (a slot edge reversed by the new gap uses its inverse twist; the mirror
half of a doubled diagram), Lemma 13.27, Theorem 12.10 and Lemma 15.19.

A mask of positions inverts the slot permutations at the masked positions of the labels (`Expr.invAt`). The term
of a closed expression at the inverted labels is the reference tree with `Π_{g⁻¹}` at the masked edges, so as a
labelled map it is built by the node rules from the labelled resolution at the unmasked edges and the labelled
reversed resolution at the masked ones (`holds_term_invAt`). Its reading at the root is central, so it is one
member of the family of the code legs (`root_reading_of`, LegRoot): the record at the inverted labels, read on block
tuples, is zero or a member of the scaled family (`invRecord_mem_planarFamily`). On codes, inverting the labels
at masked positions of slot permutations is inverting the codes there (`codeTuple_invAt`), so the masked records
on legs lie in the family (`maskedRecordsInFamily_planarFamily`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape LabShape SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {G : Type} [Group G] {readers : Fin n → ℕ} {d : ℕ}

/-- A slot permutation, inverted when the flag is set. -/
def invIf (b : Bool) (g : G) : G := if b = true then g⁻¹ else g

/-- Inverting conditionally twice with the same flag is the identity. -/
theorem invIf_invIf (b : Bool) (g : G) : invIf b (invIf b g) = g := by
  cases b <;> simp [invIf]

/-- **The labels with the slot permutations at the masked positions inverted**, the positions counted in the
order of the codes. -/
def invAt : ∀ {u v : List (Fin n)} (e : Expr S u v), (ℕ → Bool) → Labels G readers e → Labels G readers e
  | _, _, coupon _, m, g => invIf (m 0) g
  | _, _, id _, m, g => invIf (m 0) g
  | _, _, read _, m, ℓ => (invIf (m 0) ℓ.1, ℓ.2)
  | _, _, comp f g, m, ℓ => (invIf (m 0) ℓ.1, invAt f (fun j => m (1 + j)) ℓ.2.1,
      invAt g (fun j => m (1 + arity f + j)) ℓ.2.2)
  | _, _, tensor f g, m, ℓ => (invIf (m 0) ℓ.1, invAt f (fun j => m (1 + j)) ℓ.2.1,
      invAt g (fun j => m (1 + arity f + j)) ℓ.2.2)

/-- Masked inversion of the labels of an expression is an involution. -/
theorem invAt_invAt : ∀ {u v : List (Fin n)} (e : Expr S u v) (m : ℕ → Bool) (ℓ : Labels G readers e),
    invAt e m (invAt e m ℓ) = ℓ
  | _, _, coupon _, m, g => invIf_invIf (m 0) g
  | _, _, id _, m, g => invIf_invIf (m 0) g
  | _, _, read _, m, ℓ => by
    change (invIf (m 0) (invIf (m 0) ℓ.1), ℓ.2) = ℓ
    rw [invIf_invIf]
  | _, _, comp f g, m, ℓ => by
    change (invIf (m 0) (invIf (m 0) ℓ.1), invAt f _ (invAt f _ ℓ.2.1), invAt g _ (invAt g _ ℓ.2.2)) = ℓ
    rw [invIf_invIf, invAt_invAt f, invAt_invAt g]
  | _, _, tensor f g, m, ℓ => by
    change (invIf (m 0) (invIf (m 0) ℓ.1), invAt f _ (invAt f _ ℓ.2.1), invAt g _ (invAt g _ ℓ.2.2)) = ℓ
    rw [invIf_invIf, invAt_invAt f, invAt_invAt g]

open Classical in
/-- The inversion of permutation codes: `code g ↦ code g⁻¹`, other values fixed. -/
def invCodeG (code : G ↪ Fin d) (c : Fin d) : Fin d :=
  match decodePerm code c with
  | some g => code g⁻¹
  | none => c

/-- On the code of a group element, `invCodeG` gives the code of its inverse. -/
theorem invCodeG_code (code : G ↪ Fin d) (g : G) : invCodeG code (code g) = code g⁻¹ := by
  unfold invCodeG
  rw [decodePerm_code]

/-- The code inversion `invCodeG` is an involution on codes. -/
theorem invCodeG_invCodeG (code : G ↪ Fin d) (c : Fin d) : invCodeG code (invCodeG code c) = c := by
  cases h : decodePerm code c with
  | none =>
    unfold invCodeG
    rw [h]
    simp only [h]
  | some g =>
    have hc := eq_of_decodePerm code h
    subst hc
    rw [invCodeG_code, invCodeG_code, inv_inv]

/-- The code of a conditionally inverted element is the conditionally inverted code. -/
theorem code_invIf (code : G ↪ Fin d) (b : Bool) (g : G) :
    code (invIf b g) = if b = true then invCodeG code (code g) else code g := by
  cases b <;> simp [invIf, invCodeG_code]

/-- **The codes of the inverted labels** are the codes with the permutation codes at the masked positions of
slot permutations inverted. -/
theorem encode_invAt_getElem (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (m : ℕ → Bool) (ℓ : Labels G readers e) (i : ℕ)
      (h1 : i < (encode code hr e (invAt e m ℓ)).length) (h2 : i < (encode code hr e ℓ).length)
      (h3 : i < (kindIdx e).length),
      (encode code hr e (invAt e m ℓ))[i] =
        if m i = true ∧ (kindIdx e)[i] = 0 then invCodeG code (encode code hr e ℓ)[i]
        else (encode code hr e ℓ)[i]
  | _, _, coupon _, m, g, i, h1, h2, h3 => by
    have hi : i = 0 := by simp [encode] at h1; omega
    subst hi
    change code (invIf (m 0) g) = _
    rw [code_invIf]
    simp [encode, kindIdx]
  | _, _, id _, m, g, i, h1, h2, h3 => by
    have hi : i = 0 := by simp [encode] at h1; omega
    subst hi
    change code (invIf (m 0) g) = _
    rw [code_invIf]
    simp [encode, kindIdx]
  | _, _, read a, m, ℓ, i, h1, h2, h3 => by
    have hi : i = 0 ∨ i = 1 := by simp [encode] at h1; omega
    rcases hi with rfl | rfl
    · change code (invIf (m 0) ℓ.1) = _
      rw [code_invIf]
      simp [encode, kindIdx]
    · simp [encode, kindIdx, invAt]
  | _, _, comp f g, m, ℓ, i, h1, h2, h3 => by
    cases i with
    | zero =>
      change code (invIf (m 0) ℓ.1) = _
      rw [code_invIf]
      simp [encode, kindIdx]
    | succ i =>
      have lf := length_encode code hr f ℓ.2.1
      have lf' := length_encode code hr f (invAt f (fun j => m (1 + j)) ℓ.2.1)
      have kf := length_kindIdx f
      simp only [encode, kindIdx, invAt, List.getElem_cons_succ]
      by_cases hi : i < arity f
      · simp only [List.getElem_append, lf, lf', kf, hi, ↓reduceDIte]
        rw [encode_invAt_getElem code hr f _ ℓ.2.1 i (by omega) (by omega) (by omega)]
        simp only [Nat.add_comm 1 i]
      · simp only [List.getElem_append, lf, lf', kf, hi, ↓reduceDIte]
        have hg := encode_invAt_getElem code hr g (fun j => m (1 + arity f + j)) ℓ.2.2 (i - arity f)
        rw [hg]
        have e1 : 1 + arity f + (i - arity f) = i + 1 := by omega
        rw [e1]
  | _, _, tensor f g, m, ℓ, i, h1, h2, h3 => by
    cases i with
    | zero =>
      change code (invIf (m 0) ℓ.1) = _
      rw [code_invIf]
      simp [encode, kindIdx]
    | succ i =>
      have lf := length_encode code hr f ℓ.2.1
      have lf' := length_encode code hr f (invAt f (fun j => m (1 + j)) ℓ.2.1)
      have kf := length_kindIdx f
      simp only [encode, kindIdx, invAt, List.getElem_cons_succ]
      by_cases hi : i < arity f
      · simp only [List.getElem_append, lf, lf', kf, hi, ↓reduceDIte]
        rw [encode_invAt_getElem code hr f _ ℓ.2.1 i (by omega) (by omega) (by omega)]
        simp only [Nat.add_comm 1 i]
      · simp only [List.getElem_append, lf, lf', kf, hi, ↓reduceDIte]
        have hg := encode_invAt_getElem code hr g (fun j => m (1 + arity f + j)) ℓ.2.2 (i - arity f)
        rw [hg]
        have e1 : 1 + arity f + (i - arity f) = i + 1 := by omega
        rw [e1]

/-- The mask of positions of a tuple, extended by `false`. -/
def maskNat {e : Expr S [] []} (mask : Fin (arity e) → Bool) (j : ℕ) : Bool :=
  if h : j < arity e then mask ⟨j, h⟩ else false

/-- **On codes, the inverted labels are the masked codes**, the masked positions being slot permutations. -/
theorem codeTuple_invAt (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) (e : Expr S [] [])
    (mask : Fin (arity e) → Bool) (hmask : ∀ i, mask i = true → kindAt e i = 0) (ℓ : Labels G readers e) :
    codeTuple code hr e (invAt e (maskNat mask) ℓ) =
      fun i => if mask i = true then invCodeG code (codeTuple code hr e ℓ i) else codeTuple code hr e ℓ i := by
  funext i
  have h3 : i.val < (kindIdx e).length := by rw [length_kindIdx]; exact i.isLt
  simp only [codeTuple, List.get_eq_getElem]
  rw [encode_invAt_getElem code hr e _ ℓ i.val (by rw [length_encode]; exact i.isLt)
    (by rw [length_encode]; exact i.isLt) h3]
  have hm : maskNat mask i.val = mask i := by simp [maskNat, i.isLt]
  rw [hm]
  by_cases hi : mask i = true
  · have hk := hmask i hi
    simp only [kindAt, List.get_eq_getElem, Fin.val_cast] at hk
    simp [hi, hk]
  · simp [hi]

/-- **The record on masked tuples is the record at the inverted labels on tuples.** -/
theorem tupleRecord_masked [Fintype G] {𝕜 : Type} [AddCommMonoid 𝕜] (code : G ↪ Fin d)
    (hr : ∀ a, readers a ≤ d) (e : Expr S [] []) (mask : Fin (arity e) → Bool)
    (hmask : ∀ i, mask i = true → kindAt e i = 0) (F : Labels G readers e → 𝕜) (z : Fin (arity e) → Fin d) :
    tupleRecord code F (fun i => if mask i = true then invCodeG code (z i) else z i) =
      tupleRecord code (fun ℓ => F (invAt e (maskNat mask) ℓ)) z := by
  classical
  rw [tupleRecord_eq_sum code hr, tupleRecord_eq_sum code hr]
  let σ : Labels G readers e ≃ Labels G readers e :=
    ⟨invAt e (maskNat mask), invAt e (maskNat mask), invAt_invAt e _, invAt_invAt e _⟩
  refine Finset.sum_equiv σ (fun ℓ => ?_) (fun ℓ _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change codeTuple code hr e ℓ = _ ↔ codeTuple code hr e (invAt e (maskNat mask) ℓ) = z
    rw [codeTuple_invAt code hr e mask hmask]
    constructor
    · intro h
      funext i
      rw [h]
      by_cases hi : mask i = true
      · simp [hi, invCodeG_invCodeG]
      · simp [hi]
    · intro h
      funext i
      rw [← h]
      by_cases hi : mask i = true
      · simp [hi, invCodeG_invCodeG]
      · simp [hi]
  · change F ℓ = F (invAt e (maskNat mask) (invAt e (maskNat mask) ℓ))
    rw [invAt_invAt]

end Expr

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

section Masked

variable {q d : ℕ} (CL : RecordCodeLegs R laws q) (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- The labelled resolution, inverted when the flag is set, holds in the calculus of code legs: `Π_g` by the
labelled resolution, `Π_{g⁻¹}` by the labelled reversed resolution. -/
theorem holds_resolution_invIf {X : LegGens R q} (b : Bool) :
    (legCalculus R laws CL X).Holds (σ := .perm) (s := .prod .ref .ref) (t := .prod .ref .ref)
      fun g => R.resolution (Expr.invIf b g) := by
  cases b
  · exact ⟨CL.res, PlanarHolds.res, fun g => (CL.res_block g).symm, fun u hu => CL.res_off u hu⟩
  · exact ⟨CL.resRev, PlanarHolds.resRev, fun g => (CL.resRev_block g).symm,
      fun u hu => CL.resRev_off u hu⟩

/-- The term of the record at fixed labels. -/
abbrev recTerm {u v : List (Fin R.letters)} (e : Expr R.signature u v) :
    Expr.Labels R.Perms R.readerCount e → Matrix (R.Reg × WordIdx R.letterDim v)
      ((R.Reg × R.Reg) × WordIdx R.letterDim u) L.K :=
  Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat R.resolution R.readerCount
    R.wordReader e

/-- **The term at the inverted labels is a labelled map of the code legs** (Lemma 15.23: the mirror half reads
`Π_{g⁻¹}` from the legs of `g`). -/
theorem holds_term_invAt {X : LegGens R q} :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (m : ℕ → Bool),
    (legCalculus R laws CL X).Holds (σ := e.labelShape) (s := .prod (.prod .ref .ref) (.word u))
      (t := .prod .ref (.word v))
      ((fun ℓ => recTerm R laws e (Expr.invAt e m ℓ)) ∘ Expr.labelsEquiv R.Perms R.readerCount e)
  | _, _, Expr.coupon k, m => by
    have hR := (legCalculus R laws CL X).kron_one (w := R.signature.input k)
      (holds_resolution_invIf R laws CL (m 0))
    exact (legCalculus R laws CL X).const_mul ((legCalculus R laws CL X).holds_completion
      (sY := .word (R.signature.input k)) (sV := .word (R.signature.output k)) (R.regAlgebra laws)
      (legCalculus_base R laws CL RecordBase.mul) _ _
      (legCalculus_base R laws CL (RecordBase.passage _)) (legCalculus_base R laws CL (RecordBase.passageInv _))
      (legCalculus_base R laws CL (RecordBase.coupon k))) hR
  | _, _, Expr.id w, m => by
    have hR := (legCalculus R laws CL X).kron_one (w := w) (holds_resolution_invIf R laws CL (m 0))
    exact (legCalculus R laws CL X).const_mul ((legCalculus R laws CL X).holds_completion
      (sY := .word w) (sV := .word w) (R.regAlgebra laws)
      (legCalculus_base R laws CL RecordBase.mul) _ _
      (legCalculus_base R laws CL (RecordBase.passage _)) (legCalculus_base R laws CL (RecordBase.passageInv _))
      (legCalculus R laws CL X).one) hR
  | _, _, Expr.read a, m => by
    have hR := (legCalculus R laws CL X).kron_one (w := [a]) (holds_resolution_invIf R laws CL (m 0))
    have hX := (legCalculus R laws CL X).holds_leftExtend (sV := .word [a]) (sY := .word [a]) (R.regAlgebra laws)
      (legCalculus_base R laws CL RecordBase.mul)
      (show (legCalculus R laws CL X).Holds (σ := .reader a) (s := .prod .ref (.word [a]))
          (t := .prod .ref (.word [a])) (R.wordReader a) from
        ⟨CL.rd a, PlanarHolds.rd a, fun i => (CL.rd_block a i).symm, fun u hu => CL.rd_off a u hu⟩)
    exact (legCalculus R laws CL X).relabel (LabShape.Rearr.comm .perm (.reader a))
      ((legCalculus R laws CL X).mul hX hR)
  | _, _, Expr.comp (u := u) (v := v) (w := w) f g, m => by
    have hf := holds_term_invAt (X := X) f (fun j => m (1 + j))
    have hg := holds_term_invAt (X := X) g (fun j => m (1 + Expr.arity f + j))
    have hR := (legCalculus R laws CL X).kron_one (w := u) (holds_resolution_invIf R laws CL (m 0))
    have hX := (legCalculus R laws CL X).holds_compNode (sW := .word w) (sV := .word v) (sY := .word u)
      (R.regAlgebra laws) (legCalculus_base R laws CL RecordBase.unit) hg hf
    exact (legCalculus R laws CL X).relabel ((LabShape.Rearr.comm .perm (.prod f.labelShape g.labelShape)).trans
      (LabShape.Rearr.congr (LabShape.Rearr.comm f.labelShape g.labelShape) (LabShape.Rearr.refl .perm)))
      ((legCalculus R laws CL X).mul hX hR)
  | _, _, Expr.tensor (u := u) (v := v) (u' := u') (v' := v') f g, m => by
    have hf := holds_term_invAt (X := X) f (fun j => m (1 + j))
    have hg := holds_term_invAt (X := X) g (fun j => m (1 + Expr.arity f + j))
    have hR := (legCalculus R laws CL X).kron_one (w := u ++ u') (holds_resolution_invIf R laws CL (m 0))
    have hX := (legCalculus R laws CL X).holds_tensorNode (sY := .word u) (sY' := .word u') (sV := .word v)
      (wV' := v') (R.regAlgebra laws) (legCalculus_base R laws CL RecordBase.unit)
      (legCalculus_base R laws CL RecordBase.mul) _ (legCalculus_base R laws CL (RecordBase.passage u))
      (legCalculus_base R laws CL (RecordBase.passageInv u)) hf hg
    have hS := (legCalculus R laws CL X).mul_const ((legCalculus R laws CL X).const_mul
      (legCalculus_base R laws CL (RecordBase.appendRows v v')) hX)
      (legCalculus_base R laws CL (RecordBase.appendCols u u'))
    rw [← funext fun ℓ => submatrix_eq_mul _ _ _] at hS
    exact (legCalculus R laws CL X).relabel (LabShape.Rearr.comm .perm (.prod f.labelShape g.labelShape))
      ((legCalculus R laws CL X).mul hS hR)

include hr in
/-- **The record at the inverted labels lies in the scaled family on block tuples** (for Lemma 15.23). -/
theorem invRecord_mem_planarFamily (e : Expr R.signature [] []) (m : ℕ → Bool)
    (X : LegGens R q := fun _ => False) :
    blockRecord (CL.termWidth e) (CL.termBlocks code e)
        (Expr.tupleRecord code fun ℓ => R.recordOf laws e (Expr.invAt e m ℓ)) = 0 ∨
      blockRecord (CL.termWidth e) (CL.termBlocks code e)
        (Expr.tupleRecord code fun ℓ => R.recordOf laws e (Expr.invAt e m ℓ)) ∈
        (planarFamily R laws CL X).scaled.functions (∑ j, CL.termWidth e j) := by
  obtain ⟨f, reading⟩ := root_reading_of R laws CL code hr e _ (holds_term_invAt R laws CL (X := X) e m)
    (fun x => R.rootValue_term_central laws e _)
  have key := TermGadgets.RootReading.eq_blockRecord (CL.termBlocks_injective code e) reading
  have e1 : (fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
      (((fun ℓ => recTerm R laws e (Expr.invAt e m ℓ)) ∘ Expr.labelsEquiv R.Perms R.readerCount e)
        ((Expr.labelsEquiv R.Perms R.readerCount e).symm ℓ))) =
      fun ℓ => R.recordOf laws e (Expr.invAt e m ℓ) := by
    funext ℓ
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  rw [e1] at key
  exact key ▸ reading.member

/-- The record's code inversion `invCode` agrees with the expression-level code inversion
`invCodeG`. -/
theorem invCode_eq_invCodeG (c : Fin d) : R.invCode code c = Expr.invCodeG code c := by
  unfold RecordDatum.invCode Expr.invCodeG
  rcases Expr.decodePerm code c with _ | g
  · rfl
  · rfl

include hr in
/-- **The masked record on legs is the record at the inverted labels on block tuples.** -/
theorem maskedLegRecord_eq (D : Expr R.signature [] []) (mask : Fin (Expr.arity D) → Bool)
    (hmask : ∀ i, mask i = true → Expr.kindShape (Expr.kindAt D i) = LabShape.perm) :
    R.maskedLegRecord laws code CL D mask = blockRecord (CL.termWidth D) (CL.termBlocks code D)
      (Expr.tupleRecord code fun ℓ => R.recordOf laws D (Expr.invAt D (Expr.maskNat mask) ℓ)) := by
  have hk : ∀ i, mask i = true → Expr.kindAt D i = 0 := by
    intro i hi
    have h := hmask i hi
    revert h
    refine Fin.cases (motive := fun κ => Expr.kindShape κ = LabShape.perm → κ = 0) (fun _ => rfl)
      (fun a h => ?_) (Expr.kindAt D i)
    simp at h
  unfold RecordDatum.maskedLegRecord
  congr 1
  funext z
  simp only [invCode_eq_invCodeG]
  exact Expr.tupleRecord_masked code hr D mask hk _ z

include hr in
/-- **The masked records of closed expressions lie in the family of the code legs** (Lemma 15.23: the
mirror half reads the reversed resolution; Lemma 15.19). -/
theorem maskedRecordsInFamily_planarFamily (X : LegGens R q := fun _ => False) :
    R.MaskedRecordsInFamily laws code CL (planarFamily R laws CL X) := by
  intro D mask hmask
  rw [maskedLegRecord_eq R laws CL code hr D mask hmask]
  exact invRecord_mem_planarFamily R laws CL code hr D _ X

end Masked

end SymPlGH.Evaluation.Odd.Record
