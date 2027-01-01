module

public import SymPlGH.Algorithm.Bands.CodedStep
public import Mathlib.Data.Nat.Bits
public import SymPlGH.Util.SharedFacts

/-!
# Products and powers of addresses of a function program

Section 14, a complete turn repeated `k` times reconstructed at once: the powers `T_A^j` of the
function of a winner are written by squaring. On a function program, the address of a product `p * y` with `p` absent
for one (`fpMulL`, `fpMulR`, for lists `fpMulLs`, `fpMulRs`), and of a power `x ^ k` written by squaring from the
leading bit, absent for `k = 0` (`fpPow`): their functions are the products and the power (`fpMulL_eval`,
`fpMulLs_spec`, `fpPow_spec`), and they write a node per product and two per bit.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## The bits of a number from the leading one -/

/-- The binary digits of a nonzero number are its lowest bit followed by the digits of its half. -/
alias bits_cons_of_ne := SymPlGH.Shared.bits_of_ne

/-- The number read from bits, most significant first. -/
def ofBitsMsb (m : ℕ) (bs : List Bool) : ℕ := bs.foldl (fun m b => 2 * m + b.toNat) m

/-- **The bits of a number, read from the leading one, give the number.** -/
theorem ofBitsMsb_bits : ∀ n : ℕ, ofBitsMsb 0 n.bits.reverse = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hn : n = 0
  · subst hn
    rfl
  · unfold ofBitsMsb at ih ⊢
    rw [bits_cons_of_ne hn, List.reverse_cons, List.foldl_append, ih (n / 2) (by omega), List.foldl_cons,
      List.foldl_nil]
    by_cases h : n % 2 = 1
    · simp only [h, decide_true, Bool.toNat_true]
      omega
    · simp only [h, decide_false, Bool.toNat_false]
      omega

variable {B : Type}

/-! ## Products -/

/-- **The address of `p * y`**, `p` absent for one: a composite node written unless `p` is absent. -/
def fpMulL (fp : List (FnNode B)) (p : Option ℕ) (y : ℕ) : List (FnNode B) × ℕ :=
  match p with
  | none => (fp, y)
  | some p => (fp ++ [.comp p y], fp.length)

/-- **The address of `y * p`**, `p` absent for one. -/
def fpMulR (fp : List (FnNode B)) (y : ℕ) (p : Option ℕ) : List (FnNode B) × ℕ :=
  match p with
  | none => (fp, y)
  | some p => (fp ++ [.comp y p], fp.length)

/-- **Products on the left of a list**: the address of `p * y` for each entry `(p, y)`, in order. -/
def fpMulLs (fp : List (FnNode B)) : List (Option ℕ × ℕ) → List (FnNode B) × List ℕ
  | [] => (fp, [])
  | x :: xs => ((fpMulLs (fpMulL fp x.1 x.2).1 xs).1, (fpMulL fp x.1 x.2).2 :: (fpMulLs (fpMulL fp x.1 x.2).1 xs).2)

/-- **Products on the right of a list**: the address of `y * p` for each entry `(y, p)`, in order. -/
def fpMulRs (fp : List (FnNode B)) : List (ℕ × Option ℕ) → List (FnNode B) × List ℕ
  | [] => (fp, [])
  | x :: xs => ((fpMulRs (fpMulR fp x.1 x.2).1 xs).1, (fpMulR fp x.1 x.2).2 :: (fpMulRs (fpMulR fp x.1 x.2).1 xs).2)

/-! ## Powers -/

/-- One bit of a power by squaring, most significant first: the power squared, then multiplied by `x` on a one. -/
def fpPowBit (x : ℕ) (q : List (FnNode B) × Option ℕ) (bit : Bool) : List (FnNode B) × Option ℕ :=
  let d : List (FnNode B) × Option ℕ := match q.2 with
    | none => (q.1, none)
    | some p => (q.1 ++ [.comp p p], some q.1.length)
  if bit then ((fpMulR d.1 x d.2).1, some (fpMulR d.1 x d.2).2) else d

/-- **The power `x ^ k` of an address**, by squaring from the leading bit; absent for `k = 0`. -/
def fpPow (fp : List (FnNode B)) (x k : ℕ) : List (FnNode B) × Option ℕ :=
  k.bits.reverse.foldl (fpPowBit x) (fp, none)

/-! ## The programs grow -/

/-- An absent address or one below a bound. -/
def OptLt (o : Option ℕ) (n : ℕ) : Prop := ∀ p ∈ o, p < n

/-- An optional address bounded by `n` is bounded by every `m ≥ n`. -/
theorem OptLt.mono {o : Option ℕ} {n m : ℕ} (h : OptLt o n) (hm : n ≤ m) : OptLt o m :=
  fun p hp => Nat.lt_of_lt_of_le (h p hp) hm

/-- The absent address is below every bound. -/
theorem optLt_none (n : ℕ) : OptLt none n := fun _ hp => absurd hp (by simp)

/-- The left multiplication step only appends nodes to the function program. -/
theorem fpMulL_ext (fp : List (FnNode B)) (p : Option ℕ) (y : ℕ) : ∃ e, (fpMulL fp p y).1 = fp ++ e := by
  cases p with
  | none => exact ⟨[], by simp [fpMulL]⟩
  | some p => exact ⟨_, rfl⟩

/-- The right multiplication step only appends nodes to the function program. -/
theorem fpMulR_ext (fp : List (FnNode B)) (y : ℕ) (p : Option ℕ) : ∃ e, (fpMulR fp y p).1 = fp ++ e := by
  cases p with
  | none => exact ⟨[], by simp [fpMulR]⟩
  | some p => exact ⟨_, rfl⟩

/-- The result address of the left multiplication step lies within the extended program. -/
theorem fpMulL_lt {fp : List (FnNode B)} {p : Option ℕ} {y : ℕ} (hy : y < fp.length) :
    (fpMulL fp p y).2 < (fpMulL fp p y).1.length := by
  cases p with
  | none => exact hy
  | some p => simp [fpMulL]

/-- The result address of the right multiplication step lies within the extended program. -/
theorem fpMulR_lt {fp : List (FnNode B)} {y : ℕ} {p : Option ℕ} (hy : y < fp.length) :
    (fpMulR fp y p).2 < (fpMulR fp y p).1.length := by
  cases p with
  | none => exact hy
  | some p => simp [fpMulR]

/-- The left product program extends the function program. -/
theorem fpMulLs_ext (fp : List (FnNode B)) : ∀ xs : List (Option ℕ × ℕ), ∃ e, (fpMulLs fp xs).1 = fp ++ e
  | [] => ⟨[], by simp [fpMulLs]⟩
  | x :: xs => by
      obtain ⟨e1, h1⟩ := fpMulL_ext fp x.1 x.2
      obtain ⟨e2, h2⟩ := fpMulLs_ext (fpMulL fp x.1 x.2).1 xs
      exact ⟨e1 ++ e2, by rw [fpMulLs, h2, h1, List.append_assoc]⟩

/-- The right product program extends the function program. -/
theorem fpMulRs_ext (fp : List (FnNode B)) : ∀ xs : List (ℕ × Option ℕ), ∃ e, (fpMulRs fp xs).1 = fp ++ e
  | [] => ⟨[], by simp [fpMulRs]⟩
  | x :: xs => by
      obtain ⟨e1, h1⟩ := fpMulR_ext fp x.1 x.2
      obtain ⟨e2, h2⟩ := fpMulRs_ext (fpMulR fp x.1 x.2).1 xs
      exact ⟨e1 ++ e2, by rw [fpMulRs, h2, h1, List.append_assoc]⟩

/-- A function program extended by appended nodes is at least as long. -/
theorem le_length_of_ext {fp fp' : List (FnNode B)} (h : ∃ e, fp' = fp ++ e) : fp.length ≤ fp'.length := by
  obtain ⟨e, rfl⟩ := h
  simp

/-- One square-and-multiply step extends the function program. -/
theorem fpPowBit_ext (x : ℕ) (q : List (FnNode B) × Option ℕ) (bit : Bool) :
    ∃ e, (fpPowBit x q bit).1 = q.1 ++ e := by
  obtain ⟨l, o⟩ := q
  cases o with
  | none =>
      cases bit
      · exact ⟨[], by simp [fpPowBit]⟩
      · obtain ⟨e, he⟩ := fpMulR_ext l x none
        exact ⟨e, by simp only [fpPowBit, ↓reduceIte]; exact he⟩
  | some p =>
      cases bit
      · exact ⟨_, rfl⟩
      · obtain ⟨e, he⟩ := fpMulR_ext (l ++ [.comp p p]) x (some l.length)
        exact ⟨[.comp p p] ++ e, by simp only [fpPowBit, ↓reduceIte]; rw [he, List.append_assoc]⟩

/-- One square-and-multiply step keeps addresses below the program length. -/
theorem fpPowBit_lt {x : ℕ} {q : List (FnNode B) × Option ℕ} (hx : x < q.1.length) (hq : OptLt q.2 q.1.length)
    (bit : Bool) : OptLt (fpPowBit x q bit).2 (fpPowBit x q bit).1.length := by
  obtain ⟨l, o⟩ := q
  simp only at hx hq
  cases o with
  | none =>
      cases bit
      · exact optLt_none _
      · intro p hp
        simp only [fpPowBit, ↓reduceIte, Option.mem_def, Option.some.injEq] at hp
        rw [← hp]
        exact fpMulR_lt hx
  | some p =>
      cases bit
      · intro p' hp'
        simp only [fpPowBit, Bool.false_eq_true, ↓reduceIte, Option.mem_def, Option.some.injEq] at hp'
        simp [fpPowBit, ← hp']
      · intro p' hp'
        simp only [fpPowBit, ↓reduceIte, Option.mem_def, Option.some.injEq] at hp'
        rw [← hp']
        exact fpMulR_lt (by simp; omega)

/-- The bit steps of the power construction only append nodes to the function program. -/
theorem foldl_fpPowBit_ext (x : ℕ) : ∀ (bs : List Bool) (q : List (FnNode B) × Option ℕ),
    ∃ e, (bs.foldl (fpPowBit x) q).1 = q.1 ++ e
  | [], q => ⟨[], by simp⟩
  | b :: bs, q => by
      obtain ⟨e1, h1⟩ := fpPowBit_ext x q b
      obtain ⟨e2, h2⟩ := foldl_fpPowBit_ext x bs (fpPowBit x q b)
      exact ⟨e1 ++ e2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩

/-- The result address of the bit steps of the power construction lies within the extended program. -/
theorem foldl_fpPowBit_lt {x : ℕ} : ∀ (bs : List Bool) (q : List (FnNode B) × Option ℕ), x < q.1.length →
    OptLt q.2 q.1.length → OptLt (bs.foldl (fpPowBit x) q).2 (bs.foldl (fpPowBit x) q).1.length
  | [], _, _, hq => hq
  | b :: bs, q, hx, hq => by
      rw [List.foldl_cons]
      refine foldl_fpPowBit_lt bs _ ?_ (fpPowBit_lt hx hq b)
      exact Nat.lt_of_lt_of_le hx (le_length_of_ext (fpPowBit_ext x q b))

/-- The power program extends the function program. -/
theorem fpPow_ext (fp : List (FnNode B)) (x k : ℕ) : ∃ e, (fpPow fp x k).1 = fp ++ e := by
  unfold fpPow
  exact foldl_fpPowBit_ext x _ (fp, none)

/-- The address returned by the power program lies below the new program length. -/
theorem fpPow_lt {fp : List (FnNode B)} {x : ℕ} (hx : x < fp.length) (k : ℕ) :
    OptLt (fpPow fp x k).2 (fpPow fp x k).1.length := by
  unfold fpPow
  exact foldl_fpPowBit_lt _ (fp, none) hx (optLt_none _)

/-! ## The functions of the products and powers -/

section Eval

variable {V : Type} (ι : B → V → V)

/-- **The function of an address**, one for an absent address. -/
def codeEv (fp : List (FnNode B)) : Option ℕ → Function.End V
  | none => 1
  | some p => endOf (fnEval ι fp p)

/-- Appending nodes to a function program does not change the value of an address already in it. -/
theorem codeEv_append {fp : List (FnNode B)} {o : Option ℕ} (h : OptLt o fp.length) (e : List (FnNode B)) :
    codeEv ι (fp ++ e) o = codeEv ι fp o := by
  cases o with
  | none => rfl
  | some p => exact congrArg endOf (fnEval_append ι fp e (h p rfl))

/-- A compatible extension of a function program does not change the value of an address already in
    it. -/
theorem codeEv_ext {fp fp' : List (FnNode B)} {o : Option ℕ} (h : OptLt o fp.length) (he : ∃ e, fp' = fp ++ e) :
    codeEv ι fp' o = codeEv ι fp o := by
  obtain ⟨e, rfl⟩ := he
  exact codeEv_append ι h e

/-- Appending nodes to a function program does not change the function of an existing address. -/
theorem fnEval_ext {fp fp' : List (FnNode B)} {y : ℕ} (h : y < fp.length) (he : ∃ e, fp' = fp ++ e) :
    fnEval ι fp' y = fnEval ι fp y := by
  obtain ⟨e, rfl⟩ := he
  exact fnEval_append ι fp e h

/-- The left multiplication step computes the product of the optional prefix and the value at `y`. -/
theorem fpMulL_eval (fp : List (FnNode B)) (p : Option ℕ) (y : ℕ) :
    endOf (fnEval ι (fpMulL fp p y).1 (fpMulL fp p y).2) = codeEv ι fp p * endOf (fnEval ι fp y) := by
  cases p with
  | none => exact (one_mul _).symm
  | some p =>
      show endOf (fnEval ι (fp ++ [.comp p y]) fp.length) = endOf (fnEval ι fp p) * endOf (fnEval ι fp y)
      exact fnEval_comp_mul ι fp p y

/-- The right multiplication step computes the product of the value at `y` and the optional suffix. -/
theorem fpMulR_eval (fp : List (FnNode B)) (y : ℕ) (p : Option ℕ) :
    endOf (fnEval ι (fpMulR fp y p).1 (fpMulR fp y p).2) = endOf (fnEval ι fp y) * codeEv ι fp p := by
  cases p with
  | none => exact (mul_one _).symm
  | some p =>
      show endOf (fnEval ι (fp ++ [.comp y p]) fp.length) = endOf (fnEval ι fp y) * endOf (fnEval ι fp p)
      exact fnEval_comp_mul ι fp y p

/-- Extension of function programs by appended nodes is transitive. -/
theorem ext_trans {fp0 fp fp' : List (FnNode B)} (h : ∃ e, fp = fp0 ++ e) (h' : ∃ e, fp' = fp ++ e) :
    ∃ e, fp' = fp0 ++ e := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨e', rfl⟩ := h'
  exact ⟨e ++ e', by rw [List.append_assoc]⟩

/-- **The products on the left of a list**: every address below the final program, with the product of the functions
of its entry, read in any program that the starting one extends. -/
theorem fpMulLs_spec (fp0 : List (FnNode B)) : ∀ (fp : List (FnNode B)) (xs : List (Option ℕ × ℕ)),
    (∃ e, fp = fp0 ++ e) → (∀ x ∈ xs, OptLt x.1 fp0.length ∧ x.2 < fp0.length) →
      List.Forall₂ (fun x r => r < (fpMulLs fp xs).1.length ∧
        endOf (fnEval ι (fpMulLs fp xs).1 r) = codeEv ι fp0 x.1 * endOf (fnEval ι fp0 x.2)) xs (fpMulLs fp xs).2
  | _, [], _, _ => List.Forall₂.nil
  | fp, x :: xs, h0, h => by
      have hx := h x List.mem_cons_self
      have hle0 := le_length_of_ext h0
      have hext := fpMulL_ext fp x.1 x.2
      have hext2 := fpMulLs_ext (fpMulL fp x.1 x.2).1 xs
      have hlt := fpMulL_lt (p := x.1) (Nat.lt_of_lt_of_le hx.2 hle0)
      have ih := fpMulLs_spec fp0 (fpMulL fp x.1 x.2).1 xs (ext_trans h0 hext)
        fun y hy => h y (List.mem_cons_of_mem _ hy)
      refine List.Forall₂.cons ⟨Nat.lt_of_lt_of_le hlt (le_length_of_ext hext2), ?_⟩ ih
      show endOf (fnEval ι (fpMulLs (fpMulL fp x.1 x.2).1 xs).1 (fpMulL fp x.1 x.2).2) = _
      rw [fnEval_ext ι hlt hext2, fpMulL_eval ι,
        codeEv_ext ι hx.1 h0, fnEval_ext ι hx.2 h0]

/-- **The products on the right of a list.** -/
theorem fpMulRs_spec (fp0 : List (FnNode B)) : ∀ (fp : List (FnNode B)) (xs : List (ℕ × Option ℕ)),
    (∃ e, fp = fp0 ++ e) → (∀ x ∈ xs, x.1 < fp0.length ∧ OptLt x.2 fp0.length) →
      List.Forall₂ (fun x r => r < (fpMulRs fp xs).1.length ∧
        endOf (fnEval ι (fpMulRs fp xs).1 r) = endOf (fnEval ι fp0 x.1) * codeEv ι fp0 x.2) xs (fpMulRs fp xs).2
  | _, [], _, _ => List.Forall₂.nil
  | fp, x :: xs, h0, h => by
      have hx := h x List.mem_cons_self
      have hle0 := le_length_of_ext h0
      have hext := fpMulR_ext fp x.1 x.2
      have hext2 := fpMulRs_ext (fpMulR fp x.1 x.2).1 xs
      have hlt := fpMulR_lt (p := x.2) (Nat.lt_of_lt_of_le hx.1 hle0)
      have ih := fpMulRs_spec fp0 (fpMulR fp x.1 x.2).1 xs (ext_trans h0 hext)
        fun y hy => h y (List.mem_cons_of_mem _ hy)
      refine List.Forall₂.cons ⟨Nat.lt_of_lt_of_le hlt (le_length_of_ext hext2), ?_⟩ ih
      show endOf (fnEval ι (fpMulRs (fpMulR fp x.1 x.2).1 xs).1 (fpMulR fp x.1 x.2).2) = _
      rw [fnEval_ext ι hlt hext2, fpMulR_eval ι,
        codeEv_ext ι hx.2 h0, fnEval_ext ι hx.1 h0]

/-- One bit of a power: from the function `X ^ m`, the function `X ^ (2 m + bit)`. -/
theorem fpPowBit_eval {x : ℕ} {q : List (FnNode B) × Option ℕ} (hx : x < q.1.length) (hq : OptLt q.2 q.1.length)
    (bit : Bool) {m : ℕ} {X : Function.End V} (hX : endOf (fnEval ι q.1 x) = X) (hm : codeEv ι q.1 q.2 = X ^ m) :
    codeEv ι (fpPowBit x q bit).1 (fpPowBit x q bit).2 = X ^ (2 * m + bit.toNat) := by
  obtain ⟨l, o⟩ := q
  simp only at hx hq hX hm
  have hsq : ∀ p, o = some p →
      endOf (fnEval ι (l ++ [.comp p p]) l.length) = X ^ (2 * m) := fun p hp => by
    rw [fnEval_comp_mul, pow_mul', pow_two]
    have : endOf (fnEval ι l p) = X ^ m := by rw [← hm, hp]; rfl
    rw [this]
  cases o with
  | none =>
      have hX1 : X ^ m = 1 := hm.symm
      cases bit
      · show (1 : Function.End V) = _
        simp only [Bool.toNat_false, Nat.add_zero, pow_mul', hX1, one_pow]
      · show endOf (fnEval ι l x) = _
        rw [Bool.toNat_true, pow_succ, pow_mul', hX1, one_pow, one_mul, hX]
  | some p =>
      cases bit
      · show endOf (fnEval ι (l ++ [FnNode.comp p p]) l.length) = _
        rw [hsq p rfl, Bool.toNat_false, Nat.add_zero]
      · show endOf (fnEval ι (l ++ [FnNode.comp p p] ++ [FnNode.comp x l.length]) (l ++ [FnNode.comp p p]).length) =
          _
        rw [fnEval_comp_mul, fnEval_append ι l _ hx, hsq p rfl, hX, Bool.toNat_true, pow_succ']

/-- The bit steps of the power construction compute the corresponding power of the value at `x`. -/
theorem foldl_fpPowBit_eval {x : ℕ} {X : Function.End V} : ∀ (bs : List Bool) (q : List (FnNode B) × Option ℕ)
    (m : ℕ), x < q.1.length → OptLt q.2 q.1.length → endOf (fnEval ι q.1 x) = X → codeEv ι q.1 q.2 = X ^ m →
      codeEv ι (bs.foldl (fpPowBit x) q).1 (bs.foldl (fpPowBit x) q).2 = X ^ ofBitsMsb m bs
  | [], _, _, _, _, _, hm => hm
  | b :: bs, q, m, hx, hq, hX, hm => by
      rw [List.foldl_cons]
      have hle := le_length_of_ext (fpPowBit_ext x q b)
      refine foldl_fpPowBit_eval bs _ (2 * m + b.toNat) (Nat.lt_of_lt_of_le hx hle) (fpPowBit_lt hx hq b) ?_
        (fpPowBit_eval ι hx hq b hX hm)
      rw [fnEval_ext ι hx (fpPowBit_ext x q b), hX]

/-- **The power of an address has the power of its function.** -/
theorem fpPow_eval {fp : List (FnNode B)} {x : ℕ} (hx : x < fp.length) (k : ℕ) :
    codeEv ι (fpPow fp x k).1 (fpPow fp x k).2 = endOf (fnEval ι fp x) ^ k := by
  have h := foldl_fpPowBit_eval ι k.bits.reverse (fp, none) 0 hx (optLt_none _) rfl (pow_zero _).symm
  rw [ofBitsMsb_bits] at h
  exact h

end Eval

end SymPlGH.Algorithm.Bands
