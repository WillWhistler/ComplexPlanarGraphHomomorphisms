module

public import SymPlGH.Algorithm.Bands.FnPowers
public import SymPlGH.Algorithm.Bands.CodedValues
public import Mathlib.Algebra.Group.Action.End

/-!
# Blocks of powers by doubling

Section 14, a complete turn repeated `k` times reconstructed at once: `H_m(X) = X (TX) ⋯ (T^{m−1}X)`
satisfies `H_{2m}(X) = H_m(X) T^m(H_m(X))`, with the two blocks on the right interchanged for descending exponents; the
binary digits of `k` and the same identity with unequal block sizes give the blocks, and a power or a whole block has
one address. The blocks `t^j y` for `j < m`, from the highest power or from the lowest (`geoV`), double (`geoV_double`)
and grow by one (`geoV_succ`). On a word program with a function program they are written by doubling from the leading
bit of `k`, at most four word nodes and two function nodes per bit (`geoWord`), with the blocks as their word
(`geoWord_inv`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Blocks of powers -/

section Blocks

variable {M V : Type} [Monoid M] [MulAction M V]

/-- **The blocks of powers** `t^j y` for `j < m`, from the highest power when `desc`. -/
def geoV (T : M) (Y : List V) (desc : Bool) (m : ℕ) : List V :=
  if desc then (List.range m).reverse.flatMap fun j => Y.map fun v => T ^ j • v
  else (List.range m).flatMap fun j => Y.map fun v => T ^ j • v

/-- The geometric list of length zero is empty. -/
theorem geoV_zero (T : M) (Y : List V) (desc : Bool) : geoV T Y desc 0 = [] := by
  cases desc <;> rfl

/-- Acting by `T ^ m` on the list of `T ^ j`-translates gives the list of `T ^ (m + j)`-translates. -/
theorem map_pow_smul (T : M) (Y : List V) (m j : ℕ) :
    (Y.map fun v => T ^ j • v).map (fun v => T ^ m • v) = Y.map fun v => T ^ (m + j) • v := by
  rw [List.map_map]
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp_apply, smul_smul, pow_add]

/-- The geometric list of length `2 * m` is the list of length `m` concatenated with its `T ^
    m`-translate, in the order given by `desc`. -/
theorem geoV_double (T : M) (Y : List V) (desc : Bool) (m : ℕ) :
    geoV T Y desc (2 * m) = if desc then (geoV T Y desc m).map (fun v => T ^ m • v) ++ geoV T Y desc m
      else geoV T Y desc m ++ (geoV T Y desc m).map (fun v => T ^ m • v) := by
  cases desc
  · simp only [geoV, Bool.false_eq_true, ↓reduceIte, Nat.two_mul, List.range_add, List.flatMap_append,
      List.map_flatMap, map_pow_smul, List.flatMap_map]
  · simp only [geoV, ↓reduceIte, Nat.two_mul, List.range_add, List.reverse_append, List.flatMap_append,
      ← List.map_reverse, List.map_flatMap, map_pow_smul, List.flatMap_map]

/-- The geometric list of length `n + 1` is `Y` together with the `T`-translate of the list of
    length `n`, the translate first when `desc` holds and last otherwise. -/
theorem geoV_succ (T : M) (Y : List V) (desc : Bool) (n : ℕ) :
    geoV T Y desc (n + 1) = if desc then (geoV T Y desc n).map (fun v => T • v) ++ Y
      else Y ++ (geoV T Y desc n).map (fun v => T • v) := by
  have hb : ∀ j, (Y.map fun v => T ^ j • v).map (fun v => T • v) = Y.map fun v => T ^ (j + 1) • v := by
    intro j
    rw [List.map_map]
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_apply, smul_smul, pow_succ']
  have h0 : (Y.map fun v => T ^ 0 • v) = Y := by simp
  cases desc
  · simp only [geoV, Bool.false_eq_true, ↓reduceIte, List.range_succ_eq_map, List.flatMap_cons, h0,
      List.map_flatMap, hb, List.flatMap_map, Nat.succ_eq_add_one]
  · simp only [geoV, ↓reduceIte, List.range_succ_eq_map, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, h0, ← List.map_reverse, List.map_flatMap, hb, List.flatMap_map,
      Nat.succ_eq_add_one]

end Blocks

/-! ## Blocks of powers on a word program -/

variable {B : Type}

/-- The word of `w` under the power at `p`, absent for one. -/
def appO (wp : WProg) (p : Option ℕ) (w : ℕ) : WProg × ℕ :=
  match p with
  | none => (wp, w)
  | some p => WProg.push wp (.app p w)

/-- **One bit of the blocks of powers by doubling**: from the word `W(m)` at `q.1.2` and the power `t ^ m` at `q.2.2`,
the word `W(2 m + bit)` and the power `t ^ (2 m + bit)`. -/
def geoBit (t y : ℕ) (desc : Bool) (q : (WProg × ℕ) × (List (FnNode B) × Option ℕ)) (bit : Bool) :
    (WProg × ℕ) × (List (FnNode B) × Option ℕ) :=
  let a := appO q.1.1 q.2.2 q.1.2
  let d := WProg.push a.1 (if desc then .cat a.2 q.1.2 else .cat q.1.2 a.2)
  let e := WProg.push d.1 (.app t d.2)
  (if bit then WProg.push e.1 (if desc then .cat e.2 y else .cat y e.2) else d, fpPowBit t q.2 bit)

/-- **The blocks `t^j y` for `j < k`** on a word program, by doubling from the leading bit of `k`. -/
def geoWord (wp : WProg) (fp : List (FnNode B)) (t y k : ℕ) (desc : Bool) :
    (WProg × ℕ) × (List (FnNode B) × Option ℕ) :=
  k.bits.reverse.foldl (geoBit t y desc) (WProg.push wp .nil, (fp, none))

/-- Applying an optional prefix to a word only appends nodes to the word program. -/
theorem appO_ext (wp : WProg) (p : Option ℕ) (w : ℕ) : ∃ e, (appO wp p w).1 = wp ++ e := by
  cases p with
  | none => exact ⟨[], by simp [appO]⟩
  | some p => exact ⟨_, rfl⟩

/-- The result address of applying an optional prefix lies within the extended word program. -/
theorem appO_lt {wp : WProg} {w : ℕ} (hw : w < wp.length) (p : Option ℕ) :
    (appO wp p w).2 < (appO wp p w).1.length := by
  cases p with
  | none => exact hw
  | some p => exact WProg.push_lt _ _

/-- Extension of word programs by appended nodes is transitive. -/
theorem WProg.ext_trans {wp0 wp wp' : WProg} (h : ∃ e, wp = wp0 ++ e) (h' : ∃ e, wp' = wp ++ e) :
    ∃ e, wp' = wp0 ++ e := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨e', rfl⟩ := h'
  exact ⟨e ++ e', by rw [List.append_assoc]⟩

/-- Pushing a node extends the word program. -/
theorem push_ext (wp : WProg) (n : WNode) : ∃ e, (WProg.push wp n).1 = wp ++ e := ⟨[n], rfl⟩

/-- One bit step of the geometric construction only appends nodes to the word program. -/
theorem geoBit_wext (t y : ℕ) (desc : Bool) (q : (WProg × ℕ) × (List (FnNode B) × Option ℕ)) (bit : Bool) :
    ∃ e, (geoBit t y desc q bit).1.1 = q.1.1 ++ e := by
  have h1 := appO_ext q.1.1 q.2.2 q.1.2
  have h2 := WProg.ext_trans h1 (push_ext _ (if desc then .cat (appO q.1.1 q.2.2 q.1.2).2 q.1.2
    else .cat q.1.2 (appO q.1.1 q.2.2 q.1.2).2))
  cases bit
  · exact h2
  · exact WProg.ext_trans (WProg.ext_trans h2 (push_ext _ _)) (push_ext _ _)

/-- The bit steps of the geometric construction together only append nodes to the word program. -/
theorem foldl_geoBit_wext (t y : ℕ) (desc : Bool) : ∀ (bs : List Bool) (q : (WProg × ℕ) × (List (FnNode B) × Option ℕ)),
    ∃ e, (bs.foldl (geoBit t y desc) q).1.1 = q.1.1 ++ e
  | [], q => ⟨[], by simp⟩
  | b :: bs, q => WProg.ext_trans (geoBit_wext t y desc q b) (foldl_geoBit_wext t y desc bs _)

/-- The geometric word program extends the word program. -/
theorem geoWord_wext (wp : WProg) (fp : List (FnNode B)) (t y k : ℕ) (desc : Bool) :
    ∃ e, (geoWord wp fp t y k desc).1.1 = wp ++ e :=
  WProg.ext_trans (push_ext wp .nil) (foldl_geoBit_wext t y desc _ _)

/-- The function program produced by the geometric word program is `fpPow fp t k`. -/
theorem geoWord_fp (wp : WProg) (fp : List (FnNode B)) (t y k : ℕ) (desc : Bool) :
    (geoWord wp fp t y k desc).2 = fpPow fp t k := by
  unfold geoWord fpPow
  generalize k.bits.reverse = bs
  have key : ∀ (bs : List Bool) (q : (WProg × ℕ) × (List (FnNode B) × Option ℕ)),
      (bs.foldl (geoBit t y desc) q).2 = bs.foldl (fpPowBit t) q.2 := by
    intro bs
    induction bs with
    | nil => intro q; rfl
    | cons b bs ih => intro q; rw [List.foldl_cons, List.foldl_cons, ih]; rfl
  exact key bs _

/-! ## The words of the blocks -/

section Eval

variable {V : Type} (ι : B → V → V) (val : ℕ → V)

/-- The word computed after applying an optional prefix `p` is the old word with every entry acted
    on by the value of `p`. -/
theorem appO_word {wp : WProg} {w : ℕ} {fp fpF : List (FnNode B)} {p : Option ℕ}
    (hp : OptLt p fp.length) (hF : ∃ e, fpF = fp ++ e) :
    WProg.word val (fnEval ι fpF) (appO wp p w).1 (appO wp p w).2 =
      (WProg.word val (fnEval ι fpF) wp w).map fun v => codeEv ι fp p • v := by
  cases p with
  | none =>
      show WProg.word val (fnEval ι fpF) wp w = _
      simp [codeEv]
  | some p =>
      rw [appO, WProg.word_push_last]
      simp only [WNode.read]
      refine List.map_congr_left fun v _ => ?_
      rw [fnEval_ext ι (hp p rfl) hF]
      rfl

/-- **The facts of a state of the doubling at `m`**: the programs extend the starting ones, the word of the state is
the blocks of powers `t^j y` for `j < m` read in every function program extending its own, and its power is `t ^ m`. -/
structure GeoInv (wp0 : WProg) (fp0 : List (FnNode B)) (t y : ℕ) (desc : Bool) (m : ℕ)
    (q : (WProg × ℕ) × (List (FnNode B) × Option ℕ)) : Prop where
  wext : ∃ e, q.1.1 = wp0 ++ e
  wlt : q.1.2 < q.1.1.length
  fext : ∃ e, q.2.1 = fp0 ++ e
  plt : OptLt q.2.2 q.2.1.length
  pow : codeEv ι q.2.1 q.2.2 = endOf (fnEval ι fp0 t) ^ m
  word : ∀ fpF : List (FnNode B), (∃ e, fpF = q.2.1 ++ e) →
    WProg.word val (fnEval ι fpF) q.1.1 q.1.2 =
      geoV (endOf (fnEval ι fp0 t)) (WProg.word val (fnEval ι fpF) wp0 y) desc m

/-- **One bit of the doubling.** -/
theorem geoBit_inv {wp0 : WProg} {fp0 : List (FnNode B)} {t y : ℕ} {desc : Bool} {m : ℕ}
    {q : (WProg × ℕ) × (List (FnNode B) × Option ℕ)} (ht : t < fp0.length) (hy : y < wp0.length)
    (h : GeoInv ι val wp0 fp0 t y desc m q) (bit : Bool) :
    GeoInv ι val wp0 fp0 t y desc (2 * m + bit.toNat) (geoBit t y desc q bit) := by
  obtain ⟨⟨wp, w⟩, ⟨fp, p⟩⟩ := q
  obtain ⟨hwe, hwl, hfe, hpl, hpow, hword⟩ := h
  simp only at hwe hwl hfe hpl hpow hword
  have htf : t < fp.length := Nat.lt_of_lt_of_le ht (le_length_of_ext hfe)
  have hyw : y < wp.length := WProg.lt_length_of_ext hwe hy
  have hfx := fpPowBit_ext t (fp, p) bit
  have hle := le_length_of_ext hfx
  have hX : endOf (fnEval ι fp t) = endOf (fnEval ι fp0 t) := by rw [fnEval_ext ι ht hfe]
  refine ⟨WProg.ext_trans hwe (geoBit_wext t y desc _ bit), ?_, ext_trans hfe hfx, fpPowBit_lt htf hpl bit,
    fpPowBit_eval ι htf hpl bit hX hpow, fun fpF hF => ?_⟩
  · cases bit <;> exact WProg.push_lt _ _
  · have hF' : ∃ e, fpF = fp ++ e := ext_trans hfx hF
    have hFt : fnEval ι fpF t = fnEval ι fp0 t := by rw [fnEval_ext ι htf hF', fnEval_ext ι ht hfe]
    -- the words of the nodes written by the bit
    have hal := appO_lt hwl p
    have hae := appO_ext wp p w
    have hwa : w < (appO wp p w).1.length := WProg.lt_length_of_ext hae hwl
    have hA : WProg.word val (fnEval ι fpF) (appO wp p w).1 (appO wp p w).2 =
        (geoV (endOf (fnEval ι fp0 t)) (WProg.word val (fnEval ι fpF) wp0 y) desc m).map
          fun v => endOf (fnEval ι fp0 t) ^ m • v := by
      rw [appO_word ι val hpl hF', hword fpF hF', hpow]
    have hW : WProg.word val (fnEval ι fpF) (appO wp p w).1 w =
        geoV (endOf (fnEval ι fp0 t)) (WProg.word val (fnEval ι fpF) wp0 y) desc m := by
      rw [WProg.word_ext val _ hae hwl, hword fpF hF']
    have hD : WProg.word val (fnEval ι fpF)
        (WProg.push (appO wp p w).1 (if desc then .cat (appO wp p w).2 w else .cat w (appO wp p w).2)).1
        (WProg.push (appO wp p w).1 (if desc then .cat (appO wp p w).2 w else .cat w (appO wp p w).2)).2 =
        geoV (endOf (fnEval ι fp0 t)) (WProg.word val (fnEval ι fpF) wp0 y) desc (2 * m) := by
      rw [WProg.word_push_last, geoV_double]
      cases desc
      · simp only [Bool.false_eq_true, ↓reduceIte, WNode.read, hW, hA]
      · simp only [↓reduceIte, WNode.read, hW, hA]
    cases bit
    · simp only [geoBit, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero]
      exact hD
    · simp only [geoBit, ↓reduceIte, Bool.toNat_true]
      set d := WProg.push (appO wp p w).1 (if desc then .cat (appO wp p w).2 w else .cat w (appO wp p w).2)
        with hd
      have hdy : y < d.1.length := WProg.lt_length_of_ext (WProg.ext_trans hae (push_ext _ _)) hyw
      have hE : WProg.word val (fnEval ι fpF) (WProg.push d.1 (.app t d.2)).1 (WProg.push d.1 (.app t d.2)).2 =
          (geoV (endOf (fnEval ι fp0 t)) (WProg.word val (fnEval ι fpF) wp0 y) desc (2 * m)).map
            fun v => endOf (fnEval ι fp0 t) • v := by
        rw [WProg.word_push_last]
        simp only [WNode.read, hD, hFt]
        rfl
      have hY : WProg.word val (fnEval ι fpF) (WProg.push d.1 (.app t d.2)).1 y =
          WProg.word val (fnEval ι fpF) wp0 y := by
        rw [WProg.word_push_old val _ _ _ hdy, WProg.word_ext val _ (WProg.ext_trans hae (push_ext _ _)) hyw,
          WProg.word_ext val _ hwe hy]
      rw [WProg.word_push_last, geoV_succ]
      cases desc
      · simp only [Bool.false_eq_true, ↓reduceIte, WNode.read, hE, hY]
      · simp only [↓reduceIte, WNode.read, hE, hY]

/-- Folding the geometric bit steps over `bs` carries the geometric invariant at counter `m` to the
    invariant at counter `ofBitsMsb m bs`. -/
theorem foldl_geoBit_inv {wp0 : WProg} {fp0 : List (FnNode B)} {t y : ℕ} {desc : Bool} (ht : t < fp0.length)
    (hy : y < wp0.length) : ∀ (bs : List Bool) (q : (WProg × ℕ) × (List (FnNode B) × Option ℕ)) (m : ℕ),
      GeoInv ι val wp0 fp0 t y desc m q →
        GeoInv ι val wp0 fp0 t y desc (ofBitsMsb m bs) (bs.foldl (geoBit t y desc) q)
  | [], _, _, h => h
  | b :: bs, _, _, h => foldl_geoBit_inv ht hy bs _ _ (geoBit_inv ι val ht hy h b)

/-- **The blocks of powers on a word program**: the word of `geoWord` is the blocks `t^j y` for `j < k`. -/
theorem geoWord_inv {wp : WProg} {fp : List (FnNode B)} {t y : ℕ} (ht : t < fp.length) (hy : y < wp.length) (k : ℕ)
    (desc : Bool) : GeoInv ι val wp fp t y desc k (geoWord wp fp t y k desc) := by
  have h0 : GeoInv ι val wp fp t y desc 0 (WProg.push wp .nil, (fp, none)) := by
    refine ⟨push_ext wp .nil, WProg.push_lt _ _, ⟨[], by simp⟩, optLt_none _, (pow_zero _).symm, fun fpF _ => ?_⟩
    rw [WProg.word_push_last, geoV_zero]
    rfl
  have h := foldl_geoBit_inv ι val ht hy k.bits.reverse _ 0 h0
  rw [ofBitsMsb_bits] at h
  exact h

end Eval

end SymPlGH.Algorithm.Bands
