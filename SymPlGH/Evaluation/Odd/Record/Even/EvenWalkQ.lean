module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkBits

/-!
# The outputs of the blocks of the walk are small

Lemma 14.37: along the walk on
the tokens of the decorated terms, the output of a block has small tokens when its input has, under the flow condition
of the block. An occurrence writes the output of its coupon on an input of the length of its input word
(`length_couponOut_le`), a reader layer writes one letter per reader and keeps the rest of its input
(`length_outSel_readsOn_le`), a table entry of kind F writes an output of its expansion on a short input
(`length_kfOut_le`), a transport writes its new current at the slot of its turn before a prefix of its input (at most
one letter, `length_slotSel_le`), a read cup writes its oracle value, a read cap the empty word and an identity its
input (`smallToks_outO_leaf`, `smallToks_outO_block`). The output of a word node has at most `2 Ω + 18 P.length + 6`
tokens more than its input for oracle values of at most `Ω` tokens (`ntok_memoHout_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion DecoProgram Letter Word readsOn portWordAt eraseDecorated)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## Bounds of the written words -/

section Written

variable (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

/-- A bound of the lengths of the outputs of the coupons on inputs of at most `m` letters. -/
def coLW (m : ℕ) : ℕ :=
  ((List.finRange R.signature.coupons).flatMap fun k => MemoKey.permsList.flatMap fun g =>
    (listsUpTo MemoKey.slotsList m).map fun su => (couponOut k g su).length).sum

/-- The output of a coupon at an input word of length at most `m` has length at most `coLW m`. -/
theorem length_couponOut_le {m : ℕ} (k : Fin R.signature.coupons) (g : R.Perms) (su : SelWord R)
    (hsu : su.length ≤ m) : (couponOut k g su).length ≤ coLW couponOut m := by
  apply List.le_sum_of_mem
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨k, List.mem_finRange k, g, mem_permsList g, su, mem_listsUpTo _ m su hsu (mem_slotsList_all su), rfl⟩

/-- **A reader layer writes one letter per reader and keeps the rest of its input.** -/
theorem length_outSel_readsOn_le : ∀ (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)) (su : SelWord R),
    (outSel couponOut (readsOn ls) ℓ su).length ≤ ls.length + su.length
  | [], _, su => by
      show su.length ≤ ([] : List (Fin R.letters)).length + su.length
      simp
  | a :: ls, ℓ, su => by
      change (([⟨a, ℓ.2.1.2⟩] : SelWord R) ++ outSel couponOut (readsOn ls) ℓ.2.2 (su.drop [a].length)).length ≤
        (a :: ls).length + su.length
      have := length_outSel_readsOn_le ls ℓ.2.2 (su.drop [a].length)
      simp only [List.length_append, List.length_drop, List.length_cons, List.length_nil] at this ⊢
      omega

variable (X : CompressedExpansion R.signature) {d : ℕ}

variable (laws) in
/-- A bound of the lengths of the outputs of the table entries of kind F listed in `KFE`, at slots of at most `KT`
turns and inputs of at most `K` letters. -/
def kfLW (KFE : List (ℕ × Word × Word)) (KT K : ℕ) : ℕ :=
  ((kfKeys (d := d) (R := R) KFE KT K).map fun x =>
    ((kfOut laws X couponOut x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2).getD []).length).sum

/-- The output of a key of the finite table, at a short tuple and a short input word, has length at most `kfLW`. -/
theorem length_kfOut_le {KFE : List (ℕ × Word × Word)} {KT K l : ℕ} {u v : Word} (he : (l, u, v) ∈ KFE)
    (τ : List (Fin d)) (hτ : τ.length ≤ KT) (su : SelWord R) (hsu : su.length ≤ K) :
    ((kfOut laws X couponOut l u v τ su).getD []).length ≤ kfLW laws couponOut X (d := d) KFE KT K := by
  apply List.le_sum_of_mem
  rw [List.mem_map]
  refine ⟨(l, u, v, τ, 1, su), ?_, rfl⟩
  simp only [kfKeys, List.mem_flatMap, List.mem_map]
  exact ⟨(l, u, v), he, τ, mem_listsUpTo _ KT τ hτ (mem_finRange_all τ), 1, mem_permsList 1, su,
    mem_listsUpTo _ K su hsu (mem_slotsList_all su), rfl⟩

end Written

/-! ## The blocks -/

section Blocks

variable {M : MoritaLines R laws} {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (P : DecoProgram) (D : DecoReading R) (trLabel : ℕ) (rr : Fin R.letters) (isStrip : ℕ → Bool)
  (Or : ℕ → DecoSel R R.Perms) (c : CExpr R.signature)
  (stripC : ℕ → ℕ × Bool → ℕ × Bool → ℕ → DecoSel R R.Perms → Prop)
  (mI : ℕ) (KFE : List (ℕ × Word × Word)) (KT K LW JB : ℕ)

variable (laws d) in
/-- **The conditions on the bounds of the small tokens**: the explicit words of the oracle values, the outputs of the
coupons on their inputs, the reader layers of `c`, the transports and the table entries of kind F are within `LW`
letters, the nodes of the oracle values within `JB`. -/
structure TokBounds : Prop where
  or_ok : ∀ off, SmallToks LW JB (Or off)
  or_nodup : ∀ off, NoDupRef (Or off)
  mI_ok : ∀ k, (R.signature.input k).length ≤ mI
  co_ok : 2 * c.tokens.length + coLW couponOut mI ≤ LW
  one_ok : 1 ≤ LW
  kf_ok : kfLW laws couponOut X (d := d) KFE (KT + 1) K ≤ LW
  kfe : ∀ l u v e, l ≠ trLabel → isStrip l = false → X.table l u v = some e → (l, u, v) ∈ KFE
  kfeK : ∀ e ∈ KFE, e.2.1.length ≤ K ∧ e.2.2.length ≤ K
  kT : ∀ l u v e, l ≠ trLabel → isStrip l = false → X.table l u v = some e → (readSlots e).length ≤ KT
  sT : isStrip trLabel = false

variable {code hr couponOut X cl tr P D trLabel rr isStrip Or c stripC mI KFE KT K LW JB}

/-- **A word node writes small tokens** on an input with small tokens, under its flow condition. -/
theorem smallToks_memoHout (hb : TokBounds laws d couponOut X trLabel isStrip Or c mI KFE KT K LW JB)
    (hstripQ : ∀ l s t off τ, isStrip l = true → NoDupRef τ → SmallToks LW JB τ → stripC l s t off τ →
      SmallToks LW JB (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or (.table l s t) off τ))
    (c' : CExpr R.signature) (hw : IsWordNode c') (off : ℕ) (τ : DecoSel R R.Perms) (hτ : NoDupRef τ)
    (hq : SmallToks LW JB τ) (hf : flowB P isStrip trLabel stripC c' off τ) :
    SmallToks LW JB (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or c' off τ) := by
  cases c' with
  | table l s t =>
      by_cases hst : isStrip l = true
      · have hlt : l ≠ trLabel := fun e => by rw [e, hb.sT] at hst; exact Bool.false_ne_true hst
        have hC : stripC l s t off τ := by simpa [flowB, hlt, hst] using hf
        exact hstripQ l s t off τ hst hτ hq hC
      · have hst' : isStrip l = false := by simpa using hst
        by_cases hlt : l = trLabel
        · subst hlt
          rw [memoHout_tr hr couponOut X cl tr P D l rr isStrip Or hb.sT s t off τ]
          unfold trOutB
          simp only [decoAlg_cat, decoAlg_lit, decoAlg_take, smallToks_cat, smallToks_lit]
          exact ⟨le_trans (length_slotSel_le _ _) hb.one_ok, smallToks_take P D _ τ hτ hq⟩
        · have hlen : DecoSel.len P τ = P.len s.1 := by simpa [flowB, hlt, hst'] using hf
          rw [memoHout_kf hr couponOut X cl tr P D trLabel rr isStrip Or l hlt hst' s t off τ]
          split
          · rename_i w hw'
            rw [smallToks_lit]
            rcases hX : X.table l (portWordAt (eraseDecorated P) s) (portWordAt (eraseDecorated P) t) with _ | e
            · simp [kfOut, hX] at hw'
            · have he := hb.kfe l _ _ e hlt hst' hX
              have hK := (hb.kfeK _ he).1
              have hKT : ∀ e', X.table l (portWordAt (eraseDecorated P) s) (portWordAt (eraseDecorated P) t) =
                  some e' → (readSlots e').length ≤ KT := fun e' h' => hb.kT l _ _ e' hlt hst' h'
              have e1 := kfOut_take (laws := laws) (X := X) (couponOut := couponOut) hKT
                (selTurns hr (DecoSel.den P D (Or off))) (DecoSel.den P D τ)
              rw [hw'] at e1
              have hsu : (DecoSel.den P D τ).length ≤ K := by
                rw [← DecoSel.len_eq P D τ, hlen, ← length_pw_erase (P := P) s.1 s.2]
                exact hK
              have hb2 := length_kfOut_le couponOut X (laws := laws) he
                ((selTurns hr (DecoSel.den P D (Or off))).take (KT + 1))
                    (List.length_take_le _ _) (DecoSel.den P D τ) hsu
              rw [e1] at hb2
              have := hb.kf_ok
              simp only [Option.getD_some] at hb2
              omega
          · exact hq
  | identity w => exact hq
  | cup w => exact hb.or_ok off
  | cap w => exact (smallToks_lit []).mpr (Nat.zero_le _)
  | occ k => exact hw.elim
  | read a => exact hw.elim
  | select ls => exact hw.elim
  | comp f g => exact hw.elim
  | tensor f g => exact hw.elim

/-- **The output of a block of the output-only walk has small tokens** when its input has, under the flow condition
of the block. -/
theorem smallToks_outO_leaf (hb : TokBounds laws d couponOut X trLabel isStrip Or c mI KFE KT K LW JB)
    (hstripQ : ∀ l s t off τ, isStrip l = true → NoDupRef τ → SmallToks LW JB τ → stripC l s t off τ →
      SmallToks LW JB (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or (.table l s t) off τ))
    {s : CExpr R.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) (hl : LeafO s) (yy : List (Fin d)) (off : ℕ)
    (τ : DecoSel R R.Perms) (hτ : NoDupRef τ) (hq : SmallToks LW JB τ) (hf : flowB P isStrip trLabel stripC s off τ) :
    SmallToks LW JB (outO code (eraseDecorated P) (decoAlg P D) couponOut
      (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or) s yy off τ) := by
  obtain ⟨-, hsc, -, -, -⟩ := SubAt.bounds hs
  have hco := hb.co_ok
  cases s with
  | occ k =>
      have hlen : DecoSel.len P τ = (R.signature.input k).length := hf
      simp only [outO, decoAlg_lit, decoAlg_den, smallToks_lit]
      have h1 : (DecoSel.den P D τ).length ≤ mI := by rw [← DecoSel.len_eq P D τ, hlen]; exact hb.mI_ok k
      have := length_couponOut_le couponOut k (topC code (CExpr.occ k) yy) _ h1
      omega
  | read a =>
      have := hb.one_ok
      have key : ∀ w : SelWord R, w.length ≤ 1 → SmallToks LW JB ((decoAlg P D).lit w) := fun w hw =>
        (smallToks_lit w).mpr (by omega)
      simp only [outO]
      repeat' split
      all_goals exact key _ (by simp)
  | select ls =>
      have hlen : DecoSel.len P τ = ls.length := hf
      have htk : (CExpr.select (S := R.signature) ls).tokens.length = ls.length + 1 := by simp [CExpr.tokens]
      simp only [outO, decoAlg_lit, decoAlg_den]
      split
      · rename_i ℓ _
        rw [smallToks_lit]
        have := length_outSel_readsOn_le couponOut ls ℓ (DecoSel.den P D τ)
        have h1 := DecoSel.len_eq P D τ
        omega
      · simp only [smallToks_lit, List.length_nil]
        omega
  | table l s' t' => exact smallToks_memoHout hb hstripQ (.table l s' t') trivial off τ hτ hq hf
  | identity w => exact smallToks_memoHout hb hstripQ (.identity w) trivial off τ hτ hq hf
  | cup w => exact smallToks_memoHout hb hstripQ (.cup w) trivial off τ hτ hq hf
  | cap w => exact smallToks_memoHout hb hstripQ (.cap w) trivial off τ hτ hq hf
  | comp f g => exact hl.elim
  | tensor f g => exact hl.elim

/-- **The output of a block of the walk has small tokens** at the moved input when the input has small tokens, under
the flow condition of the block without strips. -/
theorem smallToks_outO_block (hb : TokBounds laws d couponOut X trLabel isStrip Or c mI KFE KT K LW JB)
    {carries : Fin R.signature.coupons → Bool} {isIslandC : CExpr R.signature → Bool}
    {s : CExpr R.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) (hB : BlockF carries isIslandC s)
    (yy : List (Fin d)) (off : ℕ) (h : R.Perms) (σ : DecoSel R R.Perms) (hσ : NoDupRef σ) (hq : SmallToks LW JB σ)
    (hf : flowB P isStrip trLabel (fun _ _ _ _ _ => False) s off σ) :
    SmallToks LW JB (outO code (eraseDecorated P) (decoAlg P D) couponOut
      (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or) s yy off (DecoSel.move h σ)) := by
  have hstripF : ∀ l s t off (τ : DecoSel R R.Perms), isStrip l = true → NoDupRef τ → SmallToks LW JB τ →
      (fun _ _ _ _ _ => False : ℕ → ℕ × Bool → ℕ × Bool → ℕ → DecoSel R R.Perms → Prop) l s t off τ →
      SmallToks LW JB (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or (.table l s t) off τ) :=
    fun _ _ _ _ _ _ _ _ hF => hF.elim
  have hτ := noDupRef_move h σ hσ
  have hqτ : SmallToks LW JB (DecoSel.move h σ) := (smallToks_move h σ).mpr hq
  have hlm := DecoSel.len_move P h σ
  cases s with
  | occ k =>
      have hf' : flowB P isStrip trLabel (fun _ _ _ _ _ => False) (.occ k) off (DecoSel.move h σ) := by
        show DecoSel.len P (DecoSel.move h σ) = _
        rw [hlm]; exact hf
      exact smallToks_outO_leaf hb hstripF hs trivial yy off _ hτ hqτ hf'
  | read a =>
      have hf' : flowB P isStrip trLabel (fun _ _ _ _ _ => False) (.read a) off (DecoSel.move h σ) := by
        show DecoSel.len P (DecoSel.move h σ) = _
        rw [hlm]; exact hf
      exact smallToks_outO_leaf hb hstripF hs trivial yy off _ hτ hqτ hf'
  | select ls =>
      have hf' : flowB P isStrip trLabel (fun _ _ _ _ _ => False) (.select ls) off (DecoSel.move h σ) := by
        show DecoSel.len P (DecoSel.move h σ) = _
        rw [hlm]; exact hf
      exact smallToks_outO_leaf hb hstripF hs trivial yy off _ hτ hqτ hf'
  | table l s' t' =>
      have hf' : flowB P isStrip trLabel (fun _ _ _ _ _ => False) (.table l s' t') off (DecoSel.move h σ) := by
        simp only [flowB] at hf ⊢
        rw [hlm]; exact hf
      exact smallToks_outO_leaf hb hstripF hs trivial yy off _ hτ hqτ hf'
  | identity w => exact smallToks_outO_leaf hb hstripF hs trivial yy off _ hτ hqτ trivial
  | cup w => exact smallToks_outO_leaf hb hstripF hs trivial yy off _ hτ hqτ trivial
  | cap w => exact smallToks_outO_leaf hb hstripF hs trivial yy off _ hτ hqτ trivial
  | tensor f g => exact hB.elim
  | comp f g =>
      obtain ⟨-, hO⟩ := hB
      obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hO
      obtain ⟨-, hsc, -, -, -⟩ := SubAt.bounds hs
      have hco := hb.co_ok
      have hlen : DecoSel.len P σ = (R.signature.input k).length := hf
      have htk : (CExpr.comp (CExpr.occ (S := R.signature) k) (CExpr.select ls)).tokens.length =
          ls.length + 3 := by simp [CExpr.tokens]
      simp only [outO, decoAlg_lit, decoAlg_den]
      split
      · rename_i ℓ _
        rw [smallToks_lit]
        have h1 : (DecoSel.den P D (DecoSel.move h σ)).length ≤ mI := by
          rw [← DecoSel.len_eq P D, hlm, hlen]; exact hb.mI_ok k
        have h2 := length_couponOut_le couponOut k (topC code (CExpr.occ k) (yy.take (nVars (CExpr.occ k)))) _ h1
        have h3 := length_outSel_readsOn_le couponOut ls ℓ (couponOut k (topC code (CExpr.occ k)
          (yy.take (nVars (CExpr.occ k)))) (DecoSel.den P D (DecoSel.move h σ)))
        change (outSel couponOut (readsOn ls) ℓ (couponOut k (topC code (CExpr.occ k)
          (yy.take (nVars (CExpr.occ k)))) (DecoSel.den P D (DecoSel.move h σ)))).length ≤ LW
        omega
      · simp only [smallToks_lit, List.length_nil]
        omega

/-- **The output of a word node has at most `2 Ω + 18 P.length + 6` tokens more than its input** for oracle values of
at most `Ω` tokens. -/
theorem ntok_memoHout_le (hOr : ∀ off, NoDupRef (Or off)) (Ω : ℕ) (hΩ : ∀ off, ntok (Or off) ≤ Ω)
    (c' : CExpr R.signature) (off : ℕ) (a : DecoSel R R.Perms) (hw : IsWordNode c') (ha : NoDupRef a) :
    ntok (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or c' off a) ≤
      ntok a + (2 * Ω + 18 * P.length + 6) := by
  cases c' with
  | table l s t =>
      by_cases hst : isStrip l = true
      · rw [memoHout_strip hr couponOut X cl tr P D trLabel rr isStrip Or l hst s t off a]
        unfold stripOutA trOutA
        simp only [decoAlg_cat, decoAlg_lit, decoAlg_take, decoAlg_drop, ntok_cat, ntok_lit]
        have h1 := ntok_take P D ((portWordAt (eraseDecorated P) t).length / 2) (Or off) (hOr off)
        have h2 := ntok_drop P D ((portWordAt (eraseDecorated P) t).length / 2) (Or off) (hOr off)
        have h3 := ntok_take P D ((portWordAt (eraseDecorated P) t).length / 2 - 1)
          (DecoSel.drop P D ((portWordAt (eraseDecorated P) t).length / 2) (Or off))
          (noDupRef_drop P D _ _ (hOr off))
        have h4 := hΩ off
        omega
      · have hst' : isStrip l = false := by simpa using hst
        by_cases hlt : l = trLabel
        · subst hlt
          rw [memoHout_tr hr couponOut X cl tr P D l rr isStrip Or hst' s t off a]
          unfold trOutB
          simp only [decoAlg_cat, decoAlg_lit, decoAlg_take, ntok_cat, ntok_lit]
          have := ntok_take P D (portWordAt (eraseDecorated P) s).dropLast.length a ha
          omega
        · rw [memoHout_kf hr couponOut X cl tr P D trLabel rr isStrip Or l hlt hst' s t off a]
          split
          · simp only [ntok_lit]
            omega
          · omega
  | identity w => exact Nat.le_add_right _ _
  | cup w => exact le_trans (hΩ off) (by omega)
  | cap w =>
      show ntok (DecoSel.lit [] : DecoSel R R.Perms) ≤ _
      simp only [ntok_lit]
      omega
  | occ k => exact hw.elim
  | read a => exact hw.elim
  | select ls => exact hw.elim
  | comp f g => exact hw.elim
  | tensor f g => exact hw.elim

/-- **The sizes and the small tokens along the walk of the memoised word handle**: `ntok` grows by at most
`2 Ω + 18 P.length + 6` per token, small tokens pass along cuts, moves and the outputs under the flow conditions. -/
theorem traceOps_deco {carries : Fin R.signature.coupons → Bool} {isIslandC : CExpr R.signature → Bool}
    {y : List (Fin d)} {tk dr : List (Tok R) → ℕ → List (Tok R)} {mv : R.Perms → List (Tok R) → List (Tok R)}
    {ct : List (Tok R) → List (Tok R) → List (Tok R)}
    (ops : WalkOps (decoAlg P D) (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or) DecoSel.tokens
      NoDupRef tk dr mv ct)
    (hb : TokBounds laws d couponOut X trLabel isStrip Or c mI KFE KT K LW JB)
    (hstripQ : ∀ l s t off τ, isStrip l = true → NoDupRef τ → SmallToks LW JB τ → stripC l s t off τ →
      SmallToks LW JB (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or (.table l s t) off τ))
    (Ω : ℕ) (hΩ : ∀ off, ntok (Or off) ≤ Ω) :
    TraceOps code (eraseDecorated P) (decoAlg P D) couponOut
      (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or) carries isIslandC NoDupRef
          (SmallToks LW JB) y c ntok
      (2 * Ω + 18 * P.length + 6)
      (fun s _ off _ σ => flowB P isStrip trLabel (fun _ _ _ _ _ => False) s off σ)
      (fun s _ off τ => flowB P isStrip trLabel stripC s off τ) := by
  have q_take : ∀ n (a : (decoAlg P D).Sel), NoDupRef a → SmallToks LW JB a → SmallToks LW JB
      ((decoAlg P D).take n a) :=
    fun n a ha hq => smallToks_take P D n a ha hq
  have q_drop : ∀ n (a : (decoAlg P D).Sel), NoDupRef a → SmallToks LW JB a → SmallToks LW JB
      ((decoAlg P D).drop n a) :=
    fun n a ha hq => smallToks_drop P D n a ha hq
  have q_move : ∀ h (a : (decoAlg P D).Sel), SmallToks LW JB a → SmallToks LW JB ((decoAlg P D).move h a) :=
    fun h a hq => (smallToks_move h a).mpr hq
  have q_cat : ∀ (a b : (decoAlg P D).Sel), SmallToks LW JB a → SmallToks LW JB b → SmallToks LW JB
      ((decoAlg P D).cat a b) :=
    fun a b ha hb' => (smallToks_cat a b).mpr ⟨ha, hb'⟩
  have hblkO : ∀ s q v, SubAt c 0 0 s q v → LeafO s → ∀ off (τ : (decoAlg P D).Sel), NoDupRef τ → SmallToks LW JB τ →
      flowB P isStrip trLabel stripC s off τ →
      SmallToks LW JB (outO code (eraseDecorated P) (decoAlg P D) couponOut
        (memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or) s (yseg y v s) off τ) :=
    fun s q v hs hl off τ hτ hq hf => smallToks_outO_leaf hb hstripQ hs hl _ off τ hτ hq hf
  refine ⟨?_, ?_, ?_, ?_, q_take, q_drop, q_move, ?_, ?_⟩
  · exact sz_outO ops ntok (6 * P.length + 2) (2 * Ω + 18 * P.length + 6) (2 * Ω + 18 * P.length + 6)
      (fun _ => le_rfl) (fun a b => (ntok_cat a b).le) (fun h a => ntok_move h a)
      (fun n a ha => by
        show ntok (DecoSel.take P D n a) + ntok (DecoSel.drop P D n a) ≤ ntok a + (6 * P.length + 2)
        have := ntok_take_drop P D n a ha
        omega)
      (fun c' off a hw ha => ntok_memoHout_le hb.or_nodup Ω hΩ c' off a hw ha) (by omega) le_rfl (by omega)
  · intro n a ha
    show ntok (DecoSel.take P D n a) ≤ ntok a + (2 * Ω + 18 * P.length + 6)
    have := ntok_take P D n a ha
    omega
  · intro n a ha
    show ntok (DecoSel.drop P D n a) ≤ ntok a + (2 * Ω + 18 * P.length + 6)
    have := ntok_drop P D n a ha
    omega
  · exact fun h a => ntok_move h a
  · exact q_outO_out ops q_take q_drop q_move q_cat hblkO
  · exact q_outO_full ops q_take q_drop q_move q_cat hblkO
      fun s q v hs hB off h σ hσ hq hf => smallToks_outO_block hb hs hB _ off h σ hσ hq hf

end Blocks

end SymPlGH.Evaluation.Odd.Record.EvenProg
