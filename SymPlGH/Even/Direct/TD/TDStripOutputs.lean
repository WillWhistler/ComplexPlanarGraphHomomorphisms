module

public import SymPlGH.Even.Direct.TD.TDWalkLeaves
public import SymPlGH.Even.Direct.EntryLinks
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRead

/-!
# The outputs of the strips of the island cores on their oracle values

Lemma 14.37 (for every node of the decorated word the effect on a normalised
incoming direction is stored, memoised by node), at the lifts of the letters (Lemmas 14.34 and 14.37: no expansion
into letters of the long words, the strip update cached by decorated address).

A strip coupon of an island core is the read gate of its word `W` at a leg port (Section 12). At a
labelling whose reader
slots carry the values of a selected word `sw` of its far and dual words, its output selected word is the first half
of `sw`, a selected word of the length of the inner port, and the second half of `sw` (`outSel_readFold_ends`; a
reader layer outputs the selected word whose slot values it reads, `outSel_readsOn_of_readVals`). The oracle reads the
strips by reference: its value at a strip is the pair of the two runs of a node of the decorated program carrying the
strip word, whose selected word is `sw`. So the output of a strip is kept on its oracle value (`stripOutT`): the first
run, the selected inner port as an explicit word, and the second run. It denotes the output selected word of the entry
(`den_stripOutT`, `den_stripOutT_of_readFold`) and holds no letter of the strip word.

The output of the word nodes at the typed datum with the strips on their oracle values (`memoHoutST`) is the output
`memoHoutS` off the strips and, at a strip, the output of the typed image of its entry kept on the oracle value
(`kfOutST`). It denotes the selected word of `memoHoutS` where the strips read their oracle values in this way
(`den_kfOutST`, `den_memoHoutST`). The output handle of the walk at the lifts with the strips on their oracle values
(`tdHoutLS`) is `tdHoutL` except at the strips (`isStripT`), where it is `memoHoutST` (`tdHoutLS_of_leafOK`,
`tdHoutLS_strip`, `den_tdHoutLS`). Its outputs have at most the tokens of the outputs of `tdHoutL` (`ntok_tdHoutLS_le`;
at a strip the tokens of the oracle value and three more, `ntok_stripOutT`), small tokens at a strip when the oracle
value has them and the selected inner port is short (`smallToks_stripOutT`), and the sizes along the walk
(`tdTraceOpsLS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef ntok ntok_lit ntok_cat SmallToks smallToks_lit smallToks_cat)

/-! ## The output selected word of a read gate at the values of its reader slots -/

section ReadGate

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

/-- **A reader layer whose slot values are those of a selected word with its letters outputs that word.** -/
theorem outSel_readsOn_of_readVals : ∀ (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)) (sw : SelWord R), sw.letters = ls →
      readVals (readsOn ls) ℓ = sw.map (fun x => x.2.val) → outSel couponOut (readsOn ls) ℓ [] = sw
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, hl, _ => by simp [SelWord.letters] at hl
  | _ :: _, _, [], hl, _ => by simp [SelWord.letters] at hl
  | a :: ls, ℓ, ⟨b, i⟩ :: sw, hl, hv => by
      simp only [SelWord.letters, List.map_cons, List.cons.injEq] at hl
      obtain ⟨hab, hls⟩ := hl
      subst hab
      have hv' : ℓ.2.1.2.val :: readVals (readsOn ls) ℓ.2.2 = i.val :: sw.map (fun x => x.2.val) := hv
      obtain ⟨h1, h2⟩ := List.cons.inj hv'
      have hslot : ℓ.2.1.2 = i := Fin.ext h1
      have hrest := outSel_readsOn_of_readVals ls ℓ.2.2 sw hls h2
      change (([⟨b, ℓ.2.1.2⟩] : SelWord R) ++
        outSel couponOut (readsOn ls) ℓ.2.2 (([] : SelWord R).drop [b].length)) = _
      rw [List.drop_nil, hrest, hslot]
      rfl

variable (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    OExpr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))

/-- **The output selected word of the read gate of a word at the values of its reader slots** (Lemma 14.37): at
a consistent labelling whose reader slots carry the values of a selected word `sw` of the far and dual letters, the read
gate outputs the first half of `sw`, a selected word of the length of the inner port, and the second half of `sw`. -/
theorem outSel_readFold_ends (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hgR : ∀ a Q, readSlots (gate a Q) = []) (W Q : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readFold far dualL nextPort gate W Q))
    (hc : R.ConsistentNode laws (readFold far dualL nextPort gate W Q) ℓ) (s : SelWord R) (hs : s.letters = Q)
    (sw : SelWord R) (hsw : sw.letters = W.map far ++ (W.map dualL).reverse)
    (hv : readVals (readFold far dualL nextPort gate W Q) ℓ = sw.map (fun x => x.2.val)) :
    ∃ m : SelWord R, m.length = (innerPort nextPort W Q).length ∧
      outSel couponOut (readFold far dualL nextPort gate W Q) ℓ s = sw.take W.length ++ (m ++ sw.drop W.length) := by
  have hG : readSlots (castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q))
      (gateFold far dualL nextPort gate W Q)) = [] := by
    rw [readSlots_castTarget, readSlots_gateFold far dualL nextPort gate hgR]
  have hv' : readVals (readsOn (S := R.signature) (W.map far)) ℓ.2.2.2.1 ++
      readVals (readsOn (S := R.signature) (W.map dualL).reverse) ℓ.2.2.2.2.2.2 = sw.map (fun x => x.2.val) := by
    have e : readVals (readFold far dualL nextPort gate W Q) ℓ =
        readVals (castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q))
          (gateFold far dualL nextPort gate W Q)) ℓ.2.1 ++
          (readVals (readsOn (S := R.signature) (W.map far)) ℓ.2.2.2.1 ++
            ([] ++ readVals (readsOn (S := R.signature) (W.map dualL).reverse) ℓ.2.2.2.2.2.2)) := rfl
    rw [e, readVals_of_readSlots_nil hG, List.nil_append, List.nil_append] at hv
    exact hv
  have hsl : sw.length = W.length + W.length := by
    have := congrArg List.length hsw
    simpa [SelWord.letters] using this
  have hsplit : sw.map (fun x => x.2.val) =
      (sw.take W.length).map (fun x => x.2.val) ++ (sw.drop W.length).map (fun x => x.2.val) := by
    rw [← List.map_append, List.take_append_drop]
  rw [hsplit] at hv'
  obtain ⟨h₁, h₃⟩ := List.append_inj hv' (by
    rw [length_readVals_readsOn, List.length_map, List.length_map, List.length_take, Nat.min_eq_left (by omega)])
  have hO₁ := outSel_readsOn_of_readVals couponOut (W.map far) ℓ.2.2.2.1 (sw.take W.length)
    (by rw [SelWord.letters_take, hsw]; exact List.take_left' (by simp)) h₁
  have hO₃ := outSel_readsOn_of_readVals couponOut ((W.map dualL).reverse) ℓ.2.2.2.2.2.2 (sw.drop W.length)
    (by rw [SelWord.letters_drop, hsw]; exact List.drop_left' (by simp)) h₃
  have hx := letters_outSel couponLetters _ ℓ.2.1 s hs
  set x := outSel couponOut (castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q))
    (gateFold far dualL nextPort gate W Q)) ℓ.2.1 s with hxdef
  have hlx : x.length = W.length + ((innerPort nextPort W Q).length + W.length) := by
    have := congrArg List.length hx
    simpa [SelWord.letters] using this
  refine ⟨(x.drop (W.map far).length).take (innerPort nextPort W Q).length, ?_, ?_⟩
  · rw [List.length_take, List.length_drop, hlx, List.length_map]
    exact Nat.min_eq_left (by omega)
  · change outSel couponOut (SymPlGH.Evaluation.Odd.Record.Expr.tensor (readsOn (W.map far))
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (innerPort nextPort W Q))
        (readsOn (W.map dualL).reverse))) ℓ.2.2 x = _
    rw [outSel_readLayers couponOut ℓ.2.2 hc.2.1 _ hx, hO₁, hO₃]

end ReadGate

/-! ## The strips on their oracle values -/

section Strip

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

/-- **The output of a strip kept on its oracle value** (Lemma 14.37): on a pair of runs
`x y`, the first run, the part of the output selected word `sv` between the two runs as an explicit word, and the second
run; on any other value the explicit word `sv`. -/
def stripOutT (σo : DecoSel RT RT.Perms) (sv : SelWord RT) : DecoSel RT RT.Perms :=
  match σo with
  | .cat x y => .cat x (.cat (.lit ((sv.drop (DecoSel.len PT x)).take
      (sv.length - DecoSel.len PT x - DecoSel.len PT y))) y)
  | _ => .lit sv

/-- **The output of a strip kept on a pair of runs denotes the output selected word** when the two runs denote its
two ends. -/
theorem den_stripOutT (x y : DecoSel RT RT.Perms) (sv : SelWord RT)
    (hx : sv.take (DecoSel.len PT x) = DecoSel.den PT DT x)
    (hy : sv.drop (sv.length - DecoSel.len PT y) = DecoSel.den PT DT y)
    (hl : DecoSel.len PT x + DecoSel.len PT y ≤ sv.length) :
    DecoSel.den PT DT (stripOutT PT (.cat x y) sv) = sv := by
  have hk : DecoSel.len PT x + (sv.length - DecoSel.len PT x - DecoSel.len PT y) = sv.length - DecoSel.len PT y := by
    omega
  have e : sv.drop (DecoSel.len PT x) = (sv.drop (DecoSel.len PT x)).take
      (sv.length - DecoSel.len PT x - DecoSel.len PT y) ++ sv.drop (sv.length - DecoSel.len PT y) := by
    conv_lhs => rw [← List.take_append_drop (sv.length - DecoSel.len PT x - DecoSel.len PT y)
      (sv.drop (DecoSel.len PT x))]
    congr 1
    simp only [List.drop_drop]
    congr 1
  show DecoSel.den PT DT x ++ ((sv.drop (DecoSel.len PT x)).take
    (sv.length - DecoSel.len PT x - DecoSel.len PT y) ++ DecoSel.den PT DT y) = sv
  rw [← hx, ← hy, ← e, List.take_append_drop]

/-- **The output of a strip read by reference denotes its output selected word** (Lemma 14.37): when its entry
is the read gate of a word on a gate family without readers at a consistent labelling reading the slots of the
selected word of a pair of runs, the pair carrying the far word and the reversed dual word, the first run as long as
the word. -/
theorem den_stripOutT_of_readFold (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
    (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
      (couponOut k g su).letters = RT.signature.output k)
    (far dualL : Fin RT.letters → Fin RT.letters)
    (nextPort : Fin RT.letters → List (Fin RT.letters) → List (Fin RT.letters))
    (gate : ∀ (a : Fin RT.letters) (Q : List (Fin RT.letters)),
      OExpr RT.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
    (hgR : ∀ a Q, readSlots (gate a Q) = []) (W Q : List (Fin RT.letters)) {u v : List (Fin RT.letters)}
    (e : OExpr RT.signature u v)
    (hE : (⟨u, v, e⟩ : Σ a b, OExpr RT.signature a b) = ⟨Q, _, readFold far dualL nextPort gate W Q⟩)
    (ℓ : Expr.Labels RT.Perms RT.readerCount e) (hc : RT.ConsistentNode laws e ℓ) (x y : DecoSel RT RT.Perms)
    (hv : readVals e ℓ = (DecoSel.den PT DT (.cat x y)).map (fun z => z.2.val))
    (hlet : (DecoSel.den PT DT (.cat x y)).letters = W.map far ++ (W.map dualL).reverse)
    (hlx : DecoSel.len PT x = W.length) (s : SelWord RT) (hs : s.letters = u) :
    DecoSel.den PT DT (stripOutT PT (.cat x y) (outSel couponOut e ℓ s)) = outSel couponOut e ℓ s := by
  obtain ⟨hu, h₂⟩ := Sigma.mk.inj_iff.mp hE
  subst hu
  obtain ⟨hv', h₃⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h₂)
  subst hv'
  obtain rfl := eq_of_heq h₃
  obtain ⟨m, -, hout⟩ := outSel_readFold_ends (laws := laws) couponOut far dualL nextPort gate couponLetters hgR W _ ℓ
    hc s hs _ hlet hv
  have hxl : (DecoSel.den PT DT x).length = W.length := by rw [← DecoSel.len_eq PT DT x, hlx]
  have ht : (DecoSel.den PT DT (.cat x y)).take W.length = DecoSel.den PT DT x := by
    rw [DecoSel.den_cat]
    exact List.take_left' hxl
  have hd : (DecoSel.den PT DT (.cat x y)).drop W.length = DecoSel.den PT DT y := by
    rw [DecoSel.den_cat]
    exact List.drop_left' hxl
  rw [ht, hd] at hout
  rw [hout]
  have hlx' := DecoSel.len_eq PT DT x
  have hly := DecoSel.len_eq PT DT y
  refine den_stripOutT PT DT x y _ ?_ ?_ ?_
  · rw [hlx']
    exact List.take_left' rfl
  · have hlen : (DecoSel.den PT DT x ++ (m ++ DecoSel.den PT DT y)).length - DecoSel.len PT y =
        (DecoSel.den PT DT x ++ m).length := by
      simp only [List.length_append, hly]
      omega
    rw [hlen, ← List.append_assoc]
    exact List.drop_left' rfl
  · simp only [List.length_append, hlx', hly]
    omega

/-- A strip output kept on an oracle value without slots of a duplication has none. -/
theorem noDupRef_stripOutT (σo : DecoSel RT RT.Perms) (hσo : NoDupRef σo) (sv : SelWord RT) :
    NoDupRef (stripOutT PT σo sv) := by
  cases σo with
  | cat x y => exact ⟨hσo.1, trivial, hσo.2⟩
  | _ =>
      show NoDupRef (DecoSel.lit sv : DecoSel RT RT.Perms)
      trivial

/-- **A strip output kept on a pair of runs has the tokens of the runs and three more.** -/
theorem ntok_stripOutT (x y : DecoSel RT RT.Perms) (sv : SelWord RT) :
    ntok (stripOutT PT (.cat x y) sv) = ntok x + ntok y + 3 := by
  show ntok (DecoSel.cat x (DecoSel.cat (DecoSel.lit _) y)) = _
  rw [ntok_cat, ntok_cat, ntok_lit]
  omega

/-- **A strip output kept on a pair of small runs has small tokens** when the part of the output selected word between
the runs has at most `LW` letters. -/
theorem smallToks_stripOutT {LW JB : ℕ} (x y : DecoSel RT RT.Perms) (sv : SelWord RT) (hx : SmallToks LW JB x)
    (hy : SmallToks LW JB y) (hm : sv.length ≤ DecoSel.len PT x + DecoSel.len PT y + LW) :
    SmallToks LW JB (stripOutT PT (.cat x y) sv) := by
  show SmallToks LW JB (DecoSel.cat x (DecoSel.cat (DecoSel.lit _) y))
  rw [smallToks_cat, smallToks_cat, smallToks_lit, List.length_take, List.length_drop]
  exact ⟨hx, le_trans (Nat.min_le_left _ _) (by omega), hy⟩

/-- **A strip coupon**: a table entry of a strip label other than the transport label. -/
def isStripT {n : ℕ} {S : CouponSignature n} (stripL : ℕ → Bool) (trLabel : ℕ) : CExpr S → Bool
  | .table l _ _ => decide (l ≠ trLabel) && stripL l
  | _ => false

/-- A table entry is a strip coupon when its label is a strip label other than the transport label. -/
theorem isStripT_table {n : ℕ} {S : CouponSignature n} {stripL : ℕ → Bool} {trLabel l : ℕ} {a b : ℕ × Bool} :
    isStripT stripL trLabel (CExpr.table (S := S) l a b) = true ↔ l ≠ trLabel ∧ stripL l = true := by
  simp [isStripT]

variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)

variable (laws) in
open Classical in
/-- **The output of a table entry through its typed image kept on an oracle value** (Lemma 14.37): `kfOutT` with the
output selected word of the typed image kept on the value `σo` (`stripOutT`). -/
def kfOutST (l : ℕ) (u v : Word) (ρ : H) (τ : List (Fin d)) (σo : DecoSel RT RT.Perms) (σ : (decoAlg PT DT).Sel) :
    (decoAlg PT DT).Sel :=
  match table₀ l u v with
  | some e =>
      if hU : Expr.Untwisted T.σ e then
        match slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) τ with
        | some ℓ => stripOutT PT σo (outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ ((decoAlg PT DT).den σ))
        | none => σ
      else σ
  | none => σ

omit [Fintype H] in
/-- **The output of a table entry kept on an oracle value denotes the output of its typed image** where the value
keeps the output selected word of the typed image at the labels of the slots. -/
theorem den_kfOutST (l : ℕ) (u v : Word) (ρ : H) (τ : List (Fin d)) (σo : DecoSel RT RT.Perms)
    (σ : (decoAlg PT DT).Sel)
    (h : ∀ e (hU : Expr.Untwisted T.σ e) ℓ, table₀ l u v = some e →
      slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) τ = some ℓ →
        DecoSel.den PT DT (stripOutT PT σo (outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ
          (DecoSel.den PT DT σ))) = outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ (DecoSel.den PT DT σ)) :
    DecoSel.den PT DT (kfOutST laws T PT DT I lo₀ table₀ couponOut l u v ρ τ σo σ) =
      DecoSel.den PT DT (kfOutT laws T I lo₀ table₀ PT DT couponOut l u v ρ τ σ) := by
  unfold kfOutST kfOutT
  cases he : table₀ l u v with
  | none => rfl
  | some e =>
      by_cases hU : Expr.Untwisted T.σ e
      · simp only [hU, ↓reduceDIte]
        cases hs : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) τ with
        | none => rfl
        | some ℓ => exact h e hU ℓ he hs
      · simp only [hU, ↓reduceDIte]

omit [Fintype H] in
/-- The output of a table entry kept on an oracle value without slots of a duplication has none where its input has
none. -/
theorem noDupRef_kfOutST (l : ℕ) (u v : Word) (ρ : H) (τ : List (Fin d)) (σo : DecoSel RT RT.Perms)
    (hσo : NoDupRef σo) (σ : (decoAlg PT DT).Sel) (hσ : NoDupRef σ) :
    NoDupRef (kfOutST laws T PT DT I lo₀ table₀ couponOut l u v ρ τ σo σ) := by
  unfold kfOutST
  cases he : table₀ l u v with
  | none => exact hσ
  | some e =>
      by_cases hU : Expr.Untwisted T.σ e
      · simp only [hU, ↓reduceDIte]
        cases hs : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) τ with
        | none => exact hσ
        | some ℓ => exact noDupRef_stripOutT PT σo hσo _
      · simp only [hU, ↓reduceDIte]
        exact hσ

omit [Fintype H] in
/-- The output of a table entry kept on an oracle value has at most the tokens of its input and of the value, and two
more. -/
theorem ntok_kfOutST_le (l : ℕ) (u v : Word) (ρ : H) (τ : List (Fin d)) (σo : DecoSel RT RT.Perms)
    (σ : (decoAlg PT DT).Sel) :
    ntok (kfOutST laws T PT DT I lo₀ table₀ couponOut l u v ρ τ σo σ) ≤ ntok σ + (ntok σo + 2) := by
  unfold kfOutST
  cases he : table₀ l u v with
  | none => dsimp only; omega
  | some e =>
      by_cases hU : Expr.Untwisted T.σ e
      · simp only [hU, ↓reduceDIte]
        cases hs : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) τ with
        | none => dsimp only; omega
        | some ℓ =>
            dsimp only
            cases σo with
            | cat x y =>
                rw [ntok_stripOutT, ntok_cat]
                omega
            | _ =>
                show ntok (DecoSel.lit _ : DecoSel RT RT.Perms) ≤ _
                rw [ntok_lit]
                omega
      · simp only [hU, ↓reduceDIte]
        omega

variable (laws) in
/-- **The output selected words of the word nodes at the typed datum with the strips on their oracle values**
(Lemma 14.37): at a table entry of a strip label other than the transport the output of its typed image kept
on the oracle value (`kfOutST`), at every other word node the output `memoHoutS`. -/
def memoHoutST (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) (c : CExpr R₀.signature) (ρ : H) (off : ℕ)
    (σ : (decoAlg PT DT).Sel) : (decoAlg PT DT).Sel :=
  if isStripT stripL trLabel c = true then
    match c with
    | .table l s t => kfOutST laws T PT DT I lo₀ table₀ couponOut l (portWordAt ws s) (portWordAt ws t) ρ
        (selTurns hr (DecoSel.den PT DT (Or off))) (Or off) σ
    | _ => σ
  else memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT DT couponOut cl tr trLabel hr Or Ir c ρ off σ

omit [Fintype H] in
/-- Off the strip coupons the output with the strips on their oracle values is `memoHoutS`. -/
theorem memoHoutST_of_not (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) {c : CExpr R₀.signature}
    (hst : isStripT stripL trLabel c = false) (ρ : H) (off : ℕ) (σ : (decoAlg PT DT).Sel) :
    memoHoutST laws T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr stripL Or Ir c ρ off σ =
      memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT DT couponOut cl tr trLabel hr Or Ir c ρ off σ := by
  unfold memoHoutST
  exact ite_eq_right (by rw [hst]; exact Bool.false_ne_true)

omit [Fintype H] in
/-- At a strip coupon the output with the strips on their oracle values is the output of the typed image of the entry
kept on the oracle value. -/
theorem memoHoutST_strip (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) {l : ℕ} (hl : l ≠ trLabel)
    (hs : stripL l = true) (a b : ℕ × Bool) (ρ : H) (off : ℕ) (σ : (decoAlg PT DT).Sel) :
    memoHoutST laws T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr stripL Or Ir (.table l a b) ρ off σ =
      kfOutST laws T PT DT I lo₀ table₀ couponOut l (portWordAt ws a) (portWordAt ws b) ρ
        (selTurns hr (DecoSel.den PT DT (Or off))) (Or off) σ := by
  unfold memoHoutST
  exact ite_eq_left (isStripT_table.mpr ⟨hl, hs⟩)

omit [Fintype H] in
/-- **The output of the word nodes with the strips on their oracle values denotes the output of the word handle at the
typed datum** (Lemma 14.37) where, at every strip, the oracle value keeps the output selected word of the
typed image of the entry at the labels of the slots of the value (`den_stripOutT_of_readFold`). -/
theorem den_memoHoutST (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) (c : CExpr R₀.signature) (ρ : H)
    (off : ℕ) (σ : (decoAlg PT DT).Sel)
    (hstrip : ∀ l s t, c = .table l s t → l ≠ trLabel → stripL l = true → ∀ e (hU : Expr.Untwisted T.σ e) ℓ,
      table₀ l (portWordAt ws s) (portWordAt ws t) = some e →
      slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
        some ℓ →
        DecoSel.den PT DT (stripOutT PT (Or off) (outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ
          (DecoSel.den PT DT σ))) = outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ (DecoSel.den PT DT σ)) :
    DecoSel.den PT DT (memoHoutST laws T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr stripL Or Ir c ρ off σ) =
      DecoSel.den PT DT (memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT DT couponOut cl tr trLabel hr Or Ir c ρ off
        σ) := by
  cases hst : isStripT stripL trLabel c with
  | false => rw [memoHoutST_of_not T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws) stripL Or Ir hst]
  | true =>
      cases c with
      | table l s t =>
          obtain ⟨hl, hs⟩ := isStripT_table.mp hst
          rw [memoHoutST_strip T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws) stripL Or Ir hl hs]
          have hmS : memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT DT couponOut cl tr trLabel hr Or Ir
              (.table l s t) ρ off σ = kfOutT laws T I lo₀ table₀ PT DT couponOut l (portWordAt ws s)
                (portWordAt ws t) ρ (selTurns hr (DecoSel.den PT DT (Or off))) σ := by
            change (if l = trLabel then _ else _ : (decoAlg PT DT).Sel) = _
            rw [ite_eq_right hl]
          rw [hmS]
          exact den_kfOutST T PT DT I lo₀ table₀ couponOut (laws := laws) l _ _ ρ _ (Or off) σ
            (fun e hU ℓ he hs' => hstrip l s t rfl hl hs e hU ℓ he hs')
      | _ => simp [isStripT] at hst

omit [Fintype H] in
/-- **The output of the word nodes with the strips on their oracle values has no slot of a duplication** where its
input and the oracle values have none. -/
theorem noDupRef_memoHoutST (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) (hO : ∀ off, NoDupRef (Or off))
    (c : CExpr R₀.signature) (ρ : H) (off : ℕ) (σ : (decoAlg PT DT).Sel) (hσ : NoDupRef σ) :
    NoDupRef (memoHoutST laws T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr stripL Or Ir c ρ off σ) := by
  cases hst : isStripT stripL trLabel c with
  | false =>
      rw [memoHoutST_of_not T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws) stripL Or Ir hst]
      exact noDupRef_memoHoutS T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws) Or Ir hO c ρ off σ hσ
  | true =>
      cases c with
      | table l s t =>
          obtain ⟨hl, hs⟩ := isStripT_table.mp hst
          rw [memoHoutST_strip T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws) stripL Or Ir hl hs]
          exact noDupRef_kfOutST T PT DT I lo₀ table₀ couponOut (laws := laws) l _ _ ρ _ (Or off) (hO off) σ hσ
      | _ => simp [isStripT] at hst

variable (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  (code : RT.Perms ↪ Fin d)

/-- **The output handle of the walk at the lifts at the typed datum with the strips on their oracle values**
(Lemma 14.37): `tdHoutL` at every node other than a strip coupon,
and at a strip coupon the output of its typed image kept on the oracle value (`memoHoutST`). -/
def tdHoutLS (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) (c : CExpr R₀.signature) (y : List (Fin d))
    (off : ℕ) (ρ : H) (σ : (AL).Sel) : (AL).Sel :=
  if isStripT stripL trLabel c = true then
    toAL T readers hreaders un hun act PT DT hunlo hS hcons
      (memoHoutST laws T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr stripL Or Ir c ρ off σ.1)
  else
    tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
      hr couponOutL code Or Ir c y off ρ σ

/-- At a strip coupon the output handle with the strips on their oracle values is the typed term of `memoHoutST`. -/
theorem tdHoutLS_eq_strip (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) {c : CExpr R₀.signature}
    (hst : isStripT stripL trLabel c = true) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel) :
    tdHoutLS T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
        (laws := laws) couponOutL code stripL Or Ir c y off ρ σ =
      toAL T readers hreaders un hun act PT DT hunlo hS hcons
        (memoHoutST laws T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr stripL Or Ir c ρ off σ.1) := by
  unfold tdHoutLS
  exact ite_eq_left hst

/-- Off the strip coupons the output handle with the strips on their oracle values is `tdHoutL`. -/
theorem tdHoutLS_of_not (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) {c : CExpr R₀.signature}
    (hst : isStripT stripL trLabel c = false) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel) :
    tdHoutLS T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
        (laws := laws) couponOutL code stripL Or Ir c y off ρ σ =
      tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
        trLabel hr couponOutL code Or Ir c y off ρ σ := by
  unfold tdHoutLS
  exact ite_eq_right (by rw [hst]; exact Bool.false_ne_true)

/-- **At a strip coupon the output handle with the strips on their oracle values is the output of the typed image of
its entry kept on the oracle value**, on oracle values and an input without slots of a duplication. -/
theorem tdHoutLS_strip (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) (hO : ∀ off, NoDupRef (Or off))
    {l : ℕ} (hl : l ≠ trLabel) (hs : stripL l = true) (a b : ℕ × Bool) (y : List (Fin d)) (off : ℕ) (ρ : H)
    (σ : (AL).Sel) :
    (tdHoutLS T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
        (laws := laws) couponOutL code stripL Or Ir (.table l a b) y off ρ σ).1 =
      kfOutST laws T PT DT I lo₀ table₀ couponOut l (portWordAt ws a) (portWordAt ws b) ρ
        (selTurns hr (DecoSel.den PT DT (Or off))) (Or off) σ.1 := by
  rw [tdHoutLS_eq_strip T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
      (laws := laws) couponOutL code stripL Or Ir (isStripT_table.mpr ⟨hl, hs⟩) y off ρ σ,
    toAL_of_noDupRef T readers hreaders un hun act PT DT hunlo hS hcons
      (noDupRef_memoHoutST T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws) stripL Or Ir hO _ ρ off
        σ.1 σ.2)]
  exact memoHoutST_strip T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws) stripL Or Ir hl hs a b ρ
    off σ.1

/-- **The output handle with the strips on their oracle values denotes the output of `tdHoutL`** where, at every
strip, the oracle value keeps the output selected word of the typed image of the entry. -/
theorem den_tdHoutLS (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) (c : CExpr R₀.signature)
    (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel)
    (hstrip : ∀ l s t, c = .table l s t → l ≠ trLabel → stripL l = true → ∀ e (hU : Expr.Untwisted T.σ e) ℓ,
      table₀ l (portWordAt ws s) (portWordAt ws t) = some e →
      slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
        some ℓ →
        DecoSel.den PT DT (stripOutT PT (Or off) (outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ
          (DecoSel.den PT DT σ.1))) =
          outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ (DecoSel.den PT DT σ.1)) :
    (AL).den (tdHoutLS T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
        (laws := laws) couponOutL code stripL Or Ir c y off ρ σ) =
      (AL).den (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl
        tr trLabel hr couponOutL code Or Ir c y off ρ σ) := by
  cases hst : isStripT stripL trLabel c with
  | false =>
      rw [tdHoutLS_of_not T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
        hr (laws := laws) couponOutL code stripL Or Ir hst y off ρ σ]
  | true =>
      have hw : IsWordNode c := by
        cases c with
        | table _ _ _ => trivial
        | _ => simp [isStripT] at hst
      rw [tdHoutLS_eq_strip T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
        hr (laws := laws) couponOutL code stripL Or Ir hst y off ρ σ]
      exact (den_toAL T readers hreaders un hun act PT DT hunlo hS hcons _).trans
        ((congrArg (untypeSel readers un hun) (den_memoHoutST T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr
          (laws := laws) stripL Or Ir c ρ off σ.1 hstrip)).trans
          (den_tdHoutL_word T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
            hr (laws := laws) couponOutL code Or Ir hw y off ρ σ).symm)

/-- **Every output of the walk at the lifts with the strips on their oracle values has at most `Ω + 6 P.length + 3`
tokens more than its input** for oracle values of at most `Ω` tokens. -/
theorem ntok_tdHoutLS_le (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) (Ω : ℕ)
    (hΩ : ∀ off, ntok (Or off) ≤ Ω) (c : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel) :
    ntok (tdHoutLS T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
      (laws := laws) couponOutL code stripL Or Ir c y off ρ σ).1 ≤ ntok σ.1 + (Ω + 6 * PT.length + 3) := by
  cases hst : isStripT stripL trLabel c with
  | false =>
      rw [tdHoutLS_of_not T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
        hr (laws := laws) couponOutL code stripL Or Ir hst y off ρ σ]
      exact ntok_tdHoutL_le T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
        hr (laws := laws) couponOutL code Or Ir Ω hΩ c y off ρ σ
  | true =>
      rw [tdHoutLS_eq_strip T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
        hr (laws := laws) couponOutL code stripL Or Ir hst y off ρ σ]
      refine le_trans (ntok_toAL_le T readers hreaders un hun act PT DT hunlo hS hcons _) ?_
      cases c with
      | table l a b =>
          obtain ⟨hl, hs⟩ := isStripT_table.mp hst
          have h1 := congrArg ntok (memoHoutST_strip T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws)
            stripL Or Ir hl hs a b ρ off σ.1)
          have := ntok_kfOutST_le T PT DT I lo₀ table₀ couponOut (laws := laws) l (portWordAt ws a) (portWordAt ws b)
            ρ (selTurns hr (DecoSel.den PT DT (Or off))) (Or off) σ.1
          have := hΩ off
          omega
      | _ => simp [isStripT] at hst

end Strip

end SymPlGH.Record.Direct
