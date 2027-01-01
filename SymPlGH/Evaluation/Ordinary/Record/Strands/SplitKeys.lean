module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.OddKeys

/-!
# The splits from letters read off by keys

See Lemma 17.27. With letters read off by keys from the blocks at the tags, the form of a split, of
`X` or of `Xᵛ` alike, and its output and input conditions follow (`split_lform_of_keys`, `split_out_of_keys`,
`split_kill_of_keys`). The blocks vanish off the law when their nonzero entries step the labels by the tags
(`split_hlaw_of_steps`). The signs of the crossings of an edge square to one (`bitSign_mul_self_eq_one`,
`edgeSign_mul_self`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Signs of square one -/

/-- A sign of a bit squares to one. -/
theorem bitSign_mul_self_eq_one {K : Type} [CommRing K] (a : ZMod 2) : bitSign (K := K) a * bitSign a = 1 := by
  unfold bitSign
  split_ifs <;> ring

/-- The sign of the crossings of an edge squares to one. -/
theorem edgeSign_mul_self {sd : ℕ} [NeZero sd] {K : Type} [CommRing K] (par : Fin sd → ZMod 2)
    (xs : List (Fin sd)) : edgeSign (K := K) par xs * edgeSign par xs = 1 := by
  have hmul : ∀ a b : K, a * a = 1 → b * b = 1 → a * b * (a * b) = 1 := fun a b ha hb => by
    rw [show a * b * (a * b) = a * a * (b * b) by ring, ha, hb, one_mul]
  unfold edgeSign
  exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (bitSign_mul_self_eq_one _) (bitSign_mul_self_eq_one _))
    (bitSign_mul_self_eq_one _)) (bitSign_mul_self_eq_one _)) (bitSign_mul_self_eq_one _)

/-! ## The splits -/

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}
  {σ' : Fin T.letters → ι} {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

omit [Fintype G] [Fintype J₀] [DecidableEq J₀] in
/-- **A nonzero entry of the program of a split at a label** is a nonzero value of its letters at the
configuration and the label, when one of its words has its length. -/
theorem split_posVal_of_kern [NeZero n] (b : Bool) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (ys xs : List (Fin sd))
    (hk : κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
      (.split b) t refs) ys xs) ≠ 0) (hlen : ys.length = 6 ∨ xs.length = 4) :
    posVal (SplitCond crd (cfgTrX tagTr lineR trXL (.split b) t refs l)) (splitPos crd)
      (fun j => frCfg frL t refs (.split b j) l) ys xs ≠ 0 := by
  have hk' := (map_ne_zero κ).1 hk
  unfold roleProgAt at hk'
  rw [progMoves_split] at hk'
  exact splitT_posVal_ne crd par _ _ _ (fun j => frCfg frL t refs (.split b j) l) ys xs hk' hlen

/-- **The form of a split from letters read off by keys** (Lemma 17.27). -/
theorem split_lform_of_keys [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (b : Bool) {kt : ℕ}
    (refs : TagRefs) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (SplitCond crd (xTrs tagTr lineR trXL l (.split b) (v, v₁, v₂)))
      (splitPos crd) (fun j => frL (.split b j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hBc : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) p = some q →
      tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) t p =
        Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b))))),
      EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) t p o i = 0) :
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) (kt := kt) Fr legs idx Ψ :=
  lform_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr tup hB htotL legs idx Ψ
    (fun v v₁ v₂ l => SplitCond crd (xTrs tagTr lineR trXL l (.split b) (v, v₁, v₂))) (splitPos crd)
    (fun v v₁ v₂ l j => frL (.split b j) v v₁ v₂ l)
    (fun t l o i => (split_atomMatAt_tup ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj b t refs l Fr
      tup o i).trans
        (splitVal_eq_posVal crd _ (fun j => frCfg frL t refs (.split b j) l) _ _))
    Bc hread hBc hfit hlaw

omit [Fintype G] in
/-- **The output condition of a split from letters read off by keys.** -/
theorem split_out_of_keys [NeZero n] (b : Bool) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (SplitCond crd (xTrs tagTr lineR trXL l (.split b) (v, v₁, v₂)))
      (splitPos crd) (fun j => frL (.split b j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LOutTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.split b) (kt := kt) refs Fr
      (ρ.letter (.odd b)) (ρ.letter .even) (cfgTrXAt tagTr lineR trXL (.split b) 1 refs)
        (cfgTrXAt tagTr lineR trXL (.split b) 2 refs) :=
  lout_two_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.split b) refs Fr tup hsp
    (ρ.letter (.odd b)) (ρ.letter .even) (cfgTrXAt tagTr lineR trXL (.split b) 1 refs)
      (cfgTrXAt tagTr lineR trXL (.split b) 2 refs) (split_output ρ b)
    (by rw [sOf_odd]; norm_num) (by rw [sOf_even]; norm_num)
    (fun v v₁ v₂ l => SplitCond crd (xTrs tagTr lineR trXL l (.split b) (v, v₁, v₂))) (splitPos crd)
    (fun v v₁ v₂ l j => frL (.split b j) v v₁ v₂ l)
    Bc
    (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l _ _ xs hk => split_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par b t refs l _ xs
      hk (Or.inl (by rw [List.length_append, digits_trCoord, digits_trCoord, List.length_ofFn, List.length_ofFn,
        sOf_odd, sOf_even])))
    hfit

omit [Fintype G] in
/-- **The input condition of a split from letters read off by keys.** -/
theorem split_kill_of_keys [NeZero n] (b : Bool) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (SplitCond crd (xTrs tagTr lineR trXL l (.split b) (v, v₁, v₂)))
      (splitPos crd) (fun j => frL (.split b j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.split b) (kt := kt) refs Fr
      (ρ.letter (.odd b)) (cfgTrXAt tagTr lineR trXL (.split b) 0 refs) :=
  lkill_one_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.split b) refs Fr tup hsp
    (ρ.letter (.odd b)) (cfgTrXAt tagTr lineR trXL (.split b) 0 refs) (split_input ρ b)
      (by rw [sOf_odd]; norm_num)
    (fun v v₁ v₂ l => SplitCond crd (xTrs tagTr lineR trXL l (.split b) (v, v₁, v₂))) (splitPos crd)
    (fun v v₁ v₂ l j => frL (.split b j) v v₁ v₂ l)
    Bc
    (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l _ ys hk => split_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par b t refs l ys _
      hk (Or.inr (by rw [digits_trCoord, List.length_ofFn, sOf_odd])))
    hfit

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
