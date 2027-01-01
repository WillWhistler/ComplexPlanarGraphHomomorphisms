module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.SplitKeys

/-!
# The cups, caps and edges of odd letters from letters read off by keys

See Lemma 17.27. With letters read off by keys from the blocks at the tags, the form of a cup, a cap
and an edge of odd letters and their output and input conditions follow (`cup_lform_of_keys`, `cup_out_of_keys`,
`cup_kill_of_keys`, `cap_lform_of_keys`, `cap_kill_of_keys`, `edge_lform_of_keys`, `edge_out_of_keys`,
`edge_kill_of_keys`); the edge reads its letters off its block times the sign of its crossings. The blocks vanish off
the law when their nonzero entries step the labels by the tags (`cup_hlaw_of_steps`, `cap_hlaw_of_steps`,
`edge_hlaw_of_steps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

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
/-- **A nonzero entry of the program of a cup of two odd letters at a label** is a nonzero value of its letters at the
configuration and the label, when one of its words has its length. -/
theorem cup_posVal_of_kern [NeZero n] (b : Bool) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (ys xs : List (Fin sd))
    (hk : κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
      (.cup b) t refs) ys xs) ≠ 0) (hlen : ys.length = 8 ∨ xs.length = 2) :
    posVal (CupCond crd (cfgTrX tagTr lineR trXL (.cup b) t refs l)) (cupPos crd)
      (fun j => frCfg frL t refs (.cup b j) l) ys xs ≠ 0 := by
  have hk' := (map_ne_zero κ).1 hk
  unfold roleProgAt at hk'
  rw [progMoves_cup] at hk'
  exact cupT_posVal_ne crd par _ _ _ (fun j => frCfg frL t refs (.cup b j) l) ys xs hk' hlen

/-- **The form of a cup of two odd letters from letters read off by keys** (Lemma 17.27). -/
theorem cup_lform_of_keys [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (b : Bool) {kt : ℕ}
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
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (CupCond crd (xTrs tagTr lineR trXL l (.cup b) (v, v₁, v₂)))
      (cupPos crd) (fun j => frL (.cup b j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hBc : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) p = some q →
      tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) t p =
        Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b))))),
      EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) t p o i = 0) :
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) (kt := kt) Fr legs idx Ψ :=
  lform_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr tup hB htotL legs idx Ψ
    (fun v v₁ v₂ l => CupCond crd (xTrs tagTr lineR trXL l (.cup b) (v, v₁, v₂))) (cupPos crd)
    (fun v v₁ v₂ l j => frL (.cup b j) v v₁ v₂ l)
    (fun t l o i => (cup_atomMatAt_tup ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj b t refs l Fr
      tup o i).trans
        (cupVal_eq_posVal crd _ (fun j => frCfg frL t refs (.cup b j) l) _ _))
    Bc hread hBc hfit hlaw

omit [Fintype G] in
/-- **The output condition of a cup of two odd letters from letters read off by keys.** -/
theorem cup_out_of_keys [NeZero n] (b : Bool) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (CupCond crd (xTrs tagTr lineR trXL l (.cup b) (v, v₁, v₂)))
      (cupPos crd) (fun j => frL (.cup b j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LOutTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.cup b) (kt := kt) refs Fr
      (ρ.letter (.odd b)) (ρ.letter (.odd (!b))) (cfgTrXAt tagTr lineR trXL (.cup b) 1 refs)
        (cfgTrXAt tagTr lineR trXL (.cup b) 2 refs) :=
  lout_two_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.cup b) refs Fr tup hsp
    (ρ.letter (.odd b)) (ρ.letter (.odd (!b))) (cfgTrXAt tagTr lineR trXL (.cup b) 1 refs)
      (cfgTrXAt tagTr lineR trXL (.cup b) 2 refs) (cup_output ρ b)
    (by rw [sOf_odd]; norm_num) (by rw [sOf_odd]; norm_num)
    (fun v v₁ v₂ l => CupCond crd (xTrs tagTr lineR trXL l (.cup b) (v, v₁, v₂))) (cupPos crd)
    (fun v v₁ v₂ l j => frL (.cup b j) v v₁ v₂ l)
    Bc
    (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l _ _ xs hk => cup_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par b t refs l _ xs
      hk (Or.inl (by rw [List.length_append, digits_trCoord, digits_trCoord, List.length_ofFn, List.length_ofFn,
        sOf_odd, sOf_odd])))
    hfit

omit [Fintype G] in
/-- **The input condition of a cup of two odd letters from letters read off by keys.** -/
theorem cup_kill_of_keys [NeZero n] (b : Bool) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (CupCond crd (xTrs tagTr lineR trXL l (.cup b) (v, v₁, v₂)))
      (cupPos crd) (fun j => frL (.cup b j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.cup b) (kt := kt) refs Fr
      (ρ.letter .even) (cfgTrXAt tagTr lineR trXL (.cup b) 0 refs) :=
  lkill_one_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.cup b) refs Fr tup hsp
    (ρ.letter .even) (cfgTrXAt tagTr lineR trXL (.cup b) 0 refs) (cup_input ρ b) (by rw [sOf_even]; norm_num)
    (fun v v₁ v₂ l => CupCond crd (xTrs tagTr lineR trXL l (.cup b) (v, v₁, v₂))) (cupPos crd)
    (fun v v₁ v₂ l j => frL (.cup b j) v v₁ v₂ l)
    Bc
    (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l _ ys hk => cup_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par b t refs l ys _
      hk (Or.inr (by rw [digits_trCoord, List.length_ofFn, sOf_even])))
    hfit

omit [Fintype G] [Fintype J₀] [DecidableEq J₀] in
/-- **A nonzero entry of the program of a cap of two odd letters at a label** is a nonzero value of its letters at the
configuration and the label, when one of its words has its length. -/
theorem cap_posVal_of_kern [NeZero n] (b : Bool) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (ys xs : List (Fin sd))
    (hk : κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
      (.cap b) t refs) ys xs) ≠ 0) (hlen : ys.length = 0 ∨ xs.length = 8) :
    posVal (CapCond crd (cfgTrX tagTr lineR trXL (.cap b) t refs l)) (capPos crd)
      (fun j => frCfg frL t refs (.cap b j) l) ys xs ≠ 0 := by
  have hk' := (map_ne_zero κ).1 hk
  unfold roleProgAt at hk'
  rw [progMoves_cap] at hk'
  exact capT_posVal_ne crd par _ _ _ (fun j => frCfg frL t refs (.cap b j) l) ys xs hk' hlen

/-- **The form of a cap of two odd letters from letters read off by keys** (Lemma 17.27). -/
theorem cap_lform_of_keys [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (b : Bool) {kt : ℕ}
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
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cap b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (CapCond crd (xTrs tagTr lineR trXL l (.cap b) (v, v₁, v₂)))
      (capPos crd) (fun j => frL (.cap b j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hBc : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cap b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) p = some q →
      tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) t p =
        Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cap b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cap b))))),
      EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) t p o i = 0) :
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) (kt := kt) Fr legs idx Ψ :=
  lform_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr tup hB htotL legs idx Ψ
    (fun v v₁ v₂ l => CapCond crd (xTrs tagTr lineR trXL l (.cap b) (v, v₁, v₂))) (capPos crd)
    (fun v v₁ v₂ l j => frL (.cap b j) v v₁ v₂ l)
    (fun t l o i => (cap_atomMatAt_tup ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj b t refs l Fr
      tup o i).trans
        (capVal_eq_posVal crd _ (fun j => frCfg frL t refs (.cap b j) l) _ _))
    Bc hread hBc hfit hlaw

omit [Fintype G] in
/-- **The input condition of a cap of two odd letters from letters read off by keys.** -/
theorem cap_kill_of_keys [NeZero n] (b : Bool) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cap b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (CapCond crd (xTrs tagTr lineR trXL l (.cap b) (v, v₁, v₂)))
      (capPos crd) (fun j => frL (.cap b j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cap b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LKillTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.cap b) (kt := kt) refs Fr
      (ρ.letter (.odd b)) (ρ.letter (.odd (!b))) (cfgTrXAt tagTr lineR trXL (.cap b) 0 refs)
        (cfgTrXAt tagTr lineR trXL (.cap b) 1 refs) :=
  lkill_two_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.cap b) refs Fr tup hsp
    (ρ.letter (.odd b)) (ρ.letter (.odd (!b))) (cfgTrXAt tagTr lineR trXL (.cap b) 0 refs)
      (cfgTrXAt tagTr lineR trXL (.cap b) 1 refs) (cap_input ρ b)
    (by rw [sOf_odd]; norm_num) (by rw [sOf_odd]; norm_num)
    (fun v v₁ v₂ l => CapCond crd (xTrs tagTr lineR trXL l (.cap b) (v, v₁, v₂))) (capPos crd)
    (fun v v₁ v₂ l j => frL (.cap b j) v v₁ v₂ l)
    Bc
    (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l _ _ ys hk => cap_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par b t refs l ys _
      hk (Or.inr (by rw [List.length_append, digits_trCoord, digits_trCoord, List.length_ofFn, List.length_ofFn,
        sOf_odd, sOf_odd])))
    hfit

omit [Fintype G] [Fintype J₀] [DecidableEq J₀] in
/-- **A nonzero entry of the program of an edge at a label** is a nonzero value of its letters at the
configuration and the label, when one of its words has its length. -/
theorem edge_posVal_of_kern [NeZero n] (b : Bool) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (ys xs : List (Fin sd))
    (hk : κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
      (.edge b) t refs) ys xs) ≠ 0) (hlen : ys.length = 4 ∨ xs.length = 4) :
    posVal (EdgeCond crd (cfgTrX tagTr lineR trXL (.edge b) t refs l)) (edgePos crd)
      (fun j => frCfg frL t refs (.edge b j) l) ys xs ≠ 0 := by
  have hk' := (map_ne_zero κ).1 hk
  unfold roleProgAt at hk'
  rw [progMoves_edge] at hk'
  exact edgeT_posVal_ne crd par _ _ _ (fun j => frCfg frL t refs (.edge b j) l) ys xs hk' hlen

/-- **The form of an edge from letters read off by keys** (Lemma 17.27). -/
theorem edge_lform_of_keys [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (b : Bool) {kt : ℕ}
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
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (EdgeCond crd (xTrs tagTr lineR trXL l (.edge b) (v, v₁, v₂)))
      (edgePos crd) (fun j => frL (.edge b j) v v₁ v₂ l)
      (fun o i => κ (edgeSign par
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hBc : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) p = some q →
      tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) t p =
        Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge b))))),
      EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) t p o i = 0) :
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) (kt := kt) Fr legs idx Ψ :=
  lform_of_signed_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr tup hB htotL legs idx Ψ
    (fun v v₁ v₂ l => EdgeCond crd (xTrs tagTr lineR trXL l (.edge b) (v, v₁, v₂))) (edgePos crd)
    (fun v v₁ v₂ l j => frL (.edge b j) v v₁ v₂ l)
    (fun _ xs => edgeSign par xs) (fun _ xs => edgeSign_mul_self par xs)
    (fun t l o i => (edge_atomMatAt_tup ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj b t refs l Fr
      tup o i).trans
        (congrArg (fun z => _ * z)
          (edgeVal_eq_posVal crd _ (fun j => frCfg frL t refs (.edge b j) l) _ _)))
    Bc hread hBc hfit hlaw

omit [Fintype G] in
/-- **The output condition of an edge from letters read off by keys.** -/
theorem edge_out_of_keys [NeZero n] (b : Bool) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (EdgeCond crd (xTrs tagTr lineR trXL l (.edge b) (v, v₁, v₂)))
      (edgePos crd) (fun j => frL (.edge b j) v v₁ v₂ l)
      (fun o i => κ (edgeSign par
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LOutOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.edge b) (kt := kt) refs Fr
      (ρ.letter (.odd b)) (cfgTrXAt tagTr lineR trXL (.edge b) 1 refs) :=
  lout_one_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.edge b) refs Fr tup hsp
    (ρ.letter (.odd b)) (cfgTrXAt tagTr lineR trXL (.edge b) 1 refs) (edge_output ρ b) (by rw [sOf_odd]; norm_num)
    (fun v v₁ v₂ l => EdgeCond crd (xTrs tagTr lineR trXL l (.edge b) (v, v₁, v₂))) (edgePos crd)
    (fun v v₁ v₂ l j => frL (.edge b j) v v₁ v₂ l)
    (fun v v₁ v₂ l o i => κ (edgeSign par
      (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * Bc v v₁ v₂ l o i)
    (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l _ xs hk => edge_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par b t refs l _ xs
      hk (Or.inl (by rw [digits_trCoord, List.length_ofFn, sOf_odd])))
    (fun t p q hl o i h => hfit t p q hl o i (right_ne_zero_of_mul h))

omit [Fintype G] in
/-- **The input condition of an edge from letters read off by keys.** -/
theorem edge_kill_of_keys [NeZero n] (b : Bool) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (EdgeCond crd (xTrs tagTr lineR trXL l (.edge b) (v, v₁, v₂)))
      (edgePos crd) (fun j => frL (.edge b j) v v₁ v₂ l)
      (fun o i => κ (edgeSign par
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.edge b) (kt := kt) refs Fr
      (ρ.letter (.odd b)) (cfgTrXAt tagTr lineR trXL (.edge b) 0 refs) :=
  lkill_one_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.edge b) refs Fr tup hsp
    (ρ.letter (.odd b)) (cfgTrXAt tagTr lineR trXL (.edge b) 0 refs) (edge_input ρ b) (by rw [sOf_odd]; norm_num)
    (fun v v₁ v₂ l => EdgeCond crd (xTrs tagTr lineR trXL l (.edge b) (v, v₁, v₂))) (edgePos crd)
    (fun v v₁ v₂ l j => frL (.edge b j) v v₁ v₂ l)
    (fun v v₁ v₂ l o i => κ (edgeSign par
      (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * Bc v v₁ v₂ l o i)
    (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l _ ys hk => edge_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par b t refs l ys _
      hk (Or.inr (by rw [digits_trCoord, List.length_ofFn, sOf_odd])))
    (fun t p q hl o i h => hfit t p q hl o i (right_ne_zero_of_mul h))

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
