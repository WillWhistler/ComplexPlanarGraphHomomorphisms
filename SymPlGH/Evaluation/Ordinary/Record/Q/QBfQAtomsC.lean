module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBfQAtoms
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsConst

/-!
# The blocks of the atoms of type Q at the sectors read off the configurations

This is necessary since the relative product is zero on mismatched ends; at the blocks of type Q the tags and
labels, hence the sectors of the legs of `A`, are fixed before the bits are summed (Lemmas 17.26 and 17.27).

For the bit split of the atoms at the sector vectors read off their configurations and outer labels (`qSplitAtomsC`),
the blocks `qBfQ` vanish off the fibre law at common end labels when the fibre blocks of the family do
(`qBfQC_hsupp`). Two configurations of the references at two tuples give one sector vector, so the blocks of two
atoms of one coupon agree when the maps of the family, the edge bits and the configurations do (`qBfQC_congr`). Hence
the blocks read the tags through the configuration of their references (`qBfQC_hBflag`) and depend only on the tags at
the positions of the references (`qBfQC_hMo`) when the maps of the family and the edge bits do.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

namespace Ribbon

/-- **Two tuples agreeing at the positions of a labelled atom give its references one configuration.** -/
theorem refConfig_forgetL_congr {n : ℕ} {S : CouponSignature n} {nC kt D : ℕ} [NeZero D] (z z' : Fin kt → Fin D)
    (a : RefAtomL S nC) (h : ∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) :
    refConfig (List.ofFn z, List.ofFn z) (forgetL a).2 = refConfig (List.ofFn z', List.ofFn z') (forgetL a).2 := by
  obtain ⟨k, ⟨⟨b₀, p₀⟩, ⟨b₁, p₁⟩, ⟨b₂, p₂⟩⟩, rs⟩ := a
  have h0 := h p₀ (by simp [refPos])
  have h1 := h p₁ (by simp [refPos])
  have h2 := h p₂ (by simp [refPos])
  simp only [forgetL, refConfig, refTag]
  cases b₀ <;> cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, h0, h1, h2]

variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} [NeZero N] {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)] [NeZero T.letters]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀] {Kc : KronCoords T.letters J₀} (C : QCoordsK Kc)
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2) (hA : C.μx (ρ.letter .even) = 2)
  (hXo : ∀ o, C.μx (ρ.letter (.odd o)) = 2) (hL : ∀ r b, C.μx (ρ.letter (.line r b)) = 1)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)
  (offK : Fin (withReaders T.signature).coupons → J₀ → J₀ → Fin 2)
  {D : ℕ} [NeZero D]
  (εC : ∀ k : Fin (withReaders T.signature).coupons, Config D → J₀ → J₀ → SecAtom ρ (k, qNoRefs))
  {kt : ℕ} (εOf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders T.signature),
    WordIdx C.dim₀ ((withReaders T.signature).output a.1) → WordIdx C.dim₀ ((withReaders T.signature).input a.1) →
      SecAtom ρ a)
  (Ψk : (Fin kt → Fin D) → ∀ (a : RefAtom (withReaders T.signature)) (_ _ : J₀),
    Matrix (WordIdx Kc.dim ((withReaders T.signature).output a.1))
      (WordIdx Kc.dim ((withReaders T.signature).input a.1)) ℂ)
  (uEt : (Fin kt → Fin D) → RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2 × Fin 2)
  (secA : ∀ x, Fin (C.dim₀ x) → Fin 2)
  (hsecA : ∀ t a j i, (∀ m, posSec secA ((withReaders T.signature).output a.1) m j =
      tOε ρ a (εOf t a j i) m) ∧
    ∀ m, posSec secA ((withReaders T.signature).input a.1) m i = tIε ρ a (εOf t a j i) m)
  (hXT : ∀ t a b c, ∀ r ∈ atomRels ρ roleOf (fun a' => uEt t a' b c) a,
    KHolds C (fun x t => sec x t + secA x t) rS (Ψk t a b c) r)
  (hparL : ∀ t a b c j i (y : WordIdx C.μx ((withReaders T.signature).output a.1) ×
      WordIdx C.μx ((withReaders T.signature).input a.1)),
    bitBlk C.sp (Ψk t a b c) j i y.1 y.2 ≠ 0 →
      bitSum ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) y = offK a.1 b c)
  (hεC : ∀ t (a : RefAtom (withReaders T.signature)) b c j i, bitBlk C.sp (Ψk t a b c) j i ≠ 0 →
    εOf t a j i = εC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c)
  (κ : Lp.K →+* ℂ) {sd : ℕ} [NeZero sd] {dQ : Fin T.letters → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ sOf ρ x) × Fin (C.μx x))
  (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ sOf ρ x)) (Fin (C.dim₀ x)) ℂ)
  (tagTr : Fin D → Gt) (lineR : LineLetter N → Equiv.Perm J₀)

set_option hygiene false in
local notation "SqC" => (qSplitAtomsC ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 offK εC εOf Ψk uEt secA hsecA hXT
  hparL hεC)

/-- **The phase bit parts of two atoms of one coupon agree** when their edge bits and their configurations do. -/
theorem atomBtC_congr (t t' : Fin kt → Fin D) (c : Fin (withReaders T.signature).coupons) (r r' : TagRefs)
    (b d : J₀) (hu : uEt t (c, r) b d = uEt t' (c, r') b d)
    (hcf : refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t', List.ofFn t') r') :
    atomBtC ρ rS C roleOf hcoup offK εC uEt t (c, r) b d = atomBtC ρ rS C roleOf hcoup offK εC uEt t' (c, r') b d := by
  unfold atomBtC atomBtE εAt
  simp only
  rw [atomLinE_congr ρ rS roleOf hcoup (fun a' => uEt t a' b d) (fun a' => uEt t' a' b d) c r r' hu, hcf]
  rfl

/-- **The bit parts of the bit split at the sectors read off the configurations lie in a subring** containing `i`
(`hcovB`). -/
theorem qSplitAtomsC_Bt_mem (S : Subring ℂ) (hI : Complex.I ∈ S) (t : Fin kt → Fin D)
    (a : RefAtom (withReaders T.signature)) (b c : J₀) (τ : Fin 2) (y' y) :
    ((SqC) t).Bt a b c τ y' y ∈ S :=
  signVal_mem S hI (phaseBt_sign _ _ _ _ _ _ (y', y))

/-- **The matrix parts of the bit split at the sectors read off the configurations lie in a subring** containing `i`
and the entries of the family (`hcov`). -/
theorem qSplitAtomsC_M₀_mem (S : Subring ℂ) (hI : Complex.I ∈ S) (t : Fin kt → Fin D)
    (hK : ∀ a b c o i, Ψk t a b c o i ∈ S) (a : RefAtom (withReaders T.signature)) (b c : J₀) (τ : Fin 2) (j i) :
    ((SqC) t).M₀ a b c τ j i ∈ S :=
  splitM_mem C.sp S hI _ (fun _ y' y => phaseBt_sign _ _ _ _ _ _ (y', y)) _ _ (hK a b c) τ j i

/-- **The blocks vanish off the fibre law at common end labels** (`hsupp`) when the fibre blocks of the family do. -/
theorem qBfQC_hsupp
    (hfib : ∀ (t : Fin kt → Fin D) a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
      fibreBlkK Kc (Ψk t) a p q = 0) :
    ∀ (t : Fin kt → Fin D) a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
      qBfQ ρ κ spS W₀ (SqC) t a p q = 0 :=
  fun t a p q h0 hl hlaw => qBfQ_eq_zero_of_blk₀ ρ κ spS W₀ Ψk _ t a p q
    fun τ => by
      unfold qSplitAtomsC
      exact ofBlocks_blk₀_eq_zero (K := Kc)
        (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
        (out := fun a => (withReaders T.signature).output a.1) _ a p q (hfib t a p q h0 hl hlaw) τ

/-- **The blocks of two atoms of one coupon agree** when the maps of the family, the edge bits and the configurations
of the references at the two tuples agree. -/
theorem qBfQC_congr (t t' : Fin kt → Fin D) (c : Fin (withReaders T.signature).coupons) (r r' : TagRefs)
    (hΨ : Ψk t (c, r) = Ψk t' (c, r')) (hu : ∀ b d, uEt t (c, r) b d = uEt t' (c, r') b d)
    (hcf : refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t', List.ofFn t') r') :
    qBfQ ρ κ spS W₀ (SqC) t (c, r) = qBfQ ρ κ spS W₀ (SqC) t' (c, r') := by
  have hB : ((SqC) t).Bt (c, r) = ((SqC) t').Bt (c, r') := by
    funext b d
    exact atomBtC_congr ρ rS C roleOf hcoup offK εC uEt t t' c r r' b d (hu b d) hcf
  have hM : ((SqC) t).M₀ (c, r) = ((SqC) t').M₀ (c, r') := by
    funext b d
    show splitM C.sp (((SqC) t).Bt (c, r) b d) _ (Ψk t (c, r) b d) =
      splitM C.sp (((SqC) t').Bt (c, r') b d) _ (Ψk t' (c, r') b d)
    rw [hB, hΨ]
    rfl
  funext p q
  unfold qBfQ qM₀TableK qBitTableK qConjBlkK QSplitK.blk₀
  rw [hM, hB]

/-- **The blocks read the tags through the configuration of their references** (`hBflag`) when the maps of the family
and the edge bits do. -/
theorem qBfQC_hBflag
    (hΨc : ∀ (t : Fin kt → Fin D) c (r r' : TagRefs),
      refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' → Ψk t (c, r) = Ψk t (c, r'))
    (huc : ∀ (t : Fin kt → Fin D) c (r r' : TagRefs),
      refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
        ∀ b d, uEt t (c, r) b d = uEt t (c, r') b d) :
    ∀ (t : Fin kt → Fin D) c (r r' : TagRefs),
      refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
      qBfQ ρ κ spS W₀ (SqC) t (c, r) = qBfQ ρ κ spS W₀ (SqC) t (c, r') :=
  fun t c r r' h => qBfQC_congr ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 offK εC εOf Ψk uEt secA hsecA hXT hparL
    hεC κ spS W₀ t t c r r' (hΨc t c r r' h) (huc t c r r' h) h

/-- **The blocks depend only on the tags at the positions of the references** (`hMo`) when the maps of the family and
the edge bits do. -/
theorem qBfQC_hMo (emb : ∀ x, Fin (dQ x) → Fin (strandDim (d := sd * 2) (sOf ρ) x))
    (hΨp : ∀ (z z' : Fin kt → Fin D) (a : RefAtomL (withReaders T.signature) (1 + 2 * N)),
      (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) → Ψk z (forgetL a) = Ψk z' (forgetL a))
    (hup : ∀ (z z' : Fin kt → Fin D) (a : RefAtomL (withReaders T.signature) (1 + 2 * N)),
      (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
        ∀ b d, uEt z (forgetL a) b d = uEt z' (forgetL a) b d) :
    ∀ (z z' : Fin kt → Fin D) (a : RefAtomL (withReaders T.signature) (1 + 2 * N)),
      (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
      padBlk emb (qBfQ ρ κ spS W₀ (SqC) z) (forgetL a) = padBlk emb (qBfQ ρ κ spS W₀ (SqC) z') (forgetL a) := by
  intro z z' a h
  have e : qBfQ ρ κ spS W₀ (SqC) z (forgetL a) = qBfQ ρ κ spS W₀ (SqC) z' (forgetL a) :=
    qBfQC_congr ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 offK εC εOf Ψk uEt secA hsecA hXT hparL hεC κ spS W₀
      z z' (forgetL a).1 (forgetL a).2 (forgetL a).2 (hΨp z z' a h) (hup z z' a h) (refConfig_forgetL_congr z z' a h)
  unfold padBlk
  rw [e]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
