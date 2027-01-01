module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpSecSuppOf
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCapLinksQ
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsConst

/-!
# The sectors of the legs of the blocks of type Q along the label references of their outputs

Section 17 (the frames of a letter at a pair of labels), Lemma 17.27 (Clifford summands: the corner twists of the `A`
legs), Lemma 17.26 (the tags and labels, hence the sectors of the legs of `A`, are fixed before
the bits are summed).

A nonzero entry of the block of type Q of an atom has its strand coordinates in the frames of a pair of matrix parts
whose matrix part is nonzero (`qBfQA_ne_zero`). When the frames read the sector of `A` of the matrix parts off the
strand coordinates (`hWS`), the sectors at the positions of the matrix parts of a nonzero matrix part are prescribed
(`hM`), and the prescribed sector of every output `A` is the sector read off the resolved label reference of the output
at its left label (`hσR`, `hσRd`), the nonzero blocks satisfy `SecSel` on their outputs along the label references of
the outputs (`walkSel_of_frame`, `roleSel_qBfQ`, `readSel_qBfQ`).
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

section Frame

variable {n : ℕ} {D nC : ℕ} [NeZero D] [NeZero nC] {Gl : Type} [_root_.Group Gl] {J₀ : Type} [Fintype J₀]
  [DecidableEq J₀]
  [MulAction Gl J₀] (tS : Fin D → Gl) (cS : Fin nC → Gl) {dS d₀ dQ μ : Fin n → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (dS x) × Fin (μ x)) (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (dS x)) (Fin (d₀ x)) ℂ)
  (εS : ∀ x (_ _ : J₀), Fin (dS x) → Fin 2) (secA : ∀ x, Fin (d₀ x) → Fin 2)
  (rd : Fin n → LabVal D nC → J₀ → Fin 2) (xa : Fin n)
  (hWS : ∀ x l l' u t, W₀ x l l' u t ≠ 0 → x = xa → εS x l l' u = secA x t)
  (hεS0 : ∀ x l l' u, x ≠ xa → εS x l l' u = 0) (hrd0 : ∀ x v l, x ≠ xa → rd x v l = 0)

/-- The wire path on `x :: w` after the first wire. -/
theorem wiresPath_succ (l : J₀) (v : LabVal D nC) (vs : List (LabVal D nC)) (x : Fin n) (w : List (Fin n)) :
    (fun t : Fin (w.length + 1) => (wiresPath tS cS l (v :: vs) : Path J₀ (x :: w)) t.succ) =
      (wiresPath tS cS (labStep tS cS v • l) vs : Path J₀ w) := by
  funext t
  simp only [wiresPath_apply, Fin.val_succ, List.take_succ_cons, wiresLabel_cons]

include hWS hεS0 hrd0 in
/-- **Strand coordinates in the frames of matrix parts with prescribed sectors** satisfy the condition that the
sector `εS` of each leg at the labels of its step is `rd` at its resolved label reference, when the prescribed sector
of every leg of `xa` is `rd` there. -/
theorem walkSel_of_frame : ∀ (w : List (Fin n)) (l : J₀) (vs : List (LabVal D nC)) (σv : ℕ → Fin 2)
    (yo : WordIdx dQ w) (t : WordIdx d₀ w),
    wordFrame W₀ w (wiresPath tS cS l vs) (splitW spS w yo).1 t ≠ 0 → (∀ m, posSec secA w m t = σv m) →
    (∀ m (hm : m < w.length), w[m] = xa → σv m = rd xa (vs.getD m labDflt) (wiresLabel tS cS l (vs.take m))) →
    WalkSel tS cS (fun x l v o => εS x l (labStep tS cS v • l) (spS x o).1 = rd x v l) l vs w yo
  | [], _, vs, _, _, _, _, _, _ => by cases vs <;> trivial
  | _ :: _, _, [], _, _, _, _, _, _ => trivial
  | x :: w, l, v :: vs, σv, (o, yo), (t₀, t), hF, hsec, hσ => by
    rw [splitW_cons] at hF
    have hF' : W₀ x l (labStep tS cS v • l) (spS x o).1 t₀ *
        wordFrame W₀ w (wiresPath tS cS (labStep tS cS v • l) vs) (splitW spS w yo).1 t ≠ 0 := by
      rw [← wiresPath_succ tS cS l v vs x w]; exact hF
    refine ⟨?_, walkSel_of_frame w _ vs (fun m => σv (m + 1)) yo t (right_ne_zero_of_mul hF')
      (fun m => hsec (m + 1)) (fun m hm hw => ?_)⟩
    · show εS x l (labStep tS cS v • l) (spS x o).1 = rd x v l
      by_cases hx : x = xa
      · rw [hWS x _ _ _ _ (left_ne_zero_of_mul hF') hx]
        have h0 := hσ 0 (by simp) (by simpa using hx)
        have h1 : posSec secA (x :: w) 0 (t₀, t) = secA x t₀ := rfl
        rw [← h1, hsec 0, h0]
        subst hx
        rfl
      · rw [hεS0 x _ _ _ hx, hrd0 x _ _ hx]
    · have h := hσ (m + 1) (by simp; omega) (by simpa using hw)
      simpa only [List.getD_cons_succ, List.take_succ_cons, wiresLabel_cons] using h

end Frame

section Blocks

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {Kc : KronCoords n J₀} {C : QCoordsK Kc}
  {K : Type} [Field K] (κ : K →+* ℂ) {s : Fin n → ℕ} {sd : ℕ} {dQ : Fin n → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (C.μx x))
  (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ s x)) (Fin (C.dim₀ x)) ℂ)

/-- **A nonzero entry of a block of type Q** has its strand coordinates of the output in the frame of a pair of matrix
parts with a nonzero matrix part. -/
theorem qBfQA_ne_zero {A : Type} {inp out : A → List (Fin n)}
    {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx Kc.dim (out k)) (WordIdx Kc.dim (inp k)) ℂ} (S : QSplitK Kc Ψk C) (a : A)
    (p : Path J₀ (inp a)) (q : Path J₀ (out a)) (yo : WordIdx dQ (out a)) (yi : WordIdx dQ (inp a))
    (h : qBfQA κ spS W₀ S a p q yo yi ≠ 0) :
    ∃ τ j i, wordFrame W₀ (out a) q (splitW spS (out a) yo).1 j ≠ 0 ∧ S.M₀ a (p 0) (p (Fin.last _)) τ j i ≠ 0 := by
  classical
  unfold qBfQA at h
  rw [Matrix.sum_apply] at h
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [krW_apply] at hτ
  have h1 := left_ne_zero_of_mul hτ
  unfold qM₀TableK at h1
  rw [Matrix.map_apply] at h1
  have h2 : qConjBlkK W₀ S a p q τ (splitW spS (out a) yo).1 (splitW spS (inp a) yi).1 ≠ 0 := fun h0 => by
    rw [h0, liftK_zero] at h1; exact h1 rfl
  unfold qConjBlkK at h2
  rw [Matrix.mul_apply] at h2
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  have h3 := left_ne_zero_of_mul hi
  rw [Matrix.mul_apply] at h3
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
  refine ⟨τ, j, i, left_ne_zero_of_mul hj, fun h0 => ?_⟩
  have h4 := right_ne_zero_of_mul hj
  unfold QSplitK.blk₀ at h4
  split_ifs at h4
  · exact h4 h0
  · exact h4 rfl

end Blocks

section SplitC

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Kc : KronCoords T.letters J₀} (C : QCoordsK Kc)
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2) (hA : C.μx (ρ.letter .even) = 2)
  (hXo : ∀ o, C.μx (ρ.letter (.odd o)) = 2) (hL : ∀ r b, C.μx (ρ.letter (.line r b)) = 1)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)
  (offK : Fin (withReaders T.signature).coupons → J₀ → J₀ → Fin 2)
  (nb : Fin T.letters → ℕ) (bx : ∀ x, Fin (C.μx x) ≃ (Fin (nb x) → ZMod 2))
  (hnb : ∀ x, nb x = if C.μx x = 2 then 1 else 0)
  (hbxv : ∀ x (t : Fin (C.μx x)) (k : Fin (nb x)), bx x t k = fin2 t.val)
  {K : Type} [Field K] (κ : K →+* ℂ) (ι : K) (hκι : κ ι = Complex.I)
  {D : ℕ} [NeZero D] (uC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (εC : ∀ k : Fin (withReaders T.signature).coupons, Config D → J₀ → J₀ → SecAtom ρ (k, qNoRefs))

variable {kt : ℕ} (εOf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders T.signature),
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
  (huC : ∀ t (a : RefAtom (withReaders T.signature)) b d,
    uEt t a b d = uC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b d)
  (hεC : ∀ t (a : RefAtom (withReaders T.signature)) b c j i, bitBlk C.sp (Ψk t a b c) j i ≠ 0 →
    εOf t a j i = εC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c)

include hμ hA hXo hL hsec0 hsecA hXT hparL hεC in
/-- **A nonzero matrix part of the bit split at the sectors read off the configurations** has at the positions of its
output the sectors of the sector vector of its atom read off its configuration and its outer labels. -/
theorem posSec_of_qSplitAtomsC (t : Fin kt → Fin D) (a : RefAtom (withReaders T.signature)) (b c : J₀) (τ : Fin 2)
    (j : WordIdx C.dim₀ ((withReaders T.signature).output a.1))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input a.1))
    (h : (qSplitAtomsC ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 offK εC εOf Ψk uEt secA hsecA hXT hparL hεC t).M₀
      a b c τ j i ≠ 0) (m : ℕ) :
    posSec secA ((withReaders T.signature).output a.1) m j =
      tOε ρ a (εC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c) m := by
  obtain ⟨-, hbit⟩ := ofBlocks_M₀_ne_zero _ h
  rw [(hsecA t a j i).1 m, hεC t a b c j i hbit]

end SplitC

section Links

variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  [NeZero Tb.letters] {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀]
  {D : ℕ} [NeZero D] (κ : L.K →+* ℂ) {sd : ℕ} [NeZero sd]
  {Kc : KronCoords Tb.letters J₀} {C : QCoordsK Kc}
  {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ sOf ρ x) × Fin (C.μx x))
  (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ sOf ρ x)) (Fin (C.dim₀ x)) ℂ)
  (tagTr : Fin D → Gt) (lineR : LineLetter N → Equiv.Perm J₀) {kt : ℕ}
  {Ψk : (Fin kt → Fin D) → ∀ (a : RefAtom (withReaders Tb.signature)) (_ _ : J₀),
    Matrix (WordIdx Kc.dim ((withReaders Tb.signature).output a.1))
      (WordIdx Kc.dim ((withReaders Tb.signature).input a.1)) ℂ}
  (Sq : ∀ t : Fin kt → Fin D, QSplitK Kc (Ψk t) C)
  (εS : ∀ y (_ _ : J₀), Fin (sd ^ sOf ρ y) → Fin 2) (secA : ∀ x, Fin (C.dim₀ x) → Fin 2)
  (rd : Fin Tb.letters → LabVal D (1 + 2 * N) → J₀ → Fin 2)
  (hWS : ∀ x l l' u t, W₀ x l l' u t ≠ 0 → x = ρ.letter .even → εS x l l' u = secA x t)
  (hεS0 : ∀ x l l' u, x ≠ ρ.letter .even → εS x l l' u = 0)
  (hrd0 : ∀ x v l, x ≠ ρ.letter .even → rd x v l = 0)
  (σO : (Fin kt → Fin D) → RefAtom (withReaders Tb.signature) → J₀ → J₀ → ℕ → Fin 2)
  (hM : ∀ t a b c τ j i, (Sq t).M₀ a b c τ j i ≠ 0 →
    ∀ m, posSec secA ((withReaders Tb.signature).output a.1) m j = σO t a b c m)

include hinj hWS hεS0 hrd0 hM in
/-- **The nonzero blocks of type Q of the roles satisfy `SecSel` on their outputs** along the label references of the
outputs, when the prescribed sector of every output `A` at the label path of the law is the sector read off its
resolved label reference at its left label (`hσR`). -/
theorem roleSel_qBfQ
    (hσR : ∀ t (k : CompiledRole N W) (refs : TagRefs) p q,
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd Tb.letters (ρ.coupon k), refs)
        p = some q →
      ∀ m (hm : m < ((withReaders Tb.signature).output (Fin.castAdd Tb.letters (ρ.coupon k))).length),
        ((withReaders Tb.signature).output (Fin.castAdd Tb.letters (ρ.coupon k)))[m] = ρ.letter .even →
        σO t (Fin.castAdd Tb.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) m =
          rd (ρ.letter .even) (((outLabs ρ.words k refs).map (refLab (List.ofFn t, List.ofFn t))).getD m labDflt)
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) (p 0)
              (((outLabs ρ.words k refs).map (refLab (List.ofFn t, List.ofFn t))).take m)))
    (t : Fin kt → Fin D) :
    RoleSel ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (qBfQ ρ κ spS W₀ Sq t)
      (SecSel tagTr lineR C.μx spS εS rd) := by
  intro k refs p q j i hq hB
  obtain ⟨τ, t₀, i₀, hF, hM0⟩ := qBfQA_ne_zero κ spS W₀ (Sq t) _ p q j i hB
  have hq' := fibreLawP_out_role ρ roleOf lineR (tagSteps tagTr) hinj (List.ofFn t, List.ofFn t) k refs _ p q rfl hq
  rw [hq'] at hF
  exact walkSel_of_frame (tagSteps tagTr) (codeTrOf lineR) spS W₀ εS secA rd (ρ.letter .even) hWS hεS0 hrd0 _ (p 0)
    _ _ j t₀ hF (hM t _ _ _ τ t₀ i₀ hM0) (hσR t k refs p q hq)

include hWS hεS0 hrd0 hM in
/-- **The nonzero blocks of type Q of the readers satisfy `SecSel` on their output** at the label reference of their
own tag, when the prescribed sector of the output `A` is the sector read off it at the left label (`hσRd`). -/
theorem readSel_qBfQ
    (hσRd : ∀ t (b : CompiledLetter N) (r : ℕ) p q, IsSortT ρ (ρ.letter b) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.natAdd Tb.signature.coupons (ρ.letter b), readerRefs r) p = some q →
      ∀ m (hm : m < ((withReaders Tb.signature).output (Fin.natAdd Tb.signature.coupons (ρ.letter b))).length),
        ((withReaders Tb.signature).output (Fin.natAdd Tb.signature.coupons (ρ.letter b)))[m] = ρ.letter .even →
        σO t (Fin.natAdd Tb.signature.coupons (ρ.letter b), readerRefs r) (p 0) (p (Fin.last _)) m =
          rd (ρ.letter .even)
            ([refLab (List.ofFn t, List.ofFn t) (tagLab (false, r) : LabRef (1 + 2 * N))].getD m labDflt)
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) (p 0)
              ([refLab (List.ofFn t, List.ofFn t) (tagLab (false, r) : LabRef (1 + 2 * N))].take m)))
    (t : Fin kt → Fin D) :
    ReadSel ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (qBfQ ρ κ spS W₀ Sq t)
      (SecSel tagTr lineR C.μx spS εS rd) := by
  intro b r p q j i hb hq hB
  obtain ⟨τ, t₀, i₀, hF, hM0⟩ := qBfQA_ne_zero κ spS W₀ (Sq t) _ p q j i hB
  have hq' := fibreLawP_out_reader ρ roleOf lineR (tagSteps tagTr) (List.ofFn t, List.ofFn t) (ρ.letter b) hb r _ p
    q rfl hq
  rw [hq'] at hF
  exact walkSel_of_frame (tagSteps tagTr) (codeTrOf lineR) spS W₀ εS secA rd (ρ.letter .even) hWS hεS0 hrd0 _ (p 0)
    _ _ j t₀ hF (hM t _ _ _ τ t₀ i₀ hM0) (hσRd t b r p q hb hq)

end Links

/-! ## The word of a build of layers -/

section Run

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)

/-- **A build of layers runs them** to its word. -/
theorem runLayers_of_foldl (w₀ : List (CompiledLetter N)) : ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N))
    (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)) (w' : List (CompiledLetter N))
    (e' : Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)),
    Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ → runLayers ρ.words w Ls = some w'
  | [], w, e, w', e', h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    cases h
    rfl
  | ℓ :: Ls, w, e, w', e', h => by
    simp only [List.foldl_cons] at h
    by_cases hfit : ℓ.Fits w
    · simp only [buildStep, hfit, ↓reduceDIte] at h
      simp only [runLayers, hfit, ↓reduceIte]
      exact runLayers_of_foldl w₀ Ls _ _ w' e' h
    · have hstep : buildStep ρ w₀ (some ⟨w, e⟩) ℓ = none := by simp [buildStep, hfit]
      rw [hstep] at h
      have : Ls.foldl (buildStep ρ w₀) none = none := by
        clear h; induction Ls with
        | nil => rfl
        | cons x Ls ih => simpa [buildStep] using ih
      rw [this] at h
      exact absurd h (by simp)

/-- If the template builds along the layers, the layers run on the word. -/
theorem runLayers_of_buildLayers (w₀ : List (CompiledLetter N)) (Ls : List (Layer N W)) {w : List (CompiledLetter N)}
    {e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)} (h : buildLayers ρ w₀ Ls = some ⟨w, e⟩) :
    runLayers ρ.words w₀ Ls = some w :=
  runLayers_of_foldl ρ w₀ Ls w₀ _ w e h

end Run

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
