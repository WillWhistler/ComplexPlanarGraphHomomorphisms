module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCouponM0
public import SymPlGH.Evaluation.Ordinary.Record.QM0CEBridge
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitCells
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupCodeKernels
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSortReaders
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation

/-!
# The kernels of the coded coupons at two tuples of tags

See Lemma 17.27.

A labelled atom whose tag references read one tuple has, at two tuples of tags, the matrix of the labelled template
of its configuration, whose labels may read either tuple: where the check of the law passes at these labels it is the
strand matrix of the atom at the tags of the one tuple and the label of its left face (`atomMatL_pass_at`), where it
fails it is zero (`atomMatL_fail_at`). So the kernels of the coded coupons at the twists are these matrices at the
twisted letters (`kern_secMoves_coupon_pass_at`, `kern_secMoves_coupon_fail_at`), and the local matrix parts of the
unreflected good coded coupons are the kernels of their programs (`qM₀C_coupon_at`), also as indexed codes
(`qM₀CE_coupon_kern`): the hypothesis `hM₀` of `atomForm_codes_on` at the good coupon codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section KernelsAt

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **Where the check of the law of a labelled atom whose tag references read one tuple passes, its matrix in the
labelled template at two tuples is its strand matrix** at the tags of that tuple and the label of its left face. -/
theorem atomMatL_pass_at {kt : ℕ} (t : Fin kt → Fin d) (z : List (Fin d) × List (Fin d))
    (a : RefAtomL (withReaders T.signature) (1 + 2 * N))
    (hz : refConfig z a.2.1 = refConfig (List.ofFn t, List.ofFn t) a.2.1)
    (hchk : lawChk ρ roleOf lineR (tagSteps tagTr) a.1 (refConfig (List.ofFn t, List.ofFn t) a.2.1)
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (refConfigL z a.2).2.1)
      ((refConfigL z a.2).2.2.getD 0 labDflt) ((refConfigL z a.2).2.2.getD 1 labDflt) = true) :
    atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par) z a =
      atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (refConfigL z a.2).2.1) (forgetL a) := by
  obtain ⟨i, r⟩ := a
  have hc : lawChk ρ roleOf lineR (tagSteps tagTr) i (refConfigL z r).1
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (refConfigL z r).2.1)
      ((refConfigL z r).2.2.getD 0 labDflt) ((refConfigL z r).2.2.getD 1 labDflt) = true := by
    have e : (refConfigL z r).1 = refConfig z r.1 := rfl
    rw [e, hz]
    exact hchk
  have hz' : (refConfigL z r).1 = refConfig (List.ofFn t, List.ofFn t) r.1 := hz
  funext y x
  simp only [atomMatL, matAtLc, atomMatAtP]
  congr 1
  induction i using Fin.addCases with
  | left c' =>
    rw [progAtL_coupon_pass ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc c' _ hc]
    simp only [atomMovesP, forgetL, Fin.addCases_left]
    rw [hz']
  | right x' =>
    rw [progAtL_reader_pass ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc x' _ hc]
    simp only [atomMovesP, forgetL, Fin.addCases_right]
    rw [hz']

/-- **Where the check of the law of a labelled atom fails, its matrix in the labelled template at two tuples is
zero.** -/
theorem atomMatL_fail_at (z : List (Fin d) × List (Fin d)) (a : RefAtomL (withReaders T.signature) (1 + 2 * N))
    (hchk : lawChk ρ roleOf lineR (tagSteps tagTr) a.1 (refConfigL z a.2).1
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (refConfigL z a.2).2.1)
      ((refConfigL z a.2).2.2.getD 0 labDflt)
      ((refConfigL z a.2).2.2.getD 1 labDflt) = false) :
    atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par) z a = 0 := by
  obtain ⟨i, r⟩ := a
  funext y x
  simp only [atomMatL, matAtLc, Matrix.zero_apply]
  induction i using Fin.addCases with
  | left c' =>
    obtain ⟨e, he, hb, hk⟩ := couponLCP_tabled ρ roleOf (d := d) c'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    refine kern_zero_of_mem par _ _ ?_ (localMoveL_key_fail ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML
        σc par _ _ hchk j _ hb hk) _ _
    rw [progAtL_coupon, List.map_map]
    refine List.mem_map.2 ⟨keyE ρ roleOf j (mapEntry toLetterL id ((couponLCP ρ roleOf (d := d) c')[j])), ?_, rfl⟩
    simp only [couponLLc]
    exact List.mem_iff_getElem.2 ⟨j, by simpa using hj, by simp⟩
  | right x' =>
    obtain ⟨e, he, hb, hk⟩ := readerLC_tabled ρ (d := d) x'
    refine kern_zero_of_mem par _ _ ?_ (localMoveL_key_fail ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML
        σc par _ _ hchk 0 _ hb hk) _ _
    rw [progAtL_reader, List.map_map, readerLLc, List.map_map]
    exact List.mem_map.2 ⟨e, he, rfl⟩

end KernelsAt

section CouponsAt

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  [NeZero T.letters]
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)
  (secF : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Fin n × Fin n → Fin 2)
  (secR : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Fin n × Fin n → Fin 2)
  [NeZero (closedSlots N T * posBound ρ roleOf (d := d))]
  {m R : ℕ} [NeZero R] (Tab : Fin m → Matrix (Fin sd) (Fin sd) Lp.K)
  (TabS : Fin m → Fin 2 → Matrix (Fin sd) (Fin sd) Lp.K)
  (tabL : Fin R → Fin ((withReaders T.signature).coupons + T.letters) → ConfigL d (1 + 2 * N) → Fin m × ZMod 2)
  (ℓf : Fin (lettersOfL 2 (closedSlots N T) d nJ) → Fin m)
  (κf : Fin (closedSlots N T * posBound ρ roleOf (d := d)) → Fin R)
  (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) (idL jL : Fin m) (sw : Fin T.letters → ℕ)
  (cupFlag : Fin T.letters → Option ℕ)
  {kt : ℕ}
  (M₀s : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature),
    Path J₀ ((withReaders T.signature).input a.1) → Path J₀ ((withReaders T.signature).output a.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input a.1)) Lp.K)
  (cM₀ : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sd) (sOf ρ)) ([] : List (Fin T.letters))) Lp.K)
  (σ : Lp.K →+* Lp.K)

open scoped Notation.QTc SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TwL Notation.QEntry

variable (hTab : ∀ ℓ, Tab (ℓf ℓ) = TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc ℓ)
  (hTabS : ∀ ℓ τ, TabS (ℓf ℓ) τ =
    TabLc tagTr lineR trXL eJ crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc ℓ)
  (htab : ∀ κ (c : Fin (withReaders T.signature).coupons) τL, tabL (κf κ) (Fin.castAdd T.letters c) τL =
    (ℓf (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ c τL).1,
      (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ c τL).2))
  (hphys : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature))
    (p : Path J₀ ((withReaders T.signature).input a.1)) (q : Path J₀ ((withReaders T.signature).output a.1)) τ,
    (∀ x, a.1 = Fin.natAdd T.signature.coupons x → IsSortT ρ x) →
    fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q →
      M₀s t a p q τ = if xFlagC ρ roleOf a.1 = none ∧ τ = 1 then 0 else
        atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh plainML
          σc par t (p 0) a)

include hTab hTabS htab in
/-- **Where the check of the law passes, the kernel at a twist of an unreflected coded coupon whose tag references
read one tuple is the strand matrix at the twist of its atom** at the tags of that tuple and the label of its left
face, at two tuples of tags. -/
theorem kern_secMoves_coupon_pass_at (t : Fin kt → Fin d) (a : RefAtomL (withReaders T.signature) (1 + 2 * N))
    (z : List (Fin d) × List (Fin d)) (hz : refConfig z a.2.1 = refConfig (List.ofFn t, List.ofFn t) a.2.1)
    (τ : Fin 2)
    (hchk : lawChk ρ roleOf lineR (tagSteps tagTr) a.1 (refConfig (List.ofFn t, List.ofFn t) a.2.1)
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (refConfigL z a.2).2.1)
      ((refConfigL z a.2).2.2.getD 0 labDflt) ((refConfigL z a.2).2.2.getD 1 labDflt) = true)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output a.1))
    (x : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input a.1)) :
    kern par (secMoves Tab TabS tabL z τ (qAtomQC QTc (false, Fin.castAdd T.letters a.1, a.2)))
        (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh plainML
        σc par t (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (refConfigL z a.2).2.1) (forgetL a) y x := by
  rw [secMoves_coupon ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc secF secR Tab TabS tabL ℓf κf
    adjLetter conjLetter adjTab conjTab idL jL sw cupFlag hTab hTabS htab a.1 a.2 z τ]
  exact congrFun (congrFun (atomMatL_pass_at ρ roleOf tagTr lineR trXL eJ x₀ crd (twFrL (qCar ρ) secF τ frL)
    (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc par t z a hz hchk) y) x

include hTab hTabS htab in
/-- **Where the check of the law fails, the kernel at a twist of an unreflected coded coupon whose tag references
read one tuple is zero**, at two tuples of tags. -/
theorem kern_secMoves_coupon_fail_at (t : Fin kt → Fin d) (a : RefAtomL (withReaders T.signature) (1 + 2 * N))
    (z : List (Fin d) × List (Fin d)) (hz : refConfig z a.2.1 = refConfig (List.ofFn t, List.ofFn t) a.2.1)
    (τ : Fin 2)
    (hchk : lawChk ρ roleOf lineR (tagSteps tagTr) a.1 (refConfig (List.ofFn t, List.ofFn t) a.2.1)
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (refConfigL z a.2).2.1)
      ((refConfigL z a.2).2.2.getD 0 labDflt) ((refConfigL z a.2).2.2.getD 1 labDflt) = false)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output a.1))
    (x : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input a.1)) :
    kern par (secMoves Tab TabS tabL z τ (qAtomQC QTc (false, Fin.castAdd T.letters a.1, a.2)))
        (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) = 0 := by
  have hc : lawChk ρ roleOf lineR (tagSteps tagTr) a.1 (refConfigL z a.2).1
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (refConfigL z a.2).2.1)
      ((refConfigL z a.2).2.2.getD 0 labDflt) ((refConfigL z a.2).2.2.getD 1 labDflt) = false := by
    have e : (refConfigL z a.2).1 = refConfig z a.2.1 := rfl
    rw [e, hz]
    exact hchk
  rw [secMoves_coupon ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc secF secR Tab TabS tabL ℓf κf
    adjLetter conjLetter adjTab conjTab idL jL sw cupFlag hTab hTabS htab a.1 a.2 z τ]
  exact congrFun (congrFun (atomMatL_fail_at ρ roleOf tagTr lineR trXL eJ x₀ crd (twFrL (qCar ρ) secF τ frL)
    (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc par z a hc) y) x

include hTab hTabS htab hphys in
/-- **The local matrix parts of the unreflected coded coupons whose tag references read one tuple are the kernels of
their programs at the twists** (the hypothesis `hM₀` of `atomForm_codes` at these coded coupons): the labels may read
either tuple, the input label references are one for every input letter (`hlen`). -/
theorem qM₀C_coupon_at (A B : Fin kt → Fin d) (c : Fin (withReaders T.signature).coupons)
    (rs : TagRefsL (1 + 2 * N))
    (hz : refConfig (List.ofFn A, List.ofFn B) rs.1 =
      refConfig (List.ofFn (cond rs.1.1.1 B A), List.ofFn (cond rs.1.1.1 B A)) rs.1)
    (hlen : rs.2.2.length = ((withReaders T.signature).input c).length) (hlen2 : rs.2.2.length ≤ 2)
    (hsr : ∀ x, c = Fin.natAdd T.signature.coupons x → IsSortT ρ x) (τ : Fin 2) :
    ∀ y x, qM₀C ρ roleOf tagTr lineR (sOf ρ) M₀s cM₀ σ A B x₀ (false, Fin.castAdd T.letters c, rs) τ y x =
      if ((qAtomQC QTc (false, Fin.castAdd T.letters c, rs)).filter (fun tb : QEntry => tb.2)).length = 1 then
        kern par (secMoves Tab TabS tabL (List.ofFn A, List.ofFn B) τ
            (qAtomQC QTc (false, Fin.castAdd T.letters c, rs)))
          (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x)
      else if τ = 0 then
        kern par (secMoves Tab TabS tabL (List.ofFn A, List.ofFn B) 0
            (qAtomQC QTc (false, Fin.castAdd T.letters c, rs)))
          (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x)
      else 0 := by
  classical
  set tt := cond rs.1.1.1 B A with htt
  have hM : qM₀C ρ roleOf tagTr lineR (sOf ρ) M₀s cM₀ σ A B x₀ (false, Fin.castAdd T.letters c, rs) τ =
      castMatW (qWords_coupon_inp ρ c) (qWords_coupon_out ρ c)
        (optBlk (fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn tt, List.ofFn tt) (c, rs.1)
            (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀
              (rs.2.1.map (refLab (List.ofFn A, List.ofFn B)))) (rs.2.2.map (refLab (List.ofFn A, List.ofFn B)))))
          (fun q => M₀s tt (c, rs.1)
            (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀
              (rs.2.1.map (refLab (List.ofFn A, List.ofFn B)))) (rs.2.2.map (refLab (List.ofFn A, List.ofFn B))))
            q τ)) := by
    simp only [qM₀C, qLocGen, Fin.addCases_left]
    rfl
  rw [hM]
  refine castMatW_eq_fun (sOf ρ) (qWords_coupon_inp ρ c) (qWords_coupon_out ρ c) _
    (fun Y X => if ((qAtomQC QTc (false, Fin.castAdd T.letters c, rs)).filter (fun tb : QEntry => tb.2)).length = 1 then
        kern par (secMoves Tab TabS tabL (List.ofFn A, List.ofFn B) τ
            (qAtomQC QTc (false, Fin.castAdd T.letters c, rs)))
          Y X
      else if τ = 0 then
        kern par (secMoves Tab TabS tabL (List.ofFn A, List.ofFn B) 0
            (qAtomQC QTc (false, Fin.castAdd T.letters c, rs)))
          Y X
      else 0) ?_
  intro y x
  dsimp only
  set l := wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (rs.2.1.map (refLab (List.ofFn A, List.ofFn B))) with hl
  set vs := rs.2.2.map (refLab (List.ofFn A, List.ofFn B)) with hvs
  have hvl : vs.length = ((withReaders T.signature).input c).length := by rw [hvs, List.length_map, hlen]
  have hv2 : vs.length ≤ 2 := by rw [hvs, List.length_map]; exact hlen2
  have hcount := flags_qAtomQC_coupon ρ roleOf ℓf κf adjLetter conjLetter adjTab conjTab idL jL sw cupFlag c rs
  rw [hcount]
  cases hchk : lawChk ρ roleOf lineR (tagSteps tagTr) c (refConfig (List.ofFn tt, List.ofFn tt) rs.1) l
      (vs.getD 0 labDflt) (vs.getD 1 labDflt)
  · have hk : ∀ τ', kern par (secMoves Tab TabS tabL (List.ofFn A, List.ofFn B) τ'
        (qAtomQC QTc (false, Fin.castAdd T.letters c, rs))) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) = 0 :=
      fun τ' => kern_secMoves_coupon_fail_at ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par secF
        secR Tab TabS tabL ℓf κf adjLetter conjLetter adjTab conjTab idL jL sw cupFlag hTab hTabS htab tt (c, rs) _ hz
        τ' hchk y x
    have hnone : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn tt, List.ofFn tt) (c, rs.1)
        (wiresPath (tagSteps tagTr) (codeTrOf lineR) l vs) = none := by
      cases hf : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn tt, List.ofFn tt) (c, rs.1)
          (wiresPath (tagSteps tagTr) (codeTrOf lineR) l vs) with
      | none => rfl
      | some q =>
        have := (lawChk_iff ρ roleOf lineR (tagSteps tagTr) (List.ofFn tt, List.ofFn tt) (c, rs.1) l vs hvl hv2).2
          ⟨q, hf⟩
        exact absurd (hchk.symm.trans this) Bool.false_ne_true
    rw [hnone, hk, hk]
    simp only [optBlk, Matrix.zero_apply, ite_self]
  · obtain ⟨q, hq⟩ := (lawChk_iff ρ roleOf lineR (tagSteps tagTr) (List.ofFn tt, List.ofFn tt) (c, rs.1) l vs hvl
      hv2).1 hchk
    have hk : ∀ τ', kern par (secMoves Tab TabS tabL (List.ofFn A, List.ofFn B) τ'
        (qAtomQC QTc (false, Fin.castAdd T.letters c, rs))) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) =
        atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF τ' frL) (twFrRL (qCar ρ) secR τ' frRL) frSh
          plainML σc par tt l (c, rs.1) y x :=
      fun τ' => kern_secMoves_coupon_pass_at ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par secF
        secR Tab TabS tabL ℓf κf adjLetter conjLetter adjTab conjTab idL jL sw cupFlag hTab hTabS htab tt (c, rs) _ hz
        τ' hchk y x
    have h0 : (wiresPath (tagSteps tagTr) (codeTrOf lineR) l vs :
        Path J₀ ((withReaders T.signature).input c)) 0 = l := by
      simp [wiresPath, wiresLabel]
    rw [hq]
    simp only [optBlk]
    rw [hphys tt (c, rs.1) _ q τ hsr hq, h0, hk, hk]
    cases hc : xFlagC ρ roleOf c with
    | none =>
      rw [flag_count_none]
      fin_cases τ <;> simp
    | some j =>
      rw [flag_count_of_some j _ (xFlagC_lt ρ roleOf c j hc)]
      simp

variable {E : RefAtom (withReaders T.signature) → Type} [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)]
  (M₀E : (Fin kt → Fin d) → ∀ pa : Σ a : RefAtom (withReaders T.signature), E a,
    Path J₀ ((withReaders T.signature).input pa.1.1) → Path J₀ ((withReaders T.signature).output pa.1.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output pa.1.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input pa.1.1)) Lp.K)
  (cM₀E : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 → Fin 2 →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sd) (sOf ρ)) ([] : List (Fin T.letters))) Lp.K)

include hTab hTabS htab hphys in
/-- **The local matrix parts of the unreflected good indexed coded coupons are the kernels of their programs at the
twists** (the hypothesis `hM₀` of `atomForm_codes_on` at the good coupon codes, in the indexed form), when the matrix
parts of the indexed atoms do not depend on the index (`hM`) and the matrix parts of the atoms at their law paths are
the strand matrices at the twist (`hphys`). -/
theorem qM₀CE_coupon_kern (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
    (hM : ∀ t pa p q τ, M₀E t pa p q τ = M₀s t pa.1 p q τ)
    (A B : Fin kt → Fin d) (c : Fin (withReaders T.signature).coupons) (rs : TagRefsL (1 + 2 * N))
    (hg : CodeGood (T := T) (N := N) ((false, Fin.castAdd T.letters c, rs) :
      QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)))
    (hsr : SortReaders ρ (Fin.castAdd T.letters c, rs))
    (s : qCodeIdx E (false, Fin.castAdd T.letters c, rs)) (τ : Fin 2) (y x) :
    qM₀CE ρ roleOf tagTr lineR σ (sOf ρ) M₀E cM₀E A B x₀ ⟨(false, Fin.castAdd T.letters c, rs), s⟩ τ y x =
      kernM₀ ρ Tab TabS par (sOf ρ) tabL (List.ofFn A, List.ofFn B) adjLetter conjLetter adjTab conjTab idL jL
        (fun c => (progsLc ρ roleOf (d := d) (nJ := nJ) c).map (mapEntry ℓf κf)) (xFlagC ρ roleOf) sw cupFlag
        (Fin.castAdd T.letters c, rs) τ y x := by
  obtain ⟨⟨h1, h2⟩, hlen⟩ := hg c rfl
  have hz := refConfig_cond A B rs.1 h1 h2
  have hlen2 : rs.2.2.length ≤ 2 := hlen ▸ coupon_input_le_two ρ roleOf hcoup c
  rw [qM₀CE_coupon ρ roleOf tagTr lineR (sOf ρ) σ M₀E cM₀E M₀s (fun _ _ _ _ => 0) hM A B x₀ false c rs s τ]
  exact qM₀C_coupon_at ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par secF secR Tab TabS tabL ℓf
    κf adjLetter conjLetter adjTab conjTab idL jL sw cupFlag M₀s (fun _ _ _ _ => 0) σ hTab hTabS htab hphys A B c rs
    hz hlen hlen2 (fun x hx => hsr x (congrArg (Fin.castAdd T.letters) hx)) τ y x

end CouponsAt

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
