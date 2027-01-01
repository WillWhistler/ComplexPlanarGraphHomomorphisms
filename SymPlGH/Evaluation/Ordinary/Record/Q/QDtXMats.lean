module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QLabelDataAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The local matrices of the tests, the copies and the closed last layer as those of their codes

A coupon is tabulated at the labels of its incident faces, and a copy reads the first or the
second tuple (Lemmas 17.26 and 17.27).

The local matrix of a labelled coupon at the label path of its label references, at one tuple given twice, is the
local matrix of its unreflected code (`heq_qMatU_lift`), the reflected one that of its reflected code
(`heq_qMatU_test`). A copy reading the second or the first tuple has the local matrix of the code of the coupon with
its references put on that tuple, when the blocks read their tags through the configuration (`heq_qMatU_copy`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {dQ : Fin Tb.letters → ℕ} {K : Type} [CommRing K] {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  (σ : K →+* K)
  (cupQ : ∀ x : CompiledLetter N, J₀ → J₀ →
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters))) K)

/-- Casting commutes with the conjugate transpose. -/
theorem castMatW_transpose_map {n : ℕ} {dim : Fin n → ℕ} {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (X : Matrix (WordIdx dim v) (WordIdx dim u) K) :
    (castMatW hu hv X)ᵀ.map σ = castMatW hv hu (Xᵀ.map σ) := by
  subst hu hv
  rfl

/-- The local base of a coupon code. -/
theorem qLocBase_coupon (a b : Fin kt → Fin D) (x : J₀) (k : Fin (withReaders Tb.signature).coupons)
    (rs : TagRefsL (1 + 2 * N)) :
    qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x (Fin.castAdd Tb.letters k) rs =
      castMatW (qWords_coupon_inp ρ k) (qWords_coupon_out ρ k)
        (locAtPath (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn (cond rs.1.1.1 b a), List.ofFn (cond rs.1.1.1 b a))
          (Bf (cond rs.1.1.1 b a)) (hsupp (cond rs.1.1.1 b a))) (k, rs)
          (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
            (rs.2.1.map (refLab (List.ofFn a, List.ofFn b)))) (rs.2.2.map (refLab (List.ofFn a, List.ofFn b))))) := by
  unfold qLocBase
  rw [Fin.addCases_left]

/-- **The local matrix of a labelled coupon at one tuple is that of its unreflected code.** -/
theorem heq_qMatU_lift (a : Fin kt → Fin D) (x : J₀) (c : RefAtomL (withReaders Tb.signature) (1 + 2 * N)) :
    HEq (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x c)
      (qMatU ρ roleOf tagTr lineR Bf hsupp σ cupQ a a x (false, qLiftAtom c)) := by
  show HEq _ (qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a a x (Fin.castAdd Tb.letters c.1) c.2)
  rw [qLocBase_coupon, Bool.cond_self]
  exact (castMatW_heq _ _ _).symm

/-- **The local matrices of a test are those of its codes**: the reflected coupons those of the reflected codes. -/
theorem heq_qMatU_test (a : Fin kt → Fin D) (x : J₀)
    (c : RefAtomL (withReaders Tb.signature) (1 + 2 * N) ⊕ RefAtomL (withReaders Tb.signature) (1 + 2 * N)) :
    HEq (matR dQ σ (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x) c)
      (qMatU ρ roleOf tagTr lineR Bf hsupp σ cupQ a a x (qTestOc c)) := by
  rcases c with c | c
  · exact heq_qMatU_lift ρ roleOf tagTr lineR Bf hsupp σ cupQ a x c
  · show HEq ((qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x c)ᵀ.map σ)
      ((qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a a x (Fin.castAdd Tb.letters c.1) c.2)ᵀ.map σ)
    rw [qLocBase_coupon, Bool.cond_self, castMatW_transpose_map]
    exact (castMatW_heq _ _ _).symm

variable (hBflag : ∀ t k (r r' : TagRefs), refConfig (List.ofFn t, List.ofFn t) r =
    refConfig (List.ofFn t, List.ofFn t) r' → Bf t (k, r) = Bf t (k, r'))

include hBflag in
/-- **The local matrix of a labelled coupon does not see the tuple flags of its references** at one tuple given
twice. -/
theorem locAtPath_whichRefsL (t : Fin kt → Fin D) (fl : Bool) (k : Fin (withReaders Tb.signature).coupons)
    (rs : TagRefsL (1 + 2 * N)) (p : Path J₀ ((withReaders Tb.signature).input k)) :
    locAtPath (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t))
        (k, whichRefsL fl rs) p =
      locAtPath (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t)) (k, rs) p := by
  have hc := refConfig_whichRefsL (List.ofFn t) fl rs
  have hlaw := fibreLawP_cross (tagSteps tagTr) ρ roleOf lineR (J₀ := J₀) (List.ofFn t, List.ofFn t)
    (List.ofFn t, List.ofFn t) k _ _ hc
  have hB := hBflag t k _ _ hc
  have e1 : (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t)).law
      (k, whichRefsL fl rs) p =
        (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t)).law (k, rs) p := by
    simp only [qFibreTablesL, forgetL]
    exact congrFun hlaw p
  have e2 : ∀ q, (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t)).blk
      (k, whichRefsL fl rs) p q =
        (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t)).blk (k, rs) p q := by
    intro q
    simp only [qFibreTablesL, forgetL, hB]
  unfold locAtPath
  rw [e1]
  split
  · exact e2 _
  · rfl

include hBflag in
/-- **The local matrices of a copy are those of its codes**, a copy reading the second or the first tuple. -/
theorem heq_qMatU_copy (a b : Fin kt → Fin D) (x : J₀)
    (c : (Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N)) ⊕
      (Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N))) :
    HEq (matR dQ σ (fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) =>
        cond c.1 (qRefMat ρ roleOf tagTr lineR (List.ofFn b, List.ofFn b) (Bf b) (hsupp b) x c.2)
          (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x c.2)) c)
      (qMatU ρ roleOf tagTr lineR Bf hsupp σ cupQ a b x (qCopyOc c)) := by
  have key : ∀ (fl : Bool) (k : Fin (withReaders Tb.signature).coupons) (rs : TagRefsL (1 + 2 * N)),
      qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x (Fin.castAdd Tb.letters k) (whichRefsL fl rs) =
        castMatW (qWords_coupon_inp ρ k) (qWords_coupon_out ρ k)
          (cond fl (qRefMat ρ roleOf tagTr lineR (List.ofFn b, List.ofFn b) (Bf b) (hsupp b) x (k, rs))
            (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x (k, rs))) := by
    intro fl k rs
    rw [qLocBase_coupon]
    refine congrArg (castMatW _ _) ?_
    have hl : ∀ ls : List (LabRef (1 + 2 * N)), (ls.map (whichLabRef fl)).map (refLab (List.ofFn a, List.ofFn b)) =
        ls.map (refLab (whichPair fl (List.ofFn a, List.ofFn b))) := fun ls => by
      rw [List.map_map]
      exact List.map_congr_left fun r _ => refLab_whichLabRef _ fl r
    show locAtPath (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn (cond fl b a), List.ofFn (cond fl b a))
      (Bf (cond fl b a)) (hsupp (cond fl b a))) (k, whichRefsL fl rs)
      (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
        ((rs.2.1.map (whichLabRef fl)).map (refLab (List.ofFn a, List.ofFn b))))
        ((rs.2.2.map (whichLabRef fl)).map (refLab (List.ofFn a, List.ofFn b)))) = _
    rw [hl, hl, locAtPath_whichRefsL ρ roleOf tagTr lineR Bf hsupp hBflag]
    cases fl <;> rfl
  rcases c with ⟨fl, k, rs⟩ | ⟨fl, k, rs⟩
  · show HEq _ (qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x (Fin.castAdd Tb.letters k) (whichRefsL fl rs))
    rw [key]
    exact (castMatW_heq _ _ _).symm
  · show HEq _ ((qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x (Fin.castAdd Tb.letters k)
      (whichRefsL fl rs))ᵀ.map σ)
    rw [key, castMatW_transpose_map]
    exact (castMatW_heq _ _ _).symm

/-! ## The words of the atoms are those of their codes -/

/-- The inputs of the lifted atoms are the inputs of their codes. -/
theorem qLiftOc_inp :
    (fun a : RefAtomL (withReaders Tb.signature) (1 + 2 * N) => (withReaders Tb.signature).input a.1) =
    fun c => qInpQ ρ ((false, qLiftAtom c) : QCode _ Tb.letters _) := by
  funext c
  simp only [qInpQ, qLiftAtom]
  rw [qCodeWords_coupon]
  rfl

/-- The outputs of the lifted atoms are the outputs of their codes. -/
theorem qLiftOc_out :
    (fun a : RefAtomL (withReaders Tb.signature) (1 + 2 * N) => (withReaders Tb.signature).output a.1) =
    fun c => qOutQ ρ ((false, qLiftAtom c) : QCode _ Tb.letters _) := by
  funext c
  simp only [qOutQ, qLiftAtom]
  rw [qCodeWords_coupon]
  rfl

/-- The inputs of the test atoms are the inputs of their codes. -/
theorem qTestOc_inp :
    inpR (fun a : RefAtomL (withReaders Tb.signature) (1 + 2 * N) => (withReaders Tb.signature).input a.1)
      (fun a => (withReaders Tb.signature).output a.1) = fun c => qInpQ ρ (qTestOc c) := by
  funext c
  rcases c with c | c <;> simp only [qInpQ, qTestOc, qLiftAtom] <;> rw [qCodeWords_coupon] <;> rfl

/-- The outputs of the test atoms are the outputs of their codes. -/
theorem qTestOc_out :
    outR (fun a : RefAtomL (withReaders Tb.signature) (1 + 2 * N) => (withReaders Tb.signature).input a.1)
      (fun a => (withReaders Tb.signature).output a.1) = fun c => qOutQ ρ (qTestOc c) := by
  funext c
  rcases c with c | c <;> simp only [qOutQ, qTestOc, qLiftAtom] <;> rw [qCodeWords_coupon] <;> rfl

/-- The inputs of the copy atoms are the inputs of their codes. -/
theorem qCopyOc_inp :
    inpR (fun a : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) => (withReaders Tb.signature).input a.2.1)
      (fun a => (withReaders Tb.signature).output a.2.1) = fun c => qInpQ ρ (qCopyOc c) := by
  funext c
  rcases c with c | c <;> simp only [qInpQ, qCopyOc, qLiftAtom, qWhichAtom] <;> rw [qCodeWords_coupon] <;> rfl

/-- The outputs of the copy atoms are the outputs of their codes. -/
theorem qCopyOc_out :
    outR (fun a : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) => (withReaders Tb.signature).input a.2.1)
      (fun a => (withReaders Tb.signature).output a.2.1) = fun c => qOutQ ρ (qCopyOc c) := by
  funext c
  rcases c with c | c <;> simp only [qOutQ, qCopyOc, qLiftAtom, qWhichAtom] <;> rw [qCodeWords_coupon] <;> rfl

/-! ## The codes of the atoms are good -/

section Good

variable {u v : List (Fin Tb.letters)}

/-- The codes of the test atoms are good. -/
theorem codeGood_testAtoms
    (P : PExpr (RefAtomL (withReaders Tb.signature) (1 + 2 * N)) (fun a => (withReaders Tb.signature).input a.1)
      (fun a => (withReaders Tb.signature).output a.1) u v) (hP : ∀ a ∈ PExpr.atoms P, RefsGood a) :
    ∀ o ∈ PExpr.atoms (PExpr.comp (PExpr.embedR P) (PExpr.reflectR P)), CodeGood (T := Tb) (N := N) (qTestOc o) := by
  intro o ho
  rcases List.mem_append.mp ho with h | h
  · rw [atoms_embedR] at h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact codeGood_test _ (hP a ha)
  · obtain ⟨a, ha, rfl⟩ := atoms_reflectR P o h
    exact codeGood_test _ (hP a ha)

/-- The codes of the copy atoms are good. -/
theorem codeGood_copyAtoms
    (P : PExpr (RefAtomL (withReaders Tb.signature) (1 + 2 * N)) (fun a => (withReaders Tb.signature).input a.1)
      (fun a => (withReaders Tb.signature).output a.1) u v) (hP : ∀ a ∈ PExpr.atoms P, RefsGood a) :
    ∀ o ∈ PExpr.atoms (PExpr.comp (PExpr.embedR (PExpr.copyAt true P)) (PExpr.reflectR (PExpr.copyAt false P))),
      CodeGood (T := Tb) (N := N) (qCopyOc o) := by
  intro o ho
  rcases List.mem_append.mp ho with h | h
  · rw [atoms_embedR, atoms_copyAt] at h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact codeGood_copy _ (refsGood_inputsCover (hP a ha))
  · obtain ⟨c, hc, rfl⟩ := atoms_reflectR _ o h
    rw [atoms_copyAt] at hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact codeGood_copy _ (refsGood_inputsCover (hP a ha))

/-- The codes of the lifted atoms are good. -/
theorem codeGood_liftAtoms
    (P : PExpr (RefAtomL (withReaders Tb.signature) (1 + 2 * N)) (fun a => (withReaders Tb.signature).input a.1)
      (fun a => (withReaders Tb.signature).output a.1) u v) (hP : ∀ a ∈ PExpr.atoms P, RefsGood a) :
    ∀ o ∈ PExpr.atoms P,
      CodeGood (T := Tb) (N := N) ((false, qLiftAtom o) : QCode (withReaders Tb.signature).coupons Tb.letters _) :=
  fun o ho => codeGood_of_refsGood false (hP o ho)

end Good

/-! ## The cells as programs -/

/-- The cell program computes the cell at a label and configuration. -/
theorem qCellProgram_run_at {β : Type} (ob : BitEncoding β) {nO : ℕ}
    (cell : Bool → Fin nO → Config D → J₀ → LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → β) (x : J₀)
    (z : List (Fin D) × List (Fin D)) (o : Bool × (Fin nO × TagRefsL (1 + 2 * N))) :
    (qCellProgram (Fintype.equivFin J₀) (tagSteps tagTr) (codeTrOf lineR) ob cell).run ((Fintype.equivFin J₀ x, z), o) =
      qCellAt (tagSteps tagTr) (codeTrOf lineR) cell x z o := by
  rw [qCellProgram_run, Equiv.symm_apply_apply]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
