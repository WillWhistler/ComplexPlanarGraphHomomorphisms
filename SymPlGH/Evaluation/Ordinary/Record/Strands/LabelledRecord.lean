module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledKernels
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainLaw
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LayerRefExprs

/-!
# The labelled record of the compiled expression

See Lemma 17.27.

The labelled tables of the labelled atoms are those of the compiled atoms, read through the atoms with their tag
references (`compiledTablesL`). The label references of the wires of a word give a label path from the exterior label
(`wiresPath`). At an atom whose input path is the label path of the label references of its input wires from the label
of its left face, the check of the template sees the law of the atom (`lawChk_iff`), and the law takes the path to the
label path of the label references of its outputs (`fibreLawP_out_role`, `fibreLawP_out_reader`). So the matrix of the
atom in the labelled template is coherent with the labelled tables at that path (`localOK_atomL`).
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

/-! ## Steps along label references -/

section Steps

variable {Gl : Type} [_root_.Group Gl] {J₀ : Type} [MulAction Gl J₀] {D nC : ℕ} [NeZero D] (tagS : Fin D → Gl)
  (codeS : Fin nC → Gl)

/-- **The labels to the right of the initial segments of a list of wires step by the steps of the wires.** -/
theorem stepsOK_wiresLabel : ∀ (cs : List (Option Gl)) (vs : List (LabVal D nC)) (l : J₀),
    vs.map (labStep tagS codeS) = cs.map (fun c => c.getD 1) →
    StepsOK cs (fun i => wiresLabel tagS codeS l (vs.take i))
  | [], _, _, _ => trivial
  | _ :: _, [], _, h => by simp at h
  | c :: cs, v :: vs, l, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    refine ⟨fun g hg => ?_, ?_⟩
    · rw [hg, Option.getD_some] at h
      simp [h.1]
    · have := stepsOK_wiresLabel cs vs (labStep tagS codeS v • l) h.2
      simpa [List.take_succ_cons] using this

variable {n : ℕ}

/-- The labels along a wire path. -/
theorem lab_wiresPath (l : J₀) (vs : List (LabVal D nC)) {w : List (Fin n)} {i : ℕ} (hi : i ≤ w.length) :
    lab (wiresPath tagS codeS l vs : Path J₀ w) i = wiresLabel tagS codeS l (vs.take i) := by
  simp only [lab, show i < w.length + 1 by omega, ↓reduceDIte]
  rfl

/-- **The label path of a list of wires steps by the steps of the wires.** -/
theorem stepsOK_lab_wiresPath (cs : List (Option Gl)) (vs : List (LabVal D nC)) (l : J₀) {w : List (Fin n)}
    (h : vs.map (labStep tagS codeS) = cs.map (fun c => c.getD 1)) (hlen : cs.length ≤ w.length) :
    StepsOK cs (lab (wiresPath tagS codeS l vs : Path J₀ w)) :=
  (stepsOK_congr cs _ _ fun i hi => lab_wiresPath tagS codeS l vs (by omega)).2 (stepsOK_wiresLabel tagS codeS cs vs l h)

/-- The first two wires of a list of at most two wires, padded, are the list. -/
theorem take_pair_getD {α : Type} (dflt : α) (vs : List α) (h : vs.length ≤ 2) :
    [vs.getD 0 dflt, vs.getD 1 dflt].take vs.length = vs := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp at h

end Steps

/-! ## Expressions along label paths of wires -/

section Wires

variable {n : ℕ} {Gl : Type} [_root_.Group Gl] {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀]
  {D nC : ℕ} [NeZero D] (tagS : Fin D → Gl) (codeS : Fin nC → Gl) {A : Type} {inp out : A → List (Fin n)}
  {dim : Fin n → ℕ} {K : Type} [CommRing K] (T : LabelledTables A inp out dim K J₀)
  (Mloc : ∀ k, Matrix (WordIdx dim (out k)) (WordIdx dim (inp k)) K)

/-- Local correctness is invariant under casting. -/
theorem localOK_castP_wires {u u' v v' : List (Fin n)} {hu : u = u'} {hv : v = v'} (e : PExpr A inp out u v) (x : J₀)
    (vs : List (LabVal D nC)) (h : LocalOK T Mloc e (wiresPath tagS codeS x vs)) :
    LocalOK T Mloc (castP hu hv e) (wiresPath tagS codeS x vs) := by
  subst hu; subst hv; exact h

/-- Label propagation is invariant under casting. -/
theorem prop_castP_wires {u u' v v' : List (Fin n)} {hu : u = u'} {hv : v = v'} (e : PExpr A inp out u v) (x y : J₀)
    (vs us : List (LabVal D nC))
    (h : ∀ r, prop T e (wiresPath tagS codeS x vs) = some r → r = wiresPath tagS codeS y us) :
    ∀ r, prop T (castP hu hv e) (wiresPath tagS codeS x vs) = some r → r = wiresPath tagS codeS y us := by
  subst hu; subst hv; exact h

/-- **An expression between identities is coherent along the label path of the wires** when the expression is,
along the label path of its wires from the label to its left. -/
theorem localOK_tensor_wires {L u v R : List (Fin n)} (Dx : PExpr A inp out u v) (x : J₀) (vs : List (LabVal D nC))
    (h : LocalOK T Mloc Dx (wiresPath tagS codeS (wiresLabel tagS codeS x (vs.take L.length)) (vs.drop L.length))) :
    LocalOK T Mloc (.tensor (.tensor (.id L) Dx) (.id R)) (wiresPath tagS codeS x vs) := by
  simp only [LocalOK, pathL_wiresPath, pathR_wiresPath, true_and, and_true]
  exact h

/-- **An expression between identities propagates the label path of the wires** to the label path in which the wires of
the expression are replaced by those of its output, when the expression does so. -/
theorem prop_tensor_wires {L u v R : List (Fin n)} (Dx : PExpr A inp out u v) (x : J₀) (vs outs : List (LabVal D nC))
    (hL : L.length ≤ vs.length) (hout : outs.length = v.length)
    (h : ∀ q, prop T Dx (wiresPath tagS codeS (wiresLabel tagS codeS x (vs.take L.length)) (vs.drop L.length)) = some q →
      q = wiresPath tagS codeS (wiresLabel tagS codeS x (vs.take L.length)) outs) :
    ∀ r, prop T (.tensor (.tensor (.id L) Dx) (.id R)) (wiresPath tagS codeS x vs) = some r →
      r = wiresPath tagS codeS x (vs.take L.length ++ outs ++ vs.drop (L.length + u.length)) := by
  intro r hr
  simp only [prop, pathL_wiresPath, pathR_wiresPath] at hr
  cases hq : prop T Dx (wiresPath tagS codeS (wiresLabel tagS codeS x (vs.take L.length)) (vs.drop L.length)) with
  | none => simp [hq] at hr
  | some q =>
    simp only [hq, Option.some.injEq] at hr
    have hend : wiresLabel tagS codeS (wiresLabel tagS codeS x (vs.take L.length)) outs =
        wiresLabel tagS codeS (wiresLabel tagS codeS x (vs.take L.length)) ((vs.drop L.length).take u.length) := by
      have e := (prop_ends T Dx _ q hq).2
      rw [h q hq] at e
      simp only [wiresPath_apply, Fin.val_last] at e
      rwa [← hout, List.take_length] at e
    rw [← hr, h q hq, wiresPath_take tagS codeS x vs L,
      join_wiresPath tagS codeS x (vs.take L.length) outs L v (by simp; omega)]
    have e1 : wiresLabel tagS codeS x (vs.take (L ++ u).length) = wiresLabel tagS codeS x (vs.take L.length ++ outs) := by
      rw [wiresLabel_append, hend, ← wiresLabel_append, ← List.take_add, List.length_append]
    rw [e1, join_wiresPath tagS codeS x (vs.take L.length ++ outs) (vs.drop (L ++ u).length) (L ++ v) R
      (by simp [hout]; omega), List.length_append]

end Wires

/-! ## The law along label references -/

section Law

variable {Gl : Type} [_root_.Group Gl] {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (lineS : LineLetter N → Gl) {D : ℕ} [NeZero D] (tagS : Fin D → Gl)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀]

/-- **Every output letter of a role other than the root has a prescribed step.** -/
theorem roleCsP_output_isSome (k : CompiledRole N W) (hk : k ≠ .root) (τ : Config D) :
    ∀ c ∈ (roleCsP lineS tagS ρ.words k τ).2, c.isSome := by
  by_cases hp : isPlain k = true
  · exact (roleCsP_plain_isSome lineS tagS ρ.words hp τ).2
  · cases k <;> simp_all [roleCsP, roleTagsP, isGuardedRole, wordCs, CompiledRole.input,
      CompiledRole.output, isPlain]

/-- **The check of the template sees the law**: at an input path that is the label path of at most two wires from a
label, the check at the label and the two wires passes exactly when the law takes the path somewhere. -/
theorem lawChk_iff (zz : List (Fin D) × List (Fin D)) (a : RefAtom (withReaders T.signature)) (l : J₀)
    (vs : List (LabVal D (1 + 2 * N))) (hlen : vs.length = ((withReaders T.signature).input a.1).length)
    (h2 : vs.length ≤ 2) :
    lawChk ρ roleOf lineS tagS a.1 (refConfig zz a.2) l (vs.getD 0 labDflt) (vs.getD 1 labDflt) = true ↔
      ∃ q, fibreLawP lineS tagS ρ roleOf zz a (wiresPath tagS (codeTrOf lineS) l vs) = some q := by
  classical
  have hp : (wiresPath tagS (codeTrOf lineS) l [vs.getD 0 labDflt, vs.getD 1 labDflt] :
      Path J₀ ((withReaders T.signature).input a.1)) = wiresPath tagS (codeTrOf lineS) l vs := by
    rw [wiresPath_take, ← hlen, take_pair_getD labDflt vs h2]
  unfold lawChk
  rw [hp, decide_eq_true_iff]
  constructor
  · rintro ⟨q, hq⟩
    have he : ∃ q, AdmP lineS tagS ρ roleOf zz a (wiresPath tagS (codeTrOf lineS) l vs) q := ⟨q, hq⟩
    exact ⟨he.choose, by unfold fibreLawP; simp only [he, ↓reduceDIte]⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, fibreLawP_adm lineS tagS ρ roleOf zz hq⟩

variable (hinj : ∀ k, roleOf (ρ.coupon k) = k)

include hinj in
/-- **The law of a role takes the label path of its input wires to the label path of the label references of its
outputs**, from the label of its left face. -/
theorem fibreLawP_out_role (zz : List (Fin D) × List (Fin D)) (k : CompiledRole N W) (refs : TagRefs) (l : J₀)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))) (hp0 : p 0 = l)
    (h : fibreLawP lineS tagS ρ roleOf zz (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q) :
    q = wiresPath tagS (codeTrOf lineS) l ((outLabs ρ.words k refs).map (refLab zz)) := by
  obtain ⟨hq0, hql, -, hq⟩ := fibreLawP_adm lineS tagS ρ roleOf zz h
  rw [atomCsP_coupon, hinj] at hq
  have hlen : (roleCsP lineS tagS ρ.words k (refConfig zz refs)).2.length =
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))).length := by
    rw [withReaders_output_coupon, ρ.output_eq, List.length_map]
    exact wordCs_length lineS _ _
  by_cases hk : k = .root
  · subst hk
    have hin : ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (CompiledRole.root (N := N)
        (W := W))))).length = 0 := by
      rw [withReaders_input_coupon, ρ.input_eq]; rfl
    have hout : ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (CompiledRole.root (N := N)
        (W := W))))).length = 1 := by
      rw [withReaders_output_coupon, ρ.output_eq]; rfl
    have hpl : p (Fin.last _) = p 0 := congrArg p (Fin.ext (by
      show (Fin.last _ : Fin _).val = (0 : Fin _).val
      simp only [Fin.val_last, Fin.val_zero]
      exact hin))
    have houts : (outLabs ρ.words (CompiledRole.root (N := N) (W := W)) refs) = [codeLab unitTrCode] := rfl
    apply path_eq_of_lab_le
    intro i hi
    rw [houts, lab_wiresPath tagS (codeTrOf lineS) l _ hi]
    rcases Nat.lt_or_ge i 1 with h0 | h1
    · obtain rfl : i = 0 := by omega
      rw [lab_zero, hq0, hp0]; rfl
    · obtain rfl : i = 1 := by omega
      have e1 : lab q 1 = q (Fin.last _) := by rw [← hout, lab_last]
      rw [e1, hql, hpl, hp0]
      simp [refLab, codeLab, labStep, labTr, codeTrOf_unit]
  · have hsome := roleCsP_output_isSome ρ lineS tagS k hk (refConfig zz refs)
    have hw := stepsOK_lab_wiresPath tagS (codeTrOf lineS) (roleCsP lineS tagS ρ.words k (refConfig zz refs)).2
      ((outLabs ρ.words k refs).map (refLab zz)) l
      (w := (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))
      (by rw [List.map_map]; exact outLabs_steps lineS tagS zz ρ.words k refs) hlen.le
    apply path_eq_of_lab_le
    intro i hi
    exact steps_unique_start _ (lab q) _ hsome hq hw (by rw [lab_zero, lab_zero, hq0, hp0]; rfl) i (hlen ▸ hi)

/-- **The law of a reader of a sort letter takes the label path of its input wire to the label path of its own tag**,
from the label of its left face. -/
theorem fibreLawP_out_reader (zz : List (Fin D) × List (Fin D)) (x : Fin T.letters) (hx : IsSortT ρ x) (t : ℕ)
    (l : J₀) (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))) (hp0 : p 0 = l)
    (h : fibreLawP lineS tagS ρ roleOf zz (Fin.natAdd T.signature.coupons x, readerRefs t) p = some q) :
    q = wiresPath tagS (codeTrOf lineS) l [refLab zz (tagLab (false, t) : LabRef (1 + 2 * N))] := by
  have hlaw := h
  rw [fibreLawP_eq_fibreLaw lineS tagS ρ roleOf zz _ (notPlainAtom_reader roleOf x _)] at hlaw
  have hstep := fibreLaw_reader_step ρ roleOf lineS tagS zz x hx t p q hlaw
  obtain ⟨hq0, hql, -, -⟩ := fibreLawP_adm lineS tagS ρ roleOf zz h
  have hout : ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)).length = 1 := by
    rw [withReaders_output_reader]; rfl
  apply path_eq_of_lab_le
  intro i hi
  rw [lab_wiresPath tagS (codeTrOf lineS) l _ hi]
  rcases Nat.lt_or_ge i 1 with h0 | h1
  · obtain rfl : i = 0 := by omega
    rw [lab_zero, hq0, hp0]; rfl
  · obtain rfl : i = 1 := by omega
    have e1 : lab q 1 = q (Fin.last _) := by rw [← hout, lab_last]
    rw [e1, hql, hstep, hp0]
    simp [refLab, tagLab, labStep, labTr, refTag]

end Law

/-! ## The labelled atoms and the layers -/

section Layers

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

/-- **The labelled tables of the labelled atoms of the compiled expression**: the law and the labelled strand matrices
of the atoms with their tag references. -/
def compiledTablesL {kt : ℕ} (t : Fin kt → Fin d) :
    LabelledTables (RefAtomL (withReaders T.signature) (1 + 2 * N)) (fun a => (withReaders T.signature).input a.1)
      (fun a => (withReaders T.signature).output a.1) (strandDim (d := sd) (sOf ρ)) Lp.K J₀ where
  law a := fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (forgetL a)
  blk a := compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (forgetL a)
  law_left a p q h := (fibreLawP_keeps_ends lineR (tagSteps tagTr) ρ roleOf _ (forgetL a) p q h).1
  law_right a p q h := (fibreLawP_keeps_ends lineR (tagSteps tagTr) ρ roleOf _ (forgetL a) p q h).2
  blk_zero a _ _ h := compiledMLP_of_not ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (forgetL a) h

/-- **A labelled atom is coherent along the label path of its input wires** from the label of its left face: its matrix
in the labelled template is its labelled strand matrix where the law takes the path, and zero where the law rejects
it. -/
theorem localOK_atomL {kt : ℕ} (t : Fin kt → Fin d) (a : RefAtomL (withReaders T.signature) (1 + 2 * N))
    (hlen : a.2.2.2.length = ((withReaders T.signature).input a.1).length) (h2 : a.2.2.2.length ≤ 2) :
    LocalOK (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
      (atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
        (List.ofFn t, List.ofFn t)) (.atom a)
      (wiresPath (tagSteps tagTr) (codeTrOf lineR)
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (a.2.2.1.map (refLab (List.ofFn t, List.ofFn t))))
        (a.2.2.2.map (refLab (List.ofFn t, List.ofFn t)))) := by
  classical
  have hlen' : (a.2.2.2.map (refLab (List.ofFn t, List.ofFn t))).length =
      ((withReaders T.signature).input (forgetL a).1).length := by rw [List.length_map]; exact hlen
  have hchk := lawChk_iff ρ roleOf lineR (tagSteps tagTr) (List.ofFn t, List.ofFn t) (forgetL a)
    (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (a.2.2.1.map (refLab (List.ofFn t, List.ofFn t))))
    (a.2.2.2.map (refLab (List.ofFn t, List.ofFn t))) hlen' (by simpa using h2)
  simp only [LocalOK, compiledTablesL]
  split
  · rename_i q hq
    rw [atomMatL_pass ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par t a (hchk.2 ⟨q, hq⟩),
      compiledMLP_of_law ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (forgetL a) hq]
    rfl
  · rename_i hq
    refine atomMatL_fail ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par t a ?_
    cases hc : lawChk ρ roleOf lineR (tagSteps tagTr) (forgetL a).1 (refConfig (List.ofFn t, List.ofFn t) (forgetL a).2)
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (a.2.2.1.map (refLab (List.ofFn t, List.ofFn t))))
      ((a.2.2.2.map (refLab (List.ofFn t, List.ofFn t))).getD 0 labDflt)
      ((a.2.2.2.map (refLab (List.ofFn t, List.ofFn t))).getD 1 labDflt) with
    | false => exact hc
    | true =>
      obtain ⟨q, hq'⟩ := hchk.1 hc
      exact absurd (hq'.symm.trans hq) (by simp)

/-- Local correctness of a decorated cast expression. -/
theorem localOK_decorateL_castExpr_wires {nC : ℕ}
    (Tb : LabelledTables (RefAtomL (withReaders T.signature) nC) (fun a => (withReaders T.signature).input a.1)
      (fun a => (withReaders T.signature).output a.1) (strandDim (d := sd) (sOf ρ)) Lp.K J₀)
    (M : ∀ a : RefAtomL (withReaders T.signature) nC, Matrix (WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output a.1)) (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input a.1))
        Lp.K) {D' nC' : ℕ} [NeZero D'] {Gl : Type} [_root_.Group Gl] [MulAction Gl J₀] (tagS : Fin D' → Gl)
    (codeS : Fin nC' → Gl) (f fr : ℕ → TagRefsL nC) {u u' v v' : List (Fin T.letters)} {hu : u = u'} {hv : v = v'}
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature u v) (i t' : ℕ) (x : J₀) (vs : List (LabVal D' nC'))
    (h : LocalOK Tb M (decorateL f fr e i t') (wiresPath tagS codeS x vs)) :
    LocalOK Tb M (decorateL f fr (castExpr hu hv e) i t') (wiresPath tagS codeS x vs) := by
  subst hu; subst hv; exact h

/-- Label propagation through a decorated cast expression. -/
theorem prop_decorateL_castExpr_wires {nC : ℕ}
    (Tb : LabelledTables (RefAtomL (withReaders T.signature) nC) (fun a => (withReaders T.signature).input a.1)
      (fun a => (withReaders T.signature).output a.1) (strandDim (d := sd) (sOf ρ)) Lp.K J₀)
    {D' nC' : ℕ} [NeZero D'] {Gl : Type} [_root_.Group Gl] [MulAction Gl J₀] (tagS : Fin D' → Gl)
    (codeS : Fin nC' → Gl) (f fr : ℕ → TagRefsL nC) {u u' v v' : List (Fin T.letters)} {hu : u = u'} {hv : v = v'}
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature u v) (i t' : ℕ) (x y : J₀) (vs us : List (LabVal D' nC'))
    (h : ∀ r, prop Tb (decorateL f fr e i t') (wiresPath tagS codeS x vs) = some r → r = wiresPath tagS codeS y us) :
    ∀ r, prop Tb (decorateL f fr (castExpr hu hv e) i t') (wiresPath tagS codeS x vs) = some r →
      r = wiresPath tagS codeS y us := by
  subst hu; subst hv; exact h

/-- Every compiled role has at most two inputs. -/
alias input_length_le_two' := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.input_length_le_two

variable (hinj : ∀ k, roleOf (ρ.coupon k) = k)

include hinj in
/-- **A layer of a role is coherent along the label path of the wires of its word and propagates it** to the label
path in which the label references of its inputs are replaced by those of its outputs. -/
theorem layer_role {kt : ℕ} (t : Fin kt → Fin d) (k : CompiledRole N W) (pos : ℕ) (w : List (CompiledLetter N))
    (hfit : (⟨pos, .role k⟩ : Layer N W).Fits w) (ls : List (LabRef (1 + 2 * N))) (hls : ls.length = w.length)
    (refs : TagRefs) (f fr : ℕ → TagRefsL (1 + 2 * N)) (i t' : ℕ)
    (hf : f i = (refs, ls.take pos, (ls.drop pos).take k.input.length)) :
    LocalOK (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
        (atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
          (List.ofFn t, List.ofFn t))
        (decorateL f fr (castExpr (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role k : LayerOp N W).input.length)) (.role k))) i t')
        (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ (ls.map (refLab (List.ofFn t, List.ofFn t)))) ∧
      ∀ r, prop (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
          (decorateL f fr (castExpr (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
            (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role k : LayerOp N W).input.length)) (.role k))) i t')
          (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ (ls.map (refLab (List.ofFn t, List.ofFn t)))) = some r →
        r = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
          ((ls.take pos ++ outLabs ρ.words k refs ++ ls.drop (pos + k.input.length)).map
            (refLab (List.ofFn t, List.ofFn t))) := by
  have hpos : pos + k.input.length ≤ ls.length := hls ▸ hfit.1
  have hL : ((w.take pos).map ρ.letter).length = pos := by simp; omega
  have hu : (k.input.map ρ.letter).length = k.input.length := by simp
  have hin : ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))).length = k.input.length := by
    rw [withReaders_input_coupon, ρ.input_eq, List.length_map]
  have hlab : wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀
      ((ls.map (refLab (List.ofFn t, List.ofFn t))).take pos) =
      wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ ((ls.take pos).map (refLab (List.ofFn t, List.ofFn t))) := by
    rw [List.map_take]
  have hw : ((ls.map (refLab (List.ofFn t, List.ofFn t))).drop pos).take
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))).length =
      ((ls.drop pos).take k.input.length).map (refLab (List.ofFn t, List.ofFn t)) := by
    rw [hin, List.map_take, List.map_drop]
  refine ⟨?_, ?_⟩
  · refine localOK_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    unfold layerExpr
    refine localOK_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    show LocalOK _ _ (.tensor (.tensor (.id _) (decorateL f fr (opExpr ρ (.role k)) i t')) (.id _)) _
    refine localOK_tensor_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    show LocalOK _ _ (decorateL f fr (castExpr (ρ.input_eq k) (ρ.output_eq k) (Expr.coupon (ρ.coupon k))) i t') _
    refine localOK_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    show LocalOK _ _ (castP (withReaders_input_coupon T.signature (ρ.coupon k))
      (withReaders_output_coupon T.signature (ρ.coupon k)) (PExpr.atom (Fin.castAdd T.letters (ρ.coupon k), f i) : RefExprL (withReaders T.signature) (1 + 2 * N) _ _)) _
    refine localOK_castP_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    rw [hL, hf, wiresPath_take, hlab, hw]
    exact localOK_atomL ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par t
      (Fin.castAdd T.letters (ρ.coupon k), refs, ls.take pos, (ls.drop pos).take k.input.length)
      (by simp only [List.length_take, List.length_drop, hin]; omega)
      (by simp only [List.length_take, List.length_drop]; have := input_length_le_two' k; omega)
  · refine prop_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    unfold layerExpr
    refine prop_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    intro r hr
    have key := prop_tensor_wires (tagSteps tagTr) (codeTrOf lineR)
      (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t) (L := (w.take pos).map ρ.letter)
      (R := (w.drop (pos + (LayerOp.role k : LayerOp N W).input.length)).map ρ.letter) (decorateL f fr (opExpr ρ (.role k)) i t') x₀
      (ls.map (refLab (List.ofFn t, List.ofFn t))) ((outLabs ρ.words k refs).map (refLab (List.ofFn t, List.ofFn t)))
      (by simp; omega) (by simp [outLabs_length, LayerOp.output]) ?_ r hr
    · rw [key, hL]
      simp [List.map_append, List.map_take, List.map_drop, LayerOp.input]
    · intro q hq
      rw [hL] at hq ⊢
      revert q hq
      show ∀ q, prop _ (decorateL f fr (castExpr (ρ.input_eq k) (ρ.output_eq k) (Expr.coupon (ρ.coupon k))) i t') _ =
        some q → _
      refine prop_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
      show ∀ q, prop _ (castP (withReaders_input_coupon T.signature (ρ.coupon k))
        (withReaders_output_coupon T.signature (ρ.coupon k)) (PExpr.atom (Fin.castAdd T.letters (ρ.coupon k), f i) : RefExprL (withReaders T.signature) (1 + 2 * N) _ _)) _ =
          some q → _
      refine prop_castP_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
      intro q' hq'
      rw [hf] at hq'
      exact fibreLawP_out_role ρ roleOf lineR (tagSteps tagTr) hinj (List.ofFn t, List.ofFn t) k refs _ _ q' rfl hq'

/-- **A layer of a reader of a sort letter is coherent along the label path of the wires of its word and propagates
it** to the label path in which the label reference of its wire is its own tag. -/
theorem layer_read {kt : ℕ} (t : Fin kt → Fin d) (b : CompiledLetter N) (hb : IsSortT ρ (ρ.letter b)) (pos : ℕ)
    (w : List (CompiledLetter N)) (hfit : (⟨pos, .read b⟩ : Layer N W).Fits w) (ls : List (LabRef (1 + 2 * N)))
    (hls : ls.length = w.length) (f fr : ℕ → TagRefsL (1 + 2 * N)) (i t' r₀ : ℕ)
    (hfr : fr t' = (readerRefs r₀, ls.take pos, (ls.drop pos).take 1)) :
    LocalOK (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
        (atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
          (List.ofFn t, List.ofFn t))
        (decorateL f fr (castExpr (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .read b⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.read b : LayerOp N W).input.length)) (.read b))) i t')
        (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ (ls.map (refLab (List.ofFn t, List.ofFn t)))) ∧
      ∀ r, prop (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
          (decorateL f fr (castExpr (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .read b⟩ w hfit)) rfl
            (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.read b : LayerOp N W).input.length)) (.read b))) i t')
          (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ (ls.map (refLab (List.ofFn t, List.ofFn t)))) = some r →
        r = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
          ((ls.set pos (tagLab (false, r₀))).map (refLab (List.ofFn t, List.ofFn t))) := by
  have hpos : pos + 1 ≤ ls.length := hls ▸ hfit.1
  have hL : ((w.take pos).map ρ.letter).length = pos := by simp; omega
  have hlab : wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀
      ((ls.map (refLab (List.ofFn t, List.ofFn t))).take pos) =
      wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ ((ls.take pos).map (refLab (List.ofFn t, List.ofFn t))) := by
    rw [List.map_take]
  have hw : ((ls.map (refLab (List.ofFn t, List.ofFn t))).drop pos).take
      ((withReaders T.signature).input (Fin.natAdd T.signature.coupons (ρ.letter b))).length =
      ((ls.drop pos).take 1).map (refLab (List.ofFn t, List.ofFn t)) := by
    rw [withReaders_input_reader, List.map_take, List.map_drop]; rfl
  refine ⟨?_, ?_⟩
  · refine localOK_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    unfold layerExpr
    refine localOK_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    show LocalOK _ _ (.tensor (.tensor (.id _) (decorateL f fr (Expr.read (ρ.letter b)) i t')) (.id _)) _
    refine localOK_tensor_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    show LocalOK _ _ (castP (withReaders_input_reader T.signature (ρ.letter b))
      (withReaders_output_reader T.signature (ρ.letter b)) (PExpr.atom (Fin.natAdd T.signature.coupons (ρ.letter b), fr t') : RefExprL (withReaders T.signature) (1 + 2 * N) _ _)) _
    refine localOK_castP_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    rw [hL, hfr, wiresPath_take, hlab, hw]
    exact localOK_atomL ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par t
      (Fin.natAdd T.signature.coupons (ρ.letter b), readerRefs r₀, ls.take pos, (ls.drop pos).take 1)
      (by rw [withReaders_input_reader]; simp; omega) (by simp)
  · refine prop_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    unfold layerExpr
    refine prop_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    intro r hr
    have key := prop_tensor_wires (tagSteps tagTr) (codeTrOf lineR)
      (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t) (L := (w.take pos).map ρ.letter)
      (R := (w.drop (pos + (LayerOp.read b : LayerOp N W).input.length)).map ρ.letter) (decorateL f fr (Expr.read (ρ.letter b)) i t') x₀
      (ls.map (refLab (List.ofFn t, List.ofFn t))) [refLab (List.ofFn t, List.ofFn t) (tagLab (false, r₀))]
      (by simp; omega) rfl ?_ r hr
    · rw [key, hL, List.set_eq_take_append_cons_drop]
      simp [show pos < ls.length by omega, List.map_take, List.map_drop]
      rfl
    · intro q hq
      rw [hL] at hq ⊢
      revert q hq
      show ∀ q, prop _ (castP (withReaders_input_reader T.signature (ρ.letter b))
        (withReaders_output_reader T.signature (ρ.letter b))
          (PExpr.atom (Fin.natAdd T.signature.coupons (ρ.letter b), fr t') : RefExprL (withReaders T.signature) (1 + 2 * N) _ _)) _ = some q → _
      refine prop_castP_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
      intro q' hq'
      rw [hfr] at hq'
      exact fibreLawP_out_reader ρ roleOf lineR (tagSteps tagTr) (List.ofFn t, List.ofFn t) (ρ.letter b) hb r₀ _ _ q'
        rfl hq'

end Layers

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
