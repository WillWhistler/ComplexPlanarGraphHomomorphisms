module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelTraceGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelSupport
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCupFramesW

/-!
# The labelled comparison with signed pure cups as a trace

Lemma 17.27 (the cup of `A` is), Lemmas 17.26 and 12.8, Clifford summands.

* The weight of a signed pure cup read on strand lists (`cupWtL`): the weight at the coordinate with the given strand
  list (`cupWtL_toListS`); a weight with `σ(w) * w = 1` gives a list weight with the same property (`cupWtL_unit`).
* The labelled list kernels of the atoms with references and of the signed pure cups at the labels of their faces
  (`refCupKerLW`, `refCupKerLW_eq`); the signed pure cup at the outer label `l` and the inner label `m` is the pure cup
  times the weight of its letter half (`refCupKerLW_cup`).
* **The four-copy comparison with signed pure cups is the trace `Tr(M_z^x M_w)`** of the reduced operators of the
  states at the two halves of the tags (`compareL_eq_traceW`, `sum_compareL_eq_traceW`), when `σ(w) * w = 1`: each
  rotation meets the cup and its own reflected cup, and no weight remains on the legs of `U`. The support of the
  second copy comes from labelled frames as for the pure cups (`compare_supp_of_framesW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

namespace Ribbon

section Kernels

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) (s : Fin T.letters → ℕ)
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (sp : ∀ y (_ _ : J₀), G → (Fin (s y) → Fin k) → Prop) {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {K : Type} [CommRing K]
  (w : ∀ (x : CompiledLetter N) (_ _ : J₀),
    WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → K)

open Classical in
/-- **The weight of a signed pure cup on strand lists**: the weight at the coordinate with the given strand list, and
`1` at lists of no coordinate. -/
def cupWtL (x : CompiledLetter N) (l m : J₀) (ys : List (Fin sd)) : K :=
  if h : ∃ y : WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x],
      toListS s _ y = ys then w x l m h.choose else 1

/-- The cup weight on the strand list of `y` is the weight `w x l m y`. -/
theorem cupWtL_toListS (x : CompiledLetter N) (l m : J₀)
    (y : WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) :
    cupWtL ρ s w x l m (toListS s _ y) = w x l m y := by
  have h : ∃ y' : WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x],
      toListS s _ y' = toListS s _ y := ⟨y, rfl⟩
  unfold cupWtL
  split_ifs
  rw [toListS_injective s _ h.choose_spec]

/-- **A weight with `σ(w) * w = 1` gives a list weight with `σ(w) * w = 1`.** -/
theorem cupWtL_unit (σ : K →+* K) (hw : ∀ x l m y, σ (w x l m y) * w x l m y = 1) (x : CompiledLetter N)
    (l m : J₀) (ys : List (Fin sd)) : σ (cupWtL ρ s w x l m ys) * cupWtL ρ s w x l m ys = 1 := by
  unfold cupWtL
  split_ifs with h
  · exact hw x l m _
  · rw [map_one, one_mul]

/-- The labelled list kernel of the signed pure cup of a letter at the labels of its faces: at the input label `l`
and the output labels `(_, m, _)` the pure cup at the outer label `l` and the inner label `m` times the weight. -/
def cupKerAtLW (x : CompiledLetter N) : List J₀ → List J₀ → List (Fin sd) → List (Fin sd) → K
  | [l], [_, m, _], ys, xs => cupWtL ρ s w x l m ys * pureCupK ρ s hsd (CupSuppL ρ s hsd sp l m) crd x ys xs
  | _, _, _, _ => 0

/-- **The labelled list kernels of the atoms with references and of the signed pure cups at the labels of their
faces.** -/
def refCupKerLW (M : ∀ a : RefAtom (withReaders T.signature), Path J₀ ((withReaders T.signature).input a.1) →
      Path J₀ ((withReaders T.signature).output a.1) →
      Matrix (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).output a.1))
        (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).input a.1)) K) :
    BentAtom T N → List J₀ → List J₀ → List (Fin sd) → List (Fin sd) → K
  | .inl a => lkerL s (M a)
  | .inr x => cupKerAtLW ρ s hsd sp crd w x

variable (M : ∀ a : RefAtom (withReaders T.signature), Path J₀ ((withReaders T.signature).input a.1) →
  Path J₀ ((withReaders T.signature).output a.1) →
  Matrix (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).output a.1))
    (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).input a.1)) K)

/-- The blocks of the atoms with references and of the signed pure cups are read by their labelled list kernels. -/
theorem refCupKerLW_eq (a : BentAtom T N) (p : Path J₀ (inpB a)) (q : Path J₀ (outB ρ a))
    (y : WordIdx (strandDim (d := sd) s) (outB ρ a)) (x : WordIdx (strandDim (d := sd) s) (inpB a)) :
    sumMatL M (fun x p q => pureCupMatLW ρ s hsd sp crd w x (p 0) (q 1)) a p q y x =
      refCupKerLW ρ s hsd sp crd w M a (List.ofFn p) (List.ofFn q) (toListS s _ y) (toListS s _ x) := by
  rcases a with b | z
  · exact (lkerL_ofFn s (M b) p q y x).symm
  · show w z (p 0) (q 1) y * pureCupMatL ρ s hsd sp crd (K := K) z (p 0) (q 1) y x =
      cupWtL ρ s w z (p 0) (q 1) (toListS s [ρ.letter (CompiledLetter.dualL z), ρ.letter z] y) *
        pureCupK ρ s hsd (CupSuppL ρ s hsd sp (p 0) (q 1)) crd z
          (toListS s [ρ.letter (CompiledLetter.dualL z), ρ.letter z] y) (toListS s ([] : List (Fin T.letters)) x)
    exact congrArg₂ (· * ·) (cupWtL_toListS ρ s w z (p 0) (q 1) y).symm
      (pureCupMat_eq ρ s hsd (CupSuppL ρ s hsd sp (p 0) (q 1)) crd z y x)

open Classical in
/-- **The signed pure cup at the labels `(l, m, l)`** pairs the reversed letter half with the dual half after the
inversion of transitions, over the cup support at `(l, m)`, with the weight of the letter half. -/
theorem refCupKerLW_cup (x : CompiledLetter N) (l m : J₀) (a c : List (Fin sd))
    (ha : a.length = s (ρ.letter (CompiledLetter.dualL x))) :
    refCupKerLW ρ s hsd sp crd w M (Sum.inr x) [l] [l, m, l] (a ++ c) [] =
      if InCup ρ s (CupSuppL ρ s hsd sp l m) crd x c ∧ a.map (jinv crd) = c.reverse then
        cupWtL ρ s w x l m (c.reverse.map (jinv crd) ++ c) else 0 := by
  show cupWtL ρ s w x l m (a ++ c) * pureCupK ρ s hsd (CupSuppL ρ s hsd sp l m) crd x (a ++ c) [] = _
  rw [pureCupK_append ρ s hsd (CupSuppL ρ s hsd sp l m) crd x a c ha]
  by_cases h : InCup ρ s (CupSuppL ρ s hsd sp l m) crd x c ∧ a.map (jinv crd) = c.reverse
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h), mul_one,
      (map_eq_reverse_iff (jinv crd) (jinv_involutive crd) a c).1 h.2]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]

end Kernels

section Trace

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) (s : Fin T.letters → ℕ)
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (sp : ∀ y (_ _ : J₀), G → (Fin (s y) → Fin k) → Prop) {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {K : Type} [CommRing K] (σ : K →+* K) {kt dt : ℕ}
  (w : ∀ (x : CompiledLetter N) (_ _ : J₀),
    WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → K)
  (Mo : (Fin kt → Fin dt) → ∀ a : RefAtom (withReaders T.signature),
    Path J₀ ((withReaders T.signature).input a.1) → Path J₀ ((withReaders T.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).output a.1))
      (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).input a.1)) K)

open Classical in
/-- **The four-copy comparison with signed pure cups at the exterior label `x` is `Tr(M_z^x M_w)`** (Lemma 17.26):
with the atoms with references and the signed pure cups at the labels of their faces, read at the two halves `z` and
`w` of the tags, the labelled evaluation of the four-copy expression at `x` is the trace of the product of the reduced
operators on `U` of the states at `z` (at `x`) and at `w` (over all exteriors), when the weights satisfy
`σ(w) * w = 1` and the state at `w` vanishes off the supports of the pure cups at the faces of the letters of `L U`. -/
theorem compareL_eq_traceW (hσ : ∀ z, σ (σ z) = z) (hw : ∀ x l m y, σ (w x l m y) * w x l m y = 1)
    (l u r : List (CompiledLetter N))
    (Q : PExpr (BentAtom T N) inpB (outB ρ) [] ((l ++ u ++ r).map ρ.letter)) (t : Fin (kt + kt) → Fin dt)
    (hsupp : ∀ (pl : Fin ((l.map ρ.letter).length + 1) → J₀) (pu : Fin ((u.map ρ.letter).length + 1) → J₀)
      (pr : Fin ((r.map ρ.letter).length + 1) → J₀) (cl : Fin (strandLen s (l.map ρ.letter)) → Fin sd)
      (cu : Fin (strandLen s (u.map ρ.letter)) → Fin sd) (cr : Fin (strandLen s (r.map ρ.letter)) → Fin sd) (y : J₀),
      PExpr.lkval s (refCupKerLW ρ s hsd sp crd w (Mo (halfTuple true t))) Q
        (glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr))
        (List.ofFn cl ++ (List.ofFn cu ++ List.ofFn cr)) [y] [] ≠ 0 →
      LetterwiseAt ρ.letter s (fun x l m c => InCup ρ s (CupSuppL ρ s hsd sp l m) crd x c) (l ++ u)
        (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn cl ++ List.ofFn cu))
    (x : J₀) :
    lvalB (matRL σ (fun c : CmpAtom T N => sumMatL (Mo (halfTuple c.1 t))
        (fun x p q => pureCupMatLW ρ s hsd sp crd w x (p 0) (q 1)) c.2)) (cmpE ρ l u r Q)
        (atLabel x, ()) (atLabel x, ()) =
      (redOpK σ (stateCoefAt s (refCupKerLW ρ s hsd sp crd w (Mo (halfTuple false t))) Q (l.map ρ.letter)
          (u.map ρ.letter) (r.map ρ.letter) x) *
        redOpK σ (stateCoefAll s (refCupKerLW ρ s hsd sp crd w (Mo (halfTuple true t))) Q (l.map ρ.letter)
          (u.map ρ.letter) (r.map ρ.letter))).trace := by
  rw [lvalB_copies_eq_lkval s σ (fun t' => sumMatL (Mo t') (fun x p q => pureCupMatLW ρ s hsd sp crd w x (p 0) (q 1)))
    (fun t' => refCupKerLW ρ s hsd sp crd w (Mo t'))
    (fun t' a p q y x => refCupKerLW_eq ρ s hsd sp crd w (Mo t') a p q y x)
    t (cmpE ρ l u r Q) (atLabel x) () (atLabel x) (), ofFn_atLabel]
  exact lkval_cmpE_traceW ρ s σ (fun c => refCupKerLW ρ s hsd sp crd w (Mo (halfTuple c.1 t)) c.2) (jinv crd)
    (fun x l m c => InCup ρ s (CupSuppL ρ s hsd sp l m) crd x c) hσ (jinv_involutive crd) hsd
    (fun x l m c => cupWtL ρ s w x l m (c.reverse.map (jinv crd) ++ c))
    (fun x l m c => cupWtL_unit ρ s w σ hw x l m _)
    (fun x l m a c ha => refCupKerLW_cup ρ s hsd sp crd w (Mo (halfTuple true t)) x l m a c ha) l u r Q hsupp x

open Classical in
/-- **One loop around the whole comparison with signed pure cups** (Lemma 17.26): summed over the exterior
labels, the four-copy comparison is `Tr(M_z M_w)`, the trace of the product of the reduced operators on `U` of the
states at the two halves of the tags over all exteriors, when the weights satisfy `σ(w) * w = 1`. -/
theorem sum_compareL_eq_traceW (hσ : ∀ z, σ (σ z) = z) (hw : ∀ x l m y, σ (w x l m y) * w x l m y = 1)
    (l u r : List (CompiledLetter N))
    (Q : PExpr (BentAtom T N) inpB (outB ρ) [] ((l ++ u ++ r).map ρ.letter)) (t : Fin (kt + kt) → Fin dt)
    (hsupp : ∀ (pl : Fin ((l.map ρ.letter).length + 1) → J₀) (pu : Fin ((u.map ρ.letter).length + 1) → J₀)
      (pr : Fin ((r.map ρ.letter).length + 1) → J₀) (cl : Fin (strandLen s (l.map ρ.letter)) → Fin sd)
      (cu : Fin (strandLen s (u.map ρ.letter)) → Fin sd) (cr : Fin (strandLen s (r.map ρ.letter)) → Fin sd) (y : J₀),
      PExpr.lkval s (refCupKerLW ρ s hsd sp crd w (Mo (halfTuple true t))) Q
        (glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr))
        (List.ofFn cl ++ (List.ofFn cu ++ List.ofFn cr)) [y] [] ≠ 0 →
      LetterwiseAt ρ.letter s (fun x l m c => InCup ρ s (CupSuppL ρ s hsd sp l m) crd x c) (l ++ u)
        (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn cl ++ List.ofFn cu)) :
    ∑ x, lvalB (matRL σ (fun c : CmpAtom T N => sumMatL (Mo (halfTuple c.1 t))
        (fun x p q => pureCupMatLW ρ s hsd sp crd w x (p 0) (q 1)) c.2)) (cmpE ρ l u r Q)
        (atLabel x, ()) (atLabel x, ()) =
      (redOpK σ (stateCoefAll s (refCupKerLW ρ s hsd sp crd w (Mo (halfTuple false t))) Q (l.map ρ.letter)
          (u.map ρ.letter) (r.map ρ.letter)) *
        redOpK σ (stateCoefAll s (refCupKerLW ρ s hsd sp crd w (Mo (halfTuple true t))) Q (l.map ρ.letter)
          (u.map ρ.letter) (r.map ρ.letter))).trace := by
  simp only [compareL_eq_traceW ρ s hsd sp crd σ w Mo hσ hw l u r Q t hsupp]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, ← redOpK_stateCoefAll s σ _ Q _ _ _
    (by simp only [List.length_map, List.length_append]; omega)]

end Trace

section CompareSupport

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin T.letters → ι} {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ}
  {e : Fin d ≃ Fin Dp} {sd : ℕ} [NeZero sd] (s : Fin T.letters → ℕ)
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (sp : ∀ y (_ _ : J₀), G → (Fin (s y) → Fin k) → Prop) (crd : G × Fin k ↪ Fin sd)
  (w : ∀ (x : CompiledLetter N) (_ _ : J₀),
    WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → P.K)

/-- **The state of the second copy vanishes off the conditions of the pure cups on the letters of `L U`**, with signed
pure cups (the support hypothesis of `compareL_eq_traceW`): from labelled frames of the atoms with references and of
the signed pure cups in graded frames on supports, projecting onto their supports, when the supports are dual on the
reversed wire. -/
theorem compare_supp_of_framesW
    (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (s (ρ.letter x)) → Fin k), sp (ρ.letter x) m l h ι' →
      sp (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ s hsd x))
    {S : Set (BentAtom T N)} {kt : ℕ}
    {Mo : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature),
      Path J₀ ((withReaders T.signature).input a.1) → Path J₀ ((withReaders T.signature).output a.1) →
      Matrix (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).output a.1))
        (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).input a.1)) P.K}
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (hP : LetterProj Wf (grSuppOn crd s sp))
    (R : AtomRelL Φ C σ' P κ e s S kt
      (fun t => sumMatL (Mo t) (fun x p q => pureCupMatLW ρ s hsd sp crd w x (p 0) (q 1))) Wf)
    (l u r : List (CompiledLetter N)) (Q : PExpr (BentAtom T N) inpB (outB ρ) [] ((l ++ u ++ r).map ρ.letter))
    (hQ : ∀ a ∈ PExpr.atoms Q, a ∈ S) (t : Fin kt → Fin d)
    (pl : Fin ((l.map ρ.letter).length + 1) → J₀) (pu : Fin ((u.map ρ.letter).length + 1) → J₀)
    (pr : Fin ((r.map ρ.letter).length + 1) → J₀) (cl : Fin (strandLen s (l.map ρ.letter)) → Fin sd)
    (cu : Fin (strandLen s (u.map ρ.letter)) → Fin sd) (cr : Fin (strandLen s (r.map ρ.letter)) → Fin sd) (y : J₀)
    (hne : PExpr.lkval s (refCupKerLW ρ s hsd sp crd w (Mo t)) Q
      (glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr))
      (List.ofFn cl ++ (List.ofFn cu ++ List.ofFn cr)) [y] [] ≠ 0) :
    LetterwiseAt ρ.letter s (fun x l m c => InCup ρ s (CupSuppL ρ s hsd sp l m) crd x c) (l ++ u)
      (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn cl ++ List.ofFn cu) := by
  set Lab := glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr) with hLab
  have hlen : Lab.length = ((l ++ u ++ r).map ρ.letter).length + 1 := by
    rw [hLab, length_glue3]
    simp only [List.length_map, List.length_append]
  let q : Path J₀ ((l ++ u ++ r).map ρ.letter) := fun i => Lab[i.1]'(by rw [hlen]; exact i.2)
  have hq : List.ofFn q = Lab := by
    apply List.ext_getElem (by rw [List.length_ofFn, hlen])
    intro i h1 h2
    simp only [List.getElem_ofFn, q]
  obtain ⟨j, hj⟩ := exists_toListS s ((l ++ u ++ r).map ρ.letter) (List.ofFn cl ++ (List.ofFn cu ++ List.ofFn cr))
    (by simp only [List.length_append, List.length_ofFn, List.map_append, strandLen_append]; omega)
  have hval := lvalB_eq_lkval s (sumMatL (Mo t) (fun x p q => pureCupMatLW ρ s hsd sp crd w x (p 0) (q 1)))
    (refCupKerLW ρ s hsd sp crd w (Mo t)) (refCupKerLW_eq ρ s hsd sp crd w (Mo t)) Q q j (atLabel y) ()
  rw [hq, hj, ofFn_atLabel] at hval
  have hsW := suppW_of_lvalB_ne hP R Q hQ t y q j (by rw [hval]; exact hne)
  have hLW := letterwiseAt_of_suppW ρ s hsd sp crd hspDual (l ++ u ++ r) rfl q j hsW
  rw [hq, hj] at hLW
  exact letterwiseAt_left ρ.letter s _ (l ++ u) r (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr).tail
    (List.ofFn cl ++ List.ofFn cu) (List.ofFn cr)
    (by
      rw [length_glueP _ _ List.length_ofFn, List.length_ofFn]
      simp only [List.length_map, List.length_append]
      omega)
    (by simp only [List.length_append, List.length_ofFn, List.map_append, strandLen_append])
    (by simpa only [hLab, List.append_assoc, glueP] using hLW)

end CompareSupport

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
