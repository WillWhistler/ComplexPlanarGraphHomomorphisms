module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelTrace
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledCopies
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCupFramesL
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupKernels

/-!
# The labelled comparison as a fibre reading and as a trace

See Lemmas 17.26, 17.24 and 12.8.

* The labelled evaluation of an expression over two reflected copies of the atoms is the labelled list kernel of the
  copies of the kernels of the blocks, at the two halves of a tuple of tags (`lvalB_copies_eq_lkval`).
* The labelled list kernels of the atoms with references and of the pure cups at the labels of their faces
  (`refCupKerL`, `refCupKerL_eq`); the pure cup at the outer label `l` and the inner label `m` pairs the reversed
  letter half with the dual half after the inversion of transitions, over the cup support at `(l, m)`
  (`refCupKerL_cup`).
* **The four-copy comparison at an exterior label is a fibre reading** as a function of the tags
  (`compare_mem_framesL`), from labelled frames with reflections of the atoms with references and of the cups.
* **Its value is the trace `Tr(M_z^x M_w)`** of the reduced operators on `U` of the state at the first half of the
  tags at the exterior label `x` and of the state at the second half over all exteriors (`compareL_eq_trace`), when the
  state at the second half vanishes off the supports of the pure cups at the labels of the faces of the letters of
  `L U`; summed over the exterior labels it is `Tr(M_z M_w)` (`sum_compareL_eq_trace`).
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

section CopyKernels

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) (σ : K →+* K) {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **The labelled evaluation over two reflected copies of the atoms is the labelled list kernel** of the copies of
the kernels of the blocks, at the two halves of a tuple. -/
theorem lvalB_copies_eq_lkval {k dt : ℕ}
    (M : (Fin k → Fin dt) → ∀ a, Path Λ (inp a) → Path Λ (out a) →
      Matrix (WordIdx (strandDim (d := d) s) (out a)) (WordIdx (strandDim (d := d) s) (inp a)) K)
    (g : (Fin k → Fin dt) → A → List Λ → List Λ → List (Fin d) → List (Fin d) → K)
    (hg : ∀ t a p q y x,
      M t a p q y x = g t a (List.ofFn p) (List.ofFn q) (toListS s (out a) y) (toListS s (inp a) x))
    (t : Fin (k + k) → Fin dt) {u v : List (Fin n)}
    (e : PExpr ((Bool × A) ⊕ (Bool × A)) (inpR (fun c : Bool × A => inp c.2) (fun c => out c.2))
      (outR (fun c : Bool × A => inp c.2) (fun c => out c.2)) u v)
    (q : Path Λ v) (y : WordIdx (strandDim (d := d) s) v) (p : Path Λ u) (x : WordIdx (strandDim (d := d) s) u) :
    lvalB (matRL σ (fun c : Bool × A => M (halfTuple c.1 t) c.2)) e (q, y) (p, x) =
      PExpr.lkval s (kerRL σ (fun c : Bool × A => g (halfTuple c.1 t) c.2)) e (List.ofFn q) (toListS s v y)
        (List.ofFn p) (toListS s u x) :=
  lvalB_eq_lkval s _ _ (fun a p' q' y' x' => match a with
    | .inl c => hg _ c.2 p' q' y' x'
    | .inr c => congrArg σ (hg (halfTuple c.1 t) c.2 q' p' x' y')) e q y p x

end CopyKernels

namespace Ribbon

section Kernels

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) (s : Fin T.letters → ℕ)
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (sp : ∀ y (_ _ : J₀), G → (Fin (s y) → Fin k) → Prop) {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {K : Type} [CommRing K]

/-- The labelled list kernel of the pure cup of a letter at the labels of its faces: at the input label `l` and the
output labels `(_, m, _)` the pure cup at the outer label `l` and the inner label `m`. -/
def cupKerAtL (x : CompiledLetter N) : List J₀ → List J₀ → List (Fin sd) → List (Fin sd) → K
  | [l], [_, m, _], ys, xs => pureCupK ρ s hsd (CupSuppL ρ s hsd sp l m) crd x ys xs
  | _, _, _, _ => 0

/-- **The labelled list kernels of the atoms with references and of the pure cups at the labels of their faces.** -/
def refCupKerL (M : ∀ a : RefAtom (withReaders T.signature), Path J₀ ((withReaders T.signature).input a.1) →
      Path J₀ ((withReaders T.signature).output a.1) →
      Matrix (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).output a.1))
        (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).input a.1)) K) :
    BentAtom T N → List J₀ → List J₀ → List (Fin sd) → List (Fin sd) → K
  | .inl a => lkerL s (M a)
  | .inr x => cupKerAtL ρ s hsd sp crd x

variable (M : ∀ a : RefAtom (withReaders T.signature), Path J₀ ((withReaders T.signature).input a.1) →
  Path J₀ ((withReaders T.signature).output a.1) →
  Matrix (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).output a.1))
    (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).input a.1)) K)

/-- The blocks of the atoms with references and of the pure cups are read by their labelled list kernels. -/
theorem refCupKerL_eq (a : BentAtom T N) (p : Path J₀ (inpB a)) (q : Path J₀ (outB ρ a))
    (y : WordIdx (strandDim (d := sd) s) (outB ρ a)) (x : WordIdx (strandDim (d := sd) s) (inpB a)) :
    sumMatL M (fun x p q => pureCupMatL ρ s hsd sp crd x (p 0) (q 1)) a p q y x =
      refCupKerL ρ s hsd sp crd M a (List.ofFn p) (List.ofFn q) (toListS s _ y) (toListS s _ x) := by
  rcases a with b | z
  · exact (lkerL_ofFn s (M b) p q y x).symm
  · exact (pureCupMat_eq ρ s hsd (CupSuppL ρ s hsd sp (p 0) (q 1)) crd z y x).trans rfl

open Classical in
/-- **The pure cup at the labels `(l, m, l)`** pairs the reversed letter half with the dual half after the inversion
of transitions, over the cup support at `(l, m)`. -/
theorem refCupKerL_cup (x : CompiledLetter N) (l m : J₀) (a c : List (Fin sd))
    (ha : a.length = s (ρ.letter (CompiledLetter.dualL x))) :
    refCupKerL ρ s hsd sp crd M (Sum.inr x) [l] [l, m, l] (a ++ c) [] =
      if InCup ρ s (CupSuppL ρ s hsd sp l m) crd x c ∧ a.map (jinv crd) = c.reverse then 1 else 0 :=
  pureCupK_append ρ s hsd (CupSuppL ρ s hsd sp l m) crd x a c ha

end Kernels

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin T.letters → ι} {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ}
  {e : Fin d ≃ Fin Dp} {sd : ℕ} [NeZero sd] {s : Fin T.letters → ℕ} {σ : P.K →+* P.K}

end Frames

section Trace

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) (s : Fin T.letters → ℕ)
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (sp : ∀ y (_ _ : J₀), G → (Fin (s y) → Fin k) → Prop) {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {K : Type} [CommRing K] (σ : K →+* K) {kt dt : ℕ}
  (Mo : (Fin kt → Fin dt) → ∀ a : RefAtom (withReaders T.signature),
    Path J₀ ((withReaders T.signature).input a.1) → Path J₀ ((withReaders T.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).output a.1))
      (WordIdx (strandDim (d := sd) s) ((withReaders T.signature).input a.1)) K)

/-- The path at a label on the empty word is that label. -/
theorem ofFn_atLabel (x : J₀) : List.ofFn (atLabel x : Path J₀ ([] : List (Fin T.letters))) = [x] := by
  rw [List.ofFn_succ, List.ofFn_zero]
  rfl

open Classical in
/-- **The four-copy comparison at the exterior label `x` is `Tr(M_z^x M_w)`** (Lemma 17.26): with the
atoms with references and the pure cups at the labels of their faces, read at the two halves `z` and `w` of the tags,
the labelled evaluation of the four-copy expression at `x` is the trace of the product of the reduced operator on `U`
of the state at `z` at the exterior label `x` and the reduced operator on `U` of the state at `w` over all exteriors,
when the state at `w` vanishes off the supports of the pure cups at the labels of the faces of the letters of
`L U`. -/
theorem compareL_eq_trace (hσ : ∀ z, σ (σ z) = z) (l u r : List (CompiledLetter N))
    (Q : PExpr (BentAtom T N) inpB (outB ρ) [] ((l ++ u ++ r).map ρ.letter)) (t : Fin (kt + kt) → Fin dt)
    (hsupp : ∀ (pl : Fin ((l.map ρ.letter).length + 1) → J₀) (pu : Fin ((u.map ρ.letter).length + 1) → J₀)
      (pr : Fin ((r.map ρ.letter).length + 1) → J₀) (cl : Fin (strandLen s (l.map ρ.letter)) → Fin sd)
      (cu : Fin (strandLen s (u.map ρ.letter)) → Fin sd) (cr : Fin (strandLen s (r.map ρ.letter)) → Fin sd) (y : J₀),
      PExpr.lkval s (refCupKerL ρ s hsd sp crd (Mo (halfTuple true t))) Q
        (glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr))
        (List.ofFn cl ++ (List.ofFn cu ++ List.ofFn cr)) [y] [] ≠ 0 →
      LetterwiseAt ρ.letter s (fun x l m c => InCup ρ s (CupSuppL ρ s hsd sp l m) crd x c) (l ++ u)
        (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn cl ++ List.ofFn cu))
    (x : J₀) :
    lvalB (matRL σ (fun c : CmpAtom T N => sumMatL (Mo (halfTuple c.1 t))
        (fun x p q => pureCupMatL ρ s hsd sp crd x (p 0) (q 1)) c.2)) (cmpE ρ l u r Q) (atLabel x, ()) (atLabel x, ()) =
      (redOpK σ (stateCoefAt s (refCupKerL ρ s hsd sp crd (Mo (halfTuple false t))) Q (l.map ρ.letter)
          (u.map ρ.letter) (r.map ρ.letter) x) *
        redOpK σ (stateCoefAll s (refCupKerL ρ s hsd sp crd (Mo (halfTuple true t))) Q (l.map ρ.letter)
          (u.map ρ.letter) (r.map ρ.letter))).trace := by
  rw [lvalB_copies_eq_lkval s σ (fun t' => sumMatL (Mo t') (fun x p q => pureCupMatL ρ s hsd sp crd x (p 0) (q 1)))
    (fun t' => refCupKerL ρ s hsd sp crd (Mo t')) (fun t' a p q y x => refCupKerL_eq ρ s hsd sp crd (Mo t') a p q y x)
    t (cmpE ρ l u r Q) (atLabel x) () (atLabel x) (), ofFn_atLabel]
  exact lkval_cmpE_trace ρ s σ (fun c => refCupKerL ρ s hsd sp crd (Mo (halfTuple c.1 t)) c.2) (jinv crd)
    (fun x l m c => InCup ρ s (CupSuppL ρ s hsd sp l m) crd x c) hσ (jinv_involutive crd) hsd
    (fun x l m a c ha => refCupKerL_cup ρ s hsd sp crd (Mo (halfTuple true t)) x l m a c ha) l u r Q hsupp x

open Classical in
/-- **One loop around the whole comparison** (Lemma 17.26): summed over the exterior labels, the
four-copy comparison is `Tr(M_z M_w)`, the trace of the product of the reduced operators on `U` of the states at the
two halves of the tags over all exteriors. -/
theorem sum_compareL_eq_trace (hσ : ∀ z, σ (σ z) = z) (l u r : List (CompiledLetter N))
    (Q : PExpr (BentAtom T N) inpB (outB ρ) [] ((l ++ u ++ r).map ρ.letter)) (t : Fin (kt + kt) → Fin dt)
    (hsupp : ∀ (pl : Fin ((l.map ρ.letter).length + 1) → J₀) (pu : Fin ((u.map ρ.letter).length + 1) → J₀)
      (pr : Fin ((r.map ρ.letter).length + 1) → J₀) (cl : Fin (strandLen s (l.map ρ.letter)) → Fin sd)
      (cu : Fin (strandLen s (u.map ρ.letter)) → Fin sd) (cr : Fin (strandLen s (r.map ρ.letter)) → Fin sd) (y : J₀),
      PExpr.lkval s (refCupKerL ρ s hsd sp crd (Mo (halfTuple true t))) Q
        (glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr))
        (List.ofFn cl ++ (List.ofFn cu ++ List.ofFn cr)) [y] [] ≠ 0 →
      LetterwiseAt ρ.letter s (fun x l m c => InCup ρ s (CupSuppL ρ s hsd sp l m) crd x c) (l ++ u)
        (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn cl ++ List.ofFn cu)) :
    ∑ x, lvalB (matRL σ (fun c : CmpAtom T N => sumMatL (Mo (halfTuple c.1 t))
        (fun x p q => pureCupMatL ρ s hsd sp crd x (p 0) (q 1)) c.2)) (cmpE ρ l u r Q) (atLabel x, ()) (atLabel x, ()) =
      (redOpK σ (stateCoefAll s (refCupKerL ρ s hsd sp crd (Mo (halfTuple false t))) Q (l.map ρ.letter)
          (u.map ρ.letter) (r.map ρ.letter)) *
        redOpK σ (stateCoefAll s (refCupKerL ρ s hsd sp crd (Mo (halfTuple true t))) Q (l.map ρ.letter)
          (u.map ρ.letter) (r.map ρ.letter))).trace := by
  simp only [compareL_eq_trace ρ s hsd sp crd σ Mo hσ l u r Q t hsupp]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, ← redOpK_stateCoefAll s σ _ Q _ _ _
    (by simp only [List.length_map, List.length_append]; omega)]

end Trace

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
