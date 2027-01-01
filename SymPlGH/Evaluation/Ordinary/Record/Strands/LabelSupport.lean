module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCompareReading
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameRange
public import SymPlGH.Evaluation.Ordinary.Record.Strands.SupportFrames

/-!
# States over framed atoms are supported along their label paths

Lemma 17.27 (the frames of a
letter at a pair of labels project onto its support), Lemma 17.26.

* The conditions letter by letter on a word followed by a word give the conditions on the first word at its first
  labels (`letterwiseAt_left`).
* A tuple of strand coordinates supported along a label path in graded frames on supports satisfies the conditions of
  the pure cups letter by letter at the labels of the faces of the letters, when the supports are dual on the reversed
  wire (`letterwiseAt_of_suppW`).
* **The labelled state of an expression over atoms with labelled frames is supported along its label path** where it
  is nonzero, when the frames of the letters project onto the supports (`suppW_of_lvalB_ne`).
* So the state of the second copy in a four-copy comparison vanishes off the conditions of the pure cups on the letters
  of `L U` (`compare_supp_of_frames`): this is the support hypothesis of `compareL_eq_trace`.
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

section LetterwiseLeft

variable {n N : ℕ} (letter : CompiledLetter N → Fin n) (s : Fin n → ℕ) {d : ℕ} {Λ : Type}
  (P : CompiledLetter N → Λ → Λ → List (Fin d) → Prop)

/-- **The conditions letter by letter on a word followed by a word give the conditions on the first word**, at the
first labels. -/
theorem letterwiseAt_left : ∀ (l u : List (CompiledLetter N)) (X Y : List Λ) (cl cu : List (Fin d)),
    X.length = l.length + 1 → cl.length = strandLen s (l.map letter) →
    LetterwiseAt letter s P (l ++ u) (X ++ Y) (cl ++ cu) → LetterwiseAt letter s P l X cl
  | [], _, _, _, cl, _, _, hcl, _ => List.eq_nil_of_length_eq_zero (by rw [hcl]; rfl)
  | x :: l, u, X, Y, cl, cu, hX, hcl, h => by
    obtain ⟨m, l1, ls, rfl⟩ : ∃ m l1 ls, X = m :: l1 :: ls := match X, hX with
      | m :: l1 :: ls, _ => ⟨m, l1, ls, rfl⟩
    rw [List.map_cons, strandLen_cons] at hcl
    simp only [List.cons_append, LetterwiseAt] at h ⊢
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)] at h
    exact ⟨h.1, letterwiseAt_left l u (l1 :: ls) Y (cl.drop (s (letter x))) cu (by simpa using hX)
      (by rw [List.length_drop]; omega) h.2⟩

end LetterwiseLeft

namespace Ribbon

section Support

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) (s : Fin T.letters → ℕ)
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (sp : ∀ y (_ _ : J₀), G → (Fin (s y) → Fin k) → Prop) {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)

/-- **Supported tuples satisfy the conditions of the pure cups at the labels of their faces**, letter by letter, when
the supports are dual on the reversed wire. -/
theorem letterwiseAt_of_suppW
    (hspDual : ∀ x (m l : J₀) (h : G) (ι : Fin (s (ρ.letter x)) → Fin k), sp (ρ.letter x) m l h ι →
      sp (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι ∘ cupRevIdx ρ s hsd x)) :
    ∀ (u : List (CompiledLetter N)) {w : List (Fin T.letters)} (_ : w = u.map ρ.letter) (p : Path J₀ w)
      (x : WordIdx (strandDim (d := sd) s) w), suppW (grSuppOn crd s sp) w p x →
      LetterwiseAt ρ.letter s (fun x l m c => InCup ρ s (CupSuppL ρ s hsd sp l m) crd x c) u (List.ofFn p)
        (toListS s w x)
  | [], _, hw, _, _, _ => by
    subst hw
    rfl
  | y :: u, _, hw, p, x, h => by
    subst hw
    obtain ⟨⟨g, ι, hsp, hc⟩, hrest⟩ := h
    have e1 : List.ofFn p = p 0 :: List.ofFn (fun i : Fin ((u.map ρ.letter).length + 1) => p i.succ) :=
      List.ofFn_succ
    have e2 : List.ofFn (fun i : Fin ((u.map ρ.letter).length + 1) => p i.succ) =
        p (Fin.succ (0 : Fin ((u.map ρ.letter).length + 1))) ::
          List.ofFn (fun i : Fin (u.map ρ.letter).length => p i.succ.succ) := List.ofFn_succ
    have ht : toListS s ((y :: u).map ρ.letter) x = digits s (ρ.letter y) x.1 ++ toListS s (u.map ρ.letter) x.2 := rfl
    rw [e1, e2, ht]
    refine ⟨?_, ?_⟩
    · rw [List.take_left' (length_digits s _ _), ← hc, digits_trCoord]
      exact ⟨g, ι, ⟨hsp, hspDual y _ _ g ι hsp⟩, rfl⟩
    · rw [List.drop_left' (length_digits s _ _), ← e2]
      exact letterwiseAt_of_suppW hspDual u rfl (fun i => p i.succ) x.2 hrest

end Support

section StateSupport

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {n : ℕ} {σ' : Fin n → ι} {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ}
  {e : Fin d ≃ Fin Dp} {sd : ℕ} [NeZero sd] {s : Fin n → ℕ}

/-- **The labelled state of an expression over atoms with labelled frames is supported along its label path** where
it is nonzero, when the frames of the letters project onto the supports. -/
theorem suppW_of_lvalB_ne {A : Type} {inp out : A → List (Fin n)} {S : Set A} {k : ℕ}
    {M : (Fin k → Fin d) → ∀ a, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    {supp : ∀ x (_ _ : J₀), Fin (strandDim (d := sd) s x) → Prop} (hP : LetterProj Wf supp)
    (R : AtomRelL Φ C σ' P κ e s S k M Wf) {w : List (Fin n)} (E : PExpr A inp out [] w)
    (hS : ∀ a ∈ PExpr.atoms E, a ∈ S) (t : Fin k → Fin d) (x : J₀) (q : Path J₀ w)
    (j : WordIdx (strandDim (d := sd) s) w) (h : lvalB (M t) E (q, j) (atLabel x, ()) ≠ 0) :
    suppW supp w q j := by
  have hκ : κ (lvalB (M t) E (q, j) (atLabel x, ())) ≠ 0 := (map_ne_zero κ).mpr h
  rw [lvalB_state_frame R E hS t x q j] at hκ
  obtain ⟨j', -, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hκ
  exact suppW_of_wordFrame_ne hP (left_ne_zero_of_mul hj')

end StateSupport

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

/-- **The state of the second copy vanishes off the conditions of the pure cups on the letters of `L U`** (the support
hypothesis of `compareL_eq_trace`): from labelled frames of the atoms with references and of the pure cups in graded
frames on supports, projecting onto their supports, when the supports are dual on the reversed wire. -/
theorem compare_supp_of_frames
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
      (fun t => sumMatL (Mo t) (fun x p q => pureCupMatL ρ s hsd sp crd (K := P.K) x (p 0) (q 1))) Wf)
    (l u r : List (CompiledLetter N)) (Q : PExpr (BentAtom T N) inpB (outB ρ) [] ((l ++ u ++ r).map ρ.letter))
    (hQ : ∀ a ∈ PExpr.atoms Q, a ∈ S) (t : Fin kt → Fin d)
    (pl : Fin ((l.map ρ.letter).length + 1) → J₀) (pu : Fin ((u.map ρ.letter).length + 1) → J₀)
    (pr : Fin ((r.map ρ.letter).length + 1) → J₀) (cl : Fin (strandLen s (l.map ρ.letter)) → Fin sd)
    (cu : Fin (strandLen s (u.map ρ.letter)) → Fin sd) (cr : Fin (strandLen s (r.map ρ.letter)) → Fin sd) (y : J₀)
    (hne : PExpr.lkval s (refCupKerL ρ s hsd sp crd (Mo t)) Q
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
  have hval := lvalB_eq_lkval s (sumMatL (Mo t) (fun x p q => pureCupMatL ρ s hsd sp crd (K := P.K) x (p 0) (q 1)))
    (refCupKerL ρ s hsd sp crd (Mo t)) (refCupKerL_eq ρ s hsd sp crd (Mo t)) Q q j (atLabel y) ()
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
